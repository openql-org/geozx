// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Strict bounded OpenQASM 2 unitary subset, with no external include loading.
use crate::{
    Cyclotomic8 as C, Error, RationalAngle as A, RationalPhase as P, Result,
    circuit::Gate,
    dynamic_program::Condition,
    program::{Program, ProgramLimits},
};
use std::collections::BTreeMap;

mod dynamic;
mod expression;
pub use dynamic::{read_qasm2_dynamic, write_qasm2_dynamic};
use expression::angle;

#[derive(Debug, Clone, Copy)]
pub struct QasmLimits {
    pub max_bytes: usize,
    pub max_tokens: usize,
    pub program: ProgramLimits,
}
impl Default for QasmLimits {
    fn default() -> Self {
        Self {
            max_bytes: 1_000_000,
            max_tokens: 200_000,
            program: ProgramLimits::default(),
        }
    }
}
#[derive(Debug, Clone)]
struct Token {
    text: String,
    offset: usize,
}
fn syntax(offset: usize) -> Error {
    Error::QasmSyntax { offset }
}
fn lex(source: &str, limits: QasmLimits) -> Result<Vec<Token>> {
    if source.len() > limits.max_bytes {
        return Err(Error::QasmLimit(Some("max_bytes")));
    }
    let bytes = source.as_bytes();
    let mut i = 0;
    let mut tokens = vec![];
    while i < bytes.len() {
        if bytes[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if bytes[i..].starts_with(b"//") {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i..].starts_with(b"/*") {
            let close = bytes[i + 2..]
                .windows(2)
                .position(|pair| pair == b"*/")
                .ok_or_else(|| syntax(i))?;
            i += close + 4;
            continue;
        }
        let start = i;
        if bytes[i] == b'"' {
            i += 1;
            while i < bytes.len() && bytes[i] != b'"' {
                if !bytes[i].is_ascii() || matches!(bytes[i], b'\\' | b'\n' | b'\r') {
                    return Err(syntax(i));
                }
                i += 1;
            }
            if i == bytes.len() {
                return Err(syntax(start));
            }
            i += 1;
        } else if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
        } else if bytes[i].is_ascii_digit() {
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'.') {
                i += 1;
            }
        } else if b"[](),;+-*/{}=>".contains(&bytes[i]) {
            i += 1;
        } else {
            return Err(syntax(i));
        }
        if tokens.len() == limits.max_tokens {
            return Err(Error::QasmLimit(Some("max_tokens")));
        }
        tokens.push(Token {
            text: source[start..i].to_owned(),
            offset: start,
        });
    }
    Ok(tokens)
}
/// A complete register, or one qubit of it, as (first qubit, length, is a register).
fn operand(
    tokens: &[Token],
    registers: &BTreeMap<String, (usize, usize)>,
) -> Result<(usize, usize, bool)> {
    let offset = tokens.first().map_or(0, |token| token.offset);
    let register = |name: &Token| registers.get(&name.text).copied();
    match tokens {
        [name] => {
            let (start, len) = register(name).ok_or_else(|| syntax(offset))?;
            Ok((start, len, true))
        }
        [name, open, index, close] if open.text == "[" && close.text == "]" => {
            let (start, len) = register(name).ok_or_else(|| syntax(offset))?;
            let value: usize = index.text.parse().map_err(|_| syntax(index.offset))?;
            if value >= len {
                return Err(Error::InvalidQubit);
            }
            Ok((start + value, 1, false))
        }
        _ => Err(syntax(offset)),
    }
}
struct Instruction {
    name: String,
    parameters: Vec<A>,
    qubits: Vec<usize>,
    condition: Option<Condition>,
    /// The classical bit of a measurement.
    bit: Option<usize>,
}
fn signature(name: &str) -> Result<(usize, usize)> {
    match name {
        "h" | "x" | "y" | "z" | "s" | "sdg" | "t" | "tdg" | "id" | "sx" | "sxdg" => Ok((0, 1)),
        "cx" | "CX" | "cy" | "cz" | "ch" | "csx" | "swap" => Ok((0, 2)),
        "ccx" | "cswap" => Ok((0, 3)),
        "u1" | "p" | "rx" | "ry" | "rz" => Ok((1, 1)),
        "crx" | "cry" | "crz" | "cu1" | "rxx" | "rzz" => Ok((1, 2)),
        "u2" => Ok((2, 1)),
        "u3" | "U" => Ok((3, 1)),
        "cu3" => Ok((3, 2)),
        "cu" => Ok((4, 2)),
        "mcx" => Ok((0, 0)),
        "mcp" => Ok((1, 0)),
        _ => Err(Error::UnsupportedQasm),
    }
}
fn is_keyword(name: &str) -> bool {
    let words = [
        "pi", "include", "qreg", "creg", "gate", "opaque", "measure", "reset", "barrier", "if",
    ];
    words.contains(&name)
}
fn identifier(token: &Token) -> Result<String> {
    if !token.text.as_bytes()[0].is_ascii_lowercase() || is_keyword(&token.text) {
        return Err(syntax(token.offset));
    }
    Ok(token.text.clone())
}
type Parts<'a> = Vec<&'a [Token]>;
/// Split `name(parameters) arguments` into comma-separated token lists.
fn split_call(statement: &[Token]) -> Result<(Parts<'_>, Parts<'_>)> {
    let rest = &statement[1..];
    let mut parameters = vec![];
    let mut first = 0;
    if rest.first().is_some_and(|t| t.text == "(") {
        let mut depth = 0;
        let mut start = 1;
        for (i, token) in rest.iter().enumerate() {
            match token.text.as_str() {
                "(" => depth += 1,
                ")" => depth -= 1,
                _ => {}
            }
            if depth == 0 || (depth == 1 && token.text == ",") {
                parameters.push(&rest[start..i]);
                start = i + 1;
            }
            if depth == 0 {
                first = start;
                break;
            }
        }
        if first == 0 {
            return Err(syntax(statement[0].offset));
        }
        if parameters.len() == 1 && parameters[0].is_empty() {
            parameters.clear();
        }
    }
    let arguments = rest[first..].split(|t| t.text == ",").collect();
    Ok((parameters, arguments))
}
/// One statement of a gate body; qubits index the formal qubit arguments.
struct Call {
    name: String,
    parameters: Vec<Vec<Token>>,
    qubits: Vec<usize>,
}
struct Definition {
    parameters: Vec<String>,
    qubits: usize,
    body: Vec<Call>,
}
/// Nested gate definitions deeper than this are rejected.
const MAX_DEPTH: usize = 256;
struct Reader {
    limits: QasmLimits,
    registers: BTreeMap<String, (usize, usize)>,
    qubits: usize,
    instructions: Vec<Instruction>,
    included: bool,
    definitions: BTreeMap<String, Definition>,
    calls: usize,
    /// Number, first bit, and length of each classical register; None rejects them.
    classical: Option<BTreeMap<String, (usize, usize, usize)>>,
    condition: Option<Condition>,
}
impl Reader {
    fn check(&self, head: &Token, parameters: usize, arguments: usize) -> Result<()> {
        let name = head.text.as_str();
        let (parameter_count, arity) = match self.definitions.get(name) {
            Some(definition) => (definition.parameters.len(), definition.qubits),
            None => {
                let signature = signature(name)?;
                if !self.included && !matches!(name, "CX" | "U") {
                    return Err(Error::UnsupportedQasm);
                }
                signature
            }
        };
        if parameters != parameter_count || (arity != 0 && arguments != arity) {
            return Err(syntax(head.offset));
        }
        Ok(())
    }
    fn include(&mut self, statement: &[Token]) -> Result<()> {
        if statement.len() != 2 || statement[1].text != "\"qelib1.inc\"" {
            return Err(Error::UnsupportedQasm);
        }
        if self.definitions.keys().any(|name| signature(name).is_ok()) {
            return Err(syntax(statement[0].offset));
        }
        self.included = true;
        Ok(())
    }
    /// The new name and positive length in `qreg name[length]` or `creg name[length]`.
    fn declaration(&self, statement: &[Token]) -> Result<(String, usize)> {
        let [head, name, open, size, close] = statement else {
            return Err(syntax(statement[0].offset));
        };
        if open.text != "[" || close.text != "]" {
            return Err(syntax(head.offset));
        }
        let name_text = identifier(name)?;
        let len: usize = size.text.parse().map_err(|_| syntax(size.offset))?;
        let classical = self.classical.as_ref();
        let used = classical.is_some_and(|c| c.contains_key(&name_text));
        if len == 0 || used || self.registers.contains_key(&name_text) {
            return Err(syntax(name.offset));
        }
        Ok((name_text, len))
    }
    fn register(&mut self, statement: &[Token]) -> Result<()> {
        let (name_text, len) = self.declaration(statement)?;
        let total = self
            .qubits
            .checked_add(len)
            .ok_or(Error::ProgramLimit(None))?;
        if total > self.limits.program.max_qubits {
            return Err(Error::ProgramLimit(Some("max_qubits")));
        }
        self.registers.insert(name_text, (self.qubits, len));
        self.qubits = total;
        Ok(())
    }
    /// Read `name(parameters) qubits { body }` after the keyword `gate`.
    fn define(&mut self, header: &[Token], body: &[Token], offset: usize) -> Result<()> {
        let head = header.first().ok_or_else(|| syntax(offset))?;
        let name = identifier(head)?;
        let builtin = self.included && signature(&name).is_ok();
        if builtin || self.definitions.contains_key(&name) {
            return Err(syntax(head.offset));
        }
        let names = |parts: Parts| -> Result<Vec<String>> {
            let mut names = vec![];
            for part in parts {
                let [token] = part else {
                    return Err(syntax(head.offset));
                };
                let name = identifier(token)?;
                if names.contains(&name) {
                    return Err(syntax(token.offset));
                }
                names.push(name);
            }
            Ok(names)
        };
        let (parameters, arguments) = split_call(header)?;
        let (parameters, arguments) = (names(parameters)?, names(arguments)?);
        let zeros: BTreeMap<_, _> = parameters.iter().map(|p| (p.clone(), A::ZERO)).collect();
        let mut calls = vec![];
        let mut statements: Vec<_> = body.split(|t| t.text == ";").collect();
        if statements.pop().is_some_and(|last| !last.is_empty()) {
            return Err(syntax(head.offset));
        }
        for statement in statements {
            let call = statement.first().ok_or_else(|| syntax(head.offset))?;
            let (values, operands) = split_call(statement)?;
            let mut qubits = vec![];
            for operand in operands {
                let position = match operand {
                    [token] => arguments.iter().position(|name| *name == token.text),
                    _ => None,
                };
                qubits.push(position.ok_or_else(|| syntax(call.offset))?);
            }
            if call.text == "barrier" && values.is_empty() {
                continue;
            }
            self.check(call, values.len(), qubits.len())?;
            for value in &values {
                // Values are unknown here, so only malformed expressions are errors.
                if let Err(error @ Error::QasmSyntax { .. }) = angle(value, &zeros) {
                    return Err(error);
                }
            }
            calls.push(Call {
                name: call.text.clone(),
                parameters: values.into_iter().map(<[Token]>::to_vec).collect(),
                qubits,
            });
        }
        let definition = Definition {
            parameters,
            qubits: arguments.len(),
            body: calls,
        };
        self.definitions.insert(name, definition);
        Ok(())
    }
    fn expand(
        &mut self,
        name: &str,
        parameters: Vec<A>,
        qubits: Vec<usize>,
        depth: usize,
    ) -> Result<()> {
        // Every call counts, because definitions can multiply without emitting gates.
        if depth > MAX_DEPTH {
            return Err(Error::QasmLimit(None));
        }
        if self.calls == self.limits.max_tokens {
            return Err(Error::QasmLimit(Some("max_tokens")));
        }
        self.calls += 1;
        // A gate body refers only to earlier definitions, so it cannot contain itself.
        if let Some(definition) = self.definitions.remove(name) {
            let result = self.expand_body(&definition, parameters, &qubits, depth);
            self.definitions.insert(name.to_owned(), definition);
            return result;
        }
        self.push(name, parameters, qubits, None)
    }
    fn push(
        &mut self,
        name: &str,
        parameters: Vec<A>,
        qubits: Vec<usize>,
        bit: Option<usize>,
    ) -> Result<()> {
        if self.instructions.len() == self.limits.program.max_gates {
            return Err(Error::ProgramLimit(Some("max_gates")));
        }
        self.instructions.push(Instruction {
            name: name.to_owned(),
            parameters,
            qubits,
            condition: self.condition,
            bit,
        });
        Ok(())
    }
    fn expand_body(
        &mut self,
        definition: &Definition,
        parameters: Vec<A>,
        qubits: &[usize],
        depth: usize,
    ) -> Result<()> {
        let distinct: std::collections::BTreeSet<_> = qubits.iter().collect();
        if distinct.len() != qubits.len() {
            return Err(Error::InvalidQubit);
        }
        let names = definition.parameters.iter().cloned();
        let names: BTreeMap<_, _> = names.zip(parameters).collect();
        for call in &definition.body {
            let values = call.parameters.iter().map(|tokens| angle(tokens, &names));
            let values = values.collect::<Result<_>>()?;
            let operands = call.qubits.iter().map(|&k| qubits[k]).collect();
            self.expand(&call.name, values, operands, depth + 1)?;
        }
        Ok(())
    }
    fn apply(&mut self, statement: &[Token]) -> Result<()> {
        let head = &statement[0];
        let barrier = head.text == "barrier";
        if !barrier && !self.definitions.contains_key(&head.text) {
            signature(&head.text)?;
        }
        let (values, arguments) = split_call(statement)?;
        if !barrier {
            self.check(head, values.len(), arguments.len())?;
        }
        let none = BTreeMap::new();
        let values = values.iter().map(|part| angle(part, &none));
        let values: Vec<_> = values.collect::<Result<_>>()?;
        let operands = arguments.iter().map(|part| operand(part, &self.registers));
        let operands: Vec<_> = operands.collect::<Result<_>>()?;
        if barrier {
            // A barrier is the identity map; it constrains only scheduling.
            return if values.is_empty() {
                Ok(())
            } else {
                Err(syntax(head.offset))
            };
        }
        // Registers of equal length are applied elementwise; single qubits are repeated.
        let mut lengths = operands.iter().filter(|o| o.2).map(|o| o.1);
        let length = lengths.next().unwrap_or(1);
        if lengths.any(|other| other != length) {
            return Err(syntax(head.offset));
        }
        for k in 0..length {
            let element =
                |&(start, _, register): &(usize, usize, bool)| start + if register { k } else { 0 };
            let qubits = operands.iter().map(element).collect();
            self.expand(&head.text, values.clone(), qubits, 0)?;
        }
        Ok(())
    }
}
fn parse(source: &str, limits: QasmLimits) -> Result<(usize, Vec<Instruction>)> {
    let reader = read(source, limits, None)?;
    Ok((reader.qubits, reader.instructions))
}
fn read(
    source: &str,
    limits: QasmLimits,
    classical: Option<BTreeMap<String, (usize, usize, usize)>>,
) -> Result<Reader> {
    let tokens = lex(source, limits)?;
    if tokens.len() < 3
        || tokens[0].text != "OPENQASM"
        || tokens[1].text != "2.0"
        || tokens[2].text != ";"
    {
        return Err(syntax(0));
    }
    let mut reader = Reader {
        limits,
        registers: BTreeMap::new(),
        qubits: 0,
        instructions: vec![],
        included: false,
        definitions: BTreeMap::new(),
        calls: 0,
        classical,
        condition: None,
    };
    let mut index = 3;
    let find = |from: usize, text: &str| {
        let position = tokens[from..].iter().position(|t| t.text == text);
        position.ok_or_else(|| syntax(source.len()))
    };
    while index < tokens.len() {
        let head = &tokens[index];
        if head.text == "gate" {
            let open = index + find(index, "{")?;
            let close = open + find(open, "}")?;
            reader.define(
                &tokens[index + 1..open],
                &tokens[open + 1..close],
                head.offset,
            )?;
            index = close + 1;
            continue;
        }
        let length = find(index, ";")?;
        let statement = &tokens[index..index + length];
        index += length + 1;
        match head.text.as_str() {
            ";" => return Err(syntax(head.offset)),
            "include" => reader.include(statement)?,
            "qreg" => reader.register(statement)?,
            _ if reader.classical.is_some() => reader.dynamic(statement)?,
            _ => reader.apply(statement)?,
        }
    }
    Ok(reader)
}
/// Parse and lower unitary named gates to Program, preserving their full global factor.
pub fn read_qasm2(source: &str, limits: QasmLimits) -> Result<Program> {
    let (qubits, operations) = operations(source, limits)?;
    Program::from_operations(qubits, &operations, limits.program)
}
/// Read a circuit and lower it with additional zero-state wires after its qubits; see
/// `Program::from_operations_with_ancillas`.
pub fn read_qasm2_with_ancillas(
    source: &str,
    limits: QasmLimits,
    ancillas: usize,
) -> Result<Program> {
    let (qubits, operations) = operations(source, limits)?;
    Program::from_operations_with_ancillas(qubits, &operations, ancillas, limits.program)
}
fn operations(source: &str, limits: QasmLimits) -> Result<(usize, Vec<crate::diagram::Operation>)> {
    let (qubits, instructions) = parse(source, limits)?;
    let operations = instructions
        .iter()
        .map(operation)
        .collect::<Result<Vec<_>>>()?;
    Ok((qubits, operations.into_iter().flatten().collect()))
}

/// Read the extended rational-angle subset using Qiskit named-gate phase conventions.
/// U/u3 are U3, while rz is exp(-i*angle*Z/2), distinct from u1.
pub fn read_qasm2_diagram(
    source: &str,
    limits: QasmLimits,
    diagram_limits: crate::diagram::DiagramLimits,
) -> Result<crate::diagram::Diagram> {
    let (qubits, instructions) = parse(source, limits)?;
    let space = crate::EuclideanSpace::new(0);
    let site = space.standard_site().unwrap();
    let mut builder =
        crate::diagram::DiagramBuilder::new(space, vec![site; qubits], diagram_limits)?;
    for instruction in instructions {
        if let Some(operation) = operation(&instruction)? {
            builder.append(operation)?;
        }
    }
    Ok(builder.finish())
}
fn operation(instruction: &Instruction) -> Result<Option<crate::diagram::Operation>> {
    use crate::diagram::Operation as O;
    let q = &instruction.qubits;
    let a = &instruction.parameters;
    let phase = |n, d| P::new(n, d);
    let z = |p| {
        O::Gate(Gate::ZPhase {
            qubit: q[0],
            phase: p,
        })
    };
    Ok(Some(match instruction.name.as_str() {
        "id" => return Ok(None),
        "h" => Gate::H(q[0]).into(),
        "x" => Gate::XPhase {
            qubit: q[0],
            phase: phase(1, 1)?,
        }
        .into(),
        "y" => O::Y(q[0]),
        "z" => z(phase(1, 1)?),
        "s" => z(phase(1, 2)?),
        "sdg" => z(phase(3, 2)?),
        "t" => z(phase(1, 4)?),
        "tdg" => z(phase(7, 4)?),
        "sx" | "sxdg" => Gate::XPhase {
            qubit: q[0],
            phase: phase(if instruction.name == "sx" { 1 } else { 3 }, 2)?,
        }
        .into(),
        "u1" | "p" => z(a[0].phase()?),
        "rx" => O::Rx {
            qubit: q[0],
            angle: a[0],
        },
        "ry" => O::Ry {
            qubit: q[0],
            angle: a[0],
        },
        "rz" => O::Rz {
            qubit: q[0],
            angle: a[0],
        },
        "u2" => O::U3 {
            qubit: q[0],
            theta: A::new(1, 2)?,
            phi: a[0],
            lambda: a[1],
        },
        "u3" | "U" => O::U3 {
            qubit: q[0],
            theta: a[0],
            phi: a[1],
            lambda: a[2],
        },
        "cx" | "CX" => Gate::Cnot {
            control: q[0],
            target: q[1],
        }
        .into(),
        "cz" => O::Cz(q[0], q[1]),
        "swap" => O::Swap(q[0], q[1]),
        "cy" | "ch" => O::ControlledU {
            control: q[0],
            target: q[1],
            theta: A::new(1, if instruction.name == "cy" { 1 } else { 2 })?,
            phi: if instruction.name == "cy" {
                A::new(1, 2)?
            } else {
                A::ZERO
            },
            lambda: if instruction.name == "cy" {
                A::new(1, 2)?
            } else {
                A::new(1, 1)?
            },
            gamma: A::ZERO,
        },
        "csx" => O::ControlledU {
            control: q[0],
            target: q[1],
            theta: A::new(1, 2)?,
            phi: A::new(-1, 2)?,
            lambda: A::new(1, 2)?,
            gamma: A::new(1, 4)?,
        },
        "mcx" => O::ControlledX {
            controls: q[..q.len() - 1].to_vec(),
            target: *q.last().unwrap(),
        },
        "mcp" => O::ControlledPhase {
            controls: q[..q.len() - 1].to_vec(),
            target: *q.last().unwrap(),
            angle: a[0],
        },
        "crx" => O::Crx {
            control: q[0],
            target: q[1],
            angle: a[0],
        },
        "cry" => O::Cry {
            control: q[0],
            target: q[1],
            angle: a[0],
        },
        "crz" => O::Crz {
            control: q[0],
            target: q[1],
            angle: a[0],
        },
        "cu1" => O::ControlledPhase {
            controls: vec![q[0]],
            target: q[1],
            angle: a[0],
        },
        "cu3" | "cu" => O::ControlledU {
            control: q[0],
            target: q[1],
            theta: a[0],
            phi: a[1],
            lambda: a[2],
            gamma: if instruction.name == "cu" {
                a[3]
            } else {
                A::ZERO
            },
        },
        "rxx" => O::Rxx {
            a: q[0],
            b: q[1],
            angle: a[0],
        },
        "rzz" => O::Rzz {
            a: q[0],
            b: q[1],
            angle: a[0],
        },
        "ccx" => O::ControlledX {
            controls: vec![q[0], q[1]],
            target: q[2],
        },
        "cswap" => O::ControlledSwap {
            control: q[0],
            a: q[1],
            b: q[2],
        },
        _ => return Err(Error::UnsupportedQasm),
    }))
}

fn line(output: &mut String, text: &str, limits: QasmLimits) -> Result<()> {
    if output
        .len()
        .checked_add(text.len())
        .is_none_or(|len| len > limits.max_bytes)
    {
        return Err(Error::QasmLimit(Some("max_bytes")));
    }
    output.push_str(text);
    Ok(())
}
/// OpenQASM 2 cannot encode this API's arbitrary explicit global scalar.
pub fn write_qasm2(program: &Program, limits: QasmLimits) -> Result<String> {
    if !program.scalar_value().is_ok_and(|value| value == C::ONE) {
        return Err(Error::UnsupportedQasm);
    }
    write_gates(program, limits)
}
fn write_gates(program: &Program, limits: QasmLimits) -> Result<String> {
    if program.qubits() > limits.program.max_qubits {
        return Err(Error::ProgramLimit(Some("max_qubits")));
    }
    let mut output = String::new();
    line(
        &mut output,
        "OPENQASM 2.0;\ninclude \"qelib1.inc\";\n",
        limits,
    )?;
    if program.qubits() > 0 {
        line(
            &mut output,
            &format!("qreg q[{}];\n", program.qubits()),
            limits,
        )?;
    }
    let mut emitted = 0;
    for &gate in program.gates() {
        let lines = match gate {
            Gate::H(q) => vec![format!("h q[{q}];\n")],
            Gate::Cnot { control, target } => vec![format!("cx q[{control}],q[{target}];\n")],
            Gate::ZPhase { qubit, phase } => vec![format!(
                "u1({}*pi/{}) q[{qubit}];\n",
                phase.numerator(),
                phase.denominator()
            )],
            Gate::XPhase { qubit, phase } => vec![
                format!("h q[{qubit}];\n"),
                format!(
                    "u1({}*pi/{}) q[{qubit}];\n",
                    phase.numerator(),
                    phase.denominator()
                ),
                format!("h q[{qubit}];\n"),
            ],
        };
        for text in lines {
            if emitted == limits.program.max_gates {
                return Err(Error::ProgramLimit(Some("max_gates")));
            }
            emitted += 1;
            line(&mut output, &text, limits)?;
        }
    }
    // The output must also meet the reader's token budget before it is returned.
    lex(&output, limits)?;
    Ok(output)
}

/// Write a unit global phase as exact one-wire gate identities before the program.
/// Multiples of pi/4 use Clifford gates only, so the export of a Clifford program is
/// Clifford. Nonunit magnitudes and nontrivial zero-wire scalars remain unsupported.
pub fn write_qasm2_with_global_phase(program: &Program, limits: QasmLimits) -> Result<String> {
    let (root, rest) = unit_phase(program)?;
    if root == 0 && rest == P::ZERO {
        return write_gates(program, limits);
    }
    if program.qubits() == 0 {
        return Err(Error::UnsupportedQasm);
    }
    let mut gates = vec![];
    let (half, pi) = (P::new(1, 2)?, P::new(1, 1)?);
    if root % 2 == 1 {
        // In application order, (P(pi/2) H)^3 = exp(i*pi/4) I, and its conjugate.
        let quarter = root % 4 == 1;
        let phase = if quarter { half } else { half.negated() };
        gates.extend([Gate::ZPhase { qubit: 0, phase }, Gate::H(0)].repeat(3));
    }
    // The remaining root is a multiple of pi/2: 0 or pi if the root was odd.
    let even = match root {
        1 | 7 => 0,
        3 | 5 => 4,
        even => even,
    };
    for phase in [P::new(even, 4)?, rest] {
        if phase != P::ZERO {
            // X P(a) X P(a) = exp(i*pi*a) I, in application order P, X, P, X.
            let flip = Gate::XPhase {
                qubit: 0,
                phase: pi,
            };
            gates.extend([Gate::ZPhase { qubit: 0, phase }, flip].repeat(2));
        }
    }
    gates.extend_from_slice(program.gates());
    write_gates(
        &Program::new(program.qubits(), gates, limits.program)?,
        limits,
    )
}
/// Write the gates alone. The output equals the program up to its unit global phase,
/// which is dropped; other scalars remain unsupported.
pub fn write_qasm2_without_global_phase(program: &Program, limits: QasmLimits) -> Result<String> {
    unit_phase(program)?;
    write_gates(program, limits)
}
/// Write a unit scalar as exp(i*pi*(root/4 + rest)) with root in 0..8. Multiples of 1/4
/// belong to the root; a common denominator with other phases is not required.
fn unit_phase(program: &Program) -> Result<(i128, P)> {
    let magnitude = crate::GlobalFactor {
        sqrt2_power: program.factor().sqrt2_power,
        phase: P::ZERO,
    }
    .apply_to_cyclotomic8(program.scalar())
    .map_err(|_| Error::UnsupportedQasm)?;
    let root = (0..8).find(|&k| magnitude == C::omega(k));
    let root = root.ok_or(Error::UnsupportedQasm)? as i128;
    let rest = program.factor().phase;
    if rest.denominator() > 4 || rest.denominator() == 3 {
        return Ok((root, rest));
    }
    let quarters = rest.numerator() * (4 / rest.denominator());
    Ok(((root + quarters).rem_euclid(8), P::ZERO))
}

#[cfg(test)]
#[path = "../../tests/unit/qasm.rs"]
mod tests;
