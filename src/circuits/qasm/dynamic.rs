// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Classical registers, measurement, reset, and conditions.
use super::{QasmLimits, Reader, Token, lex, line, operand, operation, read, syntax};
use crate::{
    Error, RationalPhase as P, Result,
    circuit::Gate,
    dynamic_program::{Action, Condition, DynamicProgram},
};
use std::collections::BTreeMap;

impl Reader {
    /// A statement other than `include`, `qreg`, and `gate`, which cannot be conditional.
    pub(super) fn dynamic(&mut self, statement: &[Token]) -> Result<()> {
        let head = &statement[0];
        match head.text.as_str() {
            "creg" => {
                let (name, length) = self.declaration(statement)?;
                let known = self.classical.get_or_insert_default();
                let start = known.values().map(|r| r.2).sum::<usize>();
                let total = start.checked_add(length).ok_or(Error::ProgramLimit(None))?;
                if total > self.limits.program.max_qubits {
                    return Err(Error::ProgramLimit(Some("max_qubits")));
                }
                known.insert(name, (known.len(), start, length));
                Ok(())
            }
            "if" => {
                let [_, open, name, first, second, value, close, rest @ ..] = statement else {
                    return Err(syntax(head.offset));
                };
                let symbols = [open, first, second, close].map(|token| token.text.as_str());
                if symbols != ["(", "=", "=", ")"] || second.offset != first.offset + 1 {
                    return Err(syntax(head.offset));
                }
                let register = self.classical.as_ref().and_then(|c| c.get(&name.text));
                let condition = Condition {
                    register: register.ok_or_else(|| syntax(name.offset))?.0,
                    value: value.text.parse().map_err(|_| syntax(value.offset))?,
                };
                if rest
                    .first()
                    .is_none_or(|t| t.text == "if" || t.text == "creg")
                {
                    return Err(syntax(head.offset));
                }
                self.condition = Some(condition);
                self.dynamic(rest)?;
                self.condition = None;
                Ok(())
            }
            "measure" => {
                let arrow = statement.iter().position(|token| token.text == "-");
                let arrow = arrow.ok_or_else(|| syntax(head.offset))?;
                let (source, target) = (&statement[1..arrow], &statement[arrow + 1..]);
                let tip = target.first().ok_or_else(|| syntax(head.offset))?;
                if tip.text != ">" || tip.offset != statement[arrow].offset + 1 {
                    return Err(syntax(tip.offset));
                }
                let (qubit, qubits, register) = operand(source, &self.registers)?;
                let bits = self.classical.iter().flatten();
                let bits = bits.map(|(name, r)| (name.clone(), (r.1, r.2))).collect();
                let target = operand(&target[1..], &bits).map_err(|error| match error {
                    Error::InvalidQubit => Error::InvalidClassicalBit,
                    other => other,
                });
                let (bit, bits, other) = target?;
                if qubits != bits || register != other {
                    return Err(syntax(head.offset));
                }
                for k in 0..qubits {
                    self.push("measure", vec![], vec![qubit + k], Some(bit + k))?;
                }
                Ok(())
            }
            "reset" => {
                let (qubit, qubits, _) = operand(&statement[1..], &self.registers)?;
                for k in 0..qubits {
                    self.push("reset", vec![], vec![qubit + k], None)?;
                }
                Ok(())
            }
            _ => self.apply(statement),
        }
    }
}
/// Read a circuit with classical registers, `measure`, `reset`, and `if`. Gates are lowered
/// as by `read_qasm2`, including their global phases.
pub fn read_qasm2_dynamic(source: &str, limits: QasmLimits) -> Result<DynamicProgram> {
    let reader = read(source, limits, Some(BTreeMap::new()))?;
    let mut registers: Vec<_> = reader
        .classical
        .into_iter()
        .flatten()
        .map(|(_, r)| r)
        .collect();
    registers.sort();
    let registers = registers.into_iter().map(|r| r.2).collect();
    let mut program = DynamicProgram::new(reader.qubits, registers, limits.program)?;
    for instruction in &reader.instructions {
        let condition = instruction.condition;
        if let Some(bit) = instruction.bit {
            program.measure(condition, instruction.qubits[0], bit)?;
        } else if instruction.name == "reset" {
            program.reset(condition, instruction.qubits[0])?;
        } else if let Some(operation) = operation(instruction)? {
            program.apply(condition, operation)?;
        }
    }
    Ok(program)
}
/// Write registers as c0, c1, and so on, and global phases as gates on the first qubit.
/// Reading the result gives the same map for all outcomes.
pub fn write_qasm2_dynamic(program: &DynamicProgram, limits: QasmLimits) -> Result<String> {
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
    let mut names = vec![];
    for (k, &length) in program.registers().iter().enumerate() {
        line(&mut output, &format!("creg c{k}[{length}];\n"), limits)?;
        names.extend((0..length).map(|bit| format!("c{k}[{bit}]")));
    }
    let u1 = |qubit: usize, phase: P| {
        format!(
            "u1({}*pi/{}) q[{qubit}]",
            phase.numerator(),
            phase.denominator()
        )
    };
    for step in program.steps() {
        let lines = match step.action {
            Action::Gate(Gate::H(q)) => vec![format!("h q[{q}]")],
            Action::Gate(Gate::Cnot { control, target }) => {
                vec![format!("cx q[{control}],q[{target}]")]
            }
            Action::Gate(Gate::ZPhase { qubit, phase }) => vec![u1(qubit, phase)],
            Action::Gate(Gate::XPhase { qubit, phase }) => {
                let h = format!("h q[{qubit}]");
                vec![h.clone(), u1(qubit, phase), h]
            }
            // X P(a) X P(a) = exp(i pi a). A step needs a qubit, so qubit 0 exists.
            Action::GlobalPhase(phase) => {
                let x = "x q[0]".to_owned();
                vec![u1(0, phase), x.clone(), u1(0, phase), x]
            }
            Action::Measure { qubit, bit } => vec![format!("measure q[{qubit}] -> {}", names[bit])],
            Action::Reset(qubit) => vec![format!("reset q[{qubit}]")],
        };
        for text in lines {
            if let Some(Condition { register, value }) = step.condition {
                line(&mut output, &format!("if(c{register}=={value}) "), limits)?;
            }
            line(&mut output, &format!("{text};\n"), limits)?;
        }
    }
    // The output must also meet the reader's token budget before it is returned.
    lex(&output, limits)?;
    Ok(output)
}
