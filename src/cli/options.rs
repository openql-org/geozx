// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use super::CliError;
use crate::{Error, generate::RandomProgram, qasm::QasmLimits, simplify::Level};
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Command {
    Inspect,
    Optimize,
    Extract,
    Route,
    Matrix,
    Compare,
    Amplitude,
    Graph,
    RankWidth,
    Random,
    Link,
}
impl Command {
    pub fn reads_input(self) -> bool {
        !matches!(self, Self::Random | Self::Link)
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Format {
    Json,
    Dot,
    Svg,
}
pub(super) struct Options {
    pub command: Command,
    pub input: String,
    pub qasm: QasmLimits,
    /// None lowers without ancillas and never borrows idle wires.
    pub ancillas: Option<usize>,
    pub reduce_t: bool,
    pub keep_global_phase: bool,
    pub max_work: usize,
    pub max_vertices: usize,
    pub no_verify: bool,
    pub approximate: bool,
    pub coupling: Option<String>,
    pub directed: bool,
    pub hadamard_cost: u64,
    pub restore_each: bool,
    pub blocks: bool,
    pub with: Option<String>,
    pub input_bits: Vec<bool>,
    pub output_bits: Vec<bool>,
    pub format: Format,
    /// None leaves a graph unchanged.
    pub level: Option<Level>,
    pub iterations: usize,
    pub random: RandomProgram,
    pub braid: Vec<i64>,
    pub strands: usize,
    pub prime: u32,
}
fn usage(s: &str) -> CliError {
    CliError::Usage(s.into())
}
/// Commands that accept an option; None for general options.
fn owners(arg: &str) -> Option<&'static [Command]> {
    Some(match arg {
        "--with" => &[Command::Compare],
        "--in" | "--out" => &[Command::Amplitude],
        "--format" => &[Command::Graph],
        "--reduce-t" => &[Command::Optimize],
        "--keep-global-phase" => &[Command::Optimize, Command::Extract, Command::Route],
        "--ancillas" => &[
            Command::Inspect,
            Command::Optimize,
            Command::Extract,
            Command::Route,
            Command::Matrix,
        ],
        "--level" => &[Command::Graph, Command::Extract],
        "--iterations" => &[Command::RankWidth],
        "--seed" => &[Command::RankWidth, Command::Random],
        "--qubits" | "--gates" | "--hadamard" | "--t" => &[Command::Random],
        "--braid" | "--strands" | "--prime" => &[Command::Link],
        _ => return None,
    })
}
fn bits(value: &str) -> Option<Vec<bool>> {
    let bit = |c| match c {
        '0' => Some(false),
        '1' => Some(true),
        _ => None,
    };
    value.chars().map(bit).collect()
}
/// Store one option value; None if it is malformed.
fn set(o: &mut Options, arg: &str, value: &str) -> Option<()> {
    match arg {
        "--with" => o.with = Some(value.into()),
        "--in" => o.input_bits = bits(value)?,
        "--out" => o.output_bits = bits(value)?,
        "--format" => {
            o.format = match value {
                "json" => Format::Json,
                "dot" => Format::Dot,
                "svg" => Format::Svg,
                _ => return None,
            }
        }
        "--level" => {
            o.level = match value {
                "none" => None,
                "interior" => Some(Level::Interior),
                "clifford" => Some(Level::Clifford),
                "full" => Some(Level::Full),
                "third-order" => Some(Level::ThirdOrder),
                _ => return None,
            }
        }
        "--ancillas" => o.ancillas = Some(value.parse().ok()?),
        "--iterations" => o.iterations = value.parse().ok()?,
        "--seed" => o.random.seed = value.parse().ok()?,
        "--qubits" => o.random.qubits = value.parse().ok()?,
        "--gates" => o.random.gates = value.parse().ok()?,
        "--hadamard" => o.random.hadamard = value.parse().ok()?,
        "--t" => o.random.t = value.parse().ok()?,
        "--strands" => o.strands = value.parse().ok()?,
        "--prime" => o.prime = value.parse().ok()?,
        // The empty word is the identity braid.
        _ if value.is_empty() => o.braid = vec![],
        _ => {
            o.braid = value
                .split(',')
                .map(|g| g.parse().ok())
                .collect::<Option<_>>()?
        }
    }
    Some(())
}
pub(super) fn parse(args: &[String]) -> Result<Options, CliError> {
    let command = match args[0].as_str() {
        "inspect" => Command::Inspect,
        "optimize" => Command::Optimize,
        "extract" => Command::Extract,
        "route" => Command::Route,
        "matrix" => Command::Matrix,
        "compare" => Command::Compare,
        "amplitude" => Command::Amplitude,
        "graph" => Command::Graph,
        "rank-width" => Command::RankWidth,
        "random" => Command::Random,
        "link" => Command::Link,
        _ => return Err(usage("unknown command; use --help")),
    };
    let mut result = Options {
        command,
        input: "-".into(),
        qasm: QasmLimits::default(),
        ancillas: None,
        reduce_t: false,
        keep_global_phase: false,
        max_work: 10_000_000,
        max_vertices: 4096,
        no_verify: false,
        approximate: false,
        coupling: None,
        directed: false,
        hadamard_cost: 1,
        restore_each: false,
        blocks: false,
        with: None,
        input_bits: vec![],
        output_bits: vec![],
        format: Format::Json,
        level: (command != Command::Graph).then_some(Level::Full),
        iterations: 20_000,
        random: RandomProgram {
            qubits: 0,
            gates: 100,
            hadamard: 0.2,
            t: 0.2,
            seed: 0,
        },
        braid: vec![],
        strands: 0,
        prime: 2,
    };
    let mut given = vec![];
    let mut file = false;
    let mut index = 1;
    while index < args.len() {
        let arg = args[index].as_str();
        index += 1;
        given.push(arg);
        match arg {
            "--no-verify" => result.no_verify = true,
            "--reduce-t" => result.reduce_t = true,
            "--keep-global-phase" => result.keep_global_phase = true,
            "--approximate" => result.approximate = true,
            "--directed" => result.directed = true,
            "--restore-each" => result.restore_each = true,
            "--blocks" => result.blocks = true,
            "--coupling" | "--hadamard-cost" | "--max-gates" | "--max-work" | "--max-vertices"
            | "--max-bytes" | "--max-tokens" | "--max-qubits" => {
                let value = args
                    .get(index)
                    .ok_or_else(|| usage("missing option value"))?;
                index += 1;
                if arg == "--coupling" {
                    result.coupling = Some(value.clone());
                    continue;
                }
                if arg == "--hadamard-cost" {
                    result.hadamard_cost = value.parse().map_err(|_| usage("invalid cost"))?;
                    continue;
                }
                let value = value
                    .parse::<usize>()
                    .map_err(|_| usage("invalid budget"))?;
                match arg {
                    "--max-qubits" => result.qasm.program.max_qubits = value,
                    "--max-gates" => result.qasm.program.max_gates = value,
                    "--max-work" => result.max_work = value,
                    "--max-vertices" => result.max_vertices = value,
                    "--max-bytes" => result.qasm.max_bytes = value,
                    _ => result.qasm.max_tokens = value,
                }
            }
            _ if owners(arg).is_some() => {
                let value = args
                    .get(index)
                    .ok_or_else(|| usage("missing option value"))?;
                index += 1;
                set(&mut result, arg, value).ok_or_else(|| usage("invalid option value"))?;
            }
            "-" => {
                if file {
                    return Err(usage("multiple input files"));
                }
                file = true;
                result.input = "-".into();
            }
            a if a.starts_with('-') => return Err(usage("unknown option")),
            a => {
                if file {
                    return Err(usage("multiple input files"));
                }
                file = true;
                result.input = a.into();
            }
        }
    }
    let foreign = |arg: &&str| owners(arg).is_some_and(|list| !list.contains(&command));
    if given.iter().any(foreign) {
        return Err(usage("option does not apply to this command"));
    }
    let required: &[&str] = match command {
        Command::Compare => &["--with"],
        Command::Amplitude => &["--in", "--out"],
        Command::Random => &["--qubits"],
        Command::Link => &["--braid", "--strands"],
        _ => &[],
    };
    if required.iter().any(|arg| !given.contains(arg)) {
        return Err(usage("missing required option; use --help"));
    }
    if file && !command.reads_input() {
        return Err(usage("this command reads no input"));
    }
    if result.approximate && command != Command::Matrix {
        return Err(usage("--approximate requires matrix"));
    }
    if command != Command::Route
        && (result.coupling.is_some()
            || result.directed
            || result.restore_each
            || result.blocks
            || result.hadamard_cost != 1)
    {
        return Err(usage("routing options require route"));
    }
    if result.blocks && (result.restore_each || result.hadamard_cost != 1) {
        return Err(usage("--blocks does not use weights or placement policies"));
    }
    if command == Command::Route && result.coupling.is_none() {
        return Err(usage("route requires --coupling"));
    }
    if result
        .coupling
        .as_ref()
        .is_some_and(|c| c.len() > result.qasm.max_bytes)
    {
        return Err(Error::QasmLimit(Some("max_bytes")).into());
    }
    Ok(result)
}
