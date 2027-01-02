// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
//! Command-line adapters; mathematical algorithms remain in their owning modules.
mod commands;
mod options;
use crate::Error;
use std::{
    fmt,
    fs::File,
    io::{Read, Write},
};

const HELP: &str = "GeoZX — exact geometric ZX-calculus\n\
Usage: geozx <command> [options] [file|-], or geozx <command> --help\n\
Input defaults to stdin; results go to stdout and transformation reports to stderr.\n\
Commands on OpenQASM 2:\n\
  inspect              Costs, T count and scalar metadata\n\
  optimize             Merge phases and simplify gates\n\
  extract              Simplify as a diagram and extract a new circuit\n\
  route                Map to native couplings (needs --coupling)\n\
  matrix               Complete matrix\n\
  compare              Decide equality with another circuit (needs --with)\n\
  amplitude            One exact matrix entry (needs --in and --out)\n\
Commands on OpenQASM 2 or graph JSON:\n\
  graph                Convert, simplify, or draw a diagram\n\
  rank-width           Search for a rank decomposition\n\
inspect, compare, graph and rank-width also accept measurement, reset and if.\n\
Commands without input:\n\
  random               Random circuit (needs --qubits)\n\
  link                 Invariants of a braid closure (needs --braid and --strands)\n\
Options:\n\
  --with FILE          Second circuit (compare only)\n\
  --in BITS --out BITS Basis states, qubit 0 first (amplitude only)\n\
  --format F           json, dot, or svg, default json (graph only)\n\
  --level L            none, interior, clifford, full, or third-order\n\
                       (graph, extract)\n\
  --keep-global-phase  Write the global phase as gates (it is always in the report)\n\
                       (optimize, extract, route)\n\
  --reduce-t           Search third-order T identities; CNOTs can grow (optimize)\n\
  --ancillas N         Lower many-controlled gates with N added zero-state qubits\n\
                       (inspect, optimize, extract, route, matrix)\n\
  --iterations N       Annealing steps, default 20000 (rank-width only)\n\
  --qubits N --gates N Size, default 100 gates (random only)\n\
  --hadamard P --t P   Gate probabilities, default 0.2 (random only)\n\
  --seed N             Default 0 (random and rank-width)\n\
  --braid A,B,...      Signed generators, positive for positive crossings (link only)\n\
  --strands N          Braid strands (link only)\n\
  --prime P            Khovanov coefficient field, default 2 (link only)\n\
  --no-verify          Explicitly skip transformation checks\n\
  --approximate        Approximate complex matrix (matrix command only)\n\
  --coupling A:B:C,... Native edges with integer costs (route only)\n\
  --directed           Couplings permit only A -> B (route only)\n\
  --hadamard-cost N    Hadamard routing cost, default 1 (route only)\n\
  --restore-each       Restore placement after every CNOT (route only)\n\
  --blocks             Synthesize whole CNOT and phase blocks (route only)\n\
  --max-qubits N       Width budget, default 64\n\
  --max-gates N        Input/output gate budget, default 10000\n\
  --max-work N         Algorithm/evaluation work budget, default 10000000\n\
  --max-vertices N     Construction/normalization budget, default 4096\n\
  --max-bytes N        Input/output byte budget, default 1000000\n\
  --max-tokens N       QASM token budget, default 200000\n\
  --help | --version\n";

#[derive(Debug)]
#[non_exhaustive]
pub enum CliError {
    Usage(String),
    /// Failure of a standard stream.
    Io(std::io::Error),
    /// A named input that cannot be read.
    Input {
        input: String,
        error: std::io::Error,
    },
    /// Malformed text in the named input, with line and column from one.
    Syntax {
        input: String,
        line: usize,
        column: usize,
        error: Error,
    },
    Core(Error),
}
impl fmt::Display for CliError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Usage(s) => write!(f, "Usage: {s}"),
            Self::Io(e) => write!(f, "Io: {e}"),
            Self::Input { input, error } => write!(f, "Io: {input}: {error}"),
            Self::Syntax {
                input,
                line,
                column,
                error,
            } => write!(f, "{}: {input}:{line}:{column}", error.code()),
            Self::Core(e) => write!(f, "{}: {e}", e.code()),
        }
    }
}
impl From<std::io::Error> for CliError {
    fn from(e: std::io::Error) -> Self {
        Self::Io(e)
    }
}
impl From<Error> for CliError {
    fn from(e: Error) -> Self {
        Self::Core(e)
    }
}
/// Run with injectable standard streams; no output is written until computation succeeds.
pub fn run(
    args: &[String],
    stdin: &mut dyn Read,
    stdout: &mut dyn Write,
    stderr: &mut dyn Write,
) -> std::result::Result<(), CliError> {
    if args.is_empty() || args.iter().any(|arg| arg == "--help") {
        stdout.write_all(HELP.as_bytes())?;
        return Ok(());
    }
    if args == ["--version"] {
        writeln!(stdout, "geozx {}", env!("CARGO_PKG_VERSION"))?;
        return Ok(());
    }
    let options = options::parse(args)?;
    let source = if options.command.reads_input() {
        read(&options.input, stdin, &options)?
    } else {
        String::new()
    };
    let other = match &options.with {
        Some(path) => read(path, stdin, &options)?,
        None => String::new(),
    };
    let (output, report) = commands::execute(&source, &other, &options)?;
    if output.len() > options.qasm.max_bytes {
        return Err(Error::QasmLimit(Some("max_bytes")).into());
    }
    stderr.write_all(report.as_bytes())?;
    stdout.write_all(output.as_bytes())?;
    Ok(())
}
fn read(
    path: &str,
    stdin: &mut dyn Read,
    options: &options::Options,
) -> std::result::Result<String, CliError> {
    let max_bytes = options.qasm.max_bytes;
    let cap = max_bytes.checked_add(1).ok_or(Error::QasmLimit(None))?;
    let mut source = String::new();
    if path == "-" {
        stdin.take(cap as u64).read_to_string(&mut source)?;
    } else {
        File::open(path)
            .and_then(|file| file.take(cap as u64).read_to_string(&mut source))
            .map_err(|error| CliError::Input {
                input: path.into(),
                error,
            })?;
    }
    if source.len() > max_bytes {
        return Err(Error::QasmLimit(Some("max_bytes")).into());
    }
    Ok(source)
}
