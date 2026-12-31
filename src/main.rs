// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! The `geozx` command. See `geozx::cli`.
use geozx::cli::{CliError, run};
use std::{ffi::OsString, process::ExitCode};

fn main() -> ExitCode {
    let args = std::env::args_os().skip(1).map(OsString::into_string);
    let result = match args.collect::<Result<Vec<_>, _>>() {
        Ok(args) => run(
            &args,
            &mut std::io::stdin().lock(),
            &mut std::io::stdout().lock(),
            &mut std::io::stderr().lock(),
        ),
        Err(arg) => Err(CliError::Usage(format!("not UTF-8: {}", arg.display()))),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
