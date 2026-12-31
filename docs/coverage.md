<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Coverage and mutation checks

## Coverage gate

```sh
python3 scripts/coverage.py --check
```

The gate requires that every executable line and function in `src/**/*.rs` is run by a test. It
compares integer counts, so a value that is only rounded to 100% fails. Without `--check`, the
script writes the same reports but accepts incomplete coverage.

Prerequisites are Python 3.8 or later, Rust, and `llvm-cov` and `llvm-profdata` with the major
version of the LLVM that `rustc -vV` reports. No other crate or Cargo subcommand is needed. With
rustup, this command installs matching tools where the script finds them:

```sh
rustup component add llvm-tools-preview
```

The script searches the Rust sysroot, versioned Homebrew folders, PATH, and the macOS command-line
tools. `LLVM_COV` and `LLVM_PROFDATA` override the search. Missing or incompatible tools are
errors; nothing is installed.

### What is measured

- All core sources are measured, including `src/main.rs`, the command line, and error handling.
  No line or function is excluded by an attribute.
- Tests, examples, documentation examples, and the standard library are not part of the total.
- Unit tests that need private state are in `tests/unit`, so that `src` contains only core code.

The script builds with `instrument-coverage` in its own target directory, deletes old profiles,
runs every unit and integration test binary, and merges the profiles. Process tests start the
normal program, which is measured as well.

LLVM omits sources without executable code. For each omitted source, the script checks that it
contains only declarations and known attributes. A function, `impl`, initializer, macro call, or
unknown attribute in an omitted source fails the gate. This check has its own tests:

```sh
python3 -m unittest discover -s tests/tooling -p 'test_coverage.py'
```

### Reports

| File | Content |
| --- | --- |
| `target/coverage/html/index.html` | Annotated sources |
| `target/coverage/summary.json` | Totals for lines, functions, regions, and branches |
| `target/coverage/coverage.json` | Complete LLVM export |

These reports are the source for current numbers. Regions are reported but not required to be
complete; unexecuted ones include `?` paths that earlier validation excludes. The stable
toolchain creates no branch counters, so branches are not measured.

Complete line and function coverage does not prove that results are correct for all inputs. The
tests against independent expected values remain essential.

## Mutation checks

```sh
python3 scripts/mutation_smoke.py                  # all faults
python3 scripts/mutation_smoke.py --shard 1/4      # the first of four parts
python3 scripts/mutation_smoke.py zh_gadget_sign   # selected faults
```

`--list` prints the names. Parts can run at the same time, since each uses its own copy.

This script inserts selected faults, one at a time, into a temporary copy of the sources and
runs a test that must detect each of them. The working tree is not changed. The script first
runs all these tests without a fault and stops if one fails or if a filter selects no test. A
fault then counts as detected only if a test fails, by an assertion or another panic, not if the
code does not compile. A build and test that takes longer than `--timeout`, by default 300
seconds, is ended and counts as not detected. Logs are written to `target/mutation-smoke/`.

The faults are listed in the script. They target mistakes that keep a plausible result, for
example:

- lost scalars, normalization powers, signs, and global phases;
- exchanged CNOT directions, wire orders, or placements;
- limits that exclude their last allowed value;
- flow certificates with forbidden corrections or a wrong order;
- wrong constants or variances in numerical estimates;
- results reported as verified or decided without evidence.

### Adding a fault

Add an entry to `MUTANTS` with five parts: a name, the source file, the original text, the
changed text, and the arguments of `cargo test` that select the detecting test. The original
text must occur exactly once in the file, and the changed code must compile. When a change of
the source alters or moves quoted text, update the entry. This required check finds text that
does not occur exactly once, without running the faults:

```sh
python3 -m unittest discover -s tests/tooling -p 'test_mutation.py'
```

### Scope

This is a regression check for selected faults, not a mutation score. It is separate from the
coverage gate. Run it after a change to mathematical code; it is not one of the
[required checks](../CONTRIBUTING.md#checks-every-change-must-pass).
