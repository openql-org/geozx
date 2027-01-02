# Contributing to GeoZX

GeoZX is an independent Rust library for geometric and quantitative ZX-calculus.
These rules apply to changes written by people or assisted by tools.
Read the [project overview](README.md) and the relevant contracts in
[docs/specifications](docs/specifications).

Work in a copy of the [repository](https://github.com/openql-org/geozx). The published
package does not contain the scripts, the Lean workspace, `.mailmap`, or the CI settings.

Report vulnerabilities privately, as described in the [security policy](SECURITY.md), not
in a public issue. Wrong results are normally public issues.

## Branches and releases

Use the following branch layout:

| Branch | Purpose |
| --- | --- |
| `main` | Stable release history |
| `develop/<m.n.x>` | Integration for a release series, such as `develop/0.0.x` |
| `feature/<m.n.p>/alpha` | Implementation for a target version, such as `feature/0.0.1/alpha` |
| `feature/<m.n.p>/beta` | Validation and stabilization for that target version |

Start feature work from the corresponding development series. Submit completed,
verified feature changes to that `develop/<m.n.x>` branch through a pull request.
Promote a reviewed release from the development branch to `main`. Use alpha and
beta feature branches for implementation and stabilization as appropriate; tests
and review are required in either stage.

Keep implementation commits on feature branches. State the intended base branch
and release series in each pull request. Before integration, run the applicable
checks and prepare release notes and author updates when a release is requested.
Version changes, merges into `develop/*` or `main`, release tags, publication, and
remote operations require the owner's explicit instruction, as described in
[AGENTS.md](https://github.com/openql-org/geozx/blob/main/AGENTS.md).
Do not rewrite pushed history without such an instruction.

Merge pull requests as follows:

| From | Into | Method |
| --- | --- | --- |
| `feature/*` | `develop/*` | Squash merge |
| `develop/*` | `main` | Merge commit |
| `main` | `develop/*` | Merge commit |

After a squash merge, start further work on a new branch from the updated development
branch, since the old feature branch does not contain the squashed commit. A squash merge
between `develop/*` and `main` would leave the same changes in separate commits, and later
merges would conflict. Check the author of each squash or merge commit before confirming
it, since the [author check](#authors) covers the complete history.

Branch names do not authorize package version changes. Verify package compatibility
and obtain release approval when preparing a release.

## Checks every change must pass

During work, run the checks that the change affects. Before opening a pull request, run
all of them, and report in it each check that failed or that you could not run.
The Rust core remains std-only.

```sh
cargo test --locked --all-targets
cargo test --locked --doc
cargo fmt --all -- --check
cargo clippy --locked --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps
cargo check --locked --target wasm32-unknown-unknown
python3 -m unittest discover -s tests/tooling -p 'test_coverage.py'
python3 -m unittest discover -s tests/tooling -p 'test_mutation.py'
python3 scripts/coverage.py --check
node --test tests/tooling/authors.test.mjs
node scripts/authors.mjs
```

CI runs these checks and the runnable examples on the latest stable Rust release,
the only supported toolchain. Run `rustup update stable` first so that local
compiler and Clippy results match CI.

The [coverage guide](docs/coverage.md) describes the LLVM prerequisites. Node.js
is needed only for contributor tooling; it is not a Rust core dependency.

For changes to mathematical code, also run `python3 scripts/mutation_smoke.py`. It inserts
selected faults into a copy of the sources, and a test must detect each of them. It takes
longer and is not a required check; see [mutation checks](docs/coverage.md#mutation-checks).

## Files, links, and the package

Every new file starts with these lines, as comments of its format, with the current year. When
you change an existing file in a later year, add that year, as in `2026, 2027`:

```text
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2027 OpenQL Project
```

The exceptions are the Markdown files in the top folder, `LICENSE`, `AUTHORS`, `.gitignore`,
and formats without comments or written by tools, such as JSON and lock files.

`include` in `Cargo.toml` selects the files of the package. After adding or moving files,
check the result with `cargo package --list --allow-dirty`.

- `README.md` is also the front page of the API documentation, so its links to files are
  complete `https://github.com/openql-org/geozx/blob/main/` addresses.
- Other packaged documents use relative links, except to files outside the package, such as
  `lean/`, `scripts/`, and `AGENTS.md`. These links are complete addresses too.

## Expected values

Expected test values come from mathematical definitions in the contracts,
explicit independent derivations, or established identities. Never copy the
current evaluator's output to define correctness. AI output is not a mathematical
reference. Optional independent cross-checks do not become core dependencies.
Do not copy code from an existing ZX engine.

## Authors

Every commit author has a canonical `Name <email>` entry in `.mailmap`.
Follow its header when adding a contributor or mapping an older identity.
`node scripts/authors.mjs` checks the complete Git history against `.mailmap`
and sorts its entries, failing if it had to reorder them.

Do not edit `AUTHORS` manually. It lists non-bot authors in first-contribution
order and is regenerated for a release:

```sh
node scripts/authors.mjs --update-authors
node scripts/authors.mjs --check-authors
```

CI uses a full-history checkout. Regular verification checks `.mailmap`;
`v*` tags also require `AUTHORS` to be current. AI tools are not authors.
The author-generation tool is licensed under Apache-2.0, like the rest of the
project. Its copyright holder is the OpenQL Project.

## Changelog

Record user-visible changes in `CHANGELOG.md` in the same pull request.
Describe the result for users, not the development process. State the relevant
entry in the pull request, or explain when no user-visible entry is needed.

## AI-assisted contributions

These rules apply when a meaningful part of a change, its pull request
description or its review comments was produced by a tool rather than written by
the person submitting it. "Tool" includes generative AI, such as large language
models and coding agents, and generators such as code-rewriting scripts.

They do not apply to trivial or mechanical help: spelling and grammar fixes,
identifier completion and boilerplate, purely mechanical renaming, and
formatting. If in doubt, assume they apply.

- **Responsibility.** A person submits every change and is responsible for all
  of it. The submitter is responsible for reviewing what a tool produced, by
  reading it or through tests and checks that cover it, and says in the
  disclosure how it was reviewed. The submitter checks that it can be released
  under the project's license (see Copyright below), and must understand the
  change and be able to explain and defend it in review. Do not
  submit what you cannot explain; maintainers may close such a change without a
  detailed review.
- **Authorship.** A tool is not an author. Commits are authored by the person
  who submits them, and do not name a tool as author or co-author
  (`Co-authored-by:`) or carry other trailers or footers crediting it.
- **Disclosure (required).** Describe how the change was made in the "AI
  disclosure" section of the pull request description, not in the commit
  messages:
  - which tools were used;
  - what they were asked to do: the prompts, or for a longer session a summary
    of them and of the help the tools gave;
  - which parts of the change (files, functions, tests, text) they produced;
  - how the submitter reviewed those parts (read, or covered by which tests,
    checks and reports);
  - how the change was tested, and which tools were used for testing;
  - if a tool found the problem the change fixes, say so.

  Write "None" when the rules do not apply. A pull request without the
  disclosure is not reviewed until it is added.
- **Review.** Maintainers may treat a tool-assisted change like any other, ask
  for more tests or a fuller explanation, review it with extra scrutiny or at a
  lower priority, or decline it. The more of a change was generated, the more
  scrutiny to expect.
- **Correctness.** A tool is not a source of expected values (see
  [Expected values](#expected-values)) or of mathematical claims, and
  tool-produced code meets every rule in this document.
- **Copyright.** GeoZX is released under the Apache License 2.0. You must own the
  copyright of what you submit, or it must come under a license compatible with
  it, with its notice included. Code is not copied from existing ZX-calculus
  engines. Checking that tool-produced code does not copy code under other terms
  is your responsibility; a change whose origin is in doubt is not merged.
- **Communication.** Write issues, pull request descriptions and review comments
  yourself. A tool may translate or fix the grammar of what you wrote; say so in
  the disclosure when it translated.

The maintainers develop GeoZX with AI coding agents as well, and the same rules
apply to their changes.

AI coding agents working in the repository also follow
[AGENTS.md](https://github.com/openql-org/geozx/blob/main/AGENTS.md).

## Optional formal verification

For changes to `lean/` or its harness, run `python3 scripts/check_formal.py` and
`python3 -m unittest discover -s tests/tooling -p 'test_formal.py'`. The pinned Lean
toolchain is required only for this separate workspace. Follow its
[README](https://github.com/openql-org/geozx/blob/main/lean/README.md)
for proof scope and dependency auditing. Formal CI complements the Rust checks.
