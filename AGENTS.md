# Instructions for AI agents

Read [CONTRIBUTING.md](CONTRIBUTING.md), the [project overview](README.md), and
the relevant contracts in [docs/specifications](docs/specifications) before editing.
Read the whole section relied on, not only search excerpts. The person requesting
work is responsible for the contribution; these rules keep that person in control.

## Actions requiring an explicit instruction

Do not independently create remotes, push, open or update pull requests, comment
on issues or pull requests, commit on any branch, merge into `develop/*` or `main`,
create tags, publish packages, change package versions, rewrite pushed history, delete
data on GitHub such as branches, releases, or workflow runs, change repository settings,
or modify sibling repositories. An instruction covers only the action that it names; a goal
such as a release date is not an instruction. Prepare reviewable work before a requested
external step. Do not overwrite existing user changes or modify secrets.

If you find a possible vulnerability, tell only the person requesting the work. Do not
describe it in an issue, pull request, commit message, or CHANGELOG.md before the
maintainers publish it; see the [security policy](SECURITY.md).

## Branch strategy

Follow [Branches and releases](CONTRIBUTING.md#branches-and-releases).
Use `feature/<m.n.p>/alpha` for implementation and
`feature/<m.n.p>/beta` for stabilization, based on the matching
`develop/<m.n.x>` release series. Verified feature changes target that development
branch; reviewed releases are promoted to `main` with explicit authorization.
Keep existing user changes when switching branches. Do not rename branches,
update package versions, merge, tag, push, or publish merely to match a branch name.

## Commits and authors

- Write English commit messages explaining the change and its purpose.
- Tools are not authors. Do not add `Co-authored-by:`, `Assisted-by:`,
  "Generated with ...", or other tool-credit trailers or footers to commits.
- Disclose meaningful tool assistance in the pull request, as CONTRIBUTING.md
  requires, rather than in commit messages.
- Preserve human author identities. Do not invent identities or add tools to
  `.mailmap` or `AUTHORS`. Update `.mailmap`, check with `node scripts/authors.mjs`,
  and regenerate AUTHORS for a release. Never edit AUTHORS manually or infer a
  person's preferred identity from config.

## Pull requests and communication

- The person writes the pull request description. An agent may prepare a draft;
  the person reviews and rewrites it before submission.
- Keep every heading in `.github/PULL_REQUEST_TEMPLATE.md`. The required
  "AI disclosure" names the tools, summarizes requests, identifies generated
  parts, explains human review and testing, and states if a tool found the issue.
  Use "None" only when the policy does not apply.
- Issues and review comments are written by the person. Translation and grammar
  assistance follow CONTRIBUTING.md; disclose translation when used.
- Record only user-visible changes in CHANGELOG.md, and report validation results
  in the pull request. Do not claim that a human reviewed something without evidence.

## Architecture

- The geozx Rust core is the authority for mathematics and remains std-only. Keep all
  mathematical computation in it.
- Implement independently, with no dependency on existing ZX engines and no code
  copied from them. Do not consult GPL/AGPL implementation sources.
- Preserve exact scalars, phase arithmetic, site identity, incidences, parallel
  edges, self-loops, boundary order, and checked errors. Layout is not geometry.
- Do not provide placeholders or implicit approximations for unsupported features.
- Follow [Adding a feature](docs/architecture.md#adding-a-feature) for new features.

## Correctness and checks

- Expected values come from mathematical definitions or independent derivations,
  not from AI output or the implementation being tested.
- Do not present unproved mathematics or numerical estimates as exact results.
- During work, run the
  [CONTRIBUTING.md checks](CONTRIBUTING.md#checks-every-change-must-pass) that the change
  affects, and run all of them before a pull request is prepared. Report failures,
  skipped checks, and unavailable environments honestly.
- `scripts/mutation_smoke.py` quotes Rust source text, and `lean/obligations.json` names
  Rust files. Update both when the code they refer to changes or moves.
- After a change to `lean/` or its audit, run the
  [formal checks](CONTRIBUTING.md#optional-formal-verification). Register a new main theorem
  in `lean/obligations.json` and with `#print axioms` in `lean/GeoZX.lean`.
- Maintain the line/function coverage gate. Do not weaken assertions, skip tests,
  or suppress lints to make checks pass.
- Reproduce a bug with a test before fixing it. If reproduction is not possible,
  report that limitation. Fix mathematics in this core and preserve the regression
  test.

## Code and documents

- Use English for code, comments, and project documentation.
- Give every new public item, including each variant of `Error`, a documentation comment.
- Follow [Files, links, and the package](CONTRIBUTING.md#files-links-and-the-package) for
  license headers, links, and the files of the package.
- Comments describe present code facts; historical decisions belong in
  commit messages.
- Avoid volatile test counts in general-purpose documentation; use generated
  reports for current measurements.
- Do not put machine-specific home/temporary paths or personal information in
  files without an explicit request for that information.
