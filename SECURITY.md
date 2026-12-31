# Security policy

## Supported versions

Before version 1.0, only the latest published version receives security fixes. A fix is
released as a new version; older versions are not updated.

## Reporting a vulnerability

Do not report a vulnerability in a public issue, pull request, or discussion. Use GitHub's
private reporting instead: fill in the
[report form](https://github.com/openql-org/geozx/security/advisories/new), which is also
behind "Report a vulnerability" in the Security tab of the repository. Only the maintainers
can read the report.

Please include:

- the version or commit, the Rust version, and the platform;
- the smallest input or program that shows the problem, and the limits that were set;
- what happens, what you expected, and what an attacker could gain.

Say if a tool found the problem or wrote part of the report, and check the report yourself
before you send it. The maintainers work on reports as time permits and cannot promise a
response time. They will tell you whether they accept the report, and agree with you on when
to publish the details and whether to name you.

## What counts as a vulnerability

GeoZX has no dependencies and no `unsafe` code. The library does not use the network or start
other processes. The `geozx` command reads the files named in its arguments and writes only
to standard output and standard error.

Programs can use GeoZX to process untrusted OpenQASM or graph JSON. These are therefore
vulnerabilities:

- input text that causes a panic, an abort, or an endless loop;
- input that uses much more time or memory than the given limits allow;
- a file access that the arguments did not ask for.

A panic that needs particular values passed to the Rust API is a bug for a public
[issue](https://github.com/openql-org/geozx/issues). Report it privately if untrusted input can
lead to these values.

The default limits are meant for interactive work. Set smaller limits, and limit the time and
memory of the process, before you process input from strangers.

## Wrong results

A wrong result is a serious bug, but normally not a vulnerability. Examples are a circuit
that is reported as equal but is not, a lost scalar, or an estimate that is presented as
exact. Report it in a public [issue](https://github.com/openql-org/geozx/issues) with the
input and the independent calculation that shows the error. If you know of a system whose
security depends on the wrong result, report it privately.
