#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
"""Measure every Rust core source with matching LLVM tools, without Cargo dependencies."""
import argparse
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "target" / "coverage"


def run(args, **kwargs):
    return subprocess.run([str(a) for a in args], cwd=ROOT, check=True, **kwargs)


def llvm_tool(name, major, sysroot):
    override = os.environ.get(name.upper().replace("-", "_"))
    candidates = [override] if override else [
        str(Path(sysroot) / "lib/rustlib" / host() / "bin" / name),
        f"/opt/homebrew/opt/llvm@{major}/bin/{name}",
        f"/usr/local/opt/llvm@{major}/bin/{name}",
        shutil.which(name),
        f"/Library/Developer/CommandLineTools/usr/bin/{name}",
    ]
    for candidate in candidates:
        if not candidate or not Path(candidate).is_file():
            continue
        version = run([candidate, "--version"], capture_output=True, text=True).stdout
        if re.search(rf"version\s+{major}\.", version):
            return candidate
    raise RuntimeError(f"LLVM {major} {name} not found; set {name.upper().replace('-', '_')}")


def host():
    version = run(["rustc", "-vV"], capture_output=True, text=True).stdout
    return re.search(r"^host: (.+)$", version, re.MULTILINE).group(1)


def is_declaration_source(source):
    """Conservatively recognize sources with no handwritten executable Rust.

    Unknown attributes, macros, functions, impls and initializers are never
    exempted. Comments and explicitly whitelisted built-in attributes are
    lexed separately, so quoted/commented text cannot conceal executable items.
    """
    i = 0
    while i < len(source):
        if source.startswith("//", i):
            end = source.find("\n", i)
            i = len(source) if end < 0 else end + 1
            continue
        if source.startswith("/*", i):
            depth = 1
            i += 2
            while i < len(source) and depth:
                if source.startswith("/*", i):
                    depth += 1
                    i += 2
                elif source.startswith("*/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                return False
            continue
        if source[i] == "#":
            match = re.match(r"#!?\[", source[i:])
            if not match:
                return False
            start = i
            i += match.end()
            depth, quoted = 1, False
            while i < len(source) and depth:
                char = source[i]
                if quoted and char == "\\":
                    i += 2
                    continue
                if char == '"':
                    quoted = not quoted
                elif not quoted:
                    depth += (char == "[") - (char == "]")
                i += 1
            if depth or quoted:
                return False
            attribute = source[start:i]
            derive = re.fullmatch(r"#\[derive\(([\w\s,]+)\)\]", attribute)
            builtin = {"Debug", "Clone", "Copy", "PartialEq", "Eq", "PartialOrd", "Ord", "Hash", "Default"}
            if derive and all(name.strip() in builtin for name in derive[1].split(",") if name.strip()):
                continue
            if re.fullmatch(r'#!?\[doc\s*=\s*(?:"(?:[^"\\]|\\.)*"|include_str!\("(?:[^"\\]|\\.)*"\))\s*\]', attribute):
                continue
            if re.fullmatch(r"#\[cfg\([^\[\]!]*\)\]", attribute):
                continue
            return False
        if source[i].isalpha() or source[i] == "_":
            end = i + 1
            while end < len(source) and (source[end].isalnum() or source[end] == "_"):
                end += 1
            if source[i:end] in {"fn", "impl", "const", "static", "trait", "macro_rules"}:
                return False
            i = end
            continue
        if source[i] in "!\"'|":
            return False
        i += 1
    return True


def executable_artifacts(artifacts):
    """Run test harnesses; also measure normal binaries exercised by process tests."""
    executables = [a for a in artifacts if a.get("reason") == "compiler-artifact"
                   and a.get("executable")]
    tests = sorted({a["executable"] for a in executables
                    if a.get("profile", {}).get("test")})
    objects = sorted({a["executable"] for a in executables})
    return tests, objects


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="require exactly 100%% lines and functions")
    args = parser.parse_args()
    version = run(["rustc", "-vV"], capture_output=True, text=True).stdout
    major = re.search(r"LLVM version: (\d+)", version).group(1)
    sysroot = run(["rustc", "--print", "sysroot"], capture_output=True, text=True).stdout.strip()
    cov = llvm_tool("llvm-cov", major, sysroot)
    profdata = llvm_tool("llvm-profdata", major, sysroot)
    OUTPUT.mkdir(parents=True, exist_ok=True)
    # Never merge stale profiles from a previous version of the test binaries.
    profiles = OUTPUT / "profiles"
    if profiles.exists():
        shutil.rmtree(profiles)
    profiles.mkdir()
    env = os.environ.copy()
    flags = env.get("CARGO_ENCODED_RUSTFLAGS")
    flags = flags.split("\x1f") if flags else shlex.split(env.get("RUSTFLAGS", ""))
    env["CARGO_ENCODED_RUSTFLAGS"] = "\x1f".join(flags + ["-C", "instrument-coverage"])
    env.pop("RUSTFLAGS", None)
    env["CARGO_TARGET_DIR"] = str(OUTPUT / "build")
    env["LLVM_PROFILE_FILE"] = str(profiles / "%p-%m.profraw")
    build = run(["cargo", "test", "--locked", "--lib", "--tests", "--no-run",
                 # Compiler errors go to stderr, and the list of artifacts to stdout.
                 "--message-format=json-render-diagnostics"], env=env, capture_output=True, text=True)
    print(build.stderr, end="", file=sys.stderr)
    artifacts = [json.loads(line) for line in build.stdout.splitlines()]
    binaries, objects_to_measure = executable_artifacts(artifacts)
    if not binaries:
        raise RuntimeError("No test binaries found")
    for binary in binaries:
        run([binary], env=env)
    raw = sorted(profiles.glob("*.profraw"))
    if not raw:
        raise RuntimeError("No coverage profiles produced")
    merged = OUTPUT / "coverage.profdata"
    run([profdata, "merge", "-sparse", *raw, "-o", merged])
    objects = [objects_to_measure[0]]
    for binary in objects_to_measure[1:]:
        objects.extend(["-object", binary])
    sources = sorted(str(p) for p in (ROOT / "src").rglob("*.rs"))
    common = [*objects, f"-instr-profile={merged}", *sources]
    run([cov, "report", *common])
    exported = run([cov, "export", *common], capture_output=True, text=True)
    (OUTPUT / "coverage.json").write_text(exported.stdout)
    run([cov, "show", *common, "-format=html", f"-output-dir={OUTPUT / 'html'}", "-show-line-counts-or-regions"])
    data = json.loads(exported.stdout)["data"][0]
    # LLVM can omit facade and data-only sources. Prove those declarations do
    # not contain executable items; every other missing source remains an error.
    measured = {Path(f["filename"]).resolve() for f in data["files"]}
    missing = [p for p in sources if Path(p).resolve() not in measured
               and not is_declaration_source(Path(p).read_text())]
    if missing:
        raise RuntimeError(f"Core sources missing from report: {missing}")
    totals = data["totals"]
    summary = {metric: totals[metric] for metric in ("lines", "functions", "regions", "branches")}
    (OUTPUT / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"HTML report: {OUTPUT / 'html/index.html'}")
    if args.check and any(totals[k]["covered"] != totals[k]["count"] for k in ("lines", "functions")):
        print("Coverage gate failed: require 100% lines and functions", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (RuntimeError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        if isinstance(error, subprocess.CalledProcessError):
            print(error.stderr or "", file=sys.stderr)
        sys.exit(1)
