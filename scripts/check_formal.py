#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
"""Compile the Lean workspace and audit the dependencies of registered theorems."""
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def audit(output, manifest):
    found = set()
    allowed = set(manifest["allowed_axioms"])
    for name, dependencies, none in re.findall(
        r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))",
        output,
    ):
        if name in found:
            raise ValueError("Duplicate theorem audit: " + name)
        found.add(name)
        used = set() if none else {x.strip() for x in dependencies.split(",") if x.strip()}
        if used - allowed:
            raise ValueError("Unexpected axioms for " + name + ": " + ", ".join(sorted(used - allowed)))
    expected = set(manifest["theorems"])
    if found != expected:
        raise ValueError("Theorem audit mismatch; missing=" + str(sorted(expected - found)) +
                         "; unregistered=" + str(sorted(found - expected)))


def unused(sources, registered):
    """Theorems that are not registered and whose name occurs only once outside comments."""
    text = "\n".join(sources)
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--.*|#print.*", "", text)
    names = re.findall(r"\b(?:theorem|lemma)\s+([^\s:({\[]+)", text)
    # Only the last component counts, since namespaces are not resolved.
    last = [name.split(".")[-1] for name in names]
    words = re.findall(r"[\w']+", text)
    known = {name.split(".")[-1] for name in registered}
    return sorted(name for name in set(last) - known if words.count(name) == 1)


def main():
    manifest = json.loads((ROOT / "lean" / "obligations.json").read_text())
    files = [ROOT / "lean" / "GeoZX.lean", *sorted((ROOT / "lean" / "GeoZX").rglob("*.lean"))]
    extra = unused([path.read_text(encoding="utf-8") for path in files], manifest["theorems"])
    if extra:
        raise SystemExit("Theorems neither registered nor used: " + ", ".join(extra))
    # Build first: the audit file imports compiled modules, which must not be stale.
    for command in (
        ["lake", "build"],
        ["lake", "env", "lean", "-DwarningAsError=true", "GeoZX.lean"],
    ):
        result = subprocess.run(
            command, cwd=ROOT / "lean", text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if result.returncode:
            print(result.stdout, end="")
            raise SystemExit(result.returncode)
    print(result.stdout, end="")
    audit(result.stdout, manifest)
    print("Lean compilation and theorem dependency audit passed.")


if __name__ == "__main__":
    main()
