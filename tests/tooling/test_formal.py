# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
import importlib.util
from pathlib import Path
import unittest
from unittest import mock
from types import SimpleNamespace

SPEC = importlib.util.spec_from_file_location("geozx_formal", Path(__file__).resolve().parents[2] / "scripts" / "check_formal.py")
FORMAL = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(FORMAL)


class TheoremAudit(unittest.TestCase):
    def test_accepts_only_registered_complete_dependency_reports(self):
        manifest = {"allowed_axioms": ["propext"], "theorems": {"A": {}, "B": {}}}
        FORMAL.audit("'A' depends on axioms: [propext]\n'B' does not depend on any axioms", manifest)

    def test_rejects_missing_duplicate_and_unexpected_dependencies(self):
        manifest = {"allowed_axioms": ["propext"], "theorems": {"A": {}}}
        for output in ["", "'B' depends on axioms: []", "'A' depends on axioms: [sorryAx]",
                       "'A' depends on axioms: [propext, customAx]",
                       "'A' depends on axioms: [Lean.ofReduceBool]",
                       "'A' depends on axioms: []\n'A' depends on axioms: []"]:
            with self.assertRaises(ValueError):
                FORMAL.audit(output, manifest)

    def test_compiler_failure_is_fatal_before_audit(self):
        with mock.patch.object(FORMAL.subprocess, "run", return_value=SimpleNamespace(returncode=1, stdout="Lean failure")):
            with mock.patch("builtins.print"), self.assertRaises(SystemExit) as error:
                FORMAL.main()
            self.assertEqual(error.exception.code, 1)

    def test_audits_the_registry_after_a_fresh_module_build(self):
        names = FORMAL.json.loads((FORMAL.ROOT / "lean" / "obligations.json").read_text())["theorems"]
        report = "\n".join("'" + name + "' does not depend on any axioms" for name in names)
        results = [SimpleNamespace(returncode=0, stdout=""), SimpleNamespace(returncode=0, stdout=report)]
        with mock.patch.object(FORMAL.subprocess, "run", side_effect=results) as run, mock.patch("builtins.print"):
            FORMAL.main()
        self.assertEqual([call.args[0][:2] for call in run.call_args_list], [["lake", "build"], ["lake", "env"]])

    def test_audit_file_failure_after_a_successful_build_is_fatal(self):
        results = [SimpleNamespace(returncode=0, stdout=""), SimpleNamespace(returncode=2, stdout="Lean failure")]
        with mock.patch.object(FORMAL.subprocess, "run", side_effect=results):
            with mock.patch("builtins.print"), self.assertRaises(SystemExit) as error:
                FORMAL.main()
        self.assertEqual(error.exception.code, 2)

    def test_theorems_are_registered_or_used(self):
        source = "\n".join([
            "theorem step (n : Nat) : n = n := rfl",
            "/-- Not a use of forgotten. -/",
            "theorem A.result : 1 = 1 := step 1",
            "theorem forgotten: 2 = 2 := rfl -- forgotten",
            "#print axioms forgotten",
        ])
        self.assertEqual(FORMAL.unused([source], ["N.A.result"]), ["forgotten"])
        self.assertEqual(FORMAL.unused([source], []), ["forgotten", "result"])
        self.assertEqual(FORMAL.unused([source, "example := N.forgotten"], ["N.A.result"]), [])

    def test_an_unused_theorem_is_fatal_before_the_build(self):
        with mock.patch.object(FORMAL, "unused", return_value=["extra"]):
            with mock.patch.object(FORMAL.subprocess, "run") as run, self.assertRaises(SystemExit) as error:
                FORMAL.main()
        self.assertIn("extra", str(error.exception.code))
        run.assert_not_called()

    def test_registered_rust_paths_exist(self):
        manifest = FORMAL.json.loads((FORMAL.ROOT / "lean" / "obligations.json").read_text())
        for name, entry in manifest["theorems"].items():
            self.assertTrue((FORMAL.ROOT / entry["rust"]).is_file(), name)
