# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
import importlib.util
from pathlib import Path
import unittest

SPEC = importlib.util.spec_from_file_location("geozx_coverage", Path(__file__).resolve().parents[2] / "scripts" / "coverage.py")
COVERAGE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(COVERAGE)


class DeclarationClassification(unittest.TestCase):
    def test_facades_and_data_records_have_no_handwritten_executable_items(self):
        for source in [
            '//! A facade\nmod implementation; pub use implementation::{Thing, Other};',
            '#![doc = include_str!("../README.md")]\npub mod a; mod b;',
            '#[derive(Debug, Clone, PartialEq)] pub(crate) struct Wire { pub q: usize }',
            '/* outer /* fn fake() {} */ comment */ pub struct Edge;',
            '// fn commented() {}\npub use crate::other::Type;',
            '#[doc = "a [quoted] fn example"] pub struct Data;',
        ]:
            self.assertTrue(COVERAGE.is_declaration_source(source), source)

    def test_executable_items_macros_and_unknown_attributes_never_pass(self):
        for source in [
            'fn function() {}', 'pub(crate) fn private_function() {}',
            '// SPDX-License-Identifier: Apache-2.0\nfn real_function() {}',
            '#![doc = include_str!("README.md")]\nfn real_function() {}',
            '/* outer /* nested */ end */ fn real_function() {}',
            'pub struct X; impl X { pub fn f(&self) {} }',
            'const VALUE: usize = 2;', 'static VALUE: usize = 2;',
            'include!("implementation.rs");', 'macro_rules! generated { () => {} }',
            '#[unknown_attribute] pub struct Data;', '#[derive(Custom)] pub struct Data;',
            '#![doc = arbitrary_macro!("data")] pub mod a;',
            'pub struct X; /* comment */ fn still_executable() {}',
            'fn f() { let text = "/* hidden? */"; }',
            '/* unclosed', '#[doc = "unclosed]',
        ]:
            self.assertFalse(COVERAGE.is_declaration_source(source), source)


class ExecutableArtifacts(unittest.TestCase):
    def test_process_binaries_are_measured_without_running_them_as_test_harnesses(self):
        artifacts = [
            {"reason": "compiler-artifact", "executable": "/test", "profile": {"test": True}},
            {"reason": "compiler-artifact", "executable": "/cli", "profile": {"test": False}},
            {"reason": "compiler-artifact", "executable": None, "profile": {"test": False}},
            {"reason": "build-finished", "success": True},
        ]
        self.assertEqual(COVERAGE.executable_artifacts(artifacts), (["/test"], ["/cli", "/test"]))
        self.assertEqual(COVERAGE.executable_artifacts(artifacts * 2), (["/test"], ["/cli", "/test"]))
        self.assertEqual(COVERAGE.executable_artifacts([]), ([], []))


if __name__ == "__main__":
    unittest.main()
