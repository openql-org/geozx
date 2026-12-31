# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
import importlib.util
from pathlib import Path
import sys
import time
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("geozx_mutation", ROOT / "scripts" / "mutation_smoke.py")
MUTATION = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MUTATION)


class Mutants(unittest.TestCase):
    def test_names_and_quoted_source_text_are_unique(self):
        names = [mutant[0] for mutant in MUTATION.MUTANTS]
        self.assertEqual(len(names), len(set(names)))
        for name, filename, original, changed, _ in MUTATION.MUTANTS:
            self.assertEqual((ROOT / filename).read_text().count(original), 1, name)
            self.assertNotEqual(original, changed, name)

    def test_shards_contain_every_mutant_once(self):
        shards = [MUTATION.select([], f"{k}/4") for k in range(1, 5)]
        joined = [mutant[0] for shard in shards for mutant in shard]
        self.assertEqual(sorted(joined), sorted(mutant[0] for mutant in MUTATION.MUTANTS))

    def test_selection_by_name_rejects_unknown_names_and_shards(self):
        name = MUTATION.MUTANTS[3][0]
        self.assertEqual(MUTATION.select([name], None), [MUTATION.MUTANTS[3]])
        for names, shard in [(["unknown"], None), ([], "0/4"), ([], "5/4"), ([], "1"), ([], "1/0")]:
            with self.assertRaises(ValueError):
                MUTATION.select(names, shard)


class TimeLimit(unittest.TestCase):
    def test_a_finished_command_keeps_its_code_and_output(self):
        command = [sys.executable, "-c", "print('text'); raise SystemExit(3)"]
        self.assertEqual(MUTATION.run(command, 60), (3, "text\n"))

    def test_the_limit_also_ends_processes_started_by_the_command(self):
        # The child keeps the output open, so that waiting for it would take a minute.
        child = "import time; time.sleep(60)"
        parent = f"import subprocess, sys; subprocess.run([sys.executable, '-c', {child!r}])"
        start = time.monotonic()
        code, output = MUTATION.run([sys.executable, "-c", parent], 1)
        self.assertIsNone(code)
        self.assertIn("Ended after 1 seconds", output)
        self.assertLess(time.monotonic() - start, 30)


if __name__ == "__main__":
    unittest.main()
