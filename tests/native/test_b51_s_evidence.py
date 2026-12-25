import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from declassica.b51_s_evidence import record_run


class B51SEvidenceTest(unittest.TestCase):
    def test_failed_runs_are_immutable_and_distinct(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "input.v"
            lock = root / "lock.json"
            source.write_text("Goal False.\n", encoding="utf-8")
            lock.write_text("{}\n", encoding="utf-8")
            command = ["python3", "-c", "print('FAILED'); raise SystemExit(2)"]
            first = record_run(root / "runs", "control", command, root, lock, [source], "baseline")
            second = record_run(root / "runs", "control", command, root, lock, [source], "baseline")
            self.assertNotEqual(first, second)
            for run in (first, second):
                manifest = json.loads((run / "manifest.json").read_text())
                self.assertEqual(manifest["exit_code"], 2)
                self.assertEqual(manifest["result"], "FAILED")
                self.assertEqual((run / "stdout.log").read_text(), "FAILED\n")
                self.assertEqual(len(manifest["inputs"]), 1)
                snapshot = run / manifest["input_snapshots"][str(source.resolve())]
                self.assertEqual(snapshot.read_text(), "Goal False.\n")
            with self.assertRaises(FileExistsError):
                record_run(root / "runs", "control", command, root, lock, [source],
                           "baseline", run_id=first.name)
            self.assertEqual((first / "stdout.log").read_text(), "FAILED\n")

    def test_launch_error_is_recorded(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "input.v"
            lock = root / "lock.json"
            source.write_text("Goal True.\n", encoding="utf-8")
            lock.write_text("{}\n", encoding="utf-8")
            run = record_run(root / "runs", "missing", [str(root / "no-such-binary")],
                             root, lock, [source], "baseline")
            self.assertEqual(json.loads((run / "manifest.json").read_text())["result"],
                             "LAUNCH_ERROR")


if __name__ == "__main__":
    unittest.main()
