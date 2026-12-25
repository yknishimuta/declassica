"""Product input must not depend on saved research proofs or logs."""
import json
import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from declassica.selective_builder import PipelineError, source_revision, validate_spec


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "src/declassica/data/selective_sets92"


class SelectiveBuilderInputTest(unittest.TestCase):
    def test_source_archive_revision_requires_matching_contents(self):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            files = {"src/declassica/selective_builder.py": b"builder",
                     "src/declassica/data/selective_sets92/selection.json": b"selection"}
            for relative, contents in files.items():
                target = root / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(contents)
            (root / "SNAPSHOT.json").write_text(json.dumps({
                "commit": "a" * 40,
                "sha256": {name: hashlib.sha256(contents).hexdigest()
                           for name, contents in files.items()},
            }))
            self.assertEqual(source_revision(root), "a" * 40)
            (root / "src/declassica/selective_builder.py").write_bytes(b"changed")
            with self.assertRaisesRegex(PipelineError, "SOURCE_ARCHIVE_DRIFT"):
                source_revision(root)
            (root / "src/declassica/selective_builder.py").write_bytes(b"builder")
            selection = root / "src/declassica/data/selective_sets92/selection.json"
            selection.write_bytes(b"portable selection")
            marker = {"schema": "declassica.release-sets92-materialization.v1",
                      "source_commit": "a" * 40,
                      "selection_sha256": hashlib.sha256(selection.read_bytes()).hexdigest()}
            (root / "RELEASE_ENVIRONMENT.json").write_text(json.dumps(marker))
            self.assertEqual(source_revision(root), "a" * 40)
            marker["selection_sha256"] = "0" * 64
            (root / "RELEASE_ENVIRONMENT.json").write_text(json.dumps(marker))
            with self.assertRaisesRegex(PipelineError, "RELEASE_SOURCE_MATERIALIZATION_DRIFT"):
                source_revision(root)

    def test_fixed_product_inputs_exclude_saved_proofs(self):
        spec = json.loads((DATA / "selection.json").read_text())
        validate_spec(spec)
        for target in spec["targets"].values():
            self.assertNotIn("candidate_source", target)
            self.assertNotIn("audit_log", target)
            self.assertNotIn("original_audit_log", target)
        self.assertNotIn("reports/", json.dumps(spec))


if __name__ == "__main__":
    unittest.main()
