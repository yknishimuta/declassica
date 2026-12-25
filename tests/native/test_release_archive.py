import io
import json
import tarfile
import tempfile
import unittest
from pathlib import Path

from scripts.build_release_source import export, public_path, inspect_archive, verify_archive


class ReleaseArchiveTest(unittest.TestCase):
    def test_export_selects_only_reviewed_paths(self):
        repository = Path(__file__).resolve().parents[2]
        with tempfile.TemporaryDirectory() as temporary:
            archive = Path(temporary) / "source.tar.gz"
            export(repository, "HEAD", archive)
            paths = verify_archive(archive)["sha256"]
            self.assertIn("src/declassica/data/release_sets92/selection-template.json", paths)
            self.assertIn("src/declassica/data/release_basis93/fixed-spec.json", paths)
            self.assertNotIn("src/declassica/data/selective_sets92/selection.json", paths)
            self.assertFalse(any(path.startswith("reports/") for path in paths))

    def test_required_public_inputs(self):
        for path in (
            "pyproject.toml", "LICENSE", "license-ledger.csv",
            "src/declassica/project.py", "native/bridge/native_bridge.ml",
            "native/engine/B31/Discovery.v", "native/probe/probe.ml",
            "cases/research/topology-diagonalization-dev/input.json",
            "tests/native/fixtures/B31Tests/MixedProbe.v",
            "tests/native/routes/b40-dependency/Client.v",
            "docs/release/install.md", "docs/baseline/references/cases.json",
            "toolchains/rocq93-release.recipe.json",
            "src/declassica/data/release_sets92/foundation-certificate-template.json",
            "native/b38_basis/basis.ml", "src/declassica/b38_basis.py",
        ):
            with self.subTest(path=path):
                self.assertTrue(public_path(path))

    def test_internal_records_are_not_public(self):
        for path in (
            "AGENTS.md", "reports/b41-evaluation/raw.log",
            "docs/research/b41-summary.md", "docs/superpowers/plan.md",
            "docs/release/archive-audit.md",
            "docs/release/rocq-version-support.md",
            "docs/release/publication-boundary.md",
            "docs/release/alpha3-release-metadata-draft.md",
            "docs/release/alpha3-final-decision.md",
            "docs/release/v0.2.0-alpha.3-release-review.md",
            "docs/release/next-release-readiness.md",
            "src/declassica/data/selective_sets92/selection.json",
            "src/declassica/data/pinned_basis93/anchor-v6.json",
            "tests/native/test_selective_product_checker.py",
            "tests/native/research/B39GeneratedTransport.v",
            "tests/native/fixtures/b38/RootControl.v",
            "tests/native/test_b38_basis.py", "tests/native/routes/r10-natural/Client.v",
            "toolchains/native-dev.lock.json", "cases/research/new-study/private.json",
            "src/declassica/.secret", "src/declassica/project.py.bak",
        ):
            with self.subTest(path=path):
                self.assertFalse(public_path(path))

    def test_archive_inspection_rejects_missing_and_extra_files(self):
        def archive(files):
            out = io.BytesIO()
            with tarfile.open(fileobj=out, mode="w") as tar:
                for name, value in files.items():
                    data = value.encode()
                    info = tarfile.TarInfo("declassica-v0.2.0-alpha.3/" + name)
                    info.size = len(data)
                    tar.addfile(info, io.BytesIO(data))
            return out.getvalue()

        files = {"README.md": "readme", "LICENSE": "license"}
        self.assertEqual(set(inspect_archive(archive(files),
                                             "declassica-v0.2.0-alpha.3/")), files.keys())
        with self.assertRaisesRegex(ValueError, "unexpected"):
            inspect_archive(archive({**files, "reports/private.log": "secret"}),
                            "declassica-v0.2.0-alpha.3/")
        with self.assertRaisesRegex(ValueError, "missing"):
            inspect_archive(archive({"README.md": "readme"}),
                            "declassica-v0.2.0-alpha.3/", expected=set(files))


if __name__ == "__main__":
    unittest.main()
