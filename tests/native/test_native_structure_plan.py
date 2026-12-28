from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

from declassica.native_structure_plan import regeneration_plan, require_no_affected_reuse


def item(name):
    declaration = SimpleNamespace(id=SimpleNamespace(qualified=f"A.{name}.proof"))
    return SimpleNamespace(relative_path=Path(f"{name}.v"),
                           inventory=SimpleNamespace(declarations=(declaration,)))


class NativeStructurePlanTest(unittest.TestCase):
    def test_replacement_rebuilds_downstream_without_unrelated_module(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            files = tuple(item(name) for name in ("Base", "Consumer", "Unrelated"))
            for entry in files:
                (root / entry.relative_path).write_text("source")
                (root / entry.relative_path.with_suffix(".vo")).write_bytes(b"object")
            loads = {"Base.v": [], "Consumer.v": ["Base.v"], "Unrelated.v": []}
            records = {f"A.{name}.proof": SimpleNamespace(disposition="CONVERTED"
                        if name == "Base" else "PRESERVED")
                       for name in ("Base", "Consumer", "Unrelated")}
            result = regeneration_plan(files, loads, records, root)
            self.assertEqual(result["provided"], ["Base.v"])
            self.assertEqual(result["rebuild"], ["Consumer.v"])
            self.assertEqual(result["reuse"], ["Unrelated.v"])
            require_no_affected_reuse(result, ["Unrelated.v"])
            for name in ("Base.v", "Consumer.v"):
                with self.assertRaisesRegex(ValueError, "AFFECTED_MODULE_REUSED"):
                    require_no_affected_reuse(result, [name])

    def test_missing_graph_and_cycle_fail_closed(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            files = (item("Base"), item("Consumer"))
            for entry in files:
                (root / entry.relative_path).write_text("source")
                (root / entry.relative_path.with_suffix(".vo")).write_bytes(b"object")
            records = {"A.Base.proof": SimpleNamespace(disposition="CONVERTED"),
                       "A.Consumer.proof": SimpleNamespace(disposition="PRESERVED")}
            with self.assertRaisesRegex(ValueError, "MODULE_GRAPH"):
                regeneration_plan(files, {"Base.v": []}, records, root)
            with self.assertRaisesRegex(ValueError, "B78_PLAN_CYCLE"):
                regeneration_plan(files, {"Base.v": ["Consumer.v"],
                                          "Consumer.v": ["Base.v"]}, records, root)

    def test_all_preserved_has_no_replacement_cone(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            files = (item("Base"),)
            (root / "Base.v").write_text("source")
            (root / "Base.vo").write_bytes(b"object")
            result = regeneration_plan(files, {"Base.v": []},
                                       {"A.Base.proof": SimpleNamespace(disposition="PRESERVED")}, root)
            self.assertEqual(result["provided"], [])
            require_no_affected_reuse(result, ["Base.v"])


if __name__ == "__main__":
    unittest.main()
