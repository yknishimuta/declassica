import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from declassica.project import ProjectContractError, load_project


class NativeStructureActivationTest(unittest.TestCase):
    def test_opt_in_requires_native_track_and_boolean(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            route = root / "route"
            route.mkdir()
            source = route / "Example.v"
            source.write_text("Lemma example : True. Proof. exact I. Qed.\n")
            import hashlib
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            activation = {"case_id": "case", "source_root": "route", "logical_root": "A",
                          "profile": "NATIVE_CIC_STRICT", "track": "native",
                          "files": [{"path": "Example.v", "logical_module": "A.Example",
                                     "sha256": digest}],
                          "client": "route/Example.v", "native_structure_plan": True}
            (route / "contract.json").write_text(json.dumps({"case_id": "case",
                "required_declaration_count": 1, "required_setting_count": 0}))
            path = route / "activation.json"
            path.write_text(json.dumps(activation))
            self.assertTrue(load_project(root, path).native_structure_plan)
            activation["native_structure_plan"] = "true"
            path.write_text(json.dumps(activation))
            with self.assertRaisesRegex(ProjectContractError, "NATIVE_STRUCTURE_PLAN_FLAG"):
                load_project(root, path)
            activation.update(native_structure_plan=True, track="legacy")
            path.write_text(json.dumps(activation))
            with self.assertRaisesRegex(ProjectContractError, "NATIVE_STRUCTURE_PLAN_FLAG"):
                load_project(root, path)
            activation.update(track="native", native_local_planning=True)
            path.write_text(json.dumps(activation))
            self.assertTrue(load_project(root, path).native_local_planning)
            activation["native_local_planning"] = "true"
            path.write_text(json.dumps(activation))
            with self.assertRaisesRegex(ProjectContractError, "NATIVE_LOCAL_PLANNING_FLAG"):
                load_project(root, path)
            activation.update(native_local_planning=True, native_lemma_index=True)
            path.write_text(json.dumps(activation))
            self.assertTrue(load_project(root, path).native_lemma_index)
            activation["native_lemma_index"] = "true"
            path.write_text(json.dumps(activation))
            with self.assertRaisesRegex(ProjectContractError, "NATIVE_LEMMA_INDEX_FLAG"):
                load_project(root, path)
            activation.update(native_lemma_index=True, native_fixed_stdlib_overlay=True,
                              native_local_execution=True)
            path.write_text(json.dumps(activation))
            self.assertTrue(load_project(root, path).native_local_execution)
            activation["native_fixed_stdlib_overlay"] = False
            path.write_text(json.dumps(activation))
            self.assertTrue(load_project(root, path).native_local_execution)
            activation["native_local_planning"] = False
            path.write_text(json.dumps(activation))
            with self.assertRaisesRegex(ProjectContractError, "NATIVE_LOCAL_EXECUTION_FLAG"):
                load_project(root, path)


if __name__ == "__main__":
    unittest.main()
