import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from types import SimpleNamespace
from unittest.mock import Mock

from declassica.project import (
    Project, ProjectContractError, ProjectFile, ProjectPipeline,
    validate_fixed_stdlib_overlay,
)
from declassica.native_plan import NativePlan, NativePlanError


class FixedStdlibOverlayTest(unittest.TestCase):
    def project(self, root, *, logical_root="Stdlib.Sets", module="Stdlib.Sets.Facts",
                data=b"Lemma x : True. Proof. exact I. Qed.\n"):
        source = root / "source" / "Facts.v"
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(data)
        entry = ProjectFile(Path("Facts.v"), module, source,
                            hashlib.sha256(data).hexdigest(), None)
        return Project("case", logical_root, source.parent, (entry,), (),
                       root / "activation.json", root / "contract.json", {},
                       "NATIVE_CIC_STRICT", False, (), (), (), (), True)

    def test_exact_pinned_source_is_accepted(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            installed = root / "installed"
            target = installed / "Sets" / "Facts.v"
            target.parent.mkdir(parents=True)
            target.write_bytes(b"Lemma x : True. Proof. exact I. Qed.\n")
            self.assertEqual(validate_fixed_stdlib_overlay(self.project(root), installed),
                             ("Stdlib.Sets.Facts",))

    def test_source_drift_and_module_mismatch_are_refused(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            installed = root / "installed"
            target = installed / "Sets" / "Facts.v"
            target.parent.mkdir(parents=True)
            target.write_bytes(b"Lemma x : True. Proof. exact I. Qed.\n")
            with self.assertRaisesRegex(ProjectContractError, "FIXED_STDLIB_SOURCE_MISMATCH"):
                validate_fixed_stdlib_overlay(self.project(root, data=b"changed"), installed)
            with self.assertRaisesRegex(ProjectContractError, "FIXED_STDLIB_MODULE_LAYOUT"):
                validate_fixed_stdlib_overlay(
                    self.project(root, module="Stdlib.Sets.Other"), installed)

    def test_non_stdlib_root_is_refused(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            with self.assertRaisesRegex(ProjectContractError, "FIXED_STDLIB_ROOT"):
                validate_fixed_stdlib_overlay(self.project(root, logical_root="Corelib"),
                                              root / "installed")

    def test_dependency_copy_omits_overlay_and_preserves_other_modules(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            installed = root / "installed"
            target = installed / "Sets" / "Facts.v"
            target.parent.mkdir(parents=True)
            target.write_bytes(b"Lemma x : True. Proof. exact I. Qed.\n")
            target.with_suffix(".vo").write_bytes(b"old object")
            other = installed / "Sets" / "Other.vo"
            other.write_bytes(b"dependency")
            adapter = SimpleNamespace(toolchain=SimpleNamespace(stdlib=installed))
            project = self.project(root)
            run = root / "run"
            prepared = ProjectPipeline(root, adapter)._prepare_external_dependencies(project, run)
            copied = run / "external" / "Stdlib" / "Sets"
            self.assertFalse((copied / "Facts.v").exists())
            self.assertFalse((copied / "Facts.vo").exists())
            self.assertEqual((copied / "Other.vo").read_bytes(), b"dependency")
            self.assertEqual(prepared.external_load_paths,
                             (((run / "external/Stdlib").resolve(), "Stdlib"),))
            baseline = run / "external" / "BaselineStdlib" / "Sets"
            self.assertFalse((baseline / "Facts.v").exists())
            self.assertFalse((baseline / "Facts.vo").exists())
            self.assertEqual((baseline / "Other.vo").read_bytes(), b"dependency")

    def test_reserved_root_without_overlay_remains_refused(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            run = root / "run"
            activation = root / "activation.json"
            activation.write_text('{"track":"native","mode":"SAME_STATEMENT",'
                                  '"contract_mode":"full_contract"}')
            project = self.project(root)
            project = Project(project.case_id, project.logical_root, project.source_root,
                              project.files, project.clients, activation, project.contract_path,
                              project.contract, project.profile, False, (),
                              (((run / "external/Stdlib"), "Stdlib"),), (), (), False)
            pipeline = ProjectPipeline(root, SimpleNamespace(toolchain=SimpleNamespace()))
            with self.assertRaisesRegex(NativePlanError, "NATIVE_RESERVED_NAMESPACE"):
                pipeline._run_impl(activation, run, strategy="native-typed", project=project)

    def test_installed_source_inspection_and_target_readback_use_separate_roots(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            plan = NativePlan.__new__(NativePlan)
            plan.source_root = root / "installed"
            plan.target = root / "generated"
            plan.source_project = SimpleNamespace(logical_root="Stdlib", external_load_paths=())
            plan.project = SimpleNamespace(logical_root="Stdlib.Sets",
                                           external_load_paths=((root / "filtered", "Stdlib"),))
            plan._compile = Mock(return_value="")
            directory = root / "inspection"
            directory.mkdir()
            plan._inspect(directory, "Stdlib.Sets.Facts", "Stdlib.Sets.Facts.x",
                          source_side=True)
            self.assertEqual(plan._compile.call_args.args[2], root / "installed")
            self.assertEqual(plan._compile.call_args.args[3].external_load_paths, ())
            plan._inspect(directory, "Stdlib.Sets.Facts", "Stdlib.Sets.Facts.x",
                          source_side=False)
            self.assertEqual(plan._compile.call_args.args[2], root / "generated")
            self.assertEqual(plan._compile.call_args.args[3].external_load_paths,
                             ((root / "filtered", "Stdlib"),))

    def test_source_origin_rejects_an_unrecognized_object(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "installed" / "Sets" / "Facts.vo"
            source.parent.mkdir(parents=True)
            source.write_bytes(b"installed object")
            directory = root / "work"
            directory.mkdir()
            plan = NativePlan.__new__(NativePlan)
            plan.source_root = root / "installed"
            plan.installed_source = plan.source_root
            plan.source_project = SimpleNamespace(logical_root="Stdlib", external_load_paths=())
            plan.adapter = SimpleNamespace(
                toolchain=SimpleNamespace(bin=root, corelib=root / "corelib"),
                _load_path=Mock(return_value=[]),
                _run=Mock(return_value=SimpleNamespace(
                    returncode=0, stdout="Modules were successfully checked", stderr="")),
            )
            with self.assertRaisesRegex(NativePlanError, "NATIVE_SOURCE_VO_ORIGIN"):
                plan._verify_source_origin("Stdlib.Sets.Facts", source, directory)
