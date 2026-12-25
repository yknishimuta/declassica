"""Optional pinned-Rocq round trip for the v2 native term record."""

import os
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from declassica.native_materialize import read_declaration


class NativeV2KernelTest(unittest.TestCase):
    def test_vm_cast_and_internal_type_sort_round_trip(self):
        prefix_text = os.environ.get("DECLASSICA_V2_PREFIX")
        plugin_text = os.environ.get("DECLASSICA_V2_PLUGIN")
        if not prefix_text or not plugin_text:
            self.skipTest("set DECLASSICA_V2_PREFIX and DECLASSICA_V2_PLUGIN")
        prefix, plugin = Path(prefix_text), Path(plugin_text)
        fixture = Path(__file__).parent / "fixtures/native_term_v2.v"
        env = dict(os.environ)
        env["PATH"] = f"{prefix / 'bin'}:/usr/bin:/bin"
        env["OCAMLPATH"] = f"{plugin}:{prefix / 'lib'}"
        env["CAML_LD_LIBRARY_PATH"] = ":".join(str(prefix / item) for item in
                                              ("lib/stublibs", "lib/ocaml/stublibs", "lib/ocaml"))
        flags = ["-q", "-boot", "-Q", str(prefix / "lib/coq/theories"), "Corelib",
                 "-Q", str(prefix / "lib/coq/user-contrib/Stdlib"), "Stdlib",
                 "-Q", str(prefix / "lib/coq/user-contrib/Ltac2"), "Ltac2"]

        def compile_source(source: str, directory: Path, *, expect_success=True) -> str:
            directory.mkdir()
            path = directory / "roundtrip.v"
            path.write_text(source)
            result = subprocess.run([str(prefix / "bin/rocq"), "c", *flags, path.name],
                                    cwd=directory, env=env, text=True, capture_output=True)
            if expect_success:
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            else:
                self.assertNotEqual(result.returncode, 0)
            return result.stdout + result.stderr

        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            source = fixture.read_text()
            initial = compile_source(source, base / "source")
            vm = read_declaration(initial, "vm")
            typ = read_declaration(initial, "type")
            instance = read_declaration(initial, "instance")
            self.assertEqual(vm.body.tree[1], "vm")
            self.assertIn("Type@{", typ.body.gallina)
            self.assertTrue(typ.constraints)
            self.assertIn("@{", instance.body.gallina)
            changed = source.replace("exact (I <: True).", f"exact ({vm.body.gallina}).")
            changed = changed.replace("intros A B. exact I.",
                                      f"exact ({typ.body.gallina}).")
            changed = changed.replace("exact (@poly_true@{u} nat).",
                                      f"exact ({instance.body.gallina}).")
            regenerated = compile_source(changed, base / "regenerated")
            vm_actual = read_declaration(regenerated, "vm")
            type_actual = read_declaration(regenerated, "type")
            instance_actual = read_declaration(regenerated, "instance")
            self.assertEqual(vm.body.tree, vm_actual.body.tree)
            self.assertEqual(typ.body.tree, type_actual.body.tree)
            self.assertEqual(typ.public_type.tree, type_actual.public_type.tree)
            self.assertEqual(typ.constraints, type_actual.constraints)
            self.assertEqual(instance.body.tree, instance_actual.body.tree)

            # The cast control can pass Rocq type checking. Exact body
            # readback still rejects its altered proof structure.
            cast_control = source.replace("I <: True", "I : True")
            cast_log = compile_source(cast_control, base / "cast-control")
            self.assertNotEqual(vm.body.tree, read_declaration(cast_log, "vm").body.tree)

            # Mutating serialized universe identity or graph constraints
            # changes the binding even when the printed Gallina is the same.
            line = next(line for line in initial.splitlines()
                        if line.startswith("DECLASSICA_NATIVE_TERM type "))
            record = json.loads(line.split(" type ", 1)[1])
            record[6][2][1][0][0][3] += 1
            altered = read_declaration("DECLASSICA_NATIVE_TERM type " + json.dumps(record), "type")
            self.assertNotEqual(typ.body.tree, altered.body.tree)
            record = json.loads(line.split(" type ", 1)[1])
            record[3][0][1] = "le"
            altered = read_declaration("DECLASSICA_NATIVE_TERM type " + json.dumps(record), "type")
            self.assertNotEqual(typ.constraints, altered.constraints)
