# SPDX-FileCopyrightText: Copyright (c) 2026 Yuki Nishimuta
# SPDX-License-Identifier: MIT

"""Compile, audit and independently check one client with one explicit library root."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def evaluate(args):
    output, prefix, library = [p.resolve() for p in (args.output, args.prefix, args.library)]
    client = args.client.resolve()
    if output.exists() or any(output.is_relative_to(p) for p in (prefix, library, client.parent)):
        raise ValueError("use a fresh output directory outside read-only inputs")
    output.mkdir(parents=True)
    temp = output / "tmp"
    temp.mkdir()
    rocq = prefix / "bin/rocq"
    core = prefix / "lib/coq/theories"
    stdlib = prefix / "lib/coq/user-contrib/Stdlib"
    expected = (library / args.target).resolve(strict=True)
    if not expected.is_relative_to(library):
        raise ValueError("expected library object escapes its logical root")
    source = output / client.name
    shutil.copyfile(client, source)
    flags = ["-boot", "-Q", str(core), "Corelib", "-Q", str(stdlib), "Stdlib",
             args.mapping, str(library), args.namespace, "-Q", str(output), "Downstream"]
    env = {k: os.environ[k] for k in ("LANG", "LC_ALL") if k in os.environ}
    env.update(PATH=os.pathsep.join((str(prefix / "bin"), "/usr/bin", "/bin")),
               HOME=str(output), TMPDIR=str(temp), TMP=str(temp), TEMP=str(temp),
               OCAMLPATH=str(prefix / "lib"),
               CAML_LD_LIBRARY_PATH=os.pathsep.join(str(prefix / name) for name in
                   ("lib/stublibs", "lib/ocaml/stublibs", "lib/ocaml")))
    wrapper = []
    if args.darwin_sandbox:
        if sys.platform != "darwin":
            raise ValueError("the Darwin sandbox requires macOS")
        policy = ('(version 1) (allow default) (deny file-write*) '
                  f'(allow file-write* (subpath {json.dumps(str(output))}) (literal "/dev/null"))')
        wrapper = ["/usr/bin/sandbox-exec", "-p", policy]
    commands = {}
    def invoke(name, command, options, *, stdin=None):
        cmd = [*wrapper, str(rocq), command, *options]
        run = subprocess.run(cmd, input=stdin, text=True, capture_output=True, cwd=output,
                             env=env, timeout=180)
        log = output / f"{name}.log"
        log.write_text(run.stdout + run.stderr)
        commands[name] = {"argv": cmd, "stdin": stdin, "exit_code": run.returncode}
        if run.returncode or re.search(r"(?m)^Error:", run.stdout + run.stderr):
            raise RuntimeError(f"{name} failed with exit {run.returncode}, see {log}")
        return run.stdout + run.stderr

    bound_digest = sha(expected)
    invoke("compile", "c", ["-q", *flags, str(source)])
    logical = f"Downstream.{client.stem}"
    target_logical = args.namespace + "." + Path(args.target).with_suffix("").as_posix().replace("/", ".")
    trace = invoke("kernel", "check", [*flags, target_logical, logical])
    loaded = {}
    for name in re.findall(r"(?m)^\[?intern(?:ing)?\s+([^\]\n]+\.vo)\]?", trace):
        path = Path(name).resolve(strict=True)
        if not any(path.is_relative_to(root) for root in (library, output, core, stdlib)):
            raise ValueError(f"kernel checker loaded an external artifact: {path}")
        loaded[str(path)] = sha(path)
    if (loaded.get(str(expected)) != bound_digest or str(source.with_suffix(".vo")) not in loaded
            or [p for p in loaded if Path(p).name == expected.name] != [str(expected)]):
        raise ValueError("kernel trace did not bind the expected target and client")
    proofs = {}
    for index, theorem in enumerate(args.theorem, 1):
        if not re.fullmatch(r"[\w.']+", theorem):
            raise ValueError(f"invalid theorem name: {theorem}")
        theorem = theorem if "." in theorem else f"{logical}.{theorem}"
        script = (f"Require Import {logical}.\nLocate Library {target_logical}.\n"
                  f'Goal True. idtac "AUDIT_BEGIN". exact I. Qed.\n'
                  f"Print Assumptions {theorem}.\n"
                  f'Goal True. idtac "AUDIT_END". exact I. Qed.\n')
        log = invoke(f"assumptions-{index}", "repl", ["-q", *flags], stdin=script)
        if str(expected) not in log:
            raise ValueError("audit did not locate the same target object as the checker")
        audit = log.split("AUDIT_BEGIN\n", 1)[1].split("AUDIT_END\n", 1)[0]
        if "Axioms:" in audit:
            assumptions = re.findall(r"(?m)^([\w.']+)\s*(?:\n\s*)?:", audit.split("Axioms:", 1)[1])
            if not assumptions:
                raise ValueError("could not identify listed assumptions")
        elif "Closed under the global context" in audit:
            assumptions = []
        else:
            raise ValueError("missing assumption audit")
        proofs[theorem] = {"assumptions": assumptions, "log": f"assumptions-{index}.log"}
    if sha(expected) != bound_digest:
        raise ValueError("target object changed")
    record = {"status": "CHECKED", "client_sha256": sha(source), "target": target_logical,
              "target_path": str(expected), "target_sha256": bound_digest,
              "loaded_objects": loaded, "theorems": proofs, "commands": commands}
    (output / "result.json").write_text(json.dumps(record, indent=2) + "\n")
    return record
