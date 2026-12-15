#!/usr/bin/env python3
# SPDX-FileCopyrightText: Copyright (c) 2026 Yuki Nishimuta
# SPDX-License-Identifier: MIT
"""Reproduce one downstream example from its fixed upstream archive."""

import argparse
from difflib import unified_diff
import json
import os
from pathlib import Path
import shutil
from types import SimpleNamespace
import tarfile
from urllib.request import urlopen

from declassicalizer.finalizer import load_verified_receipt
from declassicalizer.rocq import RocqCliAdapter, Toolchain
from declassicalizer.rules import eliminate_fin_rel_dec_eqdep
from declassicalizer.toolchain_lock import validate_installation
from declassicalizer.topology_acceptance import accept

from rocq_client import evaluate, sha


EXAMPLES = Path(__file__).resolve().parent
REPOSITORY = EXAMPLES.parent
TOPOLOGY_SPEC = REPOSITORY / "cases/research/topology-diagonalization-dev/sources.json"
TOPOLOGY_NOTICE = "ed41d1c64acb59bb3f6ff4a5783d913a7656ec94c9b882dceb9595961aca163f"
THEOREMS = {
    "topology": ("positive_subsets_not_enumerable", "no_lossless_powerset_codec",
                 "no_bijection_from_positive_subsets"),
    "extlib": ("successor_comparisons_chain",),
}


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def include_member(tar, name, destination, expected):
    member = tar.getmember(name)
    if not member.isfile():
        raise ValueError(f"expected a regular member: {name}")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tar.extractfile(member) as source, destination.open("xb") as stream:
        shutil.copyfileobj(source, stream)
    if sha(destination) != expected:
        raise ValueError(f"source hash differs: {name}")


def unpack(archive, spec, directory, *, topology):
    """Copy only the fixed members and verify the intact upstream notice."""
    prefix = spec["distribution"]["prefix"]
    source_root = "theories/ZornsLemma" if topology else "theories"
    notice = TOPOLOGY_NOTICE if topology else spec["notice_sha256"]
    with tarfile.open(archive, "r:gz") as tar:
        include_member(tar, f"{prefix}/LICENSE", directory / "LICENSE.upstream", notice)
        for filename, expected in spec["files"].items():
            file = Path(filename)
            if file.is_absolute() or ".." in file.parts:
                raise ValueError(f"unsafe manifest filename: {filename}")
            include_member(tar, f"{prefix}/{source_root}/{filename}",
                           directory / "theories" / file, expected)
    return directory / "theories"


def compile_sources(adapter, root, namespace, paths):
    stdlib = ((adapter.toolchain.stdlib, "Stdlib"),)
    order = adapter.file_dependencies(tuple(paths), root, namespace,
                                      extra_load_paths=stdlib).order
    for source in order:
        compiled = adapter.compile(source, root, namespace, extra_load_paths=stdlib)
        if compiled.returncode:
            raise RuntimeError(f"Rocq compilation failed for {source}:\n"
                               + compiled.stdout + compiled.stderr)


def run(args):
    output = args.output.resolve()
    lock_path = args.lock.resolve(strict=True)
    lock = read_json(lock_path)
    toolchain = Toolchain.from_lock(lock_path)
    protected = (REPOSITORY, toolchain.prefix.resolve())
    if args.output.is_symlink() or any(output.is_relative_to(root) or root.is_relative_to(output)
                                      for root in protected):
        raise ValueError("put output in a fresh directory outside the checkout and toolchain")
    validate_installation(lock)
    topology = args.example == "topology"
    spec = read_json(TOPOLOGY_SPEC if topology else EXAMPLES / "extlib/inputs.json")
    dist = spec["distribution"]
    archive = args.archive.resolve(strict=True) if args.archive else output / "upstream.tar.gz"
    if args.archive and sha(archive) != dist["sha256"]:
        raise ValueError("upstream archive does not match the pinned SHA-256")
    output.mkdir(parents=True)
    original_client = EXAMPLES / args.example / (
        "ConstructiveTopologyClient.v" if topology else "ConstructiveFinClient.v"
    )
    inputs = output / "inputs"
    inputs.mkdir()
    client = inputs / original_client.name
    shutil.copyfile(original_client, client)
    if args.archive is None:
        with urlopen(dist["url"], timeout=60) as response, archive.open("xb") as file:
            shutil.copyfileobj(response, file)
        if sha(archive) != dist["sha256"]:
            raise ValueError("download does not match the pinned SHA-256")
    if args.darwin_sandbox:
        os.environ["DECLASSICALIZER_WRITE_SANDBOX"] = "darwin"

    namespace = "ZornsLemma" if topology else "ExtLib"
    relative = Path("Cardinals/Diagonalization.v" if topology else "Data/Fin.v")
    original = unpack(archive, spec, output / "original", topology=topology)
    adapter = RocqCliAdapter(toolchain, working_directory=output, recursive_project=topology)
    if topology:
        receipt = accept(REPOSITORY, output / "conversion", archive=archive,
                         toolchain_lock=lock_path) / "receipt.json"
        manifest = load_verified_receipt(receipt)
        generated = receipt.parent / "accepted/theories"
        for filename, digest in spec["files"].items():
            if filename != str(relative):
                dependency = Path(filename).with_suffix(".vo")
                reused = generated / dependency
                if sha(generated / filename) != digest or sha(reused) != manifest.generated[f"theories/{dependency}"]:
                    raise ValueError(f"accepted dependency differs: {dependency}")
                shutil.copyfile(reused, original / dependency)
        # With the nineteen identical dependencies prepared, compile only the
        # original target. No accepted target object is copied into this root.
        checked = adapter.compile(original / relative, original, namespace,
                                  extra_load_paths=((toolchain.stdlib, "Stdlib"),))
        if checked.returncode:
            raise RuntimeError(checked.stdout + checked.stderr)
        generation = manifest.generation_id
    else:
        generated = unpack(archive, spec, output / "generated", topology=False)
        source = original / relative
        result = eliminate_fin_rel_dec_eqdep(source.read_text(encoding="utf-8"))
        (generated / relative).write_text(result.source, encoding="utf-8")
        compile_sources(adapter, original, namespace, [original / file for file in spec["files"]])
        compile_sources(adapter, generated, namespace, [generated / file for file in spec["files"]])
        generation = None

    compare = output / "sources"
    compare.mkdir()
    shutil.copyfile(output / "original/LICENSE.upstream", compare / "LICENSE.upstream")
    original_bytes = (original / relative).read_bytes()
    generated_bytes = (generated / relative).read_bytes()
    (compare / f"original-{relative.name}").write_bytes(original_bytes)
    (compare / f"generated-{relative.name}").write_bytes(generated_bytes)
    diff = unified_diff(original_bytes.decode().splitlines(keepends=True),
                        generated_bytes.decode().splitlines(keepends=True),
                        fromfile=f"original/{relative}", tofile=f"generated/{relative}")
    (compare / f"{relative.stem}.diff").write_text("".join(diff), encoding="utf-8")

    audits = {}
    for side, library in (("original", original), ("generated", generated)):
        audits[side] = evaluate(SimpleNamespace(
            output=output / f"client-{side}", library=library, prefix=toolchain.prefix,
            client=client, theorem=THEOREMS[args.example], namespace=namespace,
            mapping="-R" if topology else "-Q", target=str(relative.with_suffix(".vo")),
            darwin_sandbox=args.darwin_sandbox,
        ))
    known = read_json(EXAMPLES / "historical-results.json")["examples"][args.example]["theorems"]
    for side, result in audits.items():
        actual = {key: row["assumptions"] for key, row in result["theorems"].items()}
        if actual != {key: row[side] for key, row in known.items()}:
            raise ValueError(f"assumption audit differs from the recorded {side} result")
    if audits["original"]["client_sha256"] != audits["generated"]["client_sha256"]:
        raise ValueError("client differs between environments")
    if audits["original"]["target_sha256"] == audits["generated"]["target_sha256"]:
        raise ValueError("library objects did not differ")
    validate_installation(lock)
    summary = {"status": "CHECKED", "revision": spec["source_commit"], "generation": generation,
               "rules": ["R7", "R8"] if topology else ["R6"],
               "targets": {side: {key: result[key] for key in ("target_path", "target_sha256", "theorems")}
                           for side, result in audits.items()}}
    (output / "comparison.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("example", choices=tuple(THEOREMS))
    parser.add_argument("--lock", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--archive", type=Path, help="reuse a local archive only if it matches the pinned digest")
    parser.add_argument("--darwin-sandbox", action="store_true")
    try:
        run(parser.parse_args())
    except (OSError, RuntimeError, ValueError) as error:
        parser.exit(1, f"reproduction failed: {error}\n")
