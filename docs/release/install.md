# Install and reproduce

Use Python 3.11 or later, a fresh virtual environment, the wheel or source
distribution, and the matching companion source archive. Check all three
SHA-256 values against the externally published release manifest before use.
Extract the companion archive to an unused directory. It supplies reviewed
source, templates, recipes, and the `SNAPSHOT.json` inventory; it does not
contain Rocq objects or historical research evidence.

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install /path/to/declassica-0.2.0a4-py3-none-any.whl
tar -xzf /path/to/declassica-v0.2.0-alpha.4.tar.gz
companion=/path/to/declassica-v0.2.0-alpha.4
```

For the fixed Rocq 9.2 Sets route, provide a local JSON file with schema
`declassica.release-sets92-environment.v1` and absolute paths for
`toolchain_prefix`, `engine_root`, and `foundation_root`. The foundation must
match the externally pinned basis-file manifest, path-neutral certificate
template, and three `.vo` hashes. The checker creates a private verified copy
for each run. A different build does not inherit that certification.
Supply the release anchor and its SHA-256 from outside the wheel and companion
archive. Use a fresh output under `/private/tmp` on the supported macOS
environment.

```sh
declassica selective-release --repository "$companion" \
  --environment /path/to/sets92-environment.json \
  --anchor /path/to/sets92-release-anchor.json \
  --anchor-sha256 "$sets92_anchor_sha256" \
  --output /private/tmp/sets92-run
declassica selective-release-receipt --repository "$companion" \
  --environment /path/to/sets92-environment.json \
  --anchor /path/to/sets92-release-anchor.json \
  --anchor-sha256 "$sets92_anchor_sha256" \
  --receipt /private/tmp/sets92-run/receipt.json \
  --output /private/tmp/sets92-recheck
```

`SELECTIVE_LOCAL_VERIFIED` applies only to the two selected Sets declarations,
three fixed clients, and identified generation. It assumes a trusted local OS
and same-user processes that do not intentionally change artifacts during
verification. The stronger same-user replacement case S02 remains unresolved.

For the fixed Rocq 9.3 V4 route, use schema
`declassica.release-basis93-environment.v1` with absolute paths for
`toolchain_lock`, `foundation_root`, `generation_root`, and
`capture_plugin_root`. The external anchor pins the 209 foundation objects,
52 generation objects, five basis declarations, three probes, toolchain,
checker, and fixed sources. No arbitrary Rocq 9.3 environment is certified.

```sh
declassica basis93-release --repository "$companion" \
  --environment /path/to/basis93-environment.json \
  --anchor /path/to/basis93-release-anchor.json \
  --anchor-sha256 "$basis93_anchor_sha256" \
  --output /private/tmp/basis93-run
declassica basis93-release-receipt --repository "$companion" \
  --environment /path/to/basis93-environment.json \
  --anchor /path/to/basis93-release-anchor.json \
  --anchor-sha256 "$basis93_anchor_sha256" \
  --receipt /private/tmp/basis93-run/receipt.json \
  --output /private/tmp/basis93-recheck
```

Both recheck commands inspect live artifacts under their external trust
anchors. A directory name or a receipt's self-declared hash is insufficient.
The fixed Rocq toolchains, Stdlib and Corelib objects, and plugins are
separate installations and are not included in Declassica's distribution.

The native profile uses Rocq and Corelib 9.3.0, Stdlib 9.2.0, OCaml 5.2.1 and
Dune 3.24.2. Choose an existing or dedicated opam switch with those versions and
write its lock locally. The procedure observes package versions and hashes
executable, library and plugin artifacts. Shell switch selection and installed
packages remain under the user's control.

```sh
.venv/bin/python -m declassica.toolchain_lock \
  --recipe toolchains/rocq93-release.recipe.json --switch /path/to/native-switch \
  --output toolchains/native-dev.lock.json --manifest native-installation.json
```

For a compatible Rocq 9.2 evaluation, select a separate switch with
`toolchains/rocq92-compat.recipe.json`. Use `--hb` when attesting its HB and Elpi
extension and use `--toolchain-lock` with commands that expose toolchain selection.
A lock describes the particular installation that was hashed. The research
repository's historical `.rocq92-switch` is quarantined.

Download the release inputs by fixed upstream commit. The Topology release
download has all twenty used members byte-identical to the original fixture.
The CLI checks the archive digest and each used Topology member.

```sh
curl -fL https://codeload.github.com/rocq-prover/stdlib/tar.gz/8dd155bc10529814202f8f4c643e5ae6c2c88fa6 -o stdlib.tar.gz
curl -fL https://codeload.github.com/rocq-community/topology/tar.gz/1e898b95f68f9ce75bf44faa8446992b03c84052 -o topology.tar.gz

.venv/bin/declassica corpus --source stdlib --archive stdlib.tar.gz --prepare-decbool
.venv/bin/declassica run --case stdlib-decbool-redundant-em --strategy redundant-em --output runs/decbool
.venv/bin/declassica run --case auto-mixed-project --strategy auto --output runs/mixed
.venv/bin/declassica topology --archive topology.tar.gz --output runs/topology
.venv/bin/declassica receipt runs/topology/current/receipt.json
```

Use an unused output directory. Output placement, compiler inputs, and
pre-existing artifact paths are checked before writing. Optional macOS worker
isolation is available with `DECLASSICA_WRITE_SANDBOX=darwin` on hosts
where `sandbox-exec` can run. In a container, mount the toolchain and input
archive read-only and supply a separate writable run volume. Application path
checks alone cannot constrain side effects of arbitrary Rocq plugins.
