<!-- SPDX-FileCopyrightText: Copyright (c) 2026 Yuki Nishimuta
     SPDX-License-Identifier: MIT -->

# Downstream proof examples

- [Topology](topology/) uses the two generated diagonal theorems in three
  new proofs about subsets of the positive natural numbers.
- [ExtLib](extlib/) uses the generated finite-number equality instance in
  a new proof about chaining two comparisons.

The first-party clients, scripts, and documentation are MIT-licensed.
The source and binary outputs made from upstream Topology and ExtLib carry
their respective upstream terms. See [third-party notices](../docs/release/third-party.md).

## Reproduction

Use Python 3.11 or later and the attested Rocq 9.3.0 toolchain from
[the installation guide](../docs/release/install.md). From the repository
root, install the current checkout in a fresh virtual environment, or use
`PYTHONPATH=src python3` in place of `.venv/bin/python` below.

```sh
.venv/bin/python examples/reproduce.py topology \
  --lock /path/to/native-dev.lock.json --output /path/outside/checkout/topology
.venv/bin/python examples/reproduce.py extlib \
  --lock /path/to/native-dev.lock.json --output /path/outside/checkout/extlib
```

Use a fresh output directory for each run. The script downloads the fixed
archive, checks its SHA-256, and extracts only declared members after
checking their hashes. Pass `--archive /path/to/archive.tar.gz` to use a
local copy with the same digest. On macOS with `sandbox-exec`, pass
`--darwin-sandbox` for file-write isolation for Rocq subprocesses. On other
hosts, a read-only mount for the toolchain and a separate writable run
volume provide a stronger boundary than path validation alone.

Each client runs in ordinary Rocq. Each run shows Rocq just one version of
the upstream library, records the actual loaded target path and SHA-256, and
checks the client and its loaded closure. In `client-original/` and
`client-generated/`, see `compile.log`, `assumptions-*.log`, and
`kernel.log`. The output `comparison.json` combines both assumption
audits. The verified upstream license notice is saved as
`original/LICENSE.upstream`. The target source pair and unified diff are
written to `sources/` in the local output directory.

[Historical evidence](historical-results.json) records the original
experiment separately. The embedded clients preserve those proofs and add
first-party SPDX notices. The new reproduction does not read the accepted
artifacts from the historical experiments.
