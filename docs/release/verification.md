# Verification for alpha.3

The formal B34-G-R3 ledger records the fixed implementation, contracts,
environment locks, and expected outcomes. The Rocq 9.2 strict fixture matrix
matched 63/63 outcomes. The Rocq 9.3 strict matrix matched 60/63; two
index-policy refusals and their blocked client are retained. The separate
fixed V4 basis profile checked three named probes, and the fixed Rocq 9.2
selective Sets route checked two selected declarations and three clients.
These results are recorded separately rather than added to a strict pass
count. The 9.2 MathComp boot HB route, 9.3 mixed-auto and Topology routes,
and DecBool Quick Start had fixed-scope `VERIFIED` results. Rocq 9.3
MathComp core stopped at its declared `UNSUPPORTED` preflight.

The release has new externally pinned profile checkers and fixed
product data. Before running either fixed profile, verify the release
manifest, wheel or source distribution, companion source archive, and
external trust anchor against independently supplied SHA-256 values. The
profile checkers compare fixed sources and toolchains with actual kernel
objects and loaded artifact closures. Rechecking a saved receipt runs the
checker again against live artifacts. A receipt is evidence for its exact
recorded generation, not for an entire library or an artifact later changed.

The distribution excludes the Rocq toolchains, upstream source archives,
compiled objects, internal evidence, and old receipts. The standard local
route trusts the OS and same-user processes; enhanced OS isolation and S02
remain separate obligations. See [scope](scope.md) and [installation](install.md).
