# Processing flow

Declassica starts from a fixed Rocq project, its source hashes, a pinned
toolchain, a target profile, and fixed downstream clients. For a native
same-statement project, the requested contract is `SAME_STATEMENT` with
`full_contract`.

1. Compile an isolated baseline and inspect the actual declarations and
   transitive dependencies in the loaded Rocq artifacts.
2. Generate candidate source in a separate target generation. A strategy may
   keep a constructive declaration, reconstruct a proof, or reconnect a
   downstream proof to a regenerated declaration. Failed searches remain
   failed attempts, without a claim of non-derivability.
3. Compile the target, read back actual opaque proof bodies, and compare the
   complete public types, names, universes, and required interface.
4. Audit transitive assumptions and loaded artifact origins, compile the
   fixed clients, perform Rocq kernel checks, and require all seven acceptance
   gates before a `VERIFIED` result.

The published examples use fixed, reproducible scopes. The later typed
proof-term route is experimental on natural libraries; its synthetic local
controls and its 0/11 independent natural-proof evaluation are different
forms of evidence. See [release scope](scope.md) and [verification](verification.md).
