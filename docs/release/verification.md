# Verification

The release scope uses normal Rocq builds, the seven acceptance gates,
and the fixed clients. The verification record accompanying the distribution
identifies the tested commit and distinguishes new runs from historical
receipts. Verify the distribution using `sha256sum -c SHA256SUMS` or
`shasum -a 256 -c SHA256SUMS` in the distribution directory.

The fixed representative cases are DecBool, the five-file mixed project, and
the Topology target with its twenty-file source closure. Run them using the
[installation and reproduction guide](install.md). Use a new run directory for
each invocation and inspect the published receipt.

Historical compatible-environment runs verified stdpp 1.13.0 (55 files,
6 clients) and MathComp 2.6.0 boot (25 files, 2 clients) in Rocq 9.2.0.
They used the same fixed package scope and source bytes. Those receipts bind
their original source catalog, profile registry, checker, and environment.
The release archive carries the fixed plans and package metadata. Use a
separately attested Rocq 9.2 lock and the `fixed-eval` command for a new package
generation. A new run is required to issue a receipt for the release bindings.

The release does not bundle a Rocq installation, upstream sources, or old
proof artifacts.
