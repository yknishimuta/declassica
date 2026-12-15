# Contributing

Use a separate run directory for each build. Keep input archives, installed
toolchains and accepted outputs outside the compiler's write scope. Record the
source, profile, checker and environment used for every acceptance result.
Run the affected regression tests and required client and kernel checks before
making an acceptance claim.

The repository coordinator and AI coding assistant contributed implementation,
experiments, tests and documentation. AI-generated code is subject to the same
review and verification requirements as other changes. Evidence records
distinguish local proof experiments from accepted projects. The maintainer
controls release and license decisions.

Keep external source copies, input-specific reference proofs, local paths and
generated objects outside a proposed public snapshot. See the [release scope](docs/release/scope.md).
