# Declassicalizer — Development Guidelines

## Purpose and Scope

Declassicalizer aims to automatically transform existing Rocq proofs and libraries into constructive counterparts while preserving their theorem statements and public interfaces.

The default transformation mode is `SAME_STATEMENT` with `full_contract` for native Rocq projects.

The project name is **Declassicalizer**. The CLI and repository name are `declassicalizer`.

Before making changes, inspect the workspace, Git status, available build caches, and pinned input versions. Preserve unrelated projects and existing user changes.

Do not push changes, publish releases, or submit pull requests without explicit authorization.

## Correctness and Soundness

- Preserve complete types, original assumptions, Section and module parameters, universe constraints, shared definitions, required public metadata, and computational obligations.
- Do not introduce new assumptions of excluded middle, double-negation elimination, choice, decidability, or stability to make a transformation succeed.
- Do not introduce new axioms, `Admitted`, `admit`, unresolved proof holes, or bypass kernel soundness checks.
- Do not infer mathematical impossibility merely from classical imports or existing classical dependencies.
- Failed transformation attempts, exhausted search budgets, and timeouts are not evidence of non-derivability.
- Distinguish mandatory interface requirements, specification-level necessary conditions, and candidate-local proof obligations.
- Require all seven acceptance gates for a complete `VERIFIED` result.
- Validate generated source code, downstream clients, assumptions, and the provenance of loaded artifacts.
- Do not report partial success as complete verification or silently remove mandatory declarations after a failed transformation.
- Check obstruction bridges in an isolated environment without access to forbidden axioms or original proofs.
- Require an applicability audit against the exact target profile before accepting `SUPPORTED` non-derivability evidence. Distinguish `SUPPORTED` from `CERTIFIED`.
- Keep native statement-preserving transformations separate from negative translations, object-logic transformations, and transformations targeting other proof assistants.

## Development Principles

- Prefer incremental extensions to existing components over unnecessary architectural rewrites.
- Start with small, reproducible examples before expanding to larger libraries or additional toolchains.
- Record unsupported language features and adapter limitations explicitly.
- Pin source revisions, toolchains, dependencies, and transformation profiles.
- Preserve the original input, installed dependencies, and previously accepted artifacts.
- Restrict build outputs, temporary files, and caches to authorized working directories.
- Keep transformation strategies separate from final acceptance checking.
- Treat transformation workers as untrusted candidate generators. Accept their outputs only after the required verification.
- Do not hard-code solutions based on theorem names, source locations, or benchmark identifiers.
- Keep reference solutions isolated from automated transformation workers and record benchmark tuning history.

## Verification Policy

Verification must be sufficient for the scope and risk of the change, rather than maximal by default.

1. Normally, perform incremental builds and tests covering modified modules, necessary dependencies, and affected downstream clients.
2. Do not perform a full clean build, full regression suite, or complete kernel check after every intermediate commit.
3. Perform broader verification when justified by a major milestone, integration, release preparation, substantial infrastructure changes, or investigation of widespread failures.
4. Before expensive verification, identify its purpose, scope, and reusable existing results. Avoid redundant checks.
5. Reuse valid build caches and compatible verification receipts. Do not clean build artifacts without justification.
6. Do not run concurrent builds that modify the same artifacts. Isolate worker-owned output directories.
7. Distinguish locally verified, integration-verified, fully verified, and unverified results. State the exact verification scope.
8. Explicitly report omitted verification and perform it at appropriate milestones.
9. Full verification refers to the selected contract scope, not necessarily the entire acquired corpus.
10. Never relax requirements concerning forbidden axioms, type soundness, proof completeness, or code correctness to reduce verification costs.

## Evidence and Reproducibility

- Record the reasons for changes, generated artifacts, verification commands, results, unverified areas, and remaining work.
- Preserve runs and receipts as immutable records. Represent resumed executions or changed conditions as new runs.
- Separate accepted outputs, verified partial results, and incomplete candidates.
- Bind verification evidence to the corresponding source, toolchain, profile, contract, target artifacts, clients, and checker versions using appropriate digests.
- Reuse previous verification results only when their applicability has been established.
- Distinguish mathematical evidence from mocked control-flow tests.
- Distinguish candidate acceptance, declaration-level success, file-level verification, and package-level verification.
- Report constructive library preservation separately from the actual elimination of classical or other axiom dependencies.
- Preserve failed evaluations and distinguish development benchmarks from previously unseen evaluation inputs.

## Workflow

- Proceed autonomously within the authorized scope without requiring confirmation for every intermediate step.
- Do not repeat unsuccessful proof searches indefinitely under unchanged conditions.
- Make small, logically coherent commits.
- Avoid unrelated changes and unnecessary verification.
- Document important architectural decisions and known limitations.
- Do not claim that an acceptance criterion has been satisfied until all its required conditions have been verified.

## Release and Licensing

- Preserve existing copyright notices, licenses, and third-party attribution.
- Do not introduce third-party code with unresolved provenance or incompatible distribution terms.
- Keep internal research materials, private reference solutions, credentials, local environment paths, and unnecessary generated artifacts out of public distributions.
- Ensure that documentation accurately reflects the features and limitations of the released version.
- Do not publish experimental capabilities as supported features before they satisfy their acceptance criteria.
