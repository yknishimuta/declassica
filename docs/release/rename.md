# Declassica migration

Install the alpha.2 distribution in a fresh virtual environment. The package,
import, CLI, and source directory are `declassica`, `import declassica`,
`declassica`, and `src/declassica/`. Use `python -m declassica` for module
execution. Configure write isolation with `DECLASSICA_WRITE_SANDBOX`. Existing
scripts can still select the sandbox with `DECLASSICALIZER_WRITE_SANDBOX` if the
new variable is unset.

Existing receipts keep their original hashes and can be inspected with
`declassica receipt PATH`. A receipt establishes the recorded run, while
checkpoint reuse still requires matching checker, source and environment
digests. The renamed checker can invalidate prior cached checks. Resume with
`--parent-run` to let the existing validation rules determine what to reuse.
Keep the original toolchain installation at the prefix recorded in its lock.

The alpha.1 release was published as Declassicalizer under
[DOI 10.5281/zenodo.25242673](https://doi.org/10.5281/zenodo.25242673).
Use that DOI when citing alpha.1. The repository URL in the new metadata is
the planned [Declassica URL](https://github.com/yknishimuta/declassica).
