# Fresh-clone soundness: preparation, blocked

This is **not yet a runnable phase-2 build recipe**. The specified input commit
has a source-selection disagreement; strict staging stops. The diagnostic
order is useful for reconciliation but does not establish the original manifest
or any theorem. The build runner is deliberately fail-closed and must be
completed and reviewed before host use.

Required inputs are a Git `SOURCE_COMMIT`, the sole non-repository input
`BASE_ROOT`, an initially empty `WORK`, and a memory cap in GiB (at most 8).
`BASE_ROOT` must provide the pinned Lean toolchain and its runtime, the pinned
Aeneas library with the committed Discriminant hunk, and all packages at the
pinned Aeneas manifest revisions, merged into one object root with no project
objects. Do not reuse any previous project object. The base builder must also
ensure Lean's implicit sysroot and native libraries resolve exclusively inside
that root; this has not yet been demonstrated. `WORK` holds all staged sources,
objects and receipts and is retained for resume.

From the repository, with those inputs explicitly supplied:

```sh
python3 docs/research/future-version/refine/fresh-clone-soundness/stage.py --source-commit "$SOURCE_COMMIT" --work "$WORK"
python3 docs/research/future-version/refine/fresh-clone-soundness/order.py --work "$WORK"
python3 docs/research/future-version/refine/fresh-clone-soundness/build.py --source-commit "$SOURCE_COMMIT" --base-root "$BASE_ROOT" --work "$WORK" --memory-cap-gib "$MEMORY_CAP_GIB"
```

Stage obtains the manifest, selection and selected files from Git objects,
compares both path and hash, checks each staged hash, and requires an empty
workspace. It writes a disagreement report before stopping. The explicit
`--diagnostic` switch continues after disagreements to expose other issues,
but returns failure and produces an order that the runner must reject.
`order.py` strips nested block comments, line comments and strings, resolves
imports by exact module membership in the staged set or the manifest base set,
and computes an order; it records gaps and cycles. Exact base imports still
need to be checked against actual BASE_ROOT objects. The parser handles the
import forms observed here, but has not been verified against Lean's complete
header grammar; phase 2 must verify that boundary before trusting it.

The intended runner must check commit and base identity, verify actual base
objects and the complete ordered closure, and use `LEAN_PATH=WORK/objs:BASE_ROOT`
with Lean's `-j1 -M7000 -DElab.async=false` and any additional required emission
option. It must run one scope at a time with the shared slot admission and
reservation convention, MemoryHigh 6 GiB at the 8 GiB cap, MemoryMax at the
specified cap and MemorySwapMax 0, retaining exit, elapsed time, peak RSS and
swap for each module. It must preserve receipts and output objects securely,
stop on first failure, resume only when receipt, object, source and environment
identities match, collect the five `#print axioms` lines from the final module,
and write one JSON receipt plus totals. These pieces are **not implemented**;
`build.py` cannot compile. In particular, the existing wrapper hardcodes an
external workspace and cannot simply be reused as an undeclared input.

See [DRYRUN-REPORT.md](DRYRUN-REPORT.md) for the blocker, direct base imports,
option uncertainty and an approximate historical timing estimate. The selected
source files were removed after diagnostics. [READ-PATHS.txt](READ-PATHS.txt)
inventories the Git paths read for staging plus local diagnostic scripts and
the timing receipt; the actual final runner must add every further repository
path it reads. [ORDER.tsv](ORDER.tsv) describes the diagnostic selection only.
