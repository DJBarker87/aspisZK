# Proposed X21 cutover and landing check

Status: target not yet established. Tool record, nothing proved.

**Draft only. Packaging is blocked; do not adopt this cutover.** No pin document
or review_landing.py is changed by this lane.

## Prerequisite: reviewed packaging update

The installed entry point permits only W/x7/runs and W/x21/runs, requires attempt
prefix X21-, seals the old Pool Funs/Types hashes, and requires all generated
sources to equal X19 final03. Its embedded X19 loader also seals the old principal
hashes. These restrictions must be updated explicitly, with the reviewed R3A
input audit required by ASPIS-PIN-RULES section 3. A lane-local copy under
W/x21env is sufficient; W/x7/bin must remain untouched by this lane.
The update must admit W/x21env/runs, X21ENV- attempts, and the new pinned Pool
principal hashes, review the changed Pool externals.tsv (full diff retained), preserve the
unchanged template audit and sharing
decisions only after validating their dependency types, and replace the old
all-source identity expectation with an independently reviewed two-body/Source
change inventory. No broad hash bypass or gate deletion is proposed.

## Proposed cutover note (only after all gates)

“The on-chain Lean environment of record for pin
25693841f3e5e57814811a6a05ccb14d4147b957 is env/x21/lean_path_*.txt,
sealed by env/x21/SHA256SUMS. Program objects are W/x21env/joint/out, against
W/x20/aeneas-objs with the per-module recipe. The build manifest separately
lists any byte-identical modules referenced from the retained X20 root.
No REBUILD-X20 object root is on these paths. Pool-dependent landed refinements
must be re-keyed and compiled in an explicitly sealed X21 output root before
being credited at this pin. Status: target not yet established.”

This lane chooses **exclusion**, with no placeholder fallback: omit every
W/p0/rebuild-x20 root, including final/unbound-out. Mixed roots are excluded in
full; verifier-only reuse may be added only with an audited closure manifest.
No unchecked re-key output placeholder is proposed. Preserve X20's four file
roles and package roots; substitute W/x21env/joint/out and remove those round
roots. Reference X20 modules only by an explicit audited reuse manifest, never
by an unrestricted stale Pool fallback. Final path files cannot be sealed until
Lean's namespace-root resolution has been checked with the actual reuse layout.

## Proposed review_landing.py check

Check name: `X21_ENV_25693841F3E` (predicate `_x21_env`). Keep the historical
X20 report for historical receipts; require X21 for new Pool-dependent credit.

Use the actual structured `LEAN_PATH` field of the successful compile receipt,
not substring positions in an arbitrary JSON rendering. Split it on `:` and
compare its roots with the sealed selected env/x21 path file and the build/reuse
manifest. Require these markers in order:

1. `/x21env/joint/out` (or a sealed X21 re-key output root before it);
2. `/x20/aeneas-objs`;
3. the explicit Mathlib/library package roots from that file.

Reject `/p0/rebuild-x20/`, `/x6/objs`, `/p0/bind/objs`, `/p0/env/objs`, and
`/x3/aeneas-src/backends/lean/.lake/build/`. A retained `/x20/joint/out` may
be admitted **only** after the reuse manifest and resolution test establish
that every module actually resolved there is byte-identical and independent
of the changed Pool modules. Do not credit a path marker alone as provenance.
Require exit 0, source SHA-256 match, actual object hashes/resolved module roots,
no sorryAx, patched-library identity, the new Pool raw hashes, and all packaging
and inventory gate receipts. Calibrate the eventual check on a stale Pool root,
wrong root order, old Pool hash and missing receipt before real acceptance.

## Diagnostic completed now

`Guard.lean` imports the landed Pool-dependent `AspisPoolHandlerStep`.
The contaminated control using the X20 round roots and X20 program objects
exits 0. The candidate path excluding all those roots exits 1 with
`unknown module prefix 'AspisPoolHandlerStep'`. This demonstrates exclusion
on that candidate path only; it is not a gate on an assembled X21 environment.
