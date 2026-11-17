# Proposed X21 cutover and landing check

Status: target not yet established. Tool record, nothing proved.

**Draft only; lead adoption required.** No pin document or review_landing.py is
changed by this lane. R3A packaging and environment gates are now complete as
recorded in README.md and round2/joint/gates.json. The installed legacy files
remain unchanged; the audited R3A entry point and helper copies are additional
files authorized by LEAD-AUDIT-R3A.md.

## Proposed cutover note (only after all gates)

“The on-chain Lean environment of record for pin
25693841f3e5e57814811a6a05ccb14d4147b957 is env/x21/lean_path_*.txt,
sealed by env/x21/SHA256SUMS. Program objects are W/x21env/joint/out, against
W/x20/aeneas-objs with the per-module recipe. The reuse manifest lists eight byte-identical modules retained by hard-link
reference to X20 objects (same device/inode, no object copies or symlinks).
No REBUILD-X20 object root is on these paths. Pool-dependent landed refinements
must be re-keyed and compiled in an explicitly sealed X21 output root before
being credited at this pin. Status: target not yet established.”

This lane chooses **exclusion**, with no placeholder fallback: omit every
W/p0/rebuild-x20 root, including final/unbound-out. Mixed roots are excluded in
full; verifier-only reuse may be added only with an audited closure manifest.
No unchecked re-key output placeholder is proposed. Preserve X20's four file
roles and package roots; substitute W/x21env/joint/out and remove those round
roots. Reference X20 modules only through the sealed hard-link reuse manifest, never
through an unrestricted X20 object root. The final program root is self-contained
for all ten packaged modules. The first fallback layout was rejected by Lean's
namespace-directory resolution; the hard-link layout passed actual X21 compiles,
joint smoke, compiled inventory and the real-object stale guard.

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
`/x3/aeneas-src/backends/lean/.lake/build/`. Reject an unrestricted `/x20/joint/out` fallback. Validate the reused object
hashes and device/inode references against reuse.json and the retained immutable
X20 inputs. Require exit 0, source SHA-256 match, actual object hashes/resolved module roots,
no sorryAx, patched-library identity, the new Pool raw hashes, and all packaging
and inventory gate receipts. Calibrate the eventual check on a stale Pool root,
wrong root order, old Pool hash and missing receipt before real acceptance.

## Guard completed on the actual environment

`Guard.lean` imports the landed Pool-dependent `AspisPoolHandlerStep`.
The contaminated control using the X20 round roots and X20 program objects
exits 0. The final path with actual X21 objects, excluding all those roots, exits 1 with
`unknown module prefix 'AspisPoolHandlerStep'`. The unchanged contaminated-control receipt is reused; the exclusion test is
X21ENV-r3a2-stale-excluded-real on the unbound package list and
X21ENV-r3a-bound-guard on the bound list, both against the assembled X21 environment.
