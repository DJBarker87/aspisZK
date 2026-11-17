# X21-ENV R3A environment record

Status: target not yet established. Tool record, nothing proved.

Lane X21-ENV for zk-73, 17 November 2026. Branch aspis/x21-env-20261117.
Pin: `25693841f3e5e57814811a6a05ccb14d4147b957`. W is
`/home/dombarker/project-offloads/future-version-20261111` on dombarker@100.108.41.90.
Round 1's refusal record and receipts remain in host-record; this round implements
[LEAD-AUDIT-R3A.md](LEAD-AUDIT-R3A.md). Nothing here is a proof or proof-lane cutover.

The four files in `docs/research/future-version/env/x21/` now name the assembled
X21 program objects, patched X20 Aeneas objects, and X20's respective package roots.
Their sibling SHA256SUMS seals them. All REBUILD-X20 roots are excluded, including
final/unbound-out. There is no placeholder and no X20 program-object fallback.

## Installation and accepted inputs

The NEW `W/x7/bin/fv_package_joint_r3a.sh` and its five helper/input files are
installed beside the old files. The original X19 packaging algorithm is unchanged
apart from its Pool principal hash constants. The R3A input table changes exactly
Pool Funs, Types and externals.tsv, as reviewed; verifier inputs, templates,
trust roots, dependency-type dumps, feature resolves and sharing checks retain
their seals. The run root must be exactly the nonsymlink
`W/x21env/runs/4d5140e0925`. No installed file was edited, including after install.
`round2/record/bin-before-r3a.sha256`, `bin-after-r3a.sha256` and
`bin-preserved-r3a.log` show every pre-existing installed file unchanged.
`round2/joint/driver-before.json` and gates.json also seal the new installation
through compilation. Host writes outside W/x21env were limited to the explicitly
authorized new x7/bin files and standard fv_slot locks/receipts.

Round 1's ten copied raw inputs and input-comparison receipt are reused unchanged.
Pool Funs is `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`;
Types is `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`;
externals is `cf9caa49a30af6774226d69eacaa440f23c3c2dff7b2a27aa904091eaf156de8`.
No emission, Rust build, runtime gate or round-1 contaminated control was repeated.

The required plants precede acceptance: `X21ENV-r3a-plant-extra-body` and
`X21ENV-r3a-plant-class` exit 1 at the audited-input hash check; an unaudited
root exits 1 before compute. `round2/record/r3a-plants.json` records all three.
The extra-body plant adds a let to a third definition; the class plant changes
an actual table cell. The semantic externals checker also requires identical
row sets and all columns except caller metadata; source comparison allows only
the two reviewed definition bodies and Source lines.

## Compilation and reuse

`X21ENV-r3a-package` exits 0, preserving reconstruction, union, type-selection,
principal-file and raw-byte gates and their original plants. The ten packaged
program/shared sources match X19 final03 except the two reviewed Pool bodies
and Source comments. See `round2/joint/source-delta.json` and gates-plants.txt.

Eight modules reuse X20 objects **by hard-link reference**, not copies or symlinks:
AspisShared.{TypesExternal,FunsExternal}, all four AspisX1 modules, and
AspisX2.{TypesExternal,FunsExternal}. Their packaged source bytes equal X20's.
`round2/joint/reuse.json` records source/object hashes and identical device/inode
pairs for every referenced object and companion. Imported type declarations
retain identical kernel types in the compiled inventory. References must remain
immutable; a future rebuild uses fresh output paths and must not overwrite them.

`X21ENV-r3a2-AspisX2-Types` and `X21ENV-r3a2-AspisX2-Funs` exit 0, using
`lean -j1 -M7000 -DElab.async=false`, never lake, against W/x20/aeneas-objs.
JointSmoke exits 0 (`X21ENV-r3a2-JointSmoke`). The first installed-driver
orchestration had successfully packaged and calibrated NativePlant, then stopped
at `X21ENV-r3a-AspisX2-Types`: Lean chooses a namespace directory before locating
individual module files, so the attempted X20 fallback could not find the
unchanged TypesExternal under X21's AspisX2 directory. This was a resolution
failure, not memory pressure. `scripts/complete_r3a.py` resumes without repeating
packaging or NativePlant, assembles the hard-link references, removes that fallback
and compiles the two changed modules. The installed entry point was not edited.
Its original full-build orchestration is not a successful replay receipt;
`round2/joint/gates.json` records the composed package/continuation result.

## Inventory, axioms and stale-object guard

`X21ENV-r3a2-{x20,x21}-inventory` record kernel types, universe parameters and
available definition values for program declarations. There are 12,325 X21
program declarations; only `AspisX2.pair_forest.decode_checkpoint_lanes_box_v1`
and `AspisX2.vault.withdrawal_vault_authority_v1` have changed definition values.
Every surviving declaration has identical type and universe parameters. The old
vault body's compiler-generated `_proof_1` array-length obligation disappears;
its exact name and reference from the old changed body are checked explicitly.
It is a consequence of that reviewed body change, not an added/removed source
declaration. Compressed inventories are retained in round2/gates-r3a. Packaged sources
are retained byte-for-byte as .lean.gz files under round2/joint/src;
packaged-sources.json hashes their uncompressed bytes.

The initial post-check refused this auxiliary removal. The diagnostic and old
auxiliary record (`X21ENV-r3a-inventory-diagnose`, `X21ENV-r3a-aux-owner`) identify
its owning changed body. The corrected checker permits only that precise derived
auxiliary disappearance and still fires on an added declaration, third changed
value and changed type; the failed checker revision is retained.
`X21ENV-r3a-postcheck2` exits 0. No Lean inventory compile was repeated.

`X21ENV-r3a2-changed-axioms` exits 0. Both changed declarations show only
propext, Classical.choice, Quot.sound and pinned generated externals. The checker
calibrates rejection of sorryAx before accepting the real output.
`round2/gates-r3a/postcheck.json` lists every accepted external and all checker
plants. These externals remain trust assumptions; no assumption is discharged.

The unchanged round-1 control `X21ENV-stale-control` exits 0 importing the actual
landed Pool-dependent AspisPoolHandlerStep through stale round roots. With the
real X21 objects and final joint path, `X21ENV-r3a2-stale-excluded-real` exits 1
with `unknown module prefix 'AspisPoolHandlerStep'`. All four published paths
exclude every REBUILD-X20 root; unbound preserves X20's additional Cli package.
The original compiles/guard use the published unbound package list, which
adds only Cli. Final X21ENV-r3a-bound-smoke exits 0 and
X21ENV-r3a-bound-guard exits 1 on the exact published bound path shared by the
other three files. These checks have a changed path input, not an unchanged replay.

## Receipts and remaining work

`round2/receipts/`, receipts-summary.tsv, round2-inputs.json, packaged-sources.json,
objects.json and reuse.json retain commands, exits, time, RSS, cgroup peaks, swap,
source/driver/input hashes and object identities. All jobs use fv_slot admission,
8 GiB MemoryMax, 6 GiB MemoryHigh and zero swap. Compilation's peak RSS is about
2.04 GiB. Attempt budget used: 22/60, including round 1 and collection. Round 1's records remain unchanged. No local Lean, symlink, wallet/key
operation, edit to X20/p0/x6, pin-doc change or review_landing.py change occurred.

[PROPOSAL.md](PROPOSAL.md) supplies the proposed cutover and landing check only.
The lead must review/adopt that cutover; Pool-dependent landed refinements still
need an X21 re-key/recompile. The translation environment does not establish the
soundness/privacy target. No further environment build blocker remains.
