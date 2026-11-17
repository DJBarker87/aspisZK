# X20 environment cutover (17 November 2026)

Status: environment change, nothing proved. Target not yet established.

## What changes
The environment of record for every soundness lane moves from the old library objects to the Discriminant-patched
Aeneas library (option A, owner decision 16 November 2026, lane X20-DISC) with the X19 joint packaging. The verifier
and Pool emissions can now be imported in one environment.

This commit contains exactly:
1. The approved sliceArrayEq rename: lean/refine/contracts/CoreArraySliceOps_sliceArrayEq.lean, sha256
   1da5767df3dbff344d39c6dd181dbe22a24192ee08e1b5c1e58a1c0482972b56. It is reproduced from the landed 5bfdb209… by the
   one-pair map Slice.Insts.CoreCmpPartialEqArray.eq → AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq. It was approved
   by the one-tx lead (rebuild round 5 review) and committed on the rebuild branch as 48c1800709b. The trust text and
   trust-map row are unchanged, and the axioms are equal under the map.
2. The environment-of-record path files, under env/x20/. The verifier, Pool and joint files are identical by design
   (one packaged program universe), sha256 f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2 (see
   env/x20/SHA256SUMS). They are the host files W/p0/rebuild-x20/final/lean_path_{verifier_bind,pool_bind,joint}.txt.
3. This record.

## Gate
- REBUILD-X20 (records landed at d2764e26541): the round-7 gate was APPROVED at frozen revision ac47293cd0f (1,478
  passes, 4 empty inventories, 1 import shim, 4 tooling exclusions; 2,646 axiom comparisons).
- The round-8 pre-cutover delta was APPROVED at 36f009c6289 (the five AspisRR28* modules exit 0; 19 axiom sets equal).
- Round 9 produced the final path files: the gate's files (0c3cb8fc804a46aabd20d6bd8881fa543b6df1a33314319c6a0fe7915deba298)
  with ONLY round8/out prepended (exact diff in REBUILD-X20.md, round 10). Every root is symlink-free. The capped smoke
  imports passed with #print axioms as recorded, including rust_failure_bound_oca_lib.
- Round 10 (no compiles): all 1,485 non-exception landed modules pass the FIRST-RESOLUTION source-hash check on the
  final path. All 1,486 resolved objects have successful compile receipts. The shadowed-stale-copy list is empty.

## Exceptions
- Tooling, excluded from the axiom gate and to be listed as excluded in the release replay manifest:
  AspisRefineEnv, BindImpactAudit, P0EnvAudit, AspisR33ConstantWalk. None has an importer or declares a theorem.
  P0EnvAudit and AspisR33ConstantWalk do host file I/O at elaboration time (#eval with hard-coded /home/... paths).
- Unbound-context modules: AspisDigGuard, AspisSemanticPublicFinding, AspisSemanticPublicEquation, the R-BIND finding
  records written against the pre-binding public carrier. They compile on the UNBOUND path, not the bound one.
  UNBOUND PATH: PENDING. The round-5 unbound environment (W/p0/rebuild-x20/round5/unbound/lean_path_*.txt, sha256
  1b01752ec4b282649955d6475548f132d3cc182a026ed27c0366188dbfdb1453) has first root round5/unbound/out, which holds
  1,429 SYMLINKS into x6/objs. It therefore fails the symlink-free rule and is NOT part of this cutover. Follow-up:
  rebuild that root with inode-and-hash-checked hard links (the symlinks move to quarantine; no deletion), re-run
  first-resolution for the three modules, and land the fourth path file separately.

## Old environment (retired, kept)
The old environment-of-record files stay in place, unchanged, as the retired environment:
  237bac0d51f0980986fb6e8b707bd9a982d69e029a47dc5dda70f9e6b825e863  p0/lead/lean_path_verifier_bind.txt
  bc060dc55ba5456071026d168ba79145bf62aaa171079616f2c8d191e231dd70  p0/lead/lean_path_pool_bind.txt
Old objects are removed later only under the deletion rule.

## After the merge
The lanes' host notes point at the new paths, and W/p0/HOLD is lifted (soundness lead). zk-72's client side is not part
of this cutover.


## Round 11 (unbound path)

The UNBOUND PATH: PENDING entry above is superseded by this completed path repair. The separate environment of record for `AspisDigGuard`, `AspisSemanticPublicFinding`, and `AspisSemanticPublicEquation` is now `W/p0/rebuild-x20/final/lean_path_unbound.txt`, with the byte-identical committed file `env/x20/lean_path_unbound.txt`, SHA-256 `3b092fc908938e232a7e3ec50ce8e67a57eed3de8c1ff8ea47bede0b3f22eb8c`. It is the round-5 unbound path with exactly `round5/unbound/out` replaced by `final/unbound-out`; nothing else changes. This path is only for those historical pre-binding finding records; the ordinary bound verifier/Pool/joint environment remains the three existing path files.

`final/unbound-out` contains 1,634 checked hard links: 1,429 formerly symlinked files plus 205 other files. Each has the same device, inode, size and SHA-256 as its original resolved file. No cross-filesystem target occurred. The original `round5/unbound/out` was left intact, including all its symlinks; no file was moved or deleted. All root ancestors and descendants were checked: zero symlinks on the final path. The unchanged `Cli/.lake/build/lib/lean` entry is absent and contributes no objects.

FIRST-RESOLUTION found exactly one object for each of the three modules, all in the new first root, each matched by object hash and successful receipt to its committed-source hash. No shadowed copy exists. At source revision `2741f9b25b2515460daf4297bc3c8e9a1760645c`, the hashes are:

- `AspisDigGuard`: `eb2440fa860c7168afb3fa04fc69a33737f1bf2bfcd0614d1e8c42622a937369`.
- `AspisSemanticPublicFinding`: `838d1b2c72a6bf2de0d5783d06aac1bc486a54139343b1a10aca9d4413937339`.
- `AspisSemanticPublicEquation`: `8c7926b8d8539c650909970a2f55d4f5154d2080c32f1e2cdec1368ab9757fc4`.

All three were then recompiled from committed bytes on exactly that path, to separate `round11/out` outputs. HOLD was checked absent before each admission; `FV_CAP_G=8 bash W/fv_slot.sh <fresh-attempt> 600` provided admission and sequential scopes with MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Lean 4.36.0-rc2 used `-j1 -M7000 -DElab.async=false`.

| Target | Exit | Wall | Peak RSS KiB | Swap |
|---|---:|---:|---:|---:|
| `AspisDigGuard` | 0 | 0:02.39 | 4384560 | 0 |
| `AspisSemanticPublicFinding` | 0 | 0:01.82 | 3421028 | 0 |
| `AspisSemanticPublicEquation` | 0 | 0:08.02 | 3946704 | 0 |

All 13 `#print axioms` sets equal their source-hash-matched landing records: exactly `propext`, `Classical.choice`, and `Quot.sound`. The original and published objects were verified unchanged after compilation. No theorem, hypothesis, model, Rust, emission, or library was edited. This establishes the separate path's provenance and focused replay, not a new refinement or release-security result.

Complete source statements, hypotheses/limits, per-file inode/hash inventory, first-resolution provenance, exact commands, admission/cap receipts, wall/RSS/swap, stdout and landing comparisons are recorded in REBUILD-X20 round 11 at evidence commit `17f0718aa0d` on `aspis/rebuild-x20-20261116`: `docs/research/future-version/refine/REBUILD-X20.md` and `refine/rebuild-x20/round11/`. No full regression was repeated. This records branch adds one path file and updates only SHA256SUMS and this appended section.

Status: target not yet established.
