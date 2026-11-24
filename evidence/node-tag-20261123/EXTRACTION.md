Tool record, nothing proved. Node tag extraction: STOPPED, strict declaration comparison failed.

Source c88da9f6fbd on 881b95545d0; recipe PIN3 union with wallet-binding union-a3 baseline.
The staged source is union-a3's tree with exactly dense.rs, host_commitment.rs, and multiproof.rs replaced.
PIN3 overlay was copied and precedes publication_binding; retained roots plus publication_binding::prove_payment_for_publication_os, no additional roots. Roots SHA256 c615ef3459d51d6ccb69d9a5ef28a6c516308e128d87b45e8b1d02f390491603.
Charon 454586e9 (binary SHA256 57aa2359bb3e9a84480f7e4802dcdc700ef05709de30ec0eb97581b3f9c5f851); Aeneas 0d21a9ec (binary SHA256 230ee9f0c4902ea3415a01960f6887e2d4c71bc82e8b4e78dfac398da657df91).
Both used the PIN3 admission runner and separate systemd scopes on BUILD_HOST; exact commands and resource receipts with placeholders: extraction/receipts.txt. Outputs: OFFLOADS/node-tag-20261123/union/.

| Job | Exit | Wall | Peak cgroup | Swap peak | High / max / swap max |
|---|---:|---:|---:|---:|---|
| NODE-C: Charon + fresh dependency compilation | 0 | 2:16.10 | 1,292,152,832 B | 0 | 3G / 4G / 0 |
| NODE-A: Aeneas union translation | 0 | 3:59.40 | 3,186,388,992 B | 0 | 5G / 6G / 0 |

Charon LLBC SHA256 811a37da8d88e0b670170899561d3dedea5b06cb6c825ea2c74d891ffc5ae02e; has_errors=false; lock unchanged. Aeneas exited 0, with four warning blocks identical to union-a3 and no reported new translation error; volatile_store remains in the approved opaque list.

Comparison: `python3 OFFLOADS/node-tag-20261123/tools/declaration_compare.py OFFLOADS/wallet-bind-20261123/union-a3/raw/ProverAspis OFFLOADS/wallet-bind-20261123/src-roots-a3/ OFFLOADS/node-tag-20261123/union/raw/ProverAspis OFFLOADS/node-tag-20261123/src-roots/ compare.json added.txt` exited 1. Comparator SHA256 1b64819d3f1abb7f2c9b8f736a131c6cc5eceb2728b8ba4236336d9b367d451c; self control exit 0 / zero changes, one-edit control exit 1 / one change. Control JSONs and full comparison: extraction/.
Types: 4 changed, 0 removed; Funs: 50 changed, 0 removed, one genuinely added constant; external templates unchanged. Common order and preambles preserved. Full 54-name list and classification: extraction/changed-declarations.txt.
Ignoring Source lines only, four Funs declarations differ: multiproof::binary_parent and multiproof::merged_level (body, loop and loop body). The other 50, including unrelated types and helpers, differ only in Source lines. These are still changed under the required comparison; the gate fails and Lean compilation was not started. No #print axioms run.

Emitted `union/raw/ProverAspis/Funs.lean` lines 57841, 57851–57864:
```lean
@[global_simps, irreducible] def multiproof.BINARY_NODE_SEP : Std.U8 := 255#u8
def multiproof.binary_parent
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  (hash : H) (left : Array Std.U8 32#usize) (right : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice (Array.make 1#usize [ multiproof.BINARY_NODE_TAG ]))
  let s1 ← lift (Array.to_slice left)
  let s2 ←
    lift (Array.to_slice (Array.make 1#usize [ multiproof.BINARY_NODE_SEP ]))
  let s3 ← lift (Array.to_slice right)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  aspis_coredigestDigest32Inst.digest hash s4
```
`BINARY_NODE_TAG` is 18#u8 at line 57846. This is the four-part input 0x12 || left || 0xFF || right.

SHA256 of emitted modules under `union/raw/ProverAspis/`:
- Types.lean: f19faea397f9c62eb640394152a53a0d6a267940a70a460fef6ba602bc438cdb
- Funs.lean: 1b83828b21773166d165e871e3a5e008df5e8b44c93fd74c4f492aa038cab75c
- TypesExternal_Template.lean: a92a39d809a3c2ea6900c7ef9c926f2ac34dc30dabbfb3fd1d5d7dbcf125dd58
- FunsExternal_Template.lean: ac68a6c80b32473c9daf9d9a7a43f2ae9fe047bc2e1798d7787a3ac747d978ff
