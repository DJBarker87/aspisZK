# Round 61: checkpoint master validation and checkpoint binding checks

Status: target not yet established. The requested joint witness is not established. This is a partial result within item (1); items (2)–(4) were not reached. Owner item 31 remains suspended. Owner items 32 and 33 have not been used to construct a run.

[Compile receipts](BORROW-FIX-ROUND61-20261118-evidence/COMPILES.json); [ordered search path](BORROW-FIX-ROUND61-20261118-evidence/LEAN-PATH.txt). The source base is `e80e203c50f37b6a09073cd109c59f8e80388fb4`; the new sources are identified by hash in the receipts. X21 pin `25693841f3e`; the lane overlay precedes the read-only overlays. Each attempt used an eight-GiB scope with zero swap. The two final source-matching compiles exit 0. Three earlier edits of the master validation proof and two of the binding proof failed elaboration before their respective successful compiles. No unchanged compile was repeated.

## Established

`checkpoint_master_valid61`, `lean/refine/AspisCheckpointMasterValid61.lean:12`, is a local emitted-source helper. Its full statement is:

```lean
theorem checkpoint_master_valid61
    (pool mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8) (nx : U64) (last : Array U64 8#usize)
    (nonzero : ∀ bytes ∈ [pool,mint,token,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (nxNZ : nx ≠ 0#u64) (bounded : ∀ n ∈ last.val, n.val ≤ 1048576) :
    validate_master (MasterValue60 pool mint token deployment registry authority binding asset bump nx last) = .ok (.Ok ())
```

The nonzero bindings, nonzero next sequence and lane sequence bounds are the checks on this checkpointed master. The proof uses the existing symbolic lane-sequence scan. It does not prove encoding or decoding, nor remove `MasterCodecGoal60`.

`checkpoint_encode_bindings61`, `lean/refine/AspisCheckpointEncodeValidity61.lean:11`, is a local emitted-source helper. Its full statement is:

```lean
theorem checkpoint_encode_bindings61 (c : Checkpoint18) (image : Array U8 192#usize)
    (h : encode_pool_v1_pair_forest_checkpoint_v1 c = .ok (.Ok image)) :
    NonzeroBytes18 c.master ∧ NonzeroBytes18 c.deployment_domain
```

The sole hypothesis is successful execution of the emitted encoder. The result covers only the checkpoint's master and deployment bindings; it does not derive canonicality of its root or the other identity and policy bindings used by `joint_load60`. Neither theorem is a source-to-model refinement or a composed withdrawal theorem. Both print only `propext`, `Classical.choice`, and `Quot.sound`.

## Remaining

The existing master codec writes and reads an all-zero sequence suffix. The checkpointed codec needs symbolic arbitrary-sequence write and read loop lemmas, the next-sequence header, and their composition with the existing identity and policy codecs. Derive the remaining validity consequences from successful encoders, then construct the source-shaped checkpoint run and compose it with the withdrawal stages over one account table. The lane decode must return the deposit lane image. Only then can item 31's scope be stated as a proved witness. The derivation of `AtSuccessfulSites26` and `AtSitesCk59` from item 32 and logged calls, and `history61`, remain open. No counterexample to the requested statement was established.

landing check exits 0.

Status: target not yet established.
