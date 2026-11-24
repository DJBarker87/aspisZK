# Round 62: necessary encoder checks

Status: target not yet established. This is a partial result within item 1. The checkpointed master codec remains open; items 2–4 were not reached. Owner item 31 remains suspended. Owner items 32 and 33 have not been used to construct a checkpoint run.

[Compile receipts](BORROW-FIX-ROUND62-20261118-evidence/COMPILES.json); [ordered search path](BORROW-FIX-ROUND62-20261118-evidence/LEAN-PATH.txt). The base revision is `4370381082d`; X21 pin `25693841f3e`. The lane overlay precedes the read-only overlays. Every attempt ran in an eight-GiB scope with zero swap. The final source-matching compile exits 0. Three earlier attempts failed elaboration; another successful attempt preceded a source change. No unchanged compile was repeated.

## Established

All three statements are local emitted-source helpers in `lean/refine/AspisCheckpointEncodeChecks62.lean`. They are neither a source-to-model refinement nor a composed withdrawal theorem. The only hypothesis in each is success of the named emitted encoder, with its output image.

`master_encode_valid62` (line 14):

```lean
theorem master_encode_valid62 (m : PoolV1PairForestMasterV1) (image : Array U8 384#usize)
    (h : encode_pool_v1_pair_forest_master_v1 m = .ok (.Ok image)) :
    validate_master m = .ok (.Ok ())
```

This exposes the validation step of a successful master encode. It does not prove that encoding succeeds or that decoding returns its input.

`checkpoint_encode_root_check62` (line 23):

```lean
theorem checkpoint_encode_root_check62 (c : Checkpoint18) (image : Array U8 192#usize)
    (h : encode_pool_v1_pair_forest_checkpoint_v1 c = .ok (.Ok image)) :
    digest_is_canonical c.global_root = .ok true
```

This exposes the emitted root check. It does not yet derive `CanonicalWords11 c.global_root` from that check.

`master_encode_identity62` (line 35):

```lean
theorem master_encode_identity62 (m : PoolV1PairForestMasterV1) (image : Array U8 384#usize)
    (h : encode_pool_v1_pair_forest_master_v1 m = .ok (.Ok image)) :
    NonzeroBytes18 m.identity.pool ∧ NonzeroBytes18 m.identity.asset_mint ∧
    NonzeroBytes18 m.identity.token_program ∧ NonzeroBytes18 m.identity.deployment_domain
```

This derives the four identity binding checks from master encoder success. It does not derive the verifier policy binding checks. The three final theorem axiom outputs contain only `propext`, `Classical.choice`, and `Quot.sound`.

## Remaining

The arbitrary-sequence writer and reader invariants and their composition with the header and component codecs remain open, so `MasterCodecGoal60` remains a premise. The root check still needs its converse scan lemma, and policy nonzero facts remain to be extracted. Then construct a source-shaped checkpoint run and compose the withdrawal on one account table with the lane decode tied to the deposit image. The derivation of `AtSuccessfulSites26` and `AtSitesCk59` from item 32 and logged calls, and `history61`, remain open. No counterexample to the requested codec was established.

landing check exits 0.
