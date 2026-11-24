# BORROW-FIX round 71 — checkpoint continuation factoring

Status: target not yet established. Item 31 remains suspended. This is a partial result within item 1; no checkpoint execution or composed withdrawal witness is established. Owner item 32 adopts row R; item 33 adopts the `each_ref` and `map` rows. Neither is used by this helper.

## Established

[checkpoint_continue71](../lean/refine/AspisCheckpointContinue71.lean:10) proves the following equality:

```lean
theorem checkpoint_continue71 {T : Type}
    (pool master : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (i : Usize) (laneId : U8) (v : alloc.vec.Vec PoolV1PairForestLaneStateV1)
    (k : alloc.vec.Vec PoolV1PairForestLaneStateV1 → Result (core.result.Result T solana_program_error.ProgramError)) :
    (do
      let r ← branch70 pool master accounts i laneId v
      match r with
      | .Ok out => k out
      | .Err err => .ok (.Err err)) =
    (do
      let ai ← Slice.index_usize accounts i
      let r ← pair_forest.decode_lane_account_from_program_invariant_v1 pool master laneId ai false
      match r with
      | .Ok state => do
        let out ← alloc.vec.Vec.push v state
        k out
      | .Err err => .ok (.Err err))
```

This is a local source-helper theorem. It factors the round-70 `branch70` computation followed by an arbitrary continuation into its expanded read, decode, match and push form. It uses bind associativity and case analysis, without unfolding the lane decoder. It has no hypotheses: the type, account values, lane identifier, vector and continuation are arbitrary parameters. It does not establish that any read, decode, push or continuation succeeds, and it is not yet an equality for the full emitted decoder.

The printed logical axioms are `propext`, `Classical.choice` and `Quot.sound`. The emitted constants in the closure are `Pubkey`, `create_program_address`, `find_program_address`, `new_from_array`, `to_bytes`, `Pubkey.eq` and `Pubkey.as_ref` (SdkTypeModels); `Rc`, `Ref`, `RefCell`, `try_borrow_data` and `Ref.deref` (S2TrustedSdkBorrow); slice-array `ne` (CoreArraySliceOps); and `unwrap_or_default` and `is_ok_and` (CoreOptionResultCombinators). The complete output is in the [receipt](BORROW-FIX-ROUND71-20261118-evidence/COMPILES.json).

## Item 31 scope

No item-31 witness is established. `joint_load64` is a V1 load-stage theorem that retains a successful checkpoint-run hypothesis and its observation premises. This round establishes no common account table, deposit-lane image link, or new claim about lane, index, amounts, or later-stage observations.

## Stopping point

Stopped in item 1 after the continuation factoring lemma. It has not been applied to the eight expanded branches of `decode_checkpoint_lanes_box_v1`; indexed reads and compatible lane observations remain to be supplied. The join with `checkpoint_box66` and `checkpoint_roots65`, a source-shaped successful checkpoint run, item 2's withdrawal composition, and item 3's site derivations and `history65` remain open. The boxed conversion retains its allocator-success observation. No counterexample is claimed. The next step is to rewrite each of the eight emitted branches using this factoring equality and `checkpoint_branch70`, preserving the resulting vector elements in order, then join the boxed conversion.

X21 pin `25693841f3e`; [ordered search path](BORROW-FIX-ROUND71-20261118-evidence/LEAN-PATH.txt) and [compile receipts](BORROW-FIX-ROUND71-20261118-evidence/COMPILES.json). The final source-matching attempt exits 0. Four earlier attempts failed elaboration; each subsequent attempt changed the source. Each used an individual eight-GiB capped scope with zero swap. The round-70 branch and its dependencies were reused. No background job remains.

landing check exits 0.

Status: target not yet established.
