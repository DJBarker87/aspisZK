# BORROW-FIX round 67 — checkpoint lane account boundary

Status: target not yet established. This is a partial result in item 1. The source-shaped checkpoint run and item-31 witness are not established. Owner item 31 remains suspended. Owner item 32 adopts row R, and item 33 adopts `each_ref` and `map`; neither is used in this local result.

## Established

[checkpoint_lane_boundary67](../lean/refine/AspisCheckpointLane67.lean:14) is a local emitted-source helper. Its complete statement is:

```lean
theorem checkpoint_lane_boundary67 (fixed : Fixed10)
    (pool master : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (masterBytes : Array U8 32#usize) (laneId bump : U8) (tree : Tree12) (empty : EmptyRoots12)
    (nonzero : NonzeroBytes18 masterBytes) (laneRange : laneId.val < 8)
    (indexPositive : 0 < tree.next_leaf_index.val) (indexRange : tree.next_leaf_index.val ≤ 1048576)
    (canonical : CanonicalWords11 tree.root) (nodes : CanonicalNodes12 tree.frontier)
    (shape : FrontierShape12 tree.next_leaf_index tree.frontier empty)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (owner : info.owner = pool) (writable : info.is_writable = false)
    (signer : info.is_signer = false) (executable : info.executable = false)
    (guard : Guard14) (release : Release14)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard =
      .ok (Array.to_slice (laneBytes3 masterBytes laneId bump tree)))
    (keyBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (pda : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes laneId bump) pool = .ok (.Ok info.key)) :
    pair_forest.decode_lane_account_from_program_invariant_v1 pool master laneId info false =
      .ok (.Ok ⟨bump,masterBytes,laneId,tree⟩)
```

For any lane identifier below eight and a positive bounded index, the actual checkpoint lane-account decoder succeeds on the specified symbolic lane image and returns that lane with its actual tree. It uses the proved invariant frontier theorem and the existing lane image decoder, without computing a root. The `fixed` hypothesis is the adopted round-10 row package. `nonzero`, `laneRange`, `indexPositive`, `indexRange`, `canonical`, `nodes`, `shape`, and `emptyOk` describe the valid encoded lane and its tree; positive index is a scope restriction of the reused image theorem. `owner`, `writable`, `signer`, and `executable` are account metadata preconditions; in particular this emitted path requires the account to be read-only. `borrow`, `read`, `keyBytes`, and `pda` are the named SDK observations for the same account and image. `pool`, `master`, `info`, `masterBytes`, `laneId`, `bump`, `tree`, `empty`, `guard`, and `release` are parameters. This is not a proof of eight jointly consistent observations, a checkpoint run, a source-to-model refinement, or a security theorem.

The printed externals and their rows are: `Pubkey` and its create/find/new/to_bytes/eq/as_ref functions under SdkTypeModels; `AccountInfo.try_borrow_data`, `Ref.deref`, `Ref`, `RefCell` and `Rc` under S2TrustedSdkBorrow; slice-array equality and inequality under CoreArraySliceOps; option/result combinators under CoreOptionResultCombinators; `Slice.chunks`, `Chunks`, and `Chunks.next` under CoreSliceIteratorModel; `AccountMeta.new` and `new_readonly` under SdkInstructionBuilders. Full printed names are in the [receipts](BORROW-FIX-ROUND67-20261118-evidence/COMPILES.json). Standard logical axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Item 31 scope

No item-31 witness is established. The existing withdrawal tower is V1, and `joint_load64` remains conditional on a successful checkpoint run and its listed observations. This round proves no common-table composition, no deposit-lane image link, and no new scope for lane, index, amounts or later-stage observations.

## Stopping point

Stopped within item 1: the individual positive-index lane boundary compiles, but the vector-push composition and eight-lane decoder are not proved. The checkpoint run, later withdrawal composition, item-32 derivations and `history65` remain open. The allocator-success observation for `into_boxed_slice` remains necessary. No counterexample is claimed. Next, prove the eight pushes symbolically and combine them with eight instances of the lane boundary, the adopted boxed conversion and consistent SDK observations; handle zero-index lanes separately if the chosen run needs them.

X21 pin `25693841f3e`; the [ordered path](BORROW-FIX-ROUND67-20261118-evidence/LEAN-PATH.txt) and [receipts](BORROW-FIX-ROUND67-20261118-evidence/COMPILES.json) record source digests, revision and resources. Each attempt used an eight-GiB scope with zero swap, one at a time. The first two lane attempts encountered missing reference objects; reference links were added before each retry. The third exposed the read-only metadata condition; the source was changed before the fourth, which exits 0. Six distinct vector proof attempts failed elaboration after successive source changes; no vector source is claimed. No unchanged compile was repeated without an environment change. No background job remains.

landing check exits 0.

Status: target not yet established.
