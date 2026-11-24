# BORROW-FIX round 70 — one checkpoint decoder branch

Status: target not yet established. Item 31 remains suspended. This is a partial result in item 1, not a successful checkpoint run or a source-to-model refinement. Owner item 32 adopts row R and item 33 adopts the `each_ref` and `map` rows; neither is invoked in this local helper.

## Established

[checkpoint_branch70](../lean/refine/AspisCheckpointBranch70.lean:24) proves a read, a lane decode and a vector push for a single branch-shaped computation `branch70`. The full statement is:

```lean
theorem checkpoint_branch70 (fixed : Fixed10)
    (pool master : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (i : Usize) (info : solana_account_info.AccountInfo)
    (v : alloc.vec.Vec PoolV1PairForestLaneStateV1)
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
      (LaneSeeds13 masterBytes laneId bump) pool = .ok (.Ok info.key))
    (get : Slice.index_usize accounts i = .ok info) (bound : v.val.length < Usize.max) :
    branch70 pool master accounts i laneId v ⦃ fun r =>
      ∃ out, r = .Ok out ∧ out.val = v.val ++ [⟨bump,masterBytes,laneId,tree⟩] ∧
        out.val.length = v.val.length + 1 ⦄
```

The source definition `branch70` reproduces one read/decode/match/push fragment, returning the updated vector. It is a local source-helper computation, not the entire emitted eight-branch decoder. The result uses `checkpoint_lane_boundary67` without unfolding the decode and `checkpoint_push68`. The account index `i` and lane identifier `laneId` are independently quantified; the eight emitted sites instantiate them with the same numerical index. The push retains the incoming prefix and adds the decoded state, with length increased by one. The proposition `get` is the successful indexed read for the supplied slice and account; its derivation from the actual eight-account slice remains to be joined.

The parameters `pool`, `master`, `accounts`, `i`, `info`, `v`, `masterBytes`, `laneId`, `bump`, `tree`, `empty`, `guard` and `release` select the branch data. `fixed` is the adopted round-10 row package. `nonzero`, `laneRange`, `indexPositive`, `indexRange`, `canonical`, `nodes`, `shape` and `emptyOk` are the valid-image and tree conditions required by round 67; in particular this result covers positive tree indices. `owner`, `writable`, `signer` and `executable` are source account metadata preconditions. `borrow`, `read`, `keyBytes` and `pda` are the named SDK observations used at that lane boundary. `get` is the indexed account read equation, and `bound` is the vector capacity bound for the modeled push. These are not shown jointly satisfiable for eight lanes here.

The printed external constants are inherited from the round-67 lane boundary. `Pubkey` and its create/find/new/to_bytes/eq/as_ref operations are in SdkTypeModels; `AccountInfo.try_borrow_data`, `Ref.deref`, `Ref`, `RefCell` and `Rc` are in S2TrustedSdkBorrow; slice-array equality and inequality are in CoreArraySliceOps; option/result operations are in CoreOptionResultCombinators; `Slice.chunks`, `Chunks` and `Chunks.next` are in CoreSliceIteratorModel; `AccountMeta.new` and `new_readonly` are in SdkInstructionBuilders. The complete output is in the receipt. The logical axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Item 31 scope

No item-31 witness is established. The existing `joint_load64` is V1 and retains a successful checkpoint-run hypothesis and its observation premises. This round establishes neither a common account table nor a link from a deposit lane image to the withdrawal decoder, and makes no new claim about the lane, index, amounts, or observations of later stages.

## Stopping point

Stopped in item 1 after the single branch helper. It has not been rewritten into the eight expanded branches, joined to `checkpoint_box66` and `checkpoint_roots65`, or used to construct a source-shaped successful checkpoint run. The boxed conversion still needs its allocator-success observation. The source-shaped writer, reader and account observations have not been shown jointly satisfiable. Item 2's composed withdrawal witness and item 3's item-32 site derivations and `history65` were not reached. No counterexample is claimed. The next step is to connect this branch helper to the eight actual continuation branches, establish indexed reads and compatible observations for one account table, and then finish the boxed conversion and checkpoint run.

X21 pin `25693841f3e`; [ordered search path](BORROW-FIX-ROUND70-20261118-evidence/LEAN-PATH.txt) and [compile receipts](BORROW-FIX-ROUND70-20261118-evidence/COMPILES.json). Both attempts used individual eight-GiB capped scopes with zero swap. Attempt 01 failed on proof tactic syntax; the source changed before attempt 02, which exits 0. Round 67's lane boundary and round 68's push lemma were reused. No background job remains.

landing check exits 0.

Status: target not yet established.
