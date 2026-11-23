import AspisPoolHashChainCertified3
import AspisPoolHashLaneCounter3
import AspisPoolHashCoherentConsumers3
import AspisWithdrawEntryCounter24
import AspisDepositJointInterface10

/-! Round 46, part 2. The round 23 deposit witness and the round 25 withdrawal witness do not share a lane
image.

The deposit of round 23 appends one leaf to a lane whose `next_leaf_index` is 1 (`load_relative14`:
`inputs.lane.tree.next_leaf_index = 1#u64`, `inputs.append.root_sequence.val = 2`) and writes the 768-byte
image `inputs.next_lane_image` over the whole lane account (`write_account_data_v1 (a 1) 0 768 ..`,
AspisDepositLoadWrite13.lean:18). That image is the output of `prepare_deposit_append_v1` and encodes a
lane tree with `next_leaf_index = 2`. The withdrawal witness of round 25 reads its lane from the lane account
(`load_terminal_inputs_v1`) and its conclusion contains `inputs.lane.tree.next_leaf_index = 1#u64`
(`relative_whole_and_consistent25`); by `loaded_counter24` that index is the counter at bytes [88,96) of the
lane account's data before the withdrawal.

`deposit_next_counter46`: the image prepared by the deposit has counter 2.
`splice_lane46`: the lane account's data after the deposit's lane write is exactly that image.
`shared_lane_conflict46`: if the withdrawal's pre-state lane data is that image, the withdrawal load cannot
return a lane with `next_leaf_index = 1`.

Scope: this compiles a conflict between the two WITNESSES (their chosen input images); it does not say that a
withdrawal after a deposit is impossible. The withdrawal's closed hash targets (`closed_groups25`,
`continuation_values_final22c`) take the lane in its first-append state (`oldIndex : old.tree.next_leaf_index =
1#u64`), so a withdrawal witness over the two-leaf lane needs those targets for index 2. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix46
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.Pool.VaultCons
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix24
attribute [local instance] Classical.propDecidable
attribute [local irreducible] treeImage3

theorem le_zero46 (k : Nat) : littleEndian1 (List.replicate k (0#u8)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, littleEndian1, ih]

theorem lane_counter_two46 (master : Array U8 32#usize) (laneId bump : U8) (tree : Tree12)
    (index : tree.next_leaf_index = 2#u64) :
    littleEndian1 (((laneBytes3 master laneId bump tree).val.drop 88).take 8) = 2 := by
  obtain ⟨_,_,_,_,_,word,_⟩ := tree_parts3 tree
  have raw : ((treeImage3 tree).val.drop 8).take 8 = (core.num.U64.to_le_bytes tree.next_leaf_index).val := by
    simpa only [rangeSlice2,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
      Array.to_slice,Slice.length,Slice.from_val,UScalar.le_equiv,UScalar.ofNatCore_val_eq,
      Array.length_eq,show (8:Nat) ≤ 16 from by decide,show (16:Nat) ≤ 688 from by decide,
      and_self,ite_true,List.slice,Result.ok.injEq,Slice.eq_iff] using word
  have two : (core.num.U64.to_le_bytes (2#u64)).val = 2#u8 :: List.replicate 7 (0#u8) := by
    simp [core.num.U64.to_le_bytes,BitVec.toLEBytes]
    decide
  simp [-List.reduceReplicate,laneBytes3,List.drop_append,raw,index,two,littleEndian1,le_zero46]

/-- The image written by the deposit's `prepare_deposit_append_v1` on a lane of index 1 has counter 2. -/
theorem deposit_next_counter46 (master : Array U8 32#usize) (laneId bump : U8)
    (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12)
    (append : aspis_statement.pool_v1.incremental_merkle.AppendOneV1) (bytes : Array U8 768#usize)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (masterNonzero : master.val ≠ List.replicate 32 (0#u8)) (laneRange : laneId.val < 8)
    (leafCanonical : CanonicalWords11 leaf) (frontierCanonical : CanonicalNodes12 frontier)
    (shape : FrontierShape12 1#u64 frontier empty)
    (prep : pair_forest.prepare_deposit_append_v1
      { bump := bump, master := master, lane_id := laneId, tree := ⟨1#u64,oldRoot,frontier⟩ } laneId leaf =
        .ok (.Ok (append,bytes))) :
    littleEndian1 ((bytes.val.drop 88).take 8) = 2 := by
  obtain ⟨empty0,emptyOk0,emptyCanonical,emptyChain⟩ := fixed_pair_empty_chain3
  have same : empty0 = empty := Result.ok_injective (emptyOk0.symm.trans emptyOk)
  subst same
  obtain ⟨next,append',success,index,leafIndex,sequence,root,rootCanonical,_,_,valid⟩ :=
    append_coherent3 1#u64 oldRoot leaf frontier empty0 (by decide) leafCanonical frontierCanonical
      emptyCanonical shape emptyChain
  have nv : next.next_leaf_index.val = 2 := by rw [index]; rfl
  have encode := lane_encode3 master laneId bump next empty0 masterNonzero laneRange (by omega) valid
  have nextIndex : next.next_leaf_index = 2#u64 := by
    apply UScalar.eq_of_val_eq
    rw [nv]; rfl
  have computed : pair_forest.prepare_deposit_append_v1
      { bump := bump, master := master, lane_id := laneId, tree := ⟨1#u64,oldRoot,frontier⟩ } laneId leaf =
        .ok (.Ok (append',laneBytes3 master laneId bump next)) := by
    unfold pair_forest.prepare_deposit_append_v1
    simp only [emptyOk0,success,encode,bind_ok,core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq]
    change (do
      let r2 ← aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1
        ⟨bump,master,laneId,next⟩ empty0
      let r3 ← core.result.Result.map_err
        pair_forest.prepare_deposit_append_v1.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1ProgramError r2 ()
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | .Continue value => .ok (core.result.Result.Ok (append',value))
      | .Break residual => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (aspis_statement.pool_v1.incremental_merkle.AppendOneV1 × Array U8 768#usize) solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError residual) = _
    simp only [encode,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq]
  have eq := Result.ok_injective (prep.symm.trans computed)
  have pair := core.result.Result.Ok.inj eq
  have bytesEq : bytes = laneBytes3 master laneId bump next := (Prod.mk.inj pair).2
  rw [bytesEq]
  exact lane_counter_two46 master laneId bump next nextIndex

/-- After the deposit's whole-lane write (offset 0, length 768) over a 768-byte lane account, the lane
account holds exactly the written image. -/
theorem splice_lane46 (a : solana_account_info.AccountInfo) (bytes : Array U8 768#usize)
    (before : PhysicalAccountState) (length : (before a.key).copied_data.deref.val.length = 768) :
    (Splice10 a 0#usize 768#usize (Array.to_slice bytes) before a.key).copied_data.deref.val = bytes.val := by
  have fits : ((before a.key).copied_data.deref.val.take (0#usize).val ++ (Array.to_slice bytes).val ++
      (before a.key).copied_data.deref.val.drop (768#usize).val).length ≤ Usize.max := by
    simp [length, Array.to_slice]
    scalar_tac
  unfold Splice10
  simp only [↓reduceIte, dif_pos fits]
  simp [length, Array.to_slice, Slice.from_val, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using length.le

/-- The conflict. `load_terminal_inputs_v1` is the withdrawal's input load of round 25 (its success is the
hypothesis of `loaded_counter24`); `shared` says the withdrawal's pre-state lane data is the image the deposit
prepared for the lane after one append. -/
theorem shared_lane_conflict46 (master : Array U8 32#usize) (laneId bump : U8)
    (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12)
    (append : aspis_statement.pool_v1.incremental_merkle.AppendOneV1) (bytes : Array U8 768#usize)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (masterNonzero : master.val ≠ List.replicate 32 (0#u8)) (laneRange : laneId.val < 8)
    (leafCanonical : CanonicalWords11 leaf) (frontierCanonical : CanonicalNodes12 frontier)
    (shape : FrontierShape12 1#u64 frontier empty)
    (prep : pair_forest.prepare_deposit_append_v1
      { bump := bump, master := master, lane_id := laneId, tree := ⟨1#u64,oldRoot,frontier⟩ } laneId leaf =
        .ok (.Ok (append,bytes)))
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo) (data : Slice U8)
    (inputs : pair_forest.TerminalInputsV1) (cells : PoolCellBytes) (root : Execution21)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : AspisContracts.EntryData cells (Entry18 a) root)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs))
    (indexOne : inputs.lane.tree.next_leaf_index = 1#u64)
    (shared : (root.pre (a 2).key).copied_data.deref.val = bytes.val) : False := by
  have loaded := loaded_counter24 pool a data inputs cells root carried entry success
  have deposit := deposit_next_counter46 master laneId bump oldRoot leaf frontier empty append bytes emptyOk
    masterNonzero laneRange leafCanonical frontierCanonical shape prep
  rw [shared] at loaded
  rw [deposit, indexOne] at loaded
  exact absurd loaded (by decide)

#print axioms lane_counter_two46
#print axioms deposit_next_counter46
#print axioms splice_lane46
#print axioms shared_lane_conflict46
end AspisRefine.BorrowFix46
end
