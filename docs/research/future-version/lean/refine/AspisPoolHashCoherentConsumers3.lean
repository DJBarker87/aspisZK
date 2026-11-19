import AspisPoolHashPrepareBridge3
import AspisPoolHashTableConstruction3

/-! Corrected lane encoding and prepare consume the explicit empty-chain
fact. The exact prepare result below adds no external row. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash2

def LaneEncodingCoherentGoal3 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (master : Array U8 32#usize) (laneId bump : U8)
    (n : U64) (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12),
    master.val ≠ List.replicate 32 (0#u8) → laneId.val < 8 → n.val < 2^20 →
    CanonicalWords11 leaf → CanonicalNodes12 frontier → CanonicalNodes12 empty →
    FrontierShape12 n frontier empty → EmptyChain3 empty →
    ∃ (next : Tree12) (append : aspis_statement.pool_v1.incremental_merkle.AppendOneV1)
      (bytes : Array U8 768#usize),
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
        ⟨n,oldRoot,frontier⟩ leaf empty = .ok (.Ok (next,append)) ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1
        { bump := bump, master := master, lane_id := laneId, tree := next } empty = .ok (.Ok bytes) ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
        (Array.to_slice bytes) empty = .ok (.Ok { bump := bump, master := master, lane_id := laneId, tree := next })


def PairEmptyChainGoal3 : Prop := ∃ empty : EmptyRoots12,
  empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty ∧ CanonicalNodes12 empty ∧ EmptyChain3 empty

theorem lane_encoding_coherent3 : LaneEncodingCoherentGoal3 := by
  intro row master laneId bump n oldRoot leaf frontier empty masterNonzero laneRange bound
    leafCanonical frontierCanonical emptyCanonical shape emptyChain
  obtain ⟨next,append,success,index,_,_,_,rootCanonical,nextCanonical,_,valid⟩ :=
    append_coherent3 n oldRoot leaf frontier empty bound leafCanonical frontierCanonical emptyCanonical shape emptyChain
  refine ⟨next,append,laneBytes3 master laneId bump next,success,?_,?_⟩
  · exact lane_encode3 master laneId bump next empty masterNonzero laneRange (by omega) valid
  · exact lane_decode3 row master laneId bump next empty masterNonzero laneRange (by omega)
      rootCanonical nextCanonical valid

theorem prepare_append_of_coherent_table3 (tableTarget : PairEmptyChainGoal3) : PrepareAppendGoal12 := by
  intro master laneId bump n oldRoot leaf frontier masterNonzero laneRange bound leafCanonical frontierCanonical
  obtain ⟨empty,emptySuccess,emptyCanonical,emptyChain⟩ := tableTarget
  refine ⟨empty,emptySuccess,?_⟩
  intro shape
  obtain ⟨next,append,success,index,leafIndex,sequence,root,rootCanonical,_,_,valid⟩ :=
    append_coherent3 n oldRoot leaf frontier empty bound leafCanonical frontierCanonical emptyCanonical shape emptyChain
  have encode := lane_encode3 master laneId bump next empty masterNonzero laneRange (by omega) valid
  refine ⟨append,laneBytes3 master laneId bump next,?_,leafIndex,?_,?_⟩
  · unfold pair_forest.prepare_deposit_append_v1
    simp only [emptySuccess,success,encode,bind_ok,core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq]
    change (do
      let r2 ← aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1
        ⟨bump,master,laneId,next⟩ empty
      let r3 ← core.result.Result.map_err
        pair_forest.prepare_deposit_append_v1.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1ProgramError r2 ()
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | .Continue value => .ok (core.result.Result.Ok (append,value))
      | .Break residual => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (aspis_statement.pool_v1.incremental_merkle.AppendOneV1 × Array U8 768#usize) solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError residual) = _
    simp only [encode,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq]
  · simpa only [sequence] using index
  · simpa only [root] using rootCanonical


#print axioms LaneEncodingCoherentGoal3
#print axioms PairEmptyChainGoal3
#print axioms lane_encoding_coherent3
#print axioms prepare_append_of_coherent_table3
end AspisRefine.PoolHash3
end
