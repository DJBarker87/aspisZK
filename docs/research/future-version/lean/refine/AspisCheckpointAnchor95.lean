import AspisCheckpointImage95
import AspisLeafToGlobal58

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix95
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix60
open AspisRefine.PoolHash56 AspisRefine.PoolHash57 AspisRefine.PoolHash58
open AspisRefine.PoolHash59 AspisRefine.PoolHash60
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.incremental_merkle

theorem checkpoint_anchor95
    (mv : PoolV1PairForestMasterV1) (lanes : Array LaneState59 8#usize)
    (G : Digest12) (bump : U8) (plan : PoolV1PairForestCheckpointPlanV1)
    (hp : plan_pool_v1_pair_forest_checkpoint_v1 mv lanes G bump = .ok (.Ok plan))
    (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12)
    (lc : CanonicalWords11 leaf) (fc : CanonicalNodes12 frontier) (ec : CanonicalNodes12 empty)
    (next : Tree12) (append : AppendOneV1)
    (app : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨1#u64,oldRoot,frontier⟩ leaf empty = .ok (.Ok (next,append)))
    (global : Global57 (fun i => (lanes.val[i.val]'(by simp)).tree.root) G)
    (lane : Fin 8) (selected : (lanes.val[lane.val]'(by simp)).tree.root = next.root)
    (nul chg : Digest12) (master deployment destination : Array U8 32#usize) :
    plan.checkpoint.global_root = G ∧
    (WithdrawalValue60 mv.next_checkpoint_sequence G nul chg master deployment destination).anchor_root = G ∧
    next.next_leaf_index = 2#u64 ∧
    ∃ c, aspis_statement.pool_v1.format.pool_v1_tree_parent (frontier.val[0]'(by simp)) leaf = .ok c ∧
      Climb56 empty 1 c next.root ∧ LanePath57 lane.val next.root G := by
  obtain ⟨_, hc, _, _, _, _, _, _, _⟩ := plan_value60 mv lanes G bump plan hp
  have root : plan.checkpoint.global_root = G := by rw [hc]
  exact ⟨root, rfl, leaf_to_global58 oldRoot leaf frontier empty lc fc ec next append app _ G global lane selected⟩

#print axioms checkpoint_anchor95
end AspisRefine.BorrowFix95
end
