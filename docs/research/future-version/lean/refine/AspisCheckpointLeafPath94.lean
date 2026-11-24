import AspisCheckpointSelectedLane94
import AspisLeafToGlobal58

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix94
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash59
open AspisRefine.PoolHash56 AspisRefine.PoolHash57 AspisRefine.PoolHash58
open aspis_statement.pool_v1.incremental_merkle

theorem checkpoint_leaf_path94
    (master : Array U8 32#usize) (b : Fin 8 → U8) (t : Fin 8 → Tree12)
    (lanes : Array LaneState59 8#usize)
    (decoded : lanes.val = [⟨b 0,master,0#u8,t 0⟩,⟨b 1,master,1#u8,t 1⟩,
      ⟨b 2,master,2#u8,t 2⟩,⟨b 3,master,3#u8,t 3⟩,
      ⟨b 4,master,4#u8,t 4⟩,⟨b 5,master,5#u8,t 5⟩,
      ⟨b 6,master,6#u8,t 6⟩,⟨b 7,master,7#u8,t 7⟩])
    (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12)
    (lc : CanonicalWords11 leaf) (fc : CanonicalNodes12 frontier) (ec : CanonicalNodes12 empty)
    (lane : Fin 8) (append : AppendOneV1)
    (app : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨1#u64,oldRoot,frontier⟩ leaf empty = .ok (.Ok (t lane,append)))
    (G : Digest12) (hG : Global57 (fun i => (lanes.val[i.val]'(by simp)).tree.root) G) :
    (t lane).next_leaf_index = 2#u64 ∧
    ∃ c, aspis_statement.pool_v1.format.pool_v1_tree_parent (frontier.val[0]'(by simp)) leaf = .ok c ∧
      Climb56 empty 1 c (t lane).root ∧ LanePath57 lane.val (t lane).root G := by
  exact leaf_to_global58 oldRoot leaf frontier empty lc fc ec (t lane) append app _ G hG lane
    (checkpoint_selected_lane94 master b t lanes decoded lane)

#print axioms checkpoint_leaf_path94
end AspisRefine.BorrowFix94
end
