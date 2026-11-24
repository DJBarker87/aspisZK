import AspisCheckpointDecodersOnTable86
import AspisCheckpointPlanningJoin86

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix88
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash59
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_lane_facts88
    (master : Array U8 32#usize)
    (bump0 : U8) (tree0 : Tree12) (bump1 : U8) (tree1 : Tree12) (bump2 : U8) (tree2 : Tree12) (bump3 : U8) (tree3 : Tree12) (bump4 : U8) (tree4 : Tree12) (bump5 : U8) (tree5 : Tree12) (bump6 : U8) (tree6 : Tree12) (bump7 : U8) (tree7 : Tree12)
    (range0 : tree0.next_leaf_index.val ≤ 1048576) (range1 : tree1.next_leaf_index.val ≤ 1048576) (range2 : tree2.next_leaf_index.val ≤ 1048576) (range3 : tree3.next_leaf_index.val ≤ 1048576) (range4 : tree4.next_leaf_index.val ≤ 1048576) (range5 : tree5.next_leaf_index.val ≤ 1048576) (range6 : tree6.next_leaf_index.val ≤ 1048576) (range7 : tree7.next_leaf_index.val ≤ 1048576)
    (canonical0 : CanonicalWords11 tree0.root) (canonical1 : CanonicalWords11 tree1.root) (canonical2 : CanonicalWords11 tree2.root) (canonical3 : CanonicalWords11 tree3.root) (canonical4 : CanonicalWords11 tree4.root) (canonical5 : CanonicalWords11 tree5.root) (canonical6 : CanonicalWords11 tree6.root) (canonical7 : CanonicalWords11 tree7.root)
    (lanes : Array LaneState59 8#usize) (roots : Array Digest12 8#usize)
    (hl : lanes.val = [⟨bump0,master,0#u8,tree0⟩, ⟨bump1,master,1#u8,tree1⟩, ⟨bump2,master,2#u8,tree2⟩, ⟨bump3,master,3#u8,tree3⟩, ⟨bump4,master,4#u8,tree4⟩, ⟨bump5,master,5#u8,tree5⟩, ⟨bump6,master,6#u8,tree6⟩, ⟨bump7,master,7#u8,tree7⟩])
    (hr : roots.val = lanes.val.map (fun x => x.tree.root)) :
    CanonicalNodes12 roots ∧
    (∀ i : Fin 8, (lanes.val[i.val]'(by simp)).master = master) ∧
    (∀ i : Fin 8, core.convert.num.FromUsizeU8.from (lanes.val[i.val]'(by simp)).lane_id = UScalar.ofNat i.val (by scalar_tac)) ∧
    (∀ i : Fin 8, (lanes.val[i.val]'(by simp)).tree.next_leaf_index ≤ 1048576#u64) := by
  constructor
  · intro node hn
    rw [hr, hl] at hn
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h | h | h | h | h | h <;> subst node <;> assumption
  constructor
  · intro i
    fin_cases i <;> simp [hl]
  constructor
  · intro i
    fin_cases i <;> simp [hl, core.convert.num.FromUsizeU8.from] <;> apply UScalar.eq_of_val_eq <;> simp only [UScalar.ofNat, UScalar.val, BitVec.toNat_ofNat] <;> scalar_tac
  · intro i
    fin_cases i <;> simp [hl] <;> scalar_tac

#print axioms checkpoint_lane_facts88
end AspisRefine.BorrowFix88
end
