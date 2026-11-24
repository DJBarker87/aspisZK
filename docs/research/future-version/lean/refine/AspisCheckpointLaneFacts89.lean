import AspisCheckpointDecodersOnTable86

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix89
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_lane_facts89
    (mb : Array U8 32#usize) (b0 b1 b2 b3 b4 b5 b6 b7 : U8)
    (t0 t1 t2 t3 t4 t5 t6 t7 : Tree12)
    (lanes : Array PoolV1PairForestLaneStateV1 8#usize) (roots : Array Digest12 8#usize)
    (h : lanes.val = [⟨b0,mb,0#u8,t0⟩,⟨b1,mb,1#u8,t1⟩,⟨b2,mb,2#u8,t2⟩,⟨b3,mb,3#u8,t3⟩,⟨b4,mb,4#u8,t4⟩,⟨b5,mb,5#u8,t5⟩,⟨b6,mb,6#u8,t6⟩,⟨b7,mb,7#u8,t7⟩])
    (hr : roots.val = lanes.val.map (fun x => x.tree.root))
    (bound0 : t0.next_leaf_index.val ≤ 1048576) (canonical0 : CanonicalWords11 t0.root)
    (bound1 : t1.next_leaf_index.val ≤ 1048576) (canonical1 : CanonicalWords11 t1.root)
    (bound2 : t2.next_leaf_index.val ≤ 1048576) (canonical2 : CanonicalWords11 t2.root)
    (bound3 : t3.next_leaf_index.val ≤ 1048576) (canonical3 : CanonicalWords11 t3.root)
    (bound4 : t4.next_leaf_index.val ≤ 1048576) (canonical4 : CanonicalWords11 t4.root)
    (bound5 : t5.next_leaf_index.val ≤ 1048576) (canonical5 : CanonicalWords11 t5.root)
    (bound6 : t6.next_leaf_index.val ≤ 1048576) (canonical6 : CanonicalWords11 t6.root)
    (bound7 : t7.next_leaf_index.val ≤ 1048576) (canonical7 : CanonicalWords11 t7.root)
    : (∀ i : Fin 8, (lanes.val[i.val]'(by simp)).master = mb) ∧
      (∀ i : Fin 8, core.convert.num.FromUsizeU8.from (lanes.val[i.val]'(by simp)).lane_id = UScalar.ofNat i.val (by scalar_tac)) ∧
      (∀ i : Fin 8, (lanes.val[i.val]'(by simp)).tree.next_leaf_index ≤ 1048576#u64) ∧
      CanonicalNodes12 roots := by
  constructor
  · intro i; fin_cases i <;> simp [h]
  constructor
  · intro i; fin_cases i <;> simp [h, core.convert.num.FromUsizeU8.from] <;> apply UScalar.eq_of_val_eq <;> simp only [UScalar.ofNat, UScalar.ofNatCore, UScalar.val, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat, BitVec.ofNat, Fin.val_mk, Fin.Internal.ofNat] <;> exact Nat.mod_eq_of_lt (UScalar.bound_suffices .Usize _ (by decide))
  constructor
  · intro i; fin_cases i <;> simp [h] <;> scalar_tac
  · unfold CanonicalNodes12
    rw [hr, h]
    simpa using (show ∀ x ∈ [t0.root,t1.root,t2.root,t3.root,t4.root,t5.root,t6.root,t7.root], CanonicalWords11 x by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)

#print axioms checkpoint_lane_facts89
end AspisRefine.BorrowFix89
end
