import AspisSemanticAbsorptionKernel
import AspisM31InverseRefine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Both occupancy addresses are exact on every supported machine width. -/
theorem occupancy_offsets (s : Usize) (hs : s.val<8) :
    (Usize.wrapping_add 2#usize s).val=2+s.val ∧
    (Usize.wrapping_add 3#usize s).val=3+s.val := by
  have hw : 16 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 16 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  constructor <;> rw [Usize.wrapping_add_val_eq]
  · simp only [show (2#usize).val=2 from by scalar_tac]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [show (3#usize).val=3 from by scalar_tac]
    exact Nat.mod_eq_of_lt (by omega)

/-- A single actual occupancy update, including all address and no-wrap facts. -/
theorem occupancy_loop_step (opened : Array aspis_core.field.QM31 16#usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (x : aspis_core.field.QM31)
    (a : Array aspis_core.field.QM31 12#usize) (s e : Usize)
    (hp : PreparedInv p x) (hc : ∀ j, CanonQM31 (arrayAt opened j))
    (ca : ∀ j, CanonQM31 (arrayAt a j)) (hs : s.val<e.val) (he : e.val≤8) :
    ∃ t b, t.val=s.val+1 ∧
      occupancy_lanes_factored_loop.body opened p {start:=s,«end»:=e} a =
        .ok (.cont ({start:=t,«end»:=e},b)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=3+s.val then
        absQM31 x * absQM31 (arrayAt opened ⟨j.val-1,by have := j.isLt; scalar_tac⟩)
        else absQM31 (arrayAt a j)) := by
  obtain ⟨t,et,ht⟩ := usize_range_next_lt s e hs
  have h2 := (occupancy_offsets s (by omega)).1
  have h3 := (occupancy_offsets s (by omega)).2
  let k : Fin (16#usize).val := ⟨(Usize.wrapping_add 2#usize s).val,by rw [h2]; scalar_tac⟩
  obtain ⟨r,hr,cr,er⟩ := prepared_mul_invariant_refines p x (arrayAt opened k) hp (hc k)
  obtain ⟨b,hb,eb⟩ := state_array_update a (Usize.wrapping_add 3#usize s) r (by rw [h3]; scalar_tac)
  dsimp only [k] at hr
  refine ⟨t,b,et,?_,?_,?_⟩
  · simp only [occupancy_lanes_factored_loop.body,ht,bind_ok]
    simp only [Aeneas.Std.uncurry,
      aspis_core.field.square_n_loop.body.match_1,lift,bind_ok,
      array_index_at opened (Usize.wrapping_add 2#usize s) (by rw [h2]; scalar_tac),hr,hb]
  · intro j; rw [eb]; split_ifs; exact cr; exact ca j
  · intro j
    rw [eb,h3]
    split_ifs with hj
    · rw [er]
      congr 3
      apply Fin.ext
      dsimp only [k]
      rw [h2]
      omega
    · rfl

/-- The complete source occupancy digest loop, including exhausted ranges. -/
theorem occupancy_loop_refines (opened : Array aspis_core.field.QM31 16#usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (x : aspis_core.field.QM31)
    (a : Array aspis_core.field.QM31 12#usize) (s e : Usize)
    (hp : PreparedInv p x) (hc : ∀ j, CanonQM31 (arrayAt opened j))
    (ca : ∀ j, CanonQM31 (arrayAt a j)) (he : e.val≤8) :
    ∃ b, occupancy_lanes_factored_loop {start:=s,«end»:=e} opened p a = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if s.val+3≤j.val ∧ j.val<e.val+3 then
        absQM31 x * absQM31 (arrayAt opened ⟨j.val-1,by have := j.isLt; scalar_tac⟩)
        else absQM31 (arrayAt a j)) := by
  by_cases hs : s.val<e.val
  · obtain ⟨t,b,et,hb,cb,eb⟩ := occupancy_loop_step opened p x a s e hp hc ca hs he
    obtain ⟨out,ho,co,eo⟩ := occupancy_loop_refines opened p x b t e hp hc cb he
    refine ⟨out,?_,co,?_⟩
    · unfold occupancy_lanes_factored_loop
      rw [loop.eq_1]
      simp only [uncurry,hb,bind_ok]
      exact ho
    · intro j
      rw [eo,eb]
      split_ifs <;> first | rfl | omega
  · refine ⟨a,?_,ca,?_⟩
    · have hn := usize_range_next_ge s e (by omega)
      unfold occupancy_lanes_factored_loop
      rw [loop.eq_1]
      simp only [uncurry,occupancy_lanes_factored_loop.body,hn,bind_ok]
    · intro j
      simp only [if_neg (by omega : ¬(s.val+3≤j.val ∧ j.val<e.val+3))]
termination_by e.val-s.val
decreasing_by omega

#print axioms occupancy_offsets
#print axioms occupancy_loop_step
#print axioms occupancy_loop_refines
end AspisRefine.Semantic
