import AspisSemBWindow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal

theorem semB_window_abort_loop (p : Array aspis_core.field.PreparedQm31Multiplier 8#usize)
    (x : Fin 8 → aspis_core.field.QM31) (o : Array aspis_core.field.QM31 16#usize)
    (start slot : Usize) (value : aspis_core.field.QM31)
    (hp : ∀ j, PreparedInv (arrayAt p j) (x ⟨j.val,by have := j.isLt; scalar_tac⟩))
    (ho : ∀ j, CanonQM31 (arrayAt o j)) (hv : CanonQM31 value)
    (hs : 8<start.val ∧ start.val<16) (hi : slot.val<8) :
    pattern_window_loop p o start value slot=.fail .arrayOutOfBounds := by
  let addr := Usize.wrapping_add start slot
  have ea : addr.val=start.val+slot.val := semB_add start slot (by omega)
  by_cases hb : start.val+slot.val<16
  · let k : Fin (8#usize).val := ⟨slot.val,by scalar_tac⟩
    let j : Fin (16#usize).val := ⟨start.val+slot.val,by scalar_tac⟩
    obtain ⟨term,ht,ct,et⟩ := prepared_mul_invariant_refines (arrayAt p k)
      (x ⟨slot.val,hi⟩) (arrayAt o j) (hp k) (ho j)
    obtain ⟨v,hv',cv,ev⟩ := qm31_add_refines value term hv ct
    let next := Usize.wrapping_add slot 1#usize
    have en : next.val=slot.val+1 := semB_add slot 1#usize (by scalar_tac)
    have body : pattern_window_loop.body p o start value slot=.ok (.cont (v,next)) := by
      have ix := array_index_at o addr (by rw [ea]; scalar_tac)
      have ej : (⟨addr.val,by rw [ea]; scalar_tac⟩ : Fin (16#usize).val)=j := Fin.ext ea
      rw [ej] at ix
      dsimp only [k] at ht
      simp only [pattern_window_loop.body,show slot<8#usize from hi,ite_true,
        array_index_at p slot (by scalar_tac),bind_ok,lift,ix,ht,hv',addr,next]
    have rest := semB_window_abort_loop p x o start next v hp ho cv hs (by rw [en]; omega)
    unfold pattern_window_loop
    rw [loop.eq_1]
    simp only [body,bind_ok]
    exact rest
  · have len : o.val.length=16 := o.property
    have ix : Array.index_usize o addr=.fail .arrayOutOfBounds := by
      simp only [Array.index_usize,Array.getElem?_Usize_eq,
        List.getElem?_eq_none (show o.val.length≤addr.val from by rw [len,ea]; omega)]
    have body : pattern_window_loop.body p o start value slot=.fail .arrayOutOfBounds := by
      simp only [pattern_window_loop.body,show slot<8#usize from hi,ite_true,
        array_index_at p slot (by scalar_tac),bind_ok,lift,addr,ix,bind_fail]
    unfold pattern_window_loop
    rw [loop.eq_1]
    simp only [body,bind_fail]
termination_by 8-slot.val
decreasing_by rw [en]; omega

/-- Exact complementary start-address domain: canonical windows abort precisely
at the first out-of-bounds opening read. No width hypothesis or wrapping address
can rescue an out-of-range window because the first read precedes it. -/
theorem SemBFact_pattern_window_abort (p : Array aspis_core.field.PreparedQm31Multiplier 8#usize)
    (x : Fin 8 → aspis_core.field.QM31) (o : Array aspis_core.field.QM31 16#usize)
    (start : Usize) (hs : 8<start.val)
    (hp : ∀ j, PreparedInv (arrayAt p j) (x ⟨j.val,by have := j.isLt; scalar_tac⟩))
    (ho : ∀ j, CanonQM31 (arrayAt o j)) :
    pattern_window p o start=.fail .arrayOutOfBounds := by
  by_cases h16 : start.val<16
  · exact semB_window_abort_loop p x o start 0#usize aspis_core.field.QM31.ZERO hp ho
      qm31_zero_canon ⟨hs,h16⟩ (by scalar_tac)
  · have ea : (Usize.wrapping_add start 0#usize).val=start.val := by
      rw [Usize.wrapping_add_val_eq]
      simp only [show (0#usize).val=0 from by scalar_tac,Nat.add_zero]
      exact Nat.mod_eq_of_lt (by have := start.hBounds; simpa only [UScalar.size_def] using this)
    have len : o.val.length=16 := o.property
    have ix : Array.index_usize o (Usize.wrapping_add start 0#usize)=.fail .arrayOutOfBounds := by
      simp only [Array.index_usize,Array.getElem?_Usize_eq,
        List.getElem?_eq_none (show o.val.length≤(Usize.wrapping_add start 0#usize).val from by rw [len,ea]; omega)]
    unfold pattern_window pattern_window_loop
    rw [loop.eq_1]
    simp only [pattern_window_loop.body,show 0#usize<8#usize from by scalar_tac,ite_true,
      array_index_at p 0#usize (by scalar_tac),bind_ok,lift,ix,bind_fail]

#print axioms semB_window_abort_loop
#print axioms SemBFact_pattern_window_abort
end AspisRefine.Semantic
