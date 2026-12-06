import AspisSemBWindow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

/-- Closed form for the unchanged model's iterative power definition. -/
theorem semB_copyPowers (l : QM31Exact) (j : Fin 16) :
    R0P.copyPowers l j=l^(j.val+1) := by
  have h (n : Nat) (v : QM31Exact) :
      (List.range n).foldl (fun power _ => power*l) v=v*l^n := by
    induction n with
    | zero => simp
    | succ n ih => simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,pow_succ]; ring
  rw [R0P.copyPowers,h,pow_succ]
  ring

/-- All native powers are canonical and satisfy the symbolic closed form. -/
theorem semB_powers_loop (lambda : aspis_core.field.QM31)
    (a : Array aspis_core.field.QM31 8#usize) (power : aspis_core.field.QM31) (slot : Usize)
    (cl : CanonQM31 lambda) (ca : ∀ j, CanonQM31 (arrayAt a j)) (cp : CanonQM31 power)
    (ep : absQM31 power=absQM31 lambda^(slot.val+1)) :
    ∃ out, pattern_values_windowed_loop lambda a power slot=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=if slot.val≤j.val then
        absQM31 lambda^(j.val+1) else absQM31 (arrayAt a j)) := by
  by_cases hi : slot.val<8
  · obtain ⟨b,hb,eb⟩ := state_array_update a slot power (by scalar_tac)
    have cb : ∀ j, CanonQM31 (arrayAt b j) := by
      intro j; rw [eb]; split_ifs; exact cp; exact ca j
    obtain ⟨p,hp,cc,ee⟩ := qm31_mul_refines power lambda cp cl
    let next := Usize.wrapping_add slot 1#usize
    have en : next.val=slot.val+1 := semB_add slot 1#usize (by scalar_tac)
    have epp : absQM31 p=absQM31 lambda^(next.val+1) := by
      rw [ee,ep,en,pow_succ _ (slot.val+1)]
    obtain ⟨out,ho,co,eo⟩ := semB_powers_loop lambda b p next cl cb cc epp
    have body : pattern_values_windowed_loop.body lambda a power slot=.ok (.cont (b,p,next)) := by
      have alen : Slice.len (Array.to_slice a)=8#usize := by
        simp only [Slice.len,Array.to_slice,Slice.from_val,a.property,Usize.ofNatCore_val_eq]
        rfl
      simp only [pattern_values_windowed_loop.body,alen,lift,bind_ok,
        show slot<8#usize from hi,ite_true,hb,hp,next]
    refine ⟨out,?_,co,?_⟩
    · unfold pattern_values_windowed_loop
      rw [loop.eq_1]
      simp only [uncurry,body,bind_ok]
      exact ho
    · intro j
      rw [eo,eb,en]
      split_ifs <;> first | rfl | omega | (rw [ep]; congr 2; omega)
  · refine ⟨a,?_,ca,?_⟩
    · have alen : Slice.len (Array.to_slice a)=8#usize := by
        simp only [Slice.len,Array.to_slice,Slice.from_val,a.property,Usize.ofNatCore_val_eq]
        rfl
      unfold pattern_values_windowed_loop
      rw [loop.eq_1]
      simp only [uncurry,pattern_values_windowed_loop.body,alen,lift,bind_ok,
        show ¬slot<8#usize from hi,ite_false]
    · intro j
      rw [if_neg (by have hj : j.val<8 := j.isLt; omega)]
termination_by 8-slot.val
decreasing_by rw [en]; omega

/-- The powers producer, with no assumed source success. -/
theorem SemBFact_pattern_powers (lambda : aspis_core.field.QM31) (cl : CanonQM31 lambda) :
    ∃ out, pattern_values_windowed_loop lambda (Array.repeat 8#usize aspis_core.field.QM31.ZERO)
        lambda 0#usize=.ok out ∧ (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=R0P.copyPowers (absQM31 lambda) ⟨j.val,by have := j.isLt; scalar_tac⟩) := by
  have cz (j : Fin (8#usize).val) : CanonQM31 (arrayAt
      (Array.repeat 8#usize aspis_core.field.QM31.ZERO) j) := by
    simpa only [arrayAt,Array.repeat,Array.from_val,List.getElem_replicate] using qm31_zero_canon
  obtain ⟨out,ho,co,eo⟩ := semB_powers_loop lambda _ lambda 0#usize cl cz cl (by simp)
  refine ⟨out,ho,co,?_⟩
  intro j
  rw [eo,if_pos (by scalar_tac),semB_copyPowers]

#print axioms semB_copyPowers
#print axioms semB_powers_loop
#print axioms SemBFact_pattern_powers
end AspisRefine.Semantic
