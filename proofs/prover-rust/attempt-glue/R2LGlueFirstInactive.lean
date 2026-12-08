import R2LMaterialLayoutLoop
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_prover.state_only_hiding
open PTOP.R2L.Material

private theorem fi_usize_wrapping_add_val (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 1000000) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b (by omega)

private theorem firstInactive_of_found_ne_1024 (platform : I1.PlatformWord64)
    (active : Array Bool 1024#usize) (found : Usize) (hfound : found ≠ 1024#usize) :
    ∀ n (row : Usize), row.val + n = 1024 →
      firstInactive active n found row = ok found := by
  intro n
  induction n with
  | zero => intro row _; rfl
  | succ m ih =>
    intro row hrow
    unfold firstInactive
    have hlen_a : active.val.length = 1024 := by
      simp [show (1024#usize).val = 1024 from rfl]
    have hget : Array.index_usize active row = ok (active.val[row.val]'(by omega)) := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    rw [hget]
    simp only [bind_ok]
    have hnext_val := fi_usize_wrapping_add_val platform row 1#usize (by simp; omega)
    have hrec := ih (Std.Usize.wrapping_add row 1#usize) (by rw [hnext_val]; simp; omega)
    cases active.val[row.val]'(by omega) <;> simp [hfound, hrec]

/-- Whenever row `0` is inactive (`active.val[0]! = false`), `first_inactive_row active = ok 0#usize`. -/
theorem first_inactive_row_eq_zero (platform : I1.PlatformWord64)
    (active : Array Bool 1024#usize) (hactive0 : active.val[0]! = false) :
    first_inactive_row active = ok 0#usize := by
  rw [material_first platform active]
  unfold materialFirst
  have hstep0 : firstInactive active 1024 1024#usize 0#usize = ok 0#usize := by
    unfold firstInactive
    have hlen_a : active.val.length = 1024 := by
      simp [show (1024#usize).val = 1024 from rfl]
    have h0lt : (0#usize).val < active.val.length := by simp [hlen_a]
    have hget0 : Array.index_usize active 0#usize = ok false := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem h0lt]
      have : active.val[(0#usize).val]'h0lt = false := by
        simpa [List.getElem!_eq_getElem?_getD, hlen_a] using hactive0
      rw [this]
    rw [hget0]
    simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
    have hne : (0#usize) ≠ 1024#usize := by decide
    have hnext1 : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize :=
      UScalar.eq_of_val_eq (by rw [fi_usize_wrapping_add_val platform 0#usize 1#usize (by simp)]; simp)
    rw [hnext1]
    exact firstInactive_of_found_ne_1024 platform active 0#usize hne 1023 1#usize (by simp)
  rw [hstep0]
  simp [bind_ok, core.option.Option.expect]

#print axioms first_inactive_row_eq_zero

end PTOP.R2L.Glue
