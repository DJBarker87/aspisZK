import AspisWeightsDigitDot

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisRefine.Relation
open scoped BigOperators
noncomputable section

def weightsRowFactors (self : weights.Weights) (k : Usize) (hk : k.val < 5)
    (d : Fin 3) : Array aspis_core.field.QM31 4#usize :=
  arrayAt (arrayAt self.factors ⟨k.val,hk⟩) ⟨d.val+2,by scalar_tac⟩

/-- Three four-term contractions, followed by two canonical field products. -/
theorem weights_row_product_refines (self : weights.Weights) (k : Usize) (hk : k.val < 5)
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize)
    (hd : ∀ d m, CanonQM31 (arrayAt (arrayAt digits d) m))
    (hf : ∀ d m, CanonQM31 (arrayAt (weightsRowFactors self k hk d) m)) :
    ∃ z, weights.Weights.row_product self k digits = .ok (.Ok z) ∧ CanonQM31 z ∧
      absQM31 z = ∏ d : Fin 3, ∑ m : Fin 4,
        absQM31 (arrayAt (arrayAt digits d) m) *
          absQM31 (arrayAt (weightsRowFactors self k hk d) m) := by
  have hc : ∀ d : Fin 3, ∃ z,
      weights.digit_dot (arrayAt digits d) (weightsRowFactors self k hk d) = .ok (.Ok z) ∧
      CanonQM31 z ∧ absQM31 z = ∑ m : Fin 4,
        absQM31 (arrayAt (arrayAt digits d) m) *
          absQM31 (arrayAt (weightsRowFactors self k hk d) m) := by
    intro d
    exact weights_digit_dot_refines _ _ (hd d) (hf d)
  choose v hv cv ev using hc
  obtain ⟨p,hp,cp,ep⟩ := qm31_mul_refines (v 0) (v 1) (cv 0) (cv 1)
  obtain ⟨z,hz,cz,ez⟩ := qm31_mul_refines p (v 2) cp (cv 2)
  have next0 := small_range_next 0#usize 3#usize (by scalar_tac) (by scalar_tac)
  have next1 := small_range_next 1#usize 3#usize (by scalar_tac) (by scalar_tac)
  have next2 := small_range_next 2#usize 3#usize (by scalar_tac) (by scalar_tac)
  have next3 := usize_range_next_ge 3#usize 3#usize (by scalar_tac)
  have inc (i : Usize) (hi : i.val < 3) :
      (Usize.wrapping_add i 1#usize).val = i.val+1 := small_increment i (by omega)
  have inc0 : Usize.wrapping_add 0#usize 1#usize = 1#usize := UScalar.val_eq_imp _ _ (inc _ (by scalar_tac))
  have inc1 : Usize.wrapping_add 1#usize 1#usize = 2#usize := UScalar.val_eq_imp _ _ (inc _ (by scalar_tac))
  have inc2 : Usize.wrapping_add 2#usize 1#usize = 3#usize := UScalar.val_eq_imp _ _ (inc _ (by scalar_tac))
  have add2 (i : Usize) (hi : i.val ≤ 2) :
      (Usize.wrapping_add i 2#usize).val = i.val+2 := by
    have hs : 1024 < UScalar.size .Usize := by
      simp only [UScalar.size_def,UScalarTy.Usize_numBits_eq]
      cases System.Platform.numBits_eq <;> simp_all
    rw [Usize.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have add0 : Usize.wrapping_add 0#usize 2#usize = 2#usize := UScalar.val_eq_imp _ _ (add2 _ (by scalar_tac))
  have add1 : Usize.wrapping_add 1#usize 2#usize = 3#usize := UScalar.val_eq_imp _ _ (add2 _ (by scalar_tac))
  have add22 : Usize.wrapping_add 2#usize 2#usize = 4#usize := UScalar.val_eq_imp _ _ (add2 _ (by scalar_tac))
  have val0 : (0#usize).val = 0 := by scalar_tac
  have val1 : (1#usize).val = 1 := by scalar_tac
  have val2 : (2#usize).val = 2 := by scalar_tac
  have val3 : (3#usize).val = 3 := by scalar_tac
  have val4 : (4#usize).val = 4 := by scalar_tac
  have hv0 := hv (0 : Fin 3)
  change weights.digit_dot (arrayAt digits ⟨0,by scalar_tac⟩)
    (arrayAt (arrayAt self.factors ⟨k.val,hk⟩) ⟨2,by scalar_tac⟩) = .ok (.Ok (v 0)) at hv0
  have body0 : weights.Weights.row_product_loop.body self k digits
      {start := 0#usize, «end» := 3#usize} (aspis_core.field.QM31.ONE) =
      .ok (.cont ({start := 1#usize, «end» := 3#usize}, v 0)) := by
    simp only [weights.Weights.row_product_loop.body,next0,inc0,bind_ok,uncurry,
      array_index_at digits 0#usize (by scalar_tac),bind_lift,add0,
      array_index_at self.factors k hk,
      array_index_at (arrayAt self.factors ⟨k.val,hk⟩) 2#usize (by scalar_tac)]
    simp only [val0,val2]
    rw [hv0]
    simp [core.result.Result.Insts.CoreOpsTry.branch]
  have hv1 := hv (1 : Fin 3)
  change weights.digit_dot (arrayAt digits ⟨1,by scalar_tac⟩)
    (arrayAt (arrayAt self.factors ⟨k.val,hk⟩) ⟨3,by scalar_tac⟩) = .ok (.Ok (v 1)) at hv1
  have body1 : weights.Weights.row_product_loop.body self k digits
      {start := 1#usize, «end» := 3#usize} (v 0) =
      .ok (.cont ({start := 2#usize, «end» := 3#usize}, p)) := by
    simp only [weights.Weights.row_product_loop.body,next1,inc1,bind_ok,uncurry,
      array_index_at digits 1#usize (by scalar_tac),bind_lift,add1,
      array_index_at self.factors k hk,
      array_index_at (arrayAt self.factors ⟨k.val,hk⟩) 3#usize (by scalar_tac)]
    simp only [val1,val3]
    rw [hv1]
    simp [core.result.Result.Insts.CoreOpsTry.branch,hp]
  have hv2 := hv (2 : Fin 3)
  change weights.digit_dot (arrayAt digits ⟨2,by scalar_tac⟩)
    (arrayAt (arrayAt self.factors ⟨k.val,hk⟩) ⟨4,by scalar_tac⟩) = .ok (.Ok (v 2)) at hv2
  have body2 : weights.Weights.row_product_loop.body self k digits
      {start := 2#usize, «end» := 3#usize} (p) =
      .ok (.cont ({start := 3#usize, «end» := 3#usize}, z)) := by
    simp only [weights.Weights.row_product_loop.body,next2,inc2,bind_ok,uncurry,
      array_index_at digits 2#usize (by scalar_tac),bind_lift,add22,
      array_index_at self.factors k hk,
      array_index_at (arrayAt self.factors ⟨k.val,hk⟩) 4#usize (by scalar_tac)]
    simp only [val2,val4]
    rw [hv2]
    simp [core.result.Result.Insts.CoreOpsTry.branch,hz]
  have tail3 : weights.Weights.row_product_loop {start := 3#usize, «end» := 3#usize}
      self k digits z = .ok (.Ok z) := by
    unfold weights.Weights.row_product_loop
    rw [loop]
    simp [weights.Weights.row_product_loop.body,next3,uncurry]
  have tail2 : weights.Weights.row_product_loop {start := 2#usize, «end» := 3#usize}
      self k digits p = .ok (.Ok z) := by
    unfold weights.Weights.row_product_loop at tail3 ⊢
    rw [loop]
    simpa only [body2,bind_ok] using tail3
  have tail1 : weights.Weights.row_product_loop {start := 1#usize, «end» := 3#usize}
      self k digits (v 0) = .ok (.Ok z) := by
    unfold weights.Weights.row_product_loop at tail2 ⊢
    rw [loop]
    simpa only [body1,bind_ok] using tail2
  refine ⟨z,?_,cz,?_⟩
  · unfold weights.Weights.row_product weights.Weights.row_product_loop
    rw [loop]
    simpa only [body0,bind_ok,weights.Weights.row_product_loop] using tail1
  · rw [ez,ep,ev 0,ev 1,ev 2]
    simp only [Fin.prod_univ_succ,Fin.val_zero,Fin.val_succ,Fin.prod_univ_zero,mul_one]
    have h1 : (0 : Fin 2).succ = (1 : Fin 3) := by decide
    have h2 : (0 : Fin 1).succ.succ = (2 : Fin 3) := by decide
    rw [h1,h2]
    exact mul_assoc _ _ _

#print axioms weights_row_product_refines
end
end AspisRefine
