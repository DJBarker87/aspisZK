import AspisFirstBaseCoefficientsStep

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def FirstBaseCoefficientPrefix (c : Array aspis_core.field.QM31 4#usize)
    (l : Array U64 16#usize) (i : Nat) : Prop :=
  ∀ a b : Fin 4, a.val < i →
    l.val[4*a.val+b.val]'(by simp; have := a.isLt; have := b.isLt; omega) = firstBaseCoefficientLimb c a b

/-- Exact emitted copy loop; no canonicality or initial-content assumption. -/
theorem first_base_coefficients_loop (c : Array aspis_core.field.QM31 4#usize)
    (l : Array U64 16#usize) (i : Usize) (hi : i.val ≤ 4)
    (pre : FirstBaseCoefficientPrefix c l i.val) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop0 ⟨i,4#usize⟩ c l = Result.ok out ∧
      ∀ a b : Fin 4, out.val[4*a.val+b.val]'(by simp; have := a.isLt; have := b.isLt; omega) =
        firstBaseCoefficientLimb c a b := by
  generalize he : 4-i.val = n
  induction n generalizing l i with
  | zero =>
    have ei : i.val = 4 := by omega
    refine ⟨l,?_,?_⟩
    · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop0
      rw [loop]
      simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop0.body,
        usize_range_next_ge i 4#usize (by change 4 ≤ i.val; omega),bind_ok]
    · intro a b
      exact pre a b (by rw [ei]; exact a.isLt)
  | succ n ih =>
    have hil : i.val < 4 := by omega
    obtain ⟨next,en,hstep,changed⟩ := first_base_coefficient_step c l i 4#usize hil (by decide)
    let l1 := firstBaseCoefficientBlock l (c.val[i.val]'(by simp; omega)) i
    have pre1 : FirstBaseCoefficientPrefix c l1 next.val := by
      intro a b ha
      rw [changed a b]
      by_cases h : a.val = i.val
      · rw [if_pos h]
      · rw [if_neg h]
        exact pre a b (by omega)
    obtain ⟨out,ho,hout⟩ := ih l1 next (by omega) pre1 (by omega)
    refine ⟨out,?_,hout⟩
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop0 at ho ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using ho

/-- All sixteen source limbs are copied, regardless of the initial buffer. -/
theorem first_base_coefficients (c : Array aspis_core.field.QM31 4#usize) (l : Array U64 16#usize) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop0 ⟨0#usize,4#usize⟩ c l = Result.ok out ∧
      ∀ a b : Fin 4, out.val[4*a.val+b.val]'(by simp; have := a.isLt; have := b.isLt; omega) =
        firstBaseCoefficientLimb c a b := by
  exact first_base_coefficients_loop c l 0#usize (by decide) (by
    intro a b ha
    change a.val < 0 at ha
    omega)

/-- The actual coefficient buffer is bounded and represents the unchanged
QM31 coordinates. No result equality is assumed from the caller. -/
theorem first_base_coefficients_refines (c : Array aspis_core.field.QM31 4#usize) (l : Array U64 16#usize)
    (cc : ∀ k : Fin 4, CanonQM31 (c.val[k.val]'(by simp))) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop0 ⟨0#usize,4#usize⟩ c l = Result.ok out ∧
      (∀ a b : Fin 4, (out.val[4*a.val+b.val]'(by simp; have := a.isLt; have := b.isLt; omega)).val < P) ∧
      ∀ k : Fin 4,
        (⟨⟨((out.val[4*k.val]'(by simp; have := k.isLt; omega)).val : M31Exact),
             ((out.val[4*k.val+1]'(by simp; have := k.isLt; omega)).val : M31Exact)⟩,
           ⟨((out.val[4*k.val+2]'(by simp; have := k.isLt; omega)).val : M31Exact),
             ((out.val[4*k.val+3]'(by simp; have := k.isLt; omega)).val : M31Exact)⟩⟩ : QM31Exact) =
          absQM31 (c.val[k.val]'(by simp)) := by
  obtain ⟨out,ho,he⟩ := first_base_coefficients c l
  refine ⟨out,ho,?_,?_⟩
  · intro a b
    rw [he a b]
    exact first_base_coefficient_limb_bound c cc a b
  · intro k
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext
    · simpa [firstBaseCoefficientLimb,firstQArray,first_widen_word,absQM31,absCM31,absM31] using
        congrArg (fun x : U64 => (x.val : M31Exact)) (he k ⟨0,by decide⟩)
    · simpa [firstBaseCoefficientLimb,firstQArray,first_widen_word,absQM31,absCM31,absM31] using
        congrArg (fun x : U64 => (x.val : M31Exact)) (he k ⟨1,by decide⟩)
    · simpa [firstBaseCoefficientLimb,firstQArray,first_widen_word,absQM31,absCM31,absM31] using
        congrArg (fun x : U64 => (x.val : M31Exact)) (he k ⟨2,by decide⟩)
    · simpa [firstBaseCoefficientLimb,firstQArray,first_widen_word,absQM31,absCM31,absM31] using
        congrArg (fun x : U64 => (x.val : M31Exact)) (he k ⟨3,by decide⟩)

#print axioms first_base_coefficients_loop
#print axioms first_base_coefficients
#print axioms first_base_coefficients_refines
end AspisRefine
