import AspisWeightsTensorFactors

/-! Complete two-dual/six-binary-fold algebra for a five-factor tensor.
Selected-row identification and emitted-code refinement are separate. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace AspisWeightsFactors
open AspisFuture.StageD AspisR1.RoundPairing

variable {K E : Type} [Field K] [Field E]

theorem tensor_zero_of_bound (fs : List (Fin 4 → E)) (j : Nat)
    (hj : 4 ^ fs.length ≤ j) : tensor fs j = 0 := by
  induction fs generalizing j with
  | nil =>
    simp only [List.length_nil, pow_zero] at hj
    have hz : j ≠ 0 := by omega
    exact if_neg hz
  | cons f fs ih =>
    have hb : 4 ^ fs.length ≤ j / 4 := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 4)).mpr
      simpa only [List.length_cons, pow_succ] using hj
    simp only [tensor, ih (j / 4) hb, mul_zero]

theorem natVec_tensor_three (fs : List (Fin 4 → E)) (hlen : fs.length = 3) :
    AspisAcceptance.natVec (fun j : Fin 64 => tensor fs j.val) = tensor fs := by
  funext j
  by_cases hj : j < 64
  · simp only [AspisAcceptance.natVec, dif_pos hj]
  · have hz : tensor fs j = 0 := tensor_zero_of_bound fs j (by simpa [hlen] using (by omega : 64 ≤ j))
    simp only [AspisAcceptance.natVec, dif_neg hj, hz]

def scalarFactor (alpha : E) (f : Fin 4 → E) : E :=
  quarter * ∑ a : Fin 4, f a * alpha ^ ((4 - a.val) % 4)

theorem dualFold_scale {n : Nat} (alpha c : E) (w : Fin (4 * n) → E) (j : Fin n) :
    dualFold alpha (fun i => c * w i) j = c * dualFold alpha w j := by
  simp only [dualFold, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem dualFold_twice_tensor (alpha0 alpha1 : E) (f0 f1 : Fin 4 → E)
    (fs : List (Fin 4 → E)) :
    dualFold (n := 64) alpha1
      (dualFold (n := 256) alpha0
        (fun i : Fin 1024 => tensor (f0 :: f1 :: fs) i.val)) =
      fun j => scalarFactor alpha0 f0 * scalarFactor alpha1 f1 * tensor fs j.val := by
  have hfirst : dualFold (n := 256) alpha0
      (fun i : Fin 1024 => tensor (f0 :: f1 :: fs) i.val) =
      fun j => scalarFactor alpha0 f0 * tensor (f1 :: fs) j.val := by
    funext j
    exact dualFold_tensor alpha0 f0 (f1 :: fs) j
  rw [hfirst]
  funext j
  rw [dualFold_scale, dualFold_tensor]
  change scalarFactor alpha0 f0 * (scalarFactor alpha1 f1 * tensor fs j.val) = _
  ring

theorem natVec_scale (c : E) (v : Fin 64 → E) :
    AspisAcceptance.natVec (fun j => c * v j) =
      fun j => c * AspisAcceptance.natVec v j := by
  funext j
  by_cases hj : j < 64 <;> simp [AspisAcceptance.natVec, hj]

/-- The exact scalar-factor/product-row shape for arbitrary five factors. -/
theorem five_factor_model (iota : K →+* E) (alpha0 alpha1 : E)
    (f0 f1 : Fin 4 → E) (xs : List (K × K × (Fin 4 → E))) (hlen : xs.length = 3) :
    foldAll iota (challenges xs)
      (AspisAcceptance.natVec
        (dualFold (n := 64) alpha1
          (dualFold (n := 256) alpha0
            (fun i : Fin 1024 => tensor (f0 :: f1 :: factors xs) i.val)))) 0 =
      scalarFactor alpha0 f0 * scalarFactor alpha1 f1 * productDigits iota xs := by
  rw [dualFold_twice_tensor, natVec_scale]
  rw [natVec_tensor_three (factors xs) (by simpa [factors] using hlen)]
  rw [foldAll_tensor]
  simp [tensor]

#print axioms tensor_zero_of_bound
#print axioms natVec_tensor_three
#print axioms dualFold_scale
#print axioms dualFold_twice_tensor
#print axioms natVec_scale
#print axioms five_factor_model
end AspisWeightsFactors
