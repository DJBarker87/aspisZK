import AspisDigExtension

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night

open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.OracleResampling AspisRefine.Extension

private abbrev OracleTable (S : Finset Bytes) := {q // q ∈ S} → State

private def mergeTable {S T : Finset Bytes}
    (extra : OracleTable (T \ S)) (inner : OracleTable S) : OracleTable T :=
  fun q => if h : q.val ∈ S then inner ⟨q.val, h⟩
    else extra ⟨q.val, Finset.mem_sdiff.mpr ⟨q.property, h⟩⟩

private def splitTable {S T : Finset Bytes} (sub : S ⊆ T) :
    OracleTable (T \ S) × OracleTable S ≃ OracleTable T where
  toFun p := mergeTable p.1 p.2
  invFun full :=
    (fun q => full ⟨q.val, (Finset.mem_sdiff.mp q.property).1⟩,
      fun q => full ⟨q.val, sub q.property⟩)
  left_inv p := by
    apply Prod.ext
    · funext q
      simp only [mergeTable, dite_eq_right (Finset.mem_sdiff.mp q.property).2]
    · funext q
      simp only [mergeTable, dite_eq_left q.property]
  right_inv full := by
    funext q
    by_cases h : q.val ∈ S
    · simp only [mergeTable, dite_eq_left h]
    · simp only [mergeTable, dite_eq_right h]

private theorem extend_merge {S T : Finset Bytes} (sub : S ⊆ T)
    (extra : OracleTable (T \ S)) (inner : OracleTable S) (g : Bytes → State) :
    extendWith T (mergeTable extra inner) g =
      extendWith S inner (extendWith (T \ S) extra g) := by
  funext q
  by_cases hS : q ∈ S
  · simp only [extendWith, mergeTable, dite_eq_left (sub hS), dite_eq_left hS]
  · by_cases hT : q ∈ T
    · have hD : q ∈ T \ S := Finset.mem_sdiff.mpr ⟨hT, hS⟩
      simp only [extendWith, mergeTable, dite_eq_left hT, dite_eq_right hS, dite_eq_left hD]
    · have hD : q ∉ T \ S := fun h => hT (Finset.mem_sdiff.mp h).1
      simp only [extendWith, dite_eq_right hT, dite_eq_right hS, dite_eq_right hD]

/-- Extending the uniformly sampled domain amounts to averaging the old
experiment over independent choices of its extra oracle coordinates. -/
theorem oracleDomain_mean {S T : Finset Bytes} (sub : S ⊆ T)
    (f : (Bytes → State) → ℚ) (g : Bytes → State) :
    mean (fun full : {q // q ∈ T} → State => f (extendWith T full g)) =
      mean (fun extra : {q // q ∈ T \ S} → State =>
        mean (fun inner : {q // q ∈ S} → State =>
          f (extendWith S inner (extendWith (T \ S) extra g)))) := by
  rw [← mean_equiv (splitTable sub)]
  change mean (fun p : OracleTable (T \ S) × OracleTable S =>
    f (extendWith T (mergeTable p.1 p.2) g)) = _
  rw [mean_prod (fun extra inner => f (extendWith T (mergeTable extra inner) g))]
  apply mean_congr
  intro extra
  exact mean_congr fun inner => congrArg f (extend_merge sub extra inner g)

/-- A bound uniform in the total fallback is valid after sampling any larger
finite domain, with the event itself evaluated at the same extended oracle. -/
theorem oracleDomain_bound {S T : Finset Bytes} (sub : S ⊆ T)
    (f : (Bytes → State) → ℚ) (g : Bytes → State) (B : ℚ)
    (bound : ∀ fallback, mean
      (fun inner : {q // q ∈ S} → State => f (extendWith S inner fallback)) ≤ B) :
    mean (fun full : {q // q ∈ T} → State => f (extendWith T full g)) ≤ B := by
  rw [oracleDomain_mean sub f g, ← mean_const (X := OracleTable (T \ S)) B]
  unfold mean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun h _ => bound (extendWith (T \ S) h g)

#print axioms oracleDomain_mean
#print axioms oracleDomain_bound

end AspisE2E.PortH.Night
