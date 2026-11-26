import GuardBridgeEarlyHonestPrefix

/-! D-side contribution on all ten ACTUAL honestRounds indices. This does
not assume or identify the public D mask weight or coefficient transport. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyDActual2
open Polynomial PTOP.EarlyRows PTOP.GuardBridgeEarlyDRounds2
open PTOP.GuardBridgeEarlyPolynomialCore PTOP.GuardBridgeEarlyHonestPrefix
open PTOP.GuardBridgeEarlyChartCore2
variable {F : Type*} [Field F]

theorem index_after_exists (p k : Nat) (AddedIndexAfter : p<k) :
    ∃ t, k=p+(t+1) := by
  exact ⟨k-p-1,by omega⟩

theorem getD_after_current (x s : List F) (X : F) (p k : Nat)
    (AddedPrefixLength : x.length=p) (AddedIndexAfter : p<k) :
    (x++X::s).getD k 0 = s.getD (k-p-1) 0 := by
  obtain ⟨t,rfl⟩ := index_after_exists p k AddedIndexAfter
  have h : ¬ p+(t+1)<p := by omega
  simp [List.getD,List.getElem?_append,AddedPrefixLength,h]

theorem canonicalEncode_const_tail (nodes : Fin 28 → F)
    (AddedNodesInjective : Function.Injective nodes) (c : F) :
    tail (canonicalEncode nodes (fun _ => c))=0 := by
  have he : canonicalEncode nodes (fun _ => c)=coeffWire (C c) := by
    have h := canonicalEncode_polynomial nodes AddedNodesInjective (C c) (by simp)
    simpa only [Polynomial.eval_C] using h
  rw [he]
  apply Prod.ext
  · change (C c : Polynomial F).coeff 1=0
    rw [Polynomial.coeff_C]
    simp
  · funext i
    change (C c : Polynomial F).coeff (i.val+2)=0
    rw [Polynomial.coeff_C]
    simp

theorem earlyExtra_tail {n : Nat} (dc : Column F n →ₗ[F] (Fin 56 → F))
    (C : Column F n) (nodes : Fin 28 → F)
    (AddedNodesInjective : Function.Injective nodes) (x : List F) (p q : Nat)
    (AddedPrefixLength : x.length=p) (AddedRoundEarly : p<8) :
    tail (canonicalEncode nodes (fun X => cube q (fun s => extraL dc
      ((x++X::s).getD 8 0) ((x++X::s).getD 9 0) C))) = 0 := by
  have h : (fun X => cube q (fun s => extraL dc
      ((x++X::s).getD 8 0) ((x++X::s).getD 9 0) C)) =
      fun _ => cube q (fun s => extraL dc (s.getD (8-p-1) 0) (s.getD (9-p-1) 0) C) := by
    funext X
    apply congrArg (cube q)
    funext s
    rw [getD_after_current x s X p 8 AddedPrefixLength AddedRoundEarly,
      getD_after_current x s X p 9 AddedPrefixLength (by omega)]
  rw [h]
  exact canonicalEncode_const_tail nodes AddedNodesInjective _

/-- Earlier D side rounds have no positive-degree coefficients. -/
theorem honestExtra_early {n : Nat} (dc : Column F n →ₗ[F] (Fin 56 → F))
    (C : Column F n) (nodes : Fin 28 → F)
    (AddedNodesInjective : Function.Injective nodes) (alpha : Fin 10 → F) (i : Fin 8) :
    tail (honestRounds (canonicalEncode nodes) 10 alpha
      (fun x => extraL dc (x.getD 8 0) (x.getD 9 0) C) ⟨i.val,by omega⟩) = 0 := by
  rw [honestRounds_at]
  apply earlyExtra_tail dc C nodes AddedNodesInjective _ i.val (10-1-i.val)
  · exact prefix_length 10 alpha ⟨i.val,by omega⟩
  · exact i.isLt

/-- These fixed ten-round reductions expose at most the final one-variable
cube; no 1024-row or large concrete recurrence is normalized. -/
theorem honestExtra_eight {n : Nat} (dc : Column F n →ₗ[F] (Fin 56 → F))
    (C : Column F n) (nodes : Fin 28 → F)
    (AddedNodesInjective : Function.Injective nodes) (alpha : Fin 10 → F) :
    honestRounds (canonicalEncode nodes) 10 alpha
      (fun x => extraL dc (x.getD 8 0) (x.getD 9 0) C) 8 = coeffWire (d8 (dc C)) := by
  change canonicalEncode nodes (fun X => cube 1 (fun s => extraL dc X (s.getD 0 0) C)) = _
  exact canonicalEncode_extra8 dc C nodes AddedNodesInjective

theorem honestExtra_nine {n : Nat} (dc : Column F n →ₗ[F] (Fin 56 → F))
    (C : Column F n) (nodes : Fin 28 → F)
    (AddedNodesInjective : Function.Injective nodes) (alpha : Fin 10 → F) :
    honestRounds (canonicalEncode nodes) 10 alpha
      (fun x => extraL dc (x.getD 8 0) (x.getD 9 0) C) 9 = coeffWire (d9 (dc C) (alpha 8)) := by
  change canonicalEncode nodes (fun X => cube 0 (fun _ => extraL dc (alpha 8) X C)) = _
  exact canonicalEncode_extra9 dc C (alpha 8) nodes AddedNodesInjective

#print axioms index_after_exists
#print axioms getD_after_current
#print axioms canonicalEncode_const_tail
#print axioms honestExtra_early
#print axioms honestExtra_eight
#print axioms honestExtra_nine
end PTOP.GuardBridgeEarlyDActual2
