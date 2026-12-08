import R2LAttemptCEarlyDecode

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

theorem binary_msb_product {F : Type*} [CommRing F]
    (n row : Nat) (point : Nat → F) :
    (∏ i ∈ Finset.range n, if row/2^(n-1-i)%2=0 then 1-point i else point i) =
      ∏ i : Fin n, if row.testBit (n-1-i.val) then point i.val else 1-point i.val := by
  rw [← Fin.prod_univ_eq_prod_range (fun i : Nat => if row/2^(n-1-i)%2=0 then 1-point i else point i) n]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have bound : row/2^(n-1-i)%2 < 2 := Nat.mod_lt _ (by omega)
  by_cases bit : row/2^(n-1-i)%2=0
  · have one : ¬ row/2^(n-1-i)%2=1 := by omega
    simp [bit]
  · have one : row/2^(n-1-i)%2=1 := by omega
    simp [one]

theorem ofFn_getD_core {F : Type*} [Zero F] {n : Nat} (point : Fin n → F) (i : Fin n) :
    (List.ofFn point).getD i.val 0 = point i := by
  simp [List.getD_eq_getElem, i.isLt]

/-- The actual source complement decodes to field subtraction, including zero. -/
theorem native_complement_decode (platform : PlatformWord64) (q : K)
    (cq : ValueCanonical q) : absQM31 (nativeComplement q)=1-absQM31 q := by
  obtain ⟨returned,_⟩ := native_complement_canonical platform q cq
  obtain ⟨v,hv,_,decoded⟩ := qm31_sub_refines aspis_core.field.QM31.ONE q
    qm31_one_canon cq
  have same : v=nativeComplement q := Result.ok.injEq.mp (hv.symm.trans returned)
  simpa only [same,absQM31_one] using decoded

/-- The actual ten native coordinates in the model's tower. -/
def decodedPoint (point : Array K 10#usize) : List FieldInstance54.QM31 :=
  List.ofFn (fun i : Fin 10 => iota (absQM31 point.val[i.val]!))

theorem model_mle_unit {F : Type*} [Field F] {n : Nat}
    (point : List F) (row : Fin n → Bool) :
    PTOP.EarlyRows.mleL point (Pi.single row 1) =
      ∏ i : Fin n, if row i then point.getD i.val 0 else 1-point.getD i.val 0 := by
  classical
  simp [PTOP.EarlyRows.mleL,PTOP.EarlyRows.mle,Pi.single_apply]

/-- Binary evaluation of a physical unit row is exactly the model MLE
functional. All complement arithmetic is supplied from native canonical words. -/
theorem native_binary_mle (platform : PlatformWord64)
    (point : Array K 10#usize) (cp : ValuePointCanonical point) (r : Fin 1024) :
    iota (binaryEvaluationWeight 10 (nativeBinaryFactor absQM31 point) r.val) =
      PTOP.EarlyRows.mleL (decodedPoint point)
        (Pi.single (PTOP.GuardModel.physicalRow r) 1) := by
  have factors : ∀ i,i<10 → ∀ b,
      nativeBinaryFactor absQM31 point i b =
        if b=0 then 1-absQM31 point.val[i]! else absQM31 point.val[i]! := by
    intro i hi b
    unfold nativeBinaryFactor
    by_cases hb : b=0
    · simp only [hb,ite_true,native_complement_decode platform _ (cp i hi)]
    · simp only [hb,ite_false]
  have product : binaryEvaluationWeight 10 (nativeBinaryFactor absQM31 point) r.val =
      ∏ i : Fin 10, if r.val.testBit (9-i.val) then absQM31 point.val[i.val]!
        else 1-absQM31 point.val[i.val]! := by
    unfold binaryEvaluationWeight
    calc
      _ = ∏ i ∈ Finset.range 10, if r.val/2^(10-1-i)%2=0
          then 1-absQM31 point.val[i]! else absQM31 point.val[i]! := by
        apply Finset.prod_congr rfl
        intro i hi
        exact factors i (Finset.mem_range.mp hi) _
      _ = _ := binary_msb_product 10 r.val (fun i => absQM31 point.val[i]!)
  rw [product]
  change (∏ i : Fin 10, if r.val.testBit (9-i.val) then absQM31 point.val[i.val]!
    else 1-absQM31 point.val[i.val]!) = _
  rw [model_mle_unit]
  apply Finset.prod_congr rfl
  intro i _
  have read : (decodedPoint point).getD i.val 0=iota (absQM31 point.val[i.val]!) :=
    ofFn_getD_core (fun i : Fin 10 => iota (absQM31 point.val[i.val]!)) i
  rw [read]
  rfl

/-- The coefficient permutation cancels the physical-buffer row inverse. -/
theorem early_raw_mle (platform : PlatformWord64) (w : weights.Weights)
    (cp : ∀ k,k<3 → ValuePointCanonical w.points.val[k]!)
    (kind : Nat) (lower : 1≤kind) (upper : kind≤3) (r : Fin 1024) :
    iota (earlyRawFormula w kind (PVSim.Guard.inverseRow r.val)) =
      PTOP.EarlyRows.mleL (decodedPoint w.points.val[kind-1]!)
        (Pi.single (PTOP.GuardModel.physicalRow r) 1) := by
  have notExtra : ¬kind=4 := by omega
  rw [earlyRawFormula,if_neg notExtra,rowPerm_inverse r.val r.isLt]
  exact native_binary_mle platform _ (cp _ (by omega)) r

#print axioms binary_msb_product
#print axioms ofFn_getD_core
#print axioms native_complement_decode
#print axioms model_mle_unit
#print axioms native_binary_mle
#print axioms early_raw_mle
end PTOP.R2L.C
end
