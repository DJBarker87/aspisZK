import GuardModelAggregateSource
import GuardSufficiencyCompensatedUnit

/-! G2 canonical compensated unit columns on abstract coefficient fields.
No early-map, residual, or rank equation is assumed. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.EarlyRows PTOP.GuardSufficiencyCompensatedUnit
open PTOP.GuardSufficiencyGDSource
attribute [local instance] Classical.propDecidable Classical.decEq

 def gCellA {K : Type} [Field K] (base : Subfield K) (row : Fin 10 → Bool) (v : K) :
    PTOP.ConcreteSources.A base 10 := (0,Pi.single row v,0)

 def dCellA {K : Type} [Field K] (base : Subfield K) (row : Fin 10 → Bool) (v : K) :
    PTOP.ConcreteSources.A base 10 := (0,0,Pi.single row v)

 theorem gCellA_source {K : Type} [Field K] (base : Subfield K) (row : Fin 10 → Bool) (v : K) :
    PTOP.ConcreteSources.aSource base 10 (gCellA base row v)=Pi.single 27 (Pi.single row v) := by
  funext l r
  by_cases hm : 16≤l.val ∧ l.val<26
  · have hn : l.val≠27 := by omega
    simp [PTOP.ConcreteSources.aSource,gCellA,hm,Pi.single_apply,Fin.ext_iff,hn]
  · by_cases h27 : l.val=27
    · have hl : l=(27 : Fin 29) := Fin.ext h27
      subst l
      simp [PTOP.ConcreteSources.aSource,gCellA]
    · simp [PTOP.ConcreteSources.aSource,gCellA,hm,h27,Pi.single_apply,Fin.ext_iff]

 theorem dCellA_source {K : Type} [Field K] (base : Subfield K) (row : Fin 10 → Bool) (v : K) :
    PTOP.ConcreteSources.aSource base 10 (dCellA base row v)=Pi.single 28 (Pi.single row v) := by
  funext l r
  by_cases hm : 16≤l.val ∧ l.val<26
  · have hn : l.val≠28 := by omega
    simp [PTOP.ConcreteSources.aSource,dCellA,hm,Pi.single_apply,Fin.ext_iff,hn]
  · by_cases h27 : l.val=27
    · have hl : l=(27 : Fin 29) := Fin.ext h27
      subst l
      simp [PTOP.ConcreteSources.aSource,dCellA,Pi.single_apply,Fin.ext_iff]
    · by_cases h28 : l.val=28
      · have hl : l=(28 : Fin 29) := Fin.ext h28
        subst l
        simp [PTOP.ConcreteSources.aSource,dCellA]
      · simp [PTOP.ConcreteSources.aSource,dCellA,hm,h27,h28,Pi.single_apply,Fin.ext_iff]

 theorem native_unit_decomposition {K E Ch : Type} [Field K] [Field E] [Algebra K E]
    (base : Subfield K) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (pair : E ≃ₗ[K] (Fin 2 → K)) (lane : Fin 10) (row : Fin 10 → Bool) :
    nativeUnitA base c pair lane row 1 = unitA base lane row 1 -
      gCellA base row (splitA pair c.gamma (c.gamma^(PTOP.TypedSpecPivot.mLane lane).val)) -
      dCellA base row (splitB pair c.gamma (c.gamma^(PTOP.TypedSpecPivot.mLane lane).val)) := by
  apply Prod.ext
  · simp [nativeUnitA,unitA,gCellA,dCellA]
  · apply Prod.ext <;> simp [nativeUnitA,unitA,gCellA,dCellA]

 theorem native_unit_columns {K E Ch : Type} [Field K] [Field E] [Algebra K E]
    (base : Subfield K) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (pair : E ≃ₗ[K] (Fin 2 → K)) (lane : Fin 10) (row : Fin 10 → Bool) :
    PTOP.ConcreteSources.aSource base 10 (nativeUnitA base c pair lane row 1) =
      Pi.single (PTOP.TypedSpecPivot.mLane lane) (Pi.single row 1) -
      Pi.single 27 (Pi.single row (splitA pair c.gamma (c.gamma^(PTOP.TypedSpecPivot.mLane lane).val))) -
      Pi.single 28 (Pi.single row (splitB pair c.gamma (c.gamma^(PTOP.TypedSpecPivot.mLane lane).val))) := by
  rw [native_unit_decomposition,map_sub,map_sub,unit_source,gCellA_source,dCellA_source]
  simp only [OneMemClass.coe_one]

#print axioms gCellA_source
#print axioms dCellA_source
#print axioms native_unit_decomposition
#print axioms native_unit_columns
end PTOP.GuardModel
