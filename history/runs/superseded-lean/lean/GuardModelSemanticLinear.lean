import GuardModelMGSource
import GuardBridgeEarlyLinear2

/-! G2 generic linearity of the exact initial/round-tail producer, before
concrete source insertion or compensation. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.EarlyRows PTOP.GuardBridgeEarlyLinear2
open PTOP.GuardBridgeEarlyFlatten3 PTOP.GuardBridgeEarlyChartCore2

 def rawSemanticChart {F : Type*} [Field F] (encode : (F → F) →ₗ[F] Wire F)
    (alpha : Fin 10 → F) (w : Fin 29 → List F → F)
    (dc : Column F 10 →ₗ[F] (Fin 56 → F)) : Columns F 10 →ₗ[F] Chart F 10 where
  toFun C := (row14 w dc C,fun i => tail (honestRounds encode 10 alpha (linearOracle w dc C) i))
  map_add' C D := by
    apply Prod.ext
    · exact row14_add w dc C D
    · funext i
      change tail (honestRounds encode 10 alpha (linearOracle w dc (C+D)) i)=
        tail (honestRounds encode 10 alpha (linearOracle w dc C) i)+
        tail (honestRounds encode 10 alpha (linearOracle w dc D) i)
      rw [linearOracle_add,honestRounds_add]
      rfl
  map_smul' a C := by
    apply Prod.ext
    · exact row14_smul w dc a C
    · funext i
      change tail (honestRounds encode 10 alpha (linearOracle w dc (a • C)) i)=
        a • tail (honestRounds encode 10 alpha (linearOracle w dc C) i)
      rw [linearOracle_smul,honestRounds_smul]
      rfl

 def rawSemanticLinear {F : Type*} [Field F] (encode : (F → F) →ₗ[F] Wire F)
    (alpha : Fin 10 → F) (w : Fin 29 → List F → F)
    (dc : Column F 10 →ₗ[F] (Fin 56 → F)) : Columns F 10 →ₗ[F] (Fin 271 → F) :=
  chart.toLinearMap.comp (rawSemanticChart encode alpha w dc)

 theorem rawSemanticLinear_apply {F : Type*} [Field F] (encode : (F → F) →ₗ[F] Wire F)
    (alpha : Fin 10 → F) (w : Fin 29 → List F → F)
    (dc : Column F 10 →ₗ[F] (Fin 56 → F)) (C : Columns F 10) :
    rawSemanticLinear encode alpha w dc C =
      pack (row14 w dc C,fun i => tail (honestRounds encode 10 alpha (linearOracle w dc C) i)) := rfl

#print axioms rawSemanticChart
#print axioms rawSemanticLinear
#print axioms rawSemanticLinear_apply
end PTOP.GuardModel
