import GuardModelRoundMap
import GuardModelCorrectedSource

/-! Model specialization of the three round equations. All source maps are
named before their projections are transported; no round equation is assumed. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix
open PTOP.GuardSufficiencyRoundUpper PTOP.GuardSufficiencyTailCoordinates
open PTOP.GuardSufficiencyPQCoefficientMap PTOP.GuardSufficiencyCoefficientSource
open PTOP.GuardSufficiencyBalancedSource PTOP.GuardSufficiencySourceNativePQ
open PTOP.GuardSufficiencyS2
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

def modelRoundResidual {Ch : Type} (c : Public Ch) : Carrier WideE →ₗ[WideE] (WideE × (WideE × WideE)) :=
  roundResidual (roundInitial c.kappa)
    (roundFinal (PTOP.SpecAttemptPivot.weights (physicalRow 0) c) c.alpha0 c.alpha1) c.alpha0 c.alpha1

def modelRoundCarrier {Ch : Type} (c : Public Ch) : Source WideE →ₗ[WideE] Carrier WideE :=
  (sourcePrefix c.alpha0 c.alpha1 (Eval0 (physicalRow 0) c) (Eval1 c)).prod
    (tailCoordinates.toLinearMap.comp (Tail (physicalRow 0) c))

theorem modelRoundResidual_apply {Ch : Type} (c : Public Ch) (z : Carrier WideE) :
    modelRoundResidual c z = roundResidual (roundInitial c.kappa)
      (roundFinal (PTOP.SpecAttemptPivot.weights (physicalRow 0) c) c.alpha0 c.alpha1) c.alpha0 c.alpha1 z := by
  simp only [modelRoundResidual]

theorem modelRoundCarrier_apply {Ch : Type} (c : Public Ch) (x : Source WideE) :
    modelRoundCarrier c x =
      (sourcePrefix c.alpha0 c.alpha1 (Eval0 (physicalRow 0) c) (Eval1 c) x,
        splitTail (Tail (physicalRow 0) c x)) := by
  rfl

theorem modelTail_apply {Ch : Type} (c : Public Ch) (x : Source WideE) :
    Tail (physicalRow 0) c x = (coefficientMap (n:=64) c.alpha0 c.alpha1
      (PTOP.SpecAttemptPivot.weights (physicalRow 0) c) (sourceRaw (physicalRow 0) c)
      (fun i => c.embedding (c.cx i)) c.lx (packing x)).2 := by
  simp only [PTOP.GuardSufficiencyBalancedSource.Tail,tail,LinearMap.comp_apply,LinearMap.snd_apply]

/-- Inferred specialization of the exact specified-source equation. -/
def fixed_round_identities_apply {Ch : Type} (c : Public Ch) (x : Source WideE) :=
  source_round_identities (K:=QM31) (E:=WideE) (physicalRow 0) c x

/-- Inferred specialization of the exact source-map composition equation. -/
def fixed_round_map {Ch : Type} (c : Public Ch) :=
  source_round_map (K:=QM31) (E:=WideE) (physicalRow 0) c

#print axioms fixed_round_identities_apply
#print axioms fixed_round_map
end PTOP.GuardModel
