import GuardModelRoundTransport

/-! The pointwise source equations as the exact linear-map identity consumed
by the aggregate rank theorem. No equation or rank premise is added. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix
open PTOP.GuardSufficiencyRoundUpper PTOP.GuardSufficiencyTailCoordinates
open PTOP.GuardSufficiencyBalancedSource PTOP.GuardSufficiencyS2
variable {K E Ch : Type} [Field K] [Field E]
set_option maxRecDepth 2048

theorem source_round_map (pivot : Fin 10 → Bool)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) :
    (roundResidual (roundInitial c.kappa)
      (roundFinal (PTOP.SpecAttemptPivot.weights pivot c) c.alpha0 c.alpha1)
      c.alpha0 c.alpha1).comp
      ((sourcePrefix c.alpha0 c.alpha1 (Eval0 pivot c) (Eval1 c)).prod
        (tailCoordinates.toLinearMap.comp (PTOP.GuardSufficiencyBalancedSource.Tail pivot c))) = 0 := by
  apply LinearMap.ext
  intro x
  exact source_round_identities pivot c x

#print axioms source_round_map
end PTOP.GuardModel
