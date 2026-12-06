import GuardModelRoundEquations
import GuardSufficiencyBalancedSource

/-! Transport the coefficient equations through the specified source layout
while the field is abstract, avoiding reduction of the concrete field tower. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix
open PTOP.GuardSufficiencyRoundUpper PTOP.GuardSufficiencyTailCoordinates
open PTOP.GuardSufficiencyBalancedSource PTOP.GuardSufficiencyCoefficientSource
open PTOP.GuardSufficiencySourceNativePQ PTOP.GuardSufficiencyS2
set_option maxRecDepth 2048
variable {K E Ch : Type} [Field K] [Field E]

theorem source_round_identities (pivot : Fin 10 → Bool)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (x : Source E) :
    roundResidual (roundInitial c.kappa)
      (roundFinal (PTOP.SpecAttemptPivot.weights pivot c) c.alpha0 c.alpha1)
      c.alpha0 c.alpha1
      (sourcePrefix c.alpha0 c.alpha1 (Eval0 pivot c) (Eval1 c) x,
        splitTail (PTOP.GuardSufficiencyBalancedSource.Tail pivot c x)) = 0 := by
  have h := coefficient_round_identities c.kappa c.alpha0 c.alpha1
    (PTOP.SpecAttemptPivot.weights pivot c) (sourceRaw pivot c)
    (fun i => c.embedding (c.cx i)) c.lx (fun _ => rfl) (packing x)
  rw [prefix_equation] at h
  exact h

#print axioms source_round_identities
end PTOP.GuardModel
