import AspisRR159End
import AspisRR158End

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round159
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

open Round154

/-- The existing real-shaped satisfier, evaluated with the general END target. -/
theorem collision_nonvacuity (D : LiteralByteProtocol.Decoder) :
    0 < mass (Round158.T D) (Round56.Collision 0 Round158.Q) ∧
    (1 / (256^32 : ℚ)) ^ 1049838 ≤
      mass (Round158.T D) (Round56.Collision 0 Round158.Q) ∧
    mass (Round158.T D) (Round56.Collision 0 Round158.Q) ≤
      6 * (1049838 : ℚ)^2 / (256^32 : ℚ) := by
  have lower := (Round158.collision_mass_bounds D).1
  have upper := collision_target (Round158.T D) 0 Round158.Q (Round158.budget _ D)
  change mass (Round158.T D) (Round56.Collision 0 Round158.Q) ≤ collisionEps Round158.Q at upper
  rw [collisionEps_formula, Round158.numerical_Q] at upper
  refine ⟨lt_of_lt_of_le Round158.delta_positive lower, ?_, upper⟩
  simpa only [Round158.delta, Round158.numerical_Q] using lower

/-- The four remaining charges use exactly the earlier satisfier's values. -/
theorem END_nonvacuity (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    weakMass (erase (Round158.T D)) ≤ Round157.residualExpression + 3 +
      6 * (1049838 : ℚ)^2 / (256^32 : ℚ) := by
  have result := RR_end_one_collision Round155.fixedPublic 0 1 (Round89.cellCount 18+75)
    Round158.Q 1 2 (Round155.sample Round155.fixedPublic) Round157.callRuns Round158.callCode
    Round157.call_provider Round157.call_law Round157.call_sourceBudget
    Round155.tape Round155.tape (Round158.adv (Round158.acceptedInput D)) D coins 1 0 1 1
    (Round158.honest _ D) (Round158.budget _ D) (fun H => (Round158.hashBudget _ D H).2)
    (Round158.samplerTotal _ D) (Toy.mass_le_one _ _)
    (by change mass (Round158.campaign (Round158.acceptedInput D) D) Round67.DuplicateHonestLeaf ≤ 0
        rw [Round158.duplicate_mass]) (Toy.mass_le_one _ _) (Toy.mass_le_one _ _)
  change weakMass (erase (Round158.T D)) ≤
    lazyMean (erase (Round158.T D)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round158.T D)))) +
    Round157.residualExpression + 1 + collisionEps Round158.Q + 0 + 1 + 1 at result
  rw [Round158.fresh_mass, collisionEps_formula, Round158.numerical_Q] at result
  linarith

#print axioms collision_nonvacuity
#print axioms END_nonvacuity
end AspisRR.Round159
end
