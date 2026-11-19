import AspisRR160End
import AspisRR159Nonvacuity
import AspisRR156Satisfier

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round160
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open Round154
attribute [local instance] Classical.propDecidable

/-- Two height-18 C1 trees. This is a fixture parameter, not an attached
campaign cap for the real wallet or an identification with 16*S_h. -/
def leafCensus : Nat := 2 * 2^18

theorem fixture_formula_small : duplicateEps leafCensus < 1 := by
  rw [duplicateEps_formula, Nat.choose_two_right]
  norm_num [leafCensus]

/-- The complete existing END structural premise conjunction still holds
while the proposed small duplicate bound fails. No premise was dropped. -/
theorem END_counterexample (D : LiteralByteProtocol.Decoder) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) Round156.code ∧
    ConditionalTableLawFixed (Round47.simulator Round156.runs) 1 Round156.code ∧
    Round71.SourceOpeningBudget Round156.code ∧
    (∀ H, Round95.HonestRunsClassified Round156.code (run H (Round156.campaign D)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (Round156.campaign D))).1 ≤
      2*Round89.cellCount 18+1264) ∧
    (∀ H, (eval H (erase (Round156.campaign D))).2.1.hashCalls ≤ 1) ∧
    (∀ H, Round75.samplerReads H (Round156.campaign D) = 2) ∧
    CollisionTarget (Round156.campaign D) 0 (2*Round89.cellCount 18+1264)
      (Round159.collisionEps (2*Round89.cellCount 18+1264)) ∧
    mass (Round156.campaign D) Round67.DuplicateHonestLeaf = 1 ∧
    ¬ DuplicateTarget (Round156.campaign D) (duplicateEps leafCensus) := by
  refine ⟨Round156.provider,Round156.law,Round156.sourceBudget,Round156.honest D,
    Round156.budget D,(fun H => (Round156.hashBudget D H).2),Round156.samplerTotal D,
    Round159.collision_target _ _ _ (Round156.budget D),Round156.duplicate_mass D,?_⟩
  rw [Round156.duplicate_target_iff]
  exact not_le_of_gt fixture_formula_small

/-- In particular the salt-vector domination cannot follow from those END
premises: the actual campaign has mass one, the candidate product mean < 1. -/
theorem salt_transport_counterexample (D : LiteralByteProtocol.Decoder) :
    ¬ mass (Round156.campaign D) Round67.DuplicateHonestLeaf ≤
      AspisV8R19.OracleResampling.mean (fun salt : Fin leafCensus → State =>
        if ∃ i j, i < j ∧ salt i = salt j then (1:ℚ) else 0) := by
  intro transport
  have upper := Round124.birthday_generic (A := State) leafCensus
  have bound : mass (Round156.campaign D) Round67.DuplicateHonestLeaf ≤
      duplicateEps leafCensus := by
    unfold duplicateEps
    apply le_trans transport
    convert upper using 1
    apply AspisV8R19.OracleResampling.mean_congr
    intro salt
    by_cases h : ∃ i j : Fin leafCensus, i < j ∧ salt i = salt j <;> simp [h]
  rw [Round156.duplicate_mass] at bound
  exact (not_le_of_gt fixture_formula_small) bound

/-- This identifies which added premise the mass-one campaign fails. -/
theorem round156_fails_fresh_inventory (D : LiteralByteProtocol.Decoder)
    (address : Fin leafCensus → Bytes)
    (coord : Fin leafCensus → CommitmentId × Tree × Nat) :
    ¬ FreshSaltInventory (Round156.campaign D) leafCensus address coord := by
  intro source
  exact (END_counterexample D).2.2.2.2.2.2.2.2.2
    (duplicate_target _ _ _ _ source)

/-- The unchanged accepting END satisfier meets the new numerical target,
with mass zero, on the same terminal-verifier experiment. -/
theorem round158_duplicate (D : LiteralByteProtocol.Decoder) :
    mass (Round158.T D) Round67.DuplicateHonestLeaf = 0 ∧
    DuplicateTarget (Round158.T D) (duplicateEps leafCensus) := by
  refine ⟨Round158.duplicate_mass _ D,?_⟩
  change mass (Round158.T D) Round67.DuplicateHonestLeaf ≤ duplicateEps leafCensus
  rw [show mass (Round158.T D) Round67.DuplicateHonestLeaf = 0 from Round158.duplicate_mass _ D]
  unfold duplicateEps
  positivity

theorem round158_average (D : LiteralByteProtocol.Decoder) :
    AverageDuplicateTarget (fun _ : Unit => Round158.T D) (duplicateEps leafCensus) := by
  change AspisV8R19.OracleResampling.mean (fun _ : Unit =>
    mass (Round158.T D) Round67.DuplicateHonestLeaf) ≤ duplicateEps leafCensus
  rw [AspisV8R19.OracleResampling.mean_const]
  exact (round158_duplicate D).2

/-- The numerical END conclusion holds on the earlier accepting satisfier.
This reuses its deterministic salt separation; it does not assert that the
fixture's indexed constant salts are fresh uniform oracle answers. -/
theorem round158_END (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    weakMass (erase (Round158.T D)) ≤ Round157.residualExpression + 3 +
      6 * (1049838 : ℚ)^2 / (256^32 : ℚ) + duplicateEps leafCensus := by
  have nonnegative : 0 ≤ duplicateEps leafCensus := by unfold duplicateEps; positivity
  exact (Round159.END_nonvacuity D coins).trans (le_add_of_nonneg_right nonnegative)

#print axioms fixture_formula_small
#print axioms END_counterexample
#print axioms salt_transport_counterexample
#print axioms round156_fails_fresh_inventory
#print axioms round158_duplicate
#print axioms round158_average
#print axioms round158_END
end AspisRR.Round160
end
