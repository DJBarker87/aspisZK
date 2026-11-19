import AspisRR161Positive

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round161
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

open Round154
attribute [local irreducible] fixtureParsed Round158.acceptedInput

/-- A genuine positive mass, not a manually assembled observation. -/
theorem fixture_reuse_positive (D : LiteralByteProtocol.Decoder) :
    0 < mass (Round158.campaign (fixtureInput D) D) (Round56.Reuse D) := by
  unfold mass
  apply Round158.atom_positive _ AspisRefine.HonestCausalSchedule.H
  rw [Round104.materialize_eval]
  exact fixture_witness D

/-- Explicit atom lower bound and same-oracle gate upper bound. -/
theorem fixture_mass_bounds (D : LiteralByteProtocol.Decoder) :
    Round158.delta ≤ mass (Round158.campaign (fixtureInput D) D) (Round56.Reuse D) ∧
    mass (Round158.campaign (fixtureInput D) D) (Round56.Reuse D) ≤
      1 / (Fintype.card State : ℚ) := by
  let T := Round158.campaign (fixtureInput D) D
  let H := AspisRefine.HonestCausalSchedule.H
  have hit : Round56.Reuse D (eval H (Round104.materialize T)).2 := by
    rw [Round104.materialize_eval]
    exact fixture_witness D
  have atom := Round158.atom_bound (Round104.materialize T) H (Round56.Reuse D) hit
  have cap : firstReads emptyTable (eval H (Round104.materialize T)).1 ≤ Round158.Q := by
    rw [Round104.materialize_eval,congrArg Prod.fst (run_projection H T)]
    exact Round158.budget _ D H
  have small : 1 / (Fintype.card State : ℚ) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast Fintype.card_pos (α := State)
  have lower := pow_le_pow_of_le_one (by positivity : (0:ℚ) ≤ 1/(Fintype.card State:ℚ)) small cap
  rw [AspisV8R19.UniformStateFirstHit.state_card,Nat.cast_pow,Nat.cast_ofNat] at lower atom
  exact ⟨lower.trans atom,fixture_reuse_bound _ D⟩

theorem fixture_fails_inventory (D : LiteralByteProtocol.Decoder) :
    ¬ ParsedLeafInventory (Round158.campaign (fixtureInput D) D) := by
  intro inventory
  exact Round158.no_duplicate (fixtureInput D) D AspisRefine.HonestCausalSchedule.H
    (reuse_included_duplicate _ D inventory _ (fixture_witness D))

/-- All END structural premises survive. Reuse has positive mass while the
duplicate event has zero mass; hence neither a zero reuse charge nor the
missing owner inventory follows from those premises. -/
theorem END_counterexample (D : LiteralByteProtocol.Decoder) :
    let T := Round158.campaign (fixtureInput D) D
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) Round158.callCode ∧
    ConditionalTableLawFixed (Round47.simulator Round157.callRuns) 1 Round158.callCode ∧
    Round71.SourceOpeningBudget Round158.callCode ∧
    (∀ H, Round95.HonestRunsClassified Round158.callCode (run H T).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ 2*Round89.cellCount 18+1264) ∧
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ 1) ∧
    (∀ H, Round75.samplerReads H T = 2) ∧
    (∀ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H T [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 1) ∧
    mass T Round67.DuplicateHonestLeaf = 0 ∧
    0 < mass T (Round56.Reuse D) ∧ ¬ ReuseTarget T D 0 ∧ ¬ ParsedLeafInventory T := by
  intro T
  refine ⟨Round157.call_provider,Round157.call_law,Round157.call_sourceBudget,
    Round158.honest _ D,Round158.budget _ D,(fun H => (Round158.hashBudget _ D H).2),
    Round158.samplerTotal _ D,Round158.ownerBound _ D,Round158.duplicate_mass _ D,
    fixture_reuse_positive D,not_le_of_gt (fixture_reuse_positive D),fixture_fails_inventory D⟩

/-- The proposed shortcut through the duplicate target is false on the
consumer's own experiment, even with the whole END conjunction satisfied. -/
theorem reuse_not_dominated_by_duplicate (D : LiteralByteProtocol.Decoder) :
    ¬ mass (Round158.campaign (fixtureInput D) D) (Round56.Reuse D) ≤
      mass (Round158.campaign (fixtureInput D) D) Round67.DuplicateHonestLeaf := by
  rw [Round158.duplicate_mass]
  exact not_le_of_gt (fixture_reuse_positive D)

/-- Same accepting satisfier; the two new target values are both numerical
consequences, without claiming fresh oracle salts for its deterministic census. -/
theorem round158_END (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    weakMass (erase (Round158.T D)) ≤ Round157.residualExpression + 2 +
      Round159.collisionEps Round158.Q +
      Round160.duplicateEps Round160.leafCensus + Round160.duplicateEps Round160.leafCensus := by
  have result := Round159.RR_end_one_collision Round155.fixedPublic 0 1 (Round89.cellCount 18+75)
    Round158.Q 1 2 (Round155.sample Round155.fixedPublic) Round157.callRuns Round158.callCode
    Round157.call_provider Round157.call_law Round157.call_sourceBudget Round155.tape Round155.tape
    (Round158.adv (Round158.acceptedInput D)) D coins 1
    (Round160.duplicateEps Round160.leafCensus) 1 (Round160.duplicateEps Round160.leafCensus)
    (Round158.honest _ D) (Round158.budget _ D) (fun H => (Round158.hashBudget _ D H).2)
    (Round158.samplerTotal _ D) (Toy.mass_le_one _ _) (Round160.round158_duplicate D).2
    (Toy.mass_le_one _ _) (round158_reuse D)
  change weakMass (erase (Round158.T D)) ≤
    lazyMean (erase (Round158.T D)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round158.T D)))) +
      Round157.residualExpression + 1 + Round159.collisionEps Round158.Q +
      Round160.duplicateEps Round160.leafCensus + 1 + Round160.duplicateEps Round160.leafCensus at result
  rw [Round158.fresh_mass] at result
  linarith

#print axioms fixture_reuse_positive
#print axioms fixture_mass_bounds
#print axioms fixture_fails_inventory
#print axioms END_counterexample
#print axioms reuse_not_dominated_by_duplicate
#print axioms round158_END
#print axioms encoded_repeat
#print axioms zero_m31_bytes
#print axioms zero_qm31_bytes
#print axioms zero_slot_bytes
#print axioms stored_leaf
end AspisRR.Round161
end
