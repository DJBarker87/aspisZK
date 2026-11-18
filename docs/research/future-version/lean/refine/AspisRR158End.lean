import AspisRR158Masses

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round158
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRefine OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable

/-- A same-statement replay cannot inhabit the unchanged reused-accept event. -/
theorem same_statement_replay (r : AspisRR.Run) (coins : HonestIdeal.Coins)
    (produced : AspisRR.Run → List State) (same : r.2.1.forgery.statement ∈ r.2.1.queried) :
    ¬ RootSplit.ReusedAccept produced r coins := fun h => h.2.1 same

theorem mass_nonnegative (P : Trace SRun (Outcome × Bool)) (E : Round56.Observation → Prop) :
    0 ≤ mass P E := by
  have h : lazyMean (Round104.materialize P) emptyTable (fun _ => (0:ℚ)) ≤ mass P E := by
    unfold mass
    apply OracleProgramLawExt.lazyMean_le_of_eval
    intro H
    split <;> norm_num
  simpa only [FS.lazyMean_const] using h

/-- The unneeded charged masses have certified numerical intervals, not
assertions that they occur. The collision and duplicate masses are separate. -/
theorem other_charged_intervals (D : LiteralByteProtocol.Decoder) :
    (0 ≤ mass (T D) (Round64.MissingLabelSHA2 D) ∧ mass (T D) (Round64.MissingLabelSHA2 D) ≤ 1) ∧
    (0 ≤ mass (T D) (Round80.Outside2 D) ∧ mass (T D) (Round80.Outside2 D) ≤ 1) ∧
    (0 ≤ mass (T D) (Round56.Reuse D) ∧ mass (T D) (Round56.Reuse D) ≤ 1) :=
  ⟨⟨mass_nonnegative _ _,Toy.mass_le_one _ _⟩,
    ⟨mass_nonnegative _ _,Toy.mass_le_one _ _⟩,⟨mass_nonnegative _ _,Toy.mass_le_one _ _⟩⟩

theorem acceptance_mass_eq (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    mass (T D) (fun z => z.2.1.2 = true) = mass (T D) (reused (T D) coins) := by
  unfold mass
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  rw [Round104.materialize_eval]
  have eq := reused_iff_accepts D H coins
  rw [← run_projection] at eq
  simp only [eq]
  by_cases ok : (run H (T D)).2.1.2 = true
  · simp only [if_pos ok]
  · simp only [if_neg ok]

theorem fresh_mass (D : LiteralByteProtocol.Decoder) :
    lazyMean (erase (T D)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T D)))) = 0 := by
  have noFresh (H : Bytes → State) (c : HonestIdeal.Coins) :
      ¬ RootSplit.FreshKS (Round47.own (T D)) (eval H (erase (T D))) c := by
    rintro ⟨⟨ok,_⟩,fresh⟩
    have h := accepts_reused D H c ok
    rw [reused,run_projection] at h
    exact fresh h.2.2
  calc
    _ = lazyMean (erase (T D)) emptyTable (fun _ => (0:ℚ)) := by
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      unfold HonestIdeal.coinScore
      have each : ∀ c : HonestIdeal.Coins,
          HonestIdeal.indicator (RootSplit.FreshKS (Round47.own (T D))
            (eval H (erase (T D)))) c = 0 := fun c => if_neg (noFresh H c)
      simp only [each,mean_const]
    _ = 0 := FS.lazyMean_const _ _ _

/-- All unchanged END premises on this one accepting campaign. -/
theorem campaign_satisfier (D : LiteralByteProtocol.Decoder) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) callCode ∧
    ConditionalTableLawFixed (Round47.simulator Round157.callRuns) 1 callCode ∧
    Round71.SourceOpeningBudget callCode ∧
    (∀ H, Round95.HonestRunsClassified callCode (run H (T D)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (T D))).1 ≤ Q) ∧
    (∀ H, (eval H (erase (T D))).2.1.hashCalls ≤ 1) ∧
    (∀ H, Round75.samplerReads H (T D) = 2) ∧
    (∀ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (T D) [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 1) ∧
    MissingTarget (T D) D 1 ∧ CollisionTarget (T D) 0 Q (BinCombinedMerkleCollision.kappa Q) ∧
    DuplicateTarget (T D) 0 ∧ OutsideTarget (T D) D 1 ∧ ReuseTarget (T D) D 1 :=
  ⟨Round157.call_provider,Round157.call_law,Round157.call_sourceBudget,honest _ D,budget _ D,
    fun H => (hashBudget _ D H).2,samplerTotal _ D,ownerBound _ D,Toy.mass_le_one _ _,
    (collision_mass_bounds D).2,by rw [DuplicateTarget,T,duplicate_mass],Toy.mass_le_one _ _,Toy.mass_le_one _ _⟩

theorem END_instantiated (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    weakMass (erase (T D)) ≤ Round157.residualExpression + 3 + BinCombinedMerkleCollision.kappa Q := by
  have result := Round156.RR_end_one Round155.fixedPublic 0 1 (Round89.cellCount 18+75)
    Q 1 2 (Round155.sample Round155.fixedPublic) Round157.callRuns callCode
    Round157.call_provider Round157.call_law Round157.call_sourceBudget
    Round155.tape Round155.tape (adv (acceptedInput D)) D coins 1 (BinCombinedMerkleCollision.kappa Q) 0 1 1
    (honest _ D) (budget _ D) (fun H => (hashBudget _ D H).2) (samplerTotal _ D)
    (Toy.mass_le_one _ _) (collision_mass_bounds D).2
    (by change mass (campaign (acceptedInput D) D) Round67.DuplicateHonestLeaf ≤ 0
        rw [duplicate_mass]) (Toy.mass_le_one _ _) (Toy.mass_le_one _ _)
  change weakMass (erase (T D)) ≤
    lazyMean (erase (T D)) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T D)))) +
      Round157.residualExpression + 1 + BinCombinedMerkleCollision.kappa Q + 0 + 1 + 1 at result
  rw [fresh_mass] at result
  linarith

/-- Positive reused acceptance exercises the charged inclusion; the residual
branch is empty because every accepted run is in the original collision event. -/
theorem real_shaped_satisfier (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    0 < mass (T D) (reused (T D) coins) ∧
    mass (T D) (Round117.acceptedResidual D 0 Q (T D) coins) = 0 ∧
    0 < mass (T D) (Round56.Collision 0 Q) ∧
    mass (T D) Round67.DuplicateHonestLeaf = 0 ∧
    (∃ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (T D) [] [])[j]? = some cut ∧ cut.origin = .verifier ∧
      Round110.selector (Round105.prefixOfCut cut) = some s ∧
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 = 1) :=
  ⟨lt_of_lt_of_le delta_positive (reused_mass_bounds D coins).1,residual_mass D coins,
    lt_of_lt_of_le delta_positive (collision_mass_bounds D).1,duplicate_mass _ D,selected_cut _ D⟩

#print axioms same_statement_replay
#print axioms mass_nonnegative
#print axioms other_charged_intervals
#print axioms acceptance_mass_eq
#print axioms fresh_mass
#print axioms campaign_satisfier
#print axioms END_instantiated
#print axioms real_shaped_satisfier
end AspisRR.Round158
end
