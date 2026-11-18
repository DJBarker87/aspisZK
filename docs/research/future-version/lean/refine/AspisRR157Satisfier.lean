import AspisRR157Duplicate

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance Round154
attribute [local instance] Classical.propDecidable

/-- The complete endpoint conjunction, retaining its duplicate charge. -/
theorem campaign_satisfier (D : LiteralByteProtocol.Decoder) (iv : State) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) callCode ∧
    ConditionalTableLawFixed (Round47.simulator callRuns) 1 callCode ∧
    Round71.SourceOpeningBudget callCode ∧
    (∀ H, Round95.HonestRunsClassified callCode (run H (campaign D)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (campaign D))).1 ≤ 2*Round89.cellCount 18+1264) ∧
    (∀ H, (eval H (erase (campaign D))).2.1.hashCalls ≤ 1) ∧
    (∀ H, Round75.samplerReads H (campaign D) = 2) ∧
    (∀ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaign D) [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 1) ∧
    MissingTarget (campaign D) D 1 ∧ CollisionTarget (campaign D) iv (2*Round89.cellCount 18+1264) 1 ∧
    DuplicateTarget (campaign D) 0 ∧ OutsideTarget (campaign D) D 1 ∧ ReuseTarget (campaign D) D 1 :=
  ⟨call_provider,call_law,call_sourceBudget,honest D,budget D,fun H => (hashBudget D H).2,samplerTotal D,
    ownerBound D,Toy.mass_le_one _ _,Toy.mass_le_one _ _,duplicate_target D,
    Toy.mass_le_one _ _,Toy.mass_le_one _ _⟩

def residualExpression : ℚ := (1114:ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22)

/-- Positive residual expression with one actual adversary hash occurrence. -/
theorem residual_positive : 0 < residualExpression := by
  have num : 0 < Nat.choose 264 22 := Nat.choose_pos (by omega)
  have den : 0 < Nat.choose 262144 22 := Nat.choose_pos (by omega)
  exact mul_pos (by norm_num : (0:ℚ) < 1114)
    (div_pos (by exact_mod_cast num) (by exact_mod_cast den))

theorem END_instantiated (D : LiteralByteProtocol.Decoder) (iv : State) (coins : HonestIdeal.Coins) :
    weakMass (erase (campaign D)) ≤
      lazyMean (erase (campaign D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaign D)))) + residualExpression + 4 := by
  have result := Round156.RR_end_one Round155.fixedPublic iv 1 (Round89.cellCount 18+75)
    (2*Round89.cellCount 18+1264) 1 2 (Round155.sample Round155.fixedPublic) callRuns callCode
    call_provider call_law call_sourceBudget Round155.tape Round155.tape adv D coins 1 1 0 1 1
    (honest D) (budget D) (fun H => (hashBudget D H).2) (samplerTotal D)
    (Toy.mass_le_one _ _) (Toy.mass_le_one _ _) (duplicate_target D)
    (Toy.mass_le_one _ _) (Toy.mass_le_one _ _)
  change weakMass (erase (campaign D)) ≤
    lazyMean (erase (campaign D)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaign D)))) + residualExpression +
      1 + 1 + 0 + 1 + 1 at result
  linarith

#print axioms campaign_satisfier
#print axioms residual_positive
#print axioms END_instantiated
end AspisRR.Round157
end
