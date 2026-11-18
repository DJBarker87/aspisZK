import AspisRR154Mass

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round154
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- Round119's entire premise list, unchanged, followed by the five explicit targets. -/
theorem reused_accept_bound (x0 : Public) (iv : State) (n c Q K Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (eps_missing eps_collision eps_duplicate eps_outside eps_reuse : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    (∀ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H T [] [])[j]? = some f →
      Round110.selector (Round105.prefixOfCut f) = some s →
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) →
    MissingTarget T D eps_missing → CollisionTarget T iv Q eps_collision →
    DuplicateTarget T eps_duplicate → OutsideTarget T D eps_outside →
    ReuseTarget T D eps_reuse →
    mass T (reused T coins) ≤
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + eps_collision + eps_duplicate + eps_outside + eps_reuse := by
  intro T honest budget hashBudget samplerTotal ownerBound hm hc hd ho hr
  have residual := Round119.accepted_residual_bound x0 iv n c Q K Q_H Q_S
    sample runs code provider law sourceBudget nc pc adv D coins
    honest budget hashBudget samplerTotal ownerBound
  have union := reused_mass_composition T D iv Q coins
  change mass T (Round117.acceptedResidual D iv Q T coins) ≤ _ at residual
  unfold MissingTarget at hm
  unfold CollisionTarget at hc
  unfold DuplicateTarget at hd
  unfold OutsideTarget at ho
  unfold ReuseTarget at hr
  linarith

/-- Corrected KSDomain endpoint; fresh-root mass remains explicit. -/
theorem RR_end (x0 : Public) (iv : State) (n c Q K Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (eps_missing eps_collision eps_duplicate eps_outside eps_reuse : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    (∀ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H T [] [])[j]? = some f →
      Round110.selector (Round105.prefixOfCut f) = some s →
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) →
    MissingTarget T D eps_missing → CollisionTarget T iv Q eps_collision →
    DuplicateTarget T eps_duplicate → OutsideTarget T D eps_outside →
    ReuseTarget T D eps_reuse →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + eps_collision + eps_duplicate + eps_outside + eps_reuse := by
  intro T honest budget hashBudget samplerTotal ownerBound hm hc hd ho hr
  have reusedBound := reused_accept_bound x0 iv n c Q K Q_H Q_S sample runs code
    provider law sourceBudget nc pc adv D coins
    eps_missing eps_collision eps_duplicate eps_outside eps_reuse
    honest budget hashBudget samplerTotal ownerBound hm hc hd ho hr
  have endpoint := KSDomain.rr_failure_root_mass (Round47.own T) (erase T)
  rw [endpoint_reused_mass T coins] at endpoint
  linarith

#print axioms reused_accept_bound
#print axioms RR_end
end AspisRR.Round154
end
