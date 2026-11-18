import AspisRR156K
import AspisRR154Bound

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round156
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open Round154
attribute [local instance] Classical.propDecidable

theorem RR_end_one (x0 : Public) (iv : State) (n c Q Q_H Q_S : Nat)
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
    MissingTarget T D eps_missing → CollisionTarget T iv Q eps_collision →
    DuplicateTarget T eps_duplicate → OutsideTarget T D eps_outside →
    ReuseTarget T D eps_reuse →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + eps_collision + eps_duplicate + eps_outside + eps_reuse := by
  intro T honest budget hashBudget samplerTotal hm hc hd ho hr
  apply Round154.RR_end x0 iv n c Q 1 Q_H Q_S sample runs code provider law sourceBudget
    nc pc adv D coins eps_missing eps_collision eps_duplicate eps_outside eps_reuse
    honest budget hashBudget samplerTotal _ hm hc hd ho hr
  intro H j f s hit _selected
  obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? hit)).2
  have whole : (run H T).2.2.2 = f.beforeCalls ++ tail := by simpa using split
  have structuredVisits : Round69.StructuredVisits H T := by
    apply Round69.structured_seq H _ _ (Round69.structured_game H sample code
      (honest H).1.1.1.2 nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
      (by intro a v h; cases h))
    apply Round69.structured_lift; trivial
  apply k_le_one _ (instance_prefix _ tail (by rw [← whole]; exact (honest H).2))
  intro v mem
  apply Round69.structured_member H T structuredVisits v
  rw [whole]
  exact List.mem_append_left _ mem

#print axioms RR_end_one
end AspisRR.Round156
end
