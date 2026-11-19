import AspisRR119AcceptedBound
import AspisRR165Sum

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round165.TerminalOnly.Round119
open AspisRR.Round119
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

theorem accepted_residual_bound (x0 : Public) (iv : State) (n c Q K Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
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
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins r.2 then (1 : ℚ) else 0) ≤
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22) := by
  intro T honest budget hashBudget samplerTotal ownerBound
  have sumBound := AspisRR.Round165.TerminalOnly.Round117.accepted_residual_sum x0 iv n c Q K sample runs code
    provider law sourceBudget nc pc adv D coins honest budget ownerBound
  apply le_trans sumBound
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  calc
    _ ≤ lazyMean (Round104.materialize T) emptyTable
        (fun _ => ((Q_H + Q_S + 1111 : Nat) : ℚ)) := by
      apply OracleProgramLawExt.lazyMean_le_of_eval
      intro H
      rw [Round104.materialize_eval]
      exact_mod_cast operational_count (Round56.oracle (run H T)) sample code nc pc adv D
        Q_H Q_S (hashBudget _) (samplerTotal _)
    _ = _ := FS.lazyMean_const _ _ _


#print axioms accepted_residual_bound
end AspisRR.Round165.TerminalOnly.Round119
end
