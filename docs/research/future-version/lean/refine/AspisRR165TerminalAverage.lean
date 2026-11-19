import AspisRR165TerminalEnd

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round165.TerminalOnly
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open AspisOneTx OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable


open Round154

theorem RR_end_average_collision_duplicate_reuse {Tape : Type} [Fintype Tape] [Nonempty Tape] (x0 : Public) (iv : State) (n c Q Q_H Q_S N : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Tape → Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (address : Tape → Fin N → Bytes) (coord : Tape → Fin N → CommitmentId × Tree × Nat)
    (eps_missing eps_outside : ℚ) :
    let T := fun t => VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code (nc t) (pc t) adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ t H, Round95.HonestRunsClassified code (run H (T t)).2.2.2) →
    (∀ t H, firstReads emptyTable (eval H (erase (T t))).1 ≤ Q) →
    (∀ t H, (eval H (erase (T t))).2.1.hashCalls ≤ Q_H) →
    (∀ t H, Round75.samplerReads H (T t) = Q_S) →
    AverageTerminalMissingTarget T D eps_missing → AverageOutsideTarget T D eps_outside →
    (∀ t, Round160.FreshSaltInventory (T t) N (address t) (coord t)) →
    AspisV8R19.OracleResampling.mean (fun t => weakMass (erase (T t))) ≤
      AspisV8R19.OracleResampling.mean (fun t => lazyMean (erase (T t)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T t))))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + Round159.collisionEps Q + Round160.duplicateEps N + eps_outside := by
  intro T honest budget hashBudget samplerTotal hm ho salts
  have residual : averageMass T (fun t => _root_.AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q (T t) coins) ≤
      ((Q_H + Q_S + 1111 : Nat) : ℚ) *
        ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) := by
    exact (LazyContext.mean_mono (fun t => residual_bound_one x0 iv n c Q Q_H Q_S sample runs code
      provider law sourceBudget (nc t) (pc t) adv D coins (honest t) (budget t) (hashBudget t)
      (samplerTotal t))).trans (le_of_eq (AspisV8R19.OracleResampling.mean_const _))
  have union := LazyContext.mean_mono (fun t => reused_mass_composition iv n c Q sample runs code
    provider law (nc t) (pc t) adv D coins (honest t) (budget t))
  simp only [HonestIdeal.mean_add] at union
  have endpoint := LazyContext.mean_mono (fun t =>
    KSDomain.rr_failure_root_mass (Round47.own (T t)) (erase (T t)))
  simp only [endpoint_reused_mass _ coins,HonestIdeal.mean_add] at endpoint
  have collision := Round159.average_collision_target T iv Q budget
  have duplicate := Round160.average_duplicate_target T N address coord salts
  unfold AverageTerminalMissingTarget averageMass at hm
  unfold AverageOutsideTarget averageMass at ho
  unfold AverageCollisionTarget averageMass at collision
  unfold AverageDuplicateTarget averageMass at duplicate
  unfold averageMass at residual
  linarith

#print axioms RR_end_average_collision_duplicate_reuse
end AspisRR.Round165.TerminalOnly
end
