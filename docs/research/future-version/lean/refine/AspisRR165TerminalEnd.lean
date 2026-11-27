import AspisRR165Bound
import AspisRR165End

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

/-- The corrected consumer charges only recovery needed by checked openings. -/
def TerminalMissingTarget (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (eps : ℚ) : Prop :=
  mass T (Round164.TerminalArm D) ≤ eps

def AverageTerminalMissingTarget {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (T : Tape → Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (eps : ℚ) : Prop :=
  averageMass T (fun _ => Round164.TerminalArm D) ≤ eps

theorem reused_inclusion (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    ∀ H, reused T coins (run H T) →
      Round117.acceptedResidual D iv Q T coins (run H T) ∨
      Round164.TerminalArm D (run H T) ∨ Round56.Collision iv Q (run H T) ∨
      Round67.DuplicateHonestLeaf (run H T) ∨ Round80.Outside2 D (run H T) := by
  intro T honest budget H a
  by_cases m : Round164.TerminalArm D (run H T)
  · exact Or.inr (Or.inl m)
  by_cases col : Round56.Collision iv Q (run H T)
  · exact Or.inr (Or.inr (Or.inl col))
  by_cases dup : Round67.DuplicateHonestLeaf (run H T)
  · exact Or.inr (Or.inr (Or.inr (Or.inl dup)))
  by_cases o : Round80.Outside2 D (run H T)
  · exact Or.inr (Or.inr (Or.inr (Or.inr o)))
  have noReuse : ¬ Round56.Reuse D (run H T) := by
    intro reuse
    exact dup (_root_.AspisRR.Round162.accepted_reuse_included_duplicate H iv n c Q
      sample runs code provider law nc pc adv D (honest H) (budget H) ⟨a.1,reuse⟩ col)
  exact Or.inl ⟨a,m,col,dup,o,noReuse⟩

theorem reused_mass_composition (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    mass T (Round154.reused T coins) ≤
      mass T (_root_.AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins) +
      mass T (Round164.TerminalArm D) + mass T (Round56.Collision iv Q) +
      mass T Round67.DuplicateHonestLeaf + mass T (Round80.Outside2 D) := by
  intro T honest budget
  unfold mass
  rw [← lazyMean_add,← lazyMean_add,← lazyMean_add,← lazyMean_add]
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [Round104.materialize_eval]
  have inclusion : Round154.reused T coins (run H T) →
      ¬ Round56.Collision iv Q (run H T) →
      ¬ Round67.DuplicateHonestLeaf (run H T) → ¬ Round56.Reuse D (run H T) := by
    intro a col dup reuse
    exact dup (_root_.AspisRR.Round162.accepted_reuse_included_duplicate H iv n c Q sample runs code provider law
      nc pc adv D (honest H) (budget H) ⟨a.1,reuse⟩ col)
  by_cases a : Round154.reused T coins (run H T) <;>
    by_cases m : Round164.TerminalArm D (run H T) <;>
    by_cases col : Round56.Collision iv Q (run H T) <;>
    by_cases dup : Round67.DuplicateHonestLeaf (run H T) <;>
    by_cases o : Round80.Outside2 D (run H T) <;>
    simp_all [_root_.AspisRR.Round165.TerminalOnly.Round117.acceptedResidual,Round154.reused] <;> norm_num

theorem residual_bound_one (x0 : Public) (iv : State) (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
     :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    mass T (_root_.AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins) ≤
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) := by
  intro T honest budget hashBudget samplerTotal
  apply _root_.AspisRR.Round165.TerminalOnly.Round119.accepted_residual_bound x0 iv n c Q 1 Q_H Q_S sample runs code provider law
    sourceBudget nc pc adv D coins honest budget hashBudget samplerTotal
  intro H j f s hit _selected
  obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? hit)).2
  have whole : (run H T).2.2.2 = f.beforeCalls ++ tail := by simpa using split
  have structuredVisits : Round69.StructuredVisits H T := by
    apply Round69.structured_seq H _ _ (Round69.structured_game H sample code
      (honest H).1.1.1.2 nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
      (by intro a v h; cases h))
    apply Round69.structured_lift; trivial
  apply Round156.k_le_one _ (Round156.instance_prefix _ tail (by rw [← whole]; exact (honest H).2))
  intro v mem
  apply Round69.structured_member H T structuredVisits v
  rw [whole]
  exact List.mem_append_left _ mem


theorem RR_end_one_collision_charged (x0 : Public) (iv : State) (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (eps_missing eps_duplicate eps_outside : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    TerminalMissingTarget T D eps_missing →
    DuplicateTarget T eps_duplicate → OutsideTarget T D eps_outside →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + Round159.collisionEps Q + eps_duplicate + eps_outside := by
  intro T honest budget hashBudget samplerTotal hm hd ho
  have residual := residual_bound_one x0 iv n c Q Q_H Q_S sample runs code provider law sourceBudget
    nc pc adv D coins honest budget hashBudget samplerTotal
  have union := reused_mass_composition iv n c Q sample runs code provider law nc pc adv D coins honest budget
  have endpoint := KSDomain.rr_failure_root_mass (Round47.own T) (erase T)
  rw [endpoint_reused_mass T coins] at endpoint
  have collision := Round159.collision_target T iv Q budget
  unfold TerminalMissingTarget at hm
  unfold DuplicateTarget at hd
  unfold OutsideTarget at ho
  unfold CollisionTarget at collision
  linarith

theorem RR_end_one_collision_duplicate_reuse (x0 : Public) (iv : State) (n c Q Q_H Q_S N : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (eps_missing eps_outside : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    TerminalMissingTarget T D eps_missing →
    Round160.FreshSaltInventory T N address coord → OutsideTarget T D eps_outside →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + Round159.collisionEps Q + Round160.duplicateEps N + eps_outside := by
  intro T honest budget hashBudget samplerTotal hm salts ho
  exact RR_end_one_collision_charged x0 iv n c Q Q_H Q_S sample runs code provider law sourceBudget
    nc pc adv D coins eps_missing (Round160.duplicateEps N) eps_outside honest budget hashBudget
    samplerTotal hm (Round160.duplicate_target T N address coord salts) ho

#print axioms reused_inclusion
#print axioms reused_mass_composition
#print axioms residual_bound_one
#print axioms RR_end_one_collision_charged
#print axioms RR_end_one_collision_duplicate_reuse
end AspisRR.Round165.TerminalOnly
end
