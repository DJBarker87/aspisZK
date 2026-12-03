import AspisRR170End
import AspisRR165TerminalEnd

/-! RR-SALT round 6, item 1: the END partition with the sampler census as an
upper bound.  Nothing of the earlier chain is edited: the equality
`samplerReads H T = Q_S` of rounds 75 to 170 is consumed in exactly one place
at mass level (the pointwise operational count of round 119), where the
integrand is bounded by the constant `Q_H + Q_S + 1111`.  An upper bound
suffices there. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt6
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open Round154
attribute [local instance] Classical.propDecidable

/-- Round 119's gate count with `samplerReads ≤ Q_S`. -/
theorem operational_count_le {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (Q_H Q_S : Nat) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T ≤ Q_S →
    AspisRR.Round117.gateCount (Round72.cuts H T [] []) ≤ Q_H + Q_S + 1111 := by
  intro T hb sb
  have h := AspisRR.Round119.operational_count H sample code nc pc adv D Q_H
    (Round75.samplerReads H T) hb rfl
  dsimp only [T] at *
  omega

/-- Round 165 (terminal-only) `accepted_residual_bound` with `≤ Q_S`. -/
theorem accepted_residual_bound_le (x0 : Public) (iv : State) (n c Q K Q_H Q_S : Nat)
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
    (∀ H, Round75.samplerReads H T ≤ Q_S) →
    (∀ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H T [] [])[j]? = some f →
      Round110.selector (Round105.prefixOfCut f) = some s →
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) →
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins r.2
        then (1 : ℚ) else 0) ≤
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22) := by
  intro T honest budget hashBudget samplerTotal ownerBound
  have sumBound := AspisRR.Round165.TerminalOnly.Round117.accepted_residual_sum x0 iv n c Q K
    sample runs code provider law sourceBudget nc pc adv D coins honest budget ownerBound
  apply le_trans sumBound
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  calc
    _ ≤ lazyMean (Round104.materialize T) emptyTable
        (fun _ => ((Q_H + Q_S + 1111 : Nat) : ℚ)) := by
      apply OracleProgramLawExt.lazyMean_le_of_eval
      intro H
      rw [Round104.materialize_eval]
      exact_mod_cast operational_count_le (Round56.oracle (run H T)) sample code nc pc adv D
        Q_H Q_S (hashBudget _) (samplerTotal _)
    _ = _ := FS.lazyMean_const _ _ _

/-- Round 165's `residual_bound_one` with `≤ Q_S`. -/
theorem residual_bound_one_le (x0 : Public) (iv : State) (n c Q Q_H Q_S : Nat)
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
    (∀ H, Round75.samplerReads H T ≤ Q_S) →
    mass T (AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins) ≤
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) := by
  intro T honest budget hashBudget samplerTotal
  apply accepted_residual_bound_le x0 iv n c Q 1 Q_H Q_S sample runs code provider law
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

/-- Round 170's `RR_end_collision_partition` with the census premise
`samplerReads H T ≤ Q_S` in place of `= Q_S`; every other premise and the
conclusion are unchanged. -/
theorem RR_end_collision_partition_le (x0 : Public) (iv : State) (n c Q Q_H Q_S N : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (eps_terminal eps_outside : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T ≤ Q_S) →
    Round160.FreshSaltInventory T N address coord →
    mass T (Round170.chargedTerminal D iv Q) ≤ eps_terminal → OutsideTarget T D eps_outside →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
      ((Q_H + Q_S + 1111 : Nat) : ℚ) *
        ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_terminal + Round159.collisionEps Q + eps_outside := by
  intro T honest budget hashBudget samplerTotal source terminal outside
  have pointwise (H : Bytes → State) : reused T coins (run H T) →
      _root_.AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins (run H T) ∨
      Round56.Collision iv Q (run H T) ∨ Round170.chargedTerminal D iv Q (run H T) ∨
      Round170.chargedOutside D iv Q (run H T) := by
    intro accepted
    by_cases col : Round56.Collision iv Q (run H T)
    · exact Or.inr (Or.inl col)
    by_cases term : Round164.TerminalArm D (run H T)
    · exact Or.inr (Or.inr (Or.inl ⟨term,col⟩))
    by_cases out : Round80.Outside2 D (run H T)
    · exact Or.inr (Or.inr (Or.inr ⟨out,col,term⟩))
    have old := Round165.TerminalOnly.reused_inclusion iv n c Q sample runs code provider law
      nc pc adv D coins honest budget H accepted
    rcases old with residual | termHit | colHit | dup | outsideHit
    · exact Or.inl residual
    · exact False.elim (term termHit)
    · exact False.elim (col colHit)
    · exact False.elim (col (Round170.duplicate_included_collision T iv Q N address coord source H
        (budget H) dup))
    · exact False.elim (out outsideHit)
  have union : mass T (reused T coins) ≤
      mass T (_root_.AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins) +
      mass T (Round56.Collision iv Q) + mass T (Round170.chargedTerminal D iv Q) +
      mass T (Round170.chargedOutside D iv Q) := by
    unfold mass
    rw [← lazyMean_add,← lazyMean_add,← lazyMean_add]
    apply OracleProgramLawExt.lazyMean_le_of_eval
    intro H
    rw [Round104.materialize_eval]
    have inc := pointwise H
    by_cases a : reused T coins (run H T) <;>
      by_cases r : _root_.AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins (run H T) <;>
      by_cases c' : Round56.Collision iv Q (run H T) <;>
      by_cases t' : Round170.chargedTerminal D iv Q (run H T) <;>
      by_cases o' : Round170.chargedOutside D iv Q (run H T) <;> simp_all <;> norm_num
  have outBound : mass T (Round170.chargedOutside D iv Q) ≤ eps_outside := by
    apply le_trans (show mass T (Round170.chargedOutside D iv Q) ≤ mass T (Round80.Outside2 D) from ?_)
    · exact outside
    · unfold mass
      apply OracleProgramLawExt.lazyMean_le_of_eval
      intro H
      rw [Round104.materialize_eval]
      by_cases h : Round170.chargedOutside D iv Q (run H T)
      · rw [ite_eq_left h,ite_eq_left h.1]
      · rw [ite_eq_right h]; split <;> norm_num
  have residual := residual_bound_one_le x0 iv n c Q Q_H Q_S
    sample runs code provider law sourceBudget nc pc adv D coins honest budget hashBudget samplerTotal
  have collision := Round159.collision_target T iv Q budget
  have endpoint := KSDomain.rr_failure_root_mass (Round47.own T) (erase T)
  rw [endpoint_reused_mass T coins] at endpoint
  change mass T (Round56.Collision iv Q) ≤ Round159.collisionEps Q at collision
  linarith

#print axioms operational_count_le
#print axioms accepted_residual_bound_le
#print axioms residual_bound_one_le
#print axioms RR_end_collision_partition_le
end AspisRR.RoundSalt6
end
