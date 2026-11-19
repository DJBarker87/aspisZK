import AspisRR170Partition

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round170
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open Round154
attribute [local instance] Classical.propDecidable

/-- A new composition on the same END experiment. A terminal estimate used
here need only cover the collision-free event; raw TerminalMissingTarget is
not asserted. Every existing structural premise is retained. -/
theorem RR_end_collision_partition (x0 : Public) (iv : State) (n c Q Q_H Q_S N : Nat)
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
    (∀ H, Round75.samplerReads H T = Q_S) →
    Round160.FreshSaltInventory T N address coord →
    mass T (chargedTerminal D iv Q) ≤ eps_terminal → OutsideTarget T D eps_outside →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
      ((Q_H + Q_S + 1111 : Nat) : ℚ) *
        ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_terminal + Round159.collisionEps Q + eps_outside := by
  intro T honest budget hashBudget samplerTotal source terminal outside
  have pointwise (H : Bytes → State) : reused T coins (run H T) →
      _root_.AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins (run H T) ∨
      Round56.Collision iv Q (run H T) ∨ chargedTerminal D iv Q (run H T) ∨
      chargedOutside D iv Q (run H T) := by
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
    · exact False.elim (col (duplicate_included_collision T iv Q N address coord source H (budget H) dup))
    · exact False.elim (out outsideHit)
  have union : mass T (reused T coins) ≤
      mass T (_root_.AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins) +
      mass T (Round56.Collision iv Q) + mass T (chargedTerminal D iv Q) +
      mass T (chargedOutside D iv Q) := by
    unfold mass
    rw [← lazyMean_add,← lazyMean_add,← lazyMean_add]
    apply OracleProgramLawExt.lazyMean_le_of_eval
    intro H
    rw [Round104.materialize_eval]
    have inc := pointwise H
    by_cases a : reused T coins (run H T) <;>
      by_cases r : _root_.AspisRR.Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins (run H T) <;>
      by_cases c' : Round56.Collision iv Q (run H T) <;>
      by_cases t' : chargedTerminal D iv Q (run H T) <;>
      by_cases o' : chargedOutside D iv Q (run H T) <;> simp_all <;> norm_num
  have outBound : mass T (chargedOutside D iv Q) ≤ eps_outside := by
    apply le_trans (show mass T (chargedOutside D iv Q) ≤ mass T (Round80.Outside2 D) from ?_)
    · exact outside
    · unfold mass
      apply OracleProgramLawExt.lazyMean_le_of_eval
      intro H
      rw [Round104.materialize_eval]
      by_cases h : chargedOutside D iv Q (run H T)
      · rw [if_pos h,if_pos h.1]
      · rw [if_neg h]; split <;> norm_num
  have residual := Round165.TerminalOnly.residual_bound_one x0 iv n c Q Q_H Q_S
    sample runs code provider law sourceBudget nc pc adv D coins honest budget hashBudget samplerTotal
  have collision := Round159.collision_target T iv Q budget
  have endpoint := KSDomain.rr_failure_root_mass (Round47.own T) (erase T)
  rw [endpoint_reused_mass T coins] at endpoint
  change mass T (Round56.Collision iv Q) ≤ Round159.collisionEps Q at collision
  linarith

#print axioms RR_end_collision_partition
end AspisRR.Round170
end
