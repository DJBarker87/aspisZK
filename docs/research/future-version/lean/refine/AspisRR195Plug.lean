import AspisRR195End
import AspisRR191End

/-! Round 195, item 3 (plug): round 191's consumer `RR_end_collision_partition_N`,
averaged over the tape. It is applied unchanged to every tape `extTape t`; its
`OutsideTarget` premise is instantiated at the tape's own Outside mass (which
discharges it by `le_refl`), and the mean of those masses over the tape is bounded
by `average_outside`. The other premises of round 191's theorem are kept as
per-tape hypotheses, exactly as there. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round195
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open AspisRR.Round191 AspisRR.Round194
open Round154
attribute [local instance] Classical.propDecidable

theorem RR_end_collision_partition_N_average {n : Nat} (hn : n ≤ 256) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (address : (Fin n → State) → Fin (n * 262144) → Bytes)
    (coord : (Fin n → State) → Fin (n * 262144) →
      CommitmentId × PVSim.Round23.Provenance.Tree × Nat)
    (eps_terminal : ℚ) (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (honest : ∀ (t : Fin n → State) (H : Bytes → State),
      Round95.HonestRunsClassified (callCodeN (extTape t)) (run H (genN (extTape t) C D)).2.2.2)
    (budget : ∀ (t : Fin n → State) (H : Bytes → State),
      firstReads emptyTable (eval H (erase (genN (extTape t) C D))).1 ≤ Q)
    (advBudget : ∀ (t : Fin n → State) (H : Bytes → State),
      ((run H (VisitTrace.game (sampleN (extTape t)) (callCodeN (extTape t)) Round155.tape
        Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.adversary)).length ≤ Q_H)
    (inventory : ∀ t : Fin n → State,
      Round160.FreshSaltInventory (genN (extTape t) C D) (n * 262144) (address t) (coord t))
    (terminal : ∀ t : Fin n → State,
      mass (genN (extTape t) C D) (Round170.chargedTerminal D iv Q) ≤ eps_terminal) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      mean (fun t : Fin n → State => lazyMean (erase (genN (extTape t) C D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_terminal + Round159.collisionEps Q +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 := by
  have pt := fun t : Fin n → State =>
    RR_end_collision_partition_N (extTape t) C D iv Q Q_H coins (address t) (coord t)
      eps_terminal (mass (genN (extTape t) C D) (Round80.Outside2 D)) (honest t) (budget t)
      (advBudget t) (inventory t) (terminal t) (le_refl _)
  have outs := average_outside hn C D Qv viewBudget
  have step := FS.mean_mono pt
  have e : mean (fun t : Fin n → State => lazyMean (erase (genN (extTape t) C D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D)))) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_terminal + Round159.collisionEps Q +
      mass (genN (extTape t) C D) (Round80.Outside2 D)) =
      mean (fun t : Fin n → State => lazyMean (erase (genN (extTape t) C D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_terminal + Round159.collisionEps Q +
      mean (fun t : Fin n → State => mass (genN (extTape t) C D) (Round80.Outside2 D)) := by
    simp only [mean_add', mean_const]
  rw [e] at step
  linarith

#print axioms RR_end_collision_partition_N_average
end AspisRR.Round195
end
