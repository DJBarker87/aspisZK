import AspisRR196_195End
import AspisRR196_191End

/-! Round 196, item 2 (plug): round 191's consumer `RR_end_collision_partition_N`
(here `AspisRR.Round196.RR_end_collision_partition_N`, the same statement over the
fixture without a call counter), averaged over the tape for every number of calls `n`.
The consumer is applied unchanged to every tape `extTape t` whose `n` seeds are pairwise
distinct; its `OutsideTarget` premise is instantiated at the tape's own Outside mass
(discharged by `le_refl`). The tapes with a repeated seed are charged their total mass,
at most `C(n,2) / 2^256` (`seeds_not_injective`), once. The per-tape premises of the
consumer are required only for the tapes with distinct seeds. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196
open Round154
attribute [local instance] Classical.propDecidable

theorem weakMass_le_one (P : Program Bytes State (Outcome × Bool)) : weakMass P ≤ 1 := by
  unfold weakMass
  refine (AspisRR.LazyContext.bounds P _ _ (fun r => ?_)).2
  constructor
  · refine le_trans (le_of_eq ?_) (FS.mean_mono (f := fun _ => (0 : ℚ))
      (fun c => by split <;> norm_num))
    rw [mean_const]
  · refine le_trans (FS.mean_mono (g := fun _ => (1 : ℚ)) (fun c => by split <;> norm_num))
      (le_of_eq ?_)
    rw [mean_const]

theorem RR_end_collision_partition_N_average {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (address : (Fin n → State) → Fin (n * 262144) → Bytes)
    (coord : (Fin n → State) → Fin (n * 262144) →
      CommitmentId × PVSim.Round23.Provenance.Tree × Nat)
    (eps_terminal : ℚ) (h_eps : 0 ≤ eps_terminal) (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (honest : ∀ (t : Fin n → State), Function.Injective t → ∀ (H : Bytes → State),
      Round95.HonestRunsClassified (callCodeN (extTape t)) (run H (genN (extTape t) C D)).2.2.2)
    (budget : ∀ (t : Fin n → State), Function.Injective t → ∀ (H : Bytes → State),
      firstReads emptyTable (eval H (erase (genN (extTape t) C D))).1 ≤ Q)
    (advBudget : ∀ (t : Fin n → State), Function.Injective t → ∀ (H : Bytes → State),
      ((run H (VisitTrace.game (sampleN (extTape t)) (callCodeN (extTape t)) Round155.tape
        Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.adversary)).length ≤ Q_H)
    (inventory : ∀ t : Fin n → State, Function.Injective t →
      Round160.FreshSaltInventory (genN (extTape t) C D) (n * 262144) (address t) (coord t))
    (terminal : ∀ t : Fin n → State, Function.Injective t →
      mass (genN (extTape t) C D) (Round170.chargedTerminal D iv Q) ≤ eps_terminal) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      mean (fun t : Fin n → State => if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_terminal + Round159.collisionEps Q +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 +
      (n.choose 2 : ℚ) / (2 : ℚ)^256 := by
  have nn1 : (0 : ℚ) ≤ ((Q_H + QSc n + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) := by positivity
  have nn2 : (0 : ℚ) ≤ Round159.collisionEps Q := by unfold Round159.collisionEps; positivity
  have pt : ∀ t : Fin n → State, weakMass (erase (genN (extTape t) C D)) ≤
      ((if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) +
      (((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
        eps_terminal + Round159.collisionEps Q)) +
      (if GoodTape n (extTape t) then
        mass (genN (extTape t) C D) (Round80.Outside2 D) else 0) +
      (if Function.Injective t then (0 : ℚ) else 1) := by
    intro t
    by_cases hg : Function.Injective t
    · have hg' : GoodTape n (extTape t) := (goodTape_extTape t).mpr hg
      have step := RR_end_collision_partition_N (extTape t) C D iv Q Q_H coins (address t)
        (coord t) eps_terminal (mass (genN (extTape t) C D) (Round80.Outside2 D))
        (honest t hg) (budget t hg) (advBudget t hg) (inventory t hg) (terminal t hg)
        (le_refl _)
      rw [if_pos hg, if_pos hg', if_pos hg]
      linarith
    · have hg' : ¬ GoodTape n (extTape t) := fun h => hg ((goodTape_extTape t).mp h)
      rw [if_neg hg, if_neg hg', if_neg hg]
      have := weakMass_le_one (erase (genN (extTape t) C D))
      linarith
  have outs := average_outside C D Qv viewBudget
  have seed := seeds_not_injective n
  calc mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D)))
      ≤ mean (fun t : Fin n → State =>
        ((if Function.Injective t then
          lazyMean (erase (genN (extTape t) C D)) emptyTable
            (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
          else 0) +
        (((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
          eps_terminal + Round159.collisionEps Q)) +
        (if GoodTape n (extTape t) then
          mass (genN (extTape t) C D) (Round80.Outside2 D) else 0) +
        (if Function.Injective t then (0 : ℚ) else 1)) := FS.mean_mono pt
    _ = mean (fun t : Fin n → State => if Function.Injective t then
          lazyMean (erase (genN (extTape t) C D)) emptyTable
            (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
          else 0) +
        (((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
          eps_terminal + Round159.collisionEps Q) +
        mean (fun t : Fin n → State => if GoodTape n (extTape t) then
          mass (genN (extTape t) C D) (Round80.Outside2 D) else 0) +
        mean (fun t : Fin n → State => if Function.Injective t then (0 : ℚ) else 1) := by
        simp only [mean_add', mean_const]
    _ ≤ _ := by linarith

#print axioms weakMass_le_one
#print axioms RR_end_collision_partition_N_average
end AspisRR.Round196
end
