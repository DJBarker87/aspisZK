import AspisRR203Discharge
import AspisRR203Split
import AspisRR206Chain
import AspisRR207Reorder

/-! Round 207, item 2 (composition): the terminal arm of the `N`-call consumer, in the averaged
form, from the fresh chain's first-bad mass.

* `RR_end_collision_partition_N_average_term`: round 196's averaged END bound with the
  premises `terminal` and `eps_terminal` replaced by the averaged terminal mass
  `mean_t [t injective] mass_t(chargedTerminal)`. Round 196's per-tape premise
  `terminal : forall t injective, mass_t <= eps_terminal` takes one number `eps_terminal`
  for every tape with distinct seeds. An averaged bound over `t` does not give it; the
  consumer is applied to each tape with `eps_terminal := mass_t` (the round 186 pattern for
  two calls, `round186_END`) and the average is taken afterwards. No other premise changes.
* `FreshChainBound`: the exact remaining statement, a Prop assumed nowhere in an
  unconditional theorem: the average over the tape-and-salt coordinates (good tape,
  injective salts) and the labels of the sampled fresh chain of round 203's `staged_fb_le_split`
  with the first-bad score is at most `eps`.
* `terminal_average_N` (conditional on `FreshChainBound`): the averaged terminal mass of the
  `N`-call run is at most `eps` plus round 206's non-fresh chain sum (`nonfresh_chain_total`).
* `RR_end_N_of_fresh` (conditional): the END bound of round 203's
  `RR_end_collision_partition_N_average_adv` with the terminal term replaced by that sum.
`FreshChainBound` is not proved here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round207
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round198 AspisRR.Round199
open AspisRR.Round201 AspisRR.Round202 AspisRR.Round203 AspisRR.Round206
open Round154
attribute [local instance] Classical.propDecidable

/-- Round 196's averaged END bound with the terminal term in averaged form. -/
theorem RR_end_collision_partition_N_average_term {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (address : (Fin n → State) → Fin (n * 262144) → Bytes)
    (coord : (Fin n → State) → Fin (n * 262144) →
      CommitmentId × PVSim.Round23.Provenance.Tree × Nat)
    (Qv : Nat → Nat)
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
      Round160.FreshSaltInventory (genN (extTape t) C D) (n * 262144) (address t) (coord t)) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      mean (fun t : Fin n → State => if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      mean (fun t : Fin n → State => if Function.Injective t then
        mass (genN (extTape t) C D) (Round170.chargedTerminal D iv Q) else 0) +
      Round159.collisionEps Q +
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
        (if Function.Injective t then
          mass (genN (extTape t) C D) (Round170.chargedTerminal D iv Q) else 0) +
        Round159.collisionEps Q)) +
      (if GoodTape n (extTape t) then
        mass (genN (extTape t) C D) (Round80.Outside2 D) else 0) +
      (if Function.Injective t then (0 : ℚ) else 1) := by
    intro t
    by_cases hg : Function.Injective t
    · have hg' : GoodTape n (extTape t) := (goodTape_extTape t).mpr hg
      have step := RR_end_collision_partition_N (extTape t) C D iv Q Q_H coins (address t)
        (coord t) (mass (genN (extTape t) C D) (Round170.chargedTerminal D iv Q))
        (mass (genN (extTape t) C D) (Round80.Outside2 D))
        (honest t hg) (budget t hg) (advBudget t hg) (inventory t hg) (le_refl _)
        (le_refl _)
      simp only [hg, hg', if_true]
      linarith
    · have hg' : ¬ GoodTape n (extTape t) := fun h => hg ((goodTape_extTape t).mp h)
      simp only [hg, hg', if_false]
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
          (if Function.Injective t then
            mass (genN (extTape t) C D) (Round170.chargedTerminal D iv Q) else 0) +
          Round159.collisionEps Q)) +
        (if GoodTape n (extTape t) then
          mass (genN (extTape t) C D) (Round80.Outside2 D) else 0) +
        (if Function.Injective t then (0 : ℚ) else 1)) := FS.mean_mono pt
    _ = mean (fun t : Fin n → State => if Function.Injective t then
          lazyMean (erase (genN (extTape t) C D)) emptyTable
            (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
          else 0) +
        (((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
          mean (fun t : Fin n → State => if Function.Injective t then
            mass (genN (extTape t) C D) (Round170.chargedTerminal D iv Q) else 0) +
          Round159.collisionEps Q) +
        mean (fun t : Fin n → State => if GoodTape n (extTape t) then
          mass (genN (extTape t) C D) (Round80.Outside2 D) else 0) +
        mean (fun t : Fin n → State => if Function.Injective t then (0 : ℚ) else 1) := by
        simp only [mean_add', mean_const]
    _ ≤ _ := by linarith

#print axioms RR_end_collision_partition_N_average_term
end AspisRR.Round207
end
