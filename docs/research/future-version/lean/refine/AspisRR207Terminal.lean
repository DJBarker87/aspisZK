import AspisRR207Plug

/-! Round 207, item 2 (terminal arm, conditional on the fresh chain bound).

`FreshChainBound n C D eps` is the statement that the average, over the tape-and-salt
coordinates (good tape, injective salts) and the labels, of the SAMPLED fresh chain of round
203's `staged_fb_le_split` with the first-bad score is at most `eps`. It is not proved in this
round and is not a premise of any theorem outside this file.

* `terminal_average_N`: for `eps` with `FreshChainBound n C D eps`, the averaged terminal mass
  `mean_t [t injective] mass_t(chargedTerminal D iv (QN n Q_H))` of the `N`-call run is at
  most `eps` plus round 206's non-fresh chain sum (`nonfresh_chain_total`). Uses round 203's
  `charged_terminal_domination_N_adv` and `staged_fb_le_split`. Query-count budgets only.
* `RR_end_N_of_fresh`: the resulting END bound, with the averaged consumer of
  `AspisRR207Plug`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round207
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199
open AspisRR.Round201 AspisRR.Round202 AspisRR.Round203 AspisRR.Round204 AspisRR.Round205
open AspisRR.Round206
open Round154
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- The remaining statement: the sampled fresh chain's first-bad mass, averaged. -/
def FreshChainBound {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (eps : ℚ) : Prop :=
  mean (fun τ : Fin n → Coord =>
    if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
      mean (fun labels : Fin (Bc n) → State =>
        sampH TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY n
          (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
          (finY (tapeOf τ) D (fbV labels D)))
    else 0) ≤ eps

theorem terminal_average_N {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (iv : State)
    (Q_H : Nat) (adv : AdvBudgetN C Q_H) (Qv : Nat → Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (eps : ℚ) (fresh : FreshChainBound C D eps) :
    mean (fun t : Fin n → State => if Function.Injective t then
        mass (genN (extTape t) C D) (Round170.chargedTerminal D iv (QN n Q_H)) else 0) ≤
      eps + ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          (Round160.duplicateEps 262142 + Pal / (2 : ℚ)^256)) := by
  have dom := charged_terminal_domination_N_adv C D iv Q_H adv
  have conv : (fun t : Fin n → State => if Function.Injective t then
        mass (genN (extTape t) C D) (Round170.chargedTerminal D iv (QN n Q_H)) else 0) =
      (fun t : Fin n → State => if GoodTape n (extTape t) then
        Round154.mass (genN (extTape t) C D) (Round170.chargedTerminal D iv (QN n Q_H)) else 0) := by
    funext t
    have : Function.Injective t ↔ GoodTape n (extTape t) := (goodTape_extTape t).symm
    simp only [this]
  rw [conv]
  refine dom.trans ?_
  have split : ∀ τ : Fin n → Coord,
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (stagedTau τ labels)
            (fun r => if terminalFirstBadN labels D r.2 then (1 : ℚ) else 0))
      else 0) ≤
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          sampH TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY n
            (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
            (finY (tapeOf τ) D (fbV labels D)))
      else 0) +
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          lazyH TT (stagedTau τ labels) 1 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY n
            (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
            (fun _ _ => 0)) else 0) := by
    intro τ
    by_cases h : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2
    · simp only [h, and_self, if_true]
      rw [← mean_add']
      exact FS.mean_mono (fun labels => staged_fb_le_split C D τ labels)
    · simp only [h, if_false]
      norm_num
  have step := FS.mean_mono split
  rw [mean_add'] at step
  have nf := nonfresh_chain_total C D Qv budget
  unfold FreshChainBound at fresh
  linarith

/-- The END bound of the `N`-call consumer with the terminal term bounded through the fresh
chain. Premises: the query budgets `viewBudget`, `advBudget`; the fresh-salt inventory;
`FreshChainBound`. -/
theorem RR_end_N_of_fresh {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (address : (Fin n → State) → Fin (n * 262144) → Bytes)
    (coord : (Fin n → State) → Fin (n * 262144) →
      CommitmentId × PVSim.Round23.Provenance.Tree × Nat)
    (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (advBudget : AdvBudgetN C Q_H)
    (inventory : ∀ t : Fin n → State, Function.Injective t →
      Round160.FreshSaltInventory (genN (extTape t) C D) (n * 262144) (address t) (coord t))
    (eps : ℚ) (fresh : FreshChainBound C D eps) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      mean (fun t : Fin n → State => if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      (eps + ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          (Round160.duplicateEps 262142 + Pal / (2 : ℚ)^256))) +
      Round159.collisionEps (QN n Q_H) +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 +
      (n.choose 2 : ℚ) / (2 : ℚ)^256 := by
  have cons := RR_end_collision_partition_N_average_term C D iv (QN n Q_H) Q_H coins address coord
    Qv viewBudget (fun t _ H => honest_runsN (extTape t) C D H)
    (budgetN_of_adv C D Q_H advBudget) advBudget inventory
  have term := terminal_average_N C D iv Q_H advBudget Qv viewBudget eps fresh
  linarith

#print axioms terminal_average_N
#print axioms RR_end_N_of_fresh
end AspisRR.Round207
end
