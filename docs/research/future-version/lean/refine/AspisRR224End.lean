import AspisRR224Sum
import AspisRR217End

/-! Round 224, item 4: `RR_end_N_comp_G`.

`RR_end_N_composed_G` / `RR_end_N_comp_G` have the premises of round 217's `RR_end_N_composed_F` /
`RR_end_N_comp_F` and two route data: a predicate `N` on the single-pass log with
`hN : N (L ++ V) -> NodeInert L`, and a bound `mu` on the mass of the failure of `N`.  The first
bracket of round 217's bound, `ksEpsE (traceLenN n + Q_H) Q_H (n * 262143) + n * perCall`, is replaced by
`ksEpsG (traceLenN n + Q_H) Q_H mu`: `ksEpsZ` at `Z = Q_H` (adversary reads only), the mass
`(Q+1111)/256^27` of `DomainPrefixAnswer` (round 221) and `mu`.

Routes:
* `RR_end_N_comp_G_ev`: the current node address `0x12 || l || r`. `N = not Ev` (round 216's event),
  `mu = shiftEps (Q + 1111)`.
* `RR_end_N_comp_G_sep`: the item-29 node format, under the named assumption `NodeSepModel`
  (`NodeTagSeparated` stated for the model's node address; false for the present node address).
  `N = True`, `mu = 0`.

The honest chain reads are not charged (round 224's `proverFirstPaid_prodNM`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round224
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208 AspisRR.Round209 AspisRR.Round210
open AspisRR.Round211 AspisRR.Round214
open AspisRR.Round223 (NodeInert)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
attribute [local instance] Classical.propDecidable

theorem mean_freshKS_N_G {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (advBudget : AdvBudgetN C Q_H)
    (N : List (Bytes × State) → Prop)
    (hN : ∀ L V : List (Bytes × State), N (L ++ V) → NodeInert L) (mu : ℚ) (hmu0 : 0 ≤ mu)
    (hmu : ∀ tape : Nat → State, (∀ H : Bytes → State, AdvReads tape C H Q_H) →
      lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable
        (fun v => indicator (¬ N v.1)) ≤ mu) :
    mean (fun t : Fin n → State => if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) ≤
      ksEpsG (Round191.traceLenN n + Q_H) Q_H mu := by
  have hnn : 0 ≤ ksEpsG (Round191.traceLenN n + Q_H) Q_H mu := by
    have h1 := AspisRR.Round216.ksEpsE_nonneg (Round191.traceLenN n + Q_H) Q_H 0
    rw [AspisRR.Round216.ksEpsE_zero] at h1
    unfold ksEpsG
    have h2 : (0 : ℚ) ≤ ((Round191.traceLenN n + Q_H + 1111 : Nat) : ℚ) / (256 : ℚ) ^ 27 := by
      positivity
    linarith
  have hpt : ∀ t : Fin n → State,
      (if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) ≤ ksEpsG (Round191.traceLenN n + Q_H) Q_H mu := by
    intro t
    by_cases h : Function.Injective t
    · rw [if_pos h]
      exact freshKS_N_mean_G (extTape t) C D Q_H (fun H => advBudget t h H) N hN mu
        (hmu (extTape t) (fun H => advBudget t h H))
    · rw [if_neg h]
      exact hnn
  exact (mean_mono hpt).trans (le_of_eq (mean_const _))

theorem RR_end_N_composed_G {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (advBudget : AdvBudgetN C Q_H)
    (W Q : Nat) (hb : RefBudget C D Q W)
    (N : List (Bytes × State) → Prop)
    (hN : ∀ L V : List (Bytes × State), N (L ++ V) → NodeInert L) (mu : ℚ) (hmu0 : 0 ≤ mu)
    (hmu : ∀ tape : Nat → State, (∀ H : Bytes → State, AdvReads tape C H Q_H) →
      lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable
        (fun v => indicator (¬ N v.1)) ≤ mu) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      ksEpsG (Round191.traceLenN n + Q_H) Q_H mu +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      (threeTermN n W Q + ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          (Round160.duplicateEps 262142 + AspisRR.Round206.Pal / (2 : ℚ)^256))) +
      Round159.collisionEps (QN n Q_H) +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 +
      (n.choose 2 : ℚ) / (2 : ℚ)^256 := by
  have h := AspisRR.RoundSalt.RR_end_N_of_fresh_inventory C D iv Q_H coins Qv viewBudget advBudget
    (threeTermN n W Q) (freshChainBound_of_budget C D W Q hb)
  have ks := mean_freshKS_N_G C D Q_H advBudget N hN mu hmu0 hmu
  refine h.trans ?_
  gcongr

theorem RR_end_N_comp_G {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (advBudget : AdvBudgetN C Q_H)
    (c : Nat) (hcomp : ∀ J : Bytes → State, CampComp J C 0 c)
    (N : List (Bytes × State) → Prop)
    (hN : ∀ L V : List (Bytes × State), N (L ++ V) → NodeInert L) (mu : ℚ) (hmu0 : 0 ≤ mu)
    (hmu : ∀ tape : Nat → State, (∀ H : Bytes → State, AdvReads tape C H Q_H) →
      lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable
        (fun v => indicator (¬ N v.1)) ≤ mu) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      ksEpsG (Round191.traceLenN n + Q_H) Q_H mu +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      (threeTermN n (64 * QRef n c) (QRef n c) + ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          (Round160.duplicateEps 262142 + AspisRR.Round206.Pal / (2 : ℚ)^256))) +
      Round159.collisionEps (QN n Q_H) +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 +
      (n.choose 2 : ℚ) / (2 : ℚ)^256 :=
  RR_end_N_composed_G C D iv Q_H coins Qv viewBudget advBudget
    (64 * QRef n c) (QRef n c) (refBudget_of_comp C D c hcomp) N hN mu hmu0 hmu

#print axioms mean_freshKS_N_G
#print axioms RR_end_N_composed_G
#print axioms RR_end_N_comp_G
end AspisRR.Round224
end
