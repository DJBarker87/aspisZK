# Round 7 statements

These are model/counting theorems, not source refinements. Definitions, binders and full source statements follow; successful elaborated checks are also retained in the receipts.

## AspisRRRootCoverage

Source: `lean/refine/AspisRRRootCoverage.lean`.

```lean
import AspisRRHybrids
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-! Finite root-reuse envelope. These are counting theorems, not a claim that
S2 supplies the conditional sampler or the saved-label preimage law. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RootCoverage
variable {Pos Label : Type} [Fintype Pos] [DecidableEq Pos]
  [Fintype Label] [DecidableEq Label]

/-- Successful Q22 selection is without replacement. Opened must be the UNION
for this root over the entire history, not just the producing call. -/
def choices (q : Nat) : Finset (Finset Pos) := Finset.univ.powersetCard q

def covered (q : Nat) (opened : Finset Pos) : Finset (Finset Pos) :=
  (choices q).filter (fun s => s ⊆ opened)

theorem covered_eq (q : Nat) (opened : Finset Pos) :
    covered q opened = opened.powersetCard q := by
  ext s
  simp only [covered, choices, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  exact and_comm

/-- Exact all-opened probability for a uniform q-subset, before any grinding. -/
theorem reused_root_coverage (q : Nat) (opened : Finset Pos) :
    ((covered q opened).card : ℚ) / (choices (Pos := Pos) q).card =
      (Nat.choose opened.card q : ℚ) / Nat.choose (Fintype.card Pos) q := by
  rw [covered_eq]
  simp only [choices, Finset.card_powersetCard, Finset.card_univ]

/-- A conservative envelope charges ANY missing-leaf preimage hit once. Thus
it includes every partial-overlap size, without assuming independent hits at
different missing leaves. G is a set of guesses against ONE uniform label;
multiple labels/paths need a further union charge and chronological law. -/
def openingEnvelope (q : Nat) (opened : Finset Pos) (G : Finset Label) :
    Finset (Finset Pos × Label) :=
  ((covered q opened).product Finset.univ) ∪ ((choices (Pos := Pos) q).product G)

/-- Explicit coverage plus Q/|Label| bound in the finite uniform envelope.
Label=Fin (2^256) gives Q/2^256. No cryptographic premise or acceptance
probability is assumed; the source event's inclusion in this envelope is OPEN. -/
theorem reused_root_opening_bound (q Q : Nat) (opened : Finset Pos)
    (G : Finset Label) (hG : G.card ≤ Q)
    (hq : q ≤ Fintype.card Pos) [Nonempty Label] :
    ((openingEnvelope q opened G).card : ℚ) /
      ((choices (Pos := Pos) q).card * (Fintype.card Label : ℚ)) ≤
      (Nat.choose opened.card q : ℚ) / Nat.choose (Fintype.card Pos) q +
        (Q : ℚ) / Fintype.card Label := by
  have hc : 0 < ((choices (Pos := Pos) q).card : ℚ) := by
    simp only [choices, Finset.card_powersetCard, Finset.card_univ]
    exact_mod_cast Nat.choose_pos hq
  have hl : 0 < (Fintype.card Label : ℚ) := by
    exact_mod_cast Fintype.card_pos
  have hu := Finset.card_union_le
    ((covered q opened).product (Finset.univ : Finset Label))
    ((choices (Pos := Pos) q).product G)
  simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ] at hu
  have hn : ((openingEnvelope q opened G).card : ℚ) ≤
      (covered q opened).card * (Fintype.card Label : ℚ) +
        (choices (Pos := Pos) q).card * (Q : ℚ) := by
    have hu' : ((openingEnvelope q opened G).card : ℚ) ≤
        (covered q opened).card * (Fintype.card Label : ℚ) +
          (choices (Pos := Pos) q).card * (G.card : ℚ) := by
      change (((covered q opened).product Finset.univ ∪ (choices q).product G).card : ℚ) ≤ _
      exact_mod_cast hu
    have hgq : (G.card : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hG
    have hm : ((choices (Pos := Pos) q).card : ℚ) * (G.card : ℚ) ≤
        ((choices (Pos := Pos) q).card : ℚ) * (Q : ℚ) :=
      mul_le_mul_of_nonneg_left hgq hc.le
    linarith only [hu', hm]
  calc
    _ ≤ ((covered q opened).card * (Fintype.card Label : ℚ) +
        (choices (Pos := Pos) q).card * (Q : ℚ)) /
        ((choices (Pos := Pos) q).card * (Fintype.card Label : ℚ)) :=
      div_le_div_of_nonneg_right hn (le_of_lt (mul_pos hc hl))
    _ = ((covered q opened).card : ℚ) / (choices (Pos := Pos) q).card +
        (Q : ℚ) / Fintype.card Label := by
      field_simp [hc.ne', hl.ne']
    _ = _ := by rw [reused_root_coverage]

/-- Aspis Q22 / 18-bit-index / 256-bit-label specialization. The root's
opened leaves must first be pulled back into the original index domain. -/
theorem aspis_reused_root_opening_bound (Q : Nat)
    (opened : Finset (Fin 262144)) (G : Finset (Fin (2^256)))
    (hG : G.card ≤ Q) :
    ((openingEnvelope 22 opened G).card : ℚ) /
      ((choices (Pos := Fin 262144) 22).card * ((2:ℚ)^256)) ≤
      (Nat.choose opened.card 22 : ℚ) / Nat.choose 262144 22 +
        (Q : ℚ) / (2:ℚ)^256 := by
  have h := reused_root_opening_bound 22 Q opened G hG (by simp)
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h

/-- Full coverage makes the proposed small reused-root term equal to one,
even with perfectly fresh uniform selection. No sampler defect is needed. -/
theorem full_coverage (q : Nat) (hq : q ≤ Fintype.card Pos) :
    ((covered q (Finset.univ : Finset Pos)).card : ℚ) /
      (choices (Pos := Pos) q).card = 1 := by
  rw [reused_root_coverage]
  simp only [Finset.card_univ]
  exact div_self (by exact_mod_cast (Nat.choose_pos hq).ne')

open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
/-- S2 has no bound on the size or shape of programming. This diagnostic
returns bottom; it is not claimed to meet S1 for the real client. -/
def arbitraryProgramming (ps : List (Bytes × State)) : Simulator := fun _ h =>
  let fresh := ps.filter (fun av => h.table av.1 = none)
  [(⟨none,h.table,fresh,fresh,false⟩,1)]

def arbitrarySpec (ps : List (Bytes × State))
    (x : Public) (h : History) : Law (List (Bytes × State)) :=
  (arbitraryProgramming ps x h).map (fun ow => (ow.1.programmed,ow.2))

theorem S2_arbitrary_programming (ps : List (Bytes × State)) :
    S2 (arbitraryProgramming ps) (arbitrarySpec ps) ∧
    ∀ x, ∃ ow ∈ arbitraryProgramming ps x ⟨fun _ => none,[],[]⟩,
      0 < ow.2 ∧ ow.1.programmed = ps := by
  classical
  constructor
  · intro x h
    refine ⟨rfl,?_⟩
    intro ow hm _
    simp only [arbitraryProgramming, List.mem_singleton] at hm
    subst ow
    refine ⟨fun _ _ hv => hv,?_⟩
    intro av hav
    exact ⟨hav, Or.inl (by simpa using (List.mem_filter.mp hav).2)⟩
  · intro x
    refine ⟨(⟨none,(fun _ => none),ps,ps,false⟩,1),?_,by norm_num,rfl⟩
    simp [arbitraryProgramming]

#check @reused_root_coverage
#print axioms reused_root_coverage
#check @reused_root_opening_bound
#print axioms reused_root_opening_bound
#check @aspis_reused_root_opening_bound
#print axioms aspis_reused_root_opening_bound
#check @full_coverage
#print axioms full_coverage
#check @S2_arbitrary_programming
#print axioms S2_arbitrary_programming
#print axioms covered_eq
end AspisRR.RootCoverage
end

```

## AspisRRRootSplit

Source: `lean/refine/AspisRRRootSplit.lean`.

```lean
import AspisRRHonestChain
import AspisOneTxMergedRecovery

/-! Root-split public chain, without full-log-to-cut read-back. Produced roots
are observer DATA: identifying them with actual S calls is still an obligation.
No new probability/security hypothesis is introduced by the split. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RootSplit
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.HonestIdeal AspisRR.LazyContext AspisRR.Operational

/-- Exactly the three stored model roots, only on a successful summed parse. -/
def Reused (produced : Run → List State) (r : Run) : Prop :=
  ∃ p, AspisOneTx.parseSummed r.2.1.forgery.stored = some p ∧
    ∃ k < 3, OraclePortBatchDraft.committedRoot p k ∈ produced r

def FreshKS (produced : Run → List State) (r : Run) (c : Coins) : Prop :=
  KSFailure r c ∧ ¬ Reused produced r

def ReusedAccept (produced : Run → List State) (r : Run) (_c : Coins) : Prop :=
  r.2.2 = true ∧ NewStatement r ∧ Reused produced r

/-- Mixed-root proofs go to the reused branch if ANY of their three roots
was produced by S. The fresh branch requires all three to be new. -/
theorem ideal_win_root_split (produced : Run → List State)
    (r : Run) (c : Coins) (hw : Win_h r) :
    FreshKS produced r c ∨ ReusedAccept produced r c ∨ WHSuccess r c := by
  classical
  by_cases hr : Reused produced r
  · exact Or.inr (Or.inl ⟨hw.1,hw.2.1,hr⟩)
  · rcases ideal_win_split r c hw with hk | hh
    · exact Or.inl ⟨hk,hr⟩
    · exact Or.inr (Or.inr hh)

theorem root_split_score (produced : Run → List State) (r : Run) :
    honestTest r ≤ coinScore (FreshKS produced) r +
      (coinScore (ReusedAccept produced) r + coinScore WHSuccess r) := by
  classical
  have h : ∀ c : Coins, honestTest r ≤ indicator (FreshKS produced r) c +
      (indicator (ReusedAccept produced r) c + indicator (WHSuccess r) c) := by
    intro c
    by_cases hw : Win_h r
    · have hs := ideal_win_root_split produced r c hw
      by_cases hf : FreshKS produced r c <;>
        by_cases hr : ReusedAccept produced r c <;>
        by_cases hh : WHSuccess r c <;>
        simp_all [honestTest,indicator]
    · unfold honestTest indicator
      rw [if_neg hw]
      split <;> split <;> split <;> norm_num
  have hm := mean_mono h
  simpa only [mean_const,mean_add,coinScore] using hm

/-- The exact ideal masses to be bounded, rather than an assumed KS estimate
for the whole programmed log. This is a model event decomposition. -/
theorem ideal_root_split_mass {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (produced : Run → List State)
    (P : Tape → Program Bytes State (Outcome × Bool)) :
    mean (fun t => honestMass (P t)) ≤
      mean (fun t => lazyMean (P t) (fun _ => none) (coinScore (FreshKS produced))) +
      (mean (fun t => lazyMean (P t) (fun _ => none) (coinScore (ReusedAccept produced))) +
       mean (fun t => lazyMean (P t) (fun _ => none) (coinScore WHSuccess))) := by
  have h := mean_mono (fun t => lazy_le_add (P t) (fun _ => none)
    honestTest (coinScore (FreshKS produced))
    (fun r => coinScore (ReusedAccept produced) r + coinScore WHSuccess r)
    (root_split_score produced))
  have h2 := mean_mono (fun t => lazy_le_add (P t) (fun _ => none)
    (fun r => coinScore (ReusedAccept produced) r + coinScore WHSuccess r)
    (coinScore (ReusedAccept produced)) (coinScore WHSuccess) (fun _ => le_refl _))
  rw [mean_add] at h h2
  exact h.trans (add_le_add (le_refl _) h2)

/-- RR_honest public hybrid transport with the ideal endpoint split by roots.
S remains the existing named public-density premise, with its PoleSetBound,
PoleAfterCommit and HonestCompilerIdentities construction still open. The RHS
retains actual masses: neither the uniform KS join nor reuse is assumed away. -/
theorem RR_honest_round7_split {Seed Tape : Type} [Fintype Tape] [Nonempty Tape]
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (valid : ∀ i seed, ValidSample (sample i seed))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (Q_P : Nat) (budget : CallLimit Q_P adv 0)
    (δ : ℚ) (εSim εErase εAlias : Nat → ℚ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (he : ∀ j < Q_P, 0 ≤ εSim j + εErase j + εAlias j)
    (S : PublicHybridDensity Q_P sample entry sim nc pc D d adv δ εSim εErase εAlias)
    (produced : Run → List State) :
    let P := publicIdealRunFamily sample sim nc pc D d adv
    mean (fun t => honestMass (realExperiment sample entry nc pc D d adv t)) ≤
      poleFactor δ ^ (8*Q_P) *
        (mean (fun t => lazyMean (P t) (fun _ => none) (coinScore (FreshKS produced))) +
         (mean (fun t => lazyMean (P t) (fun _ => none) (coinScore (ReusedAccept produced))) +
          mean (fun t => lazyMean (P t) (fun _ => none) (coinScore WHSuccess))) +
         ∑ j ∈ Finset.range Q_P, (εSim j + εErase j + εAlias j)) := by
  dsimp only
  have endpoint := ideal_root_split_mass produced
    (publicIdealRunFamily sample sim nc pc D d adv)
  conv at endpoint =>
    lhs
    rw [← ideal_family_eq sample valid sim nc pc D d adv]
  have transport := honest_public_campaign_transport sample entry sim nc pc D d adv Q_P
    budget δ εSim εErase εAlias hδ0 hδ1 he S
  unfold idealRunFamily at endpoint
  exact transport.trans (mul_le_mul_of_nonneg_left
    (add_le_add endpoint (le_refl _)) (pow_nonneg (inv_nonneg.mpr (by linarith)) _))

#check @ideal_win_root_split
#print axioms ideal_win_root_split
#check @root_split_score
#print axioms root_split_score
#check @ideal_root_split_mass
#print axioms ideal_root_split_mass
#check @RR_honest_round7_split
#print axioms RR_honest_round7_split
end AspisRR.RootSplit
end

```
