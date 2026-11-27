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
