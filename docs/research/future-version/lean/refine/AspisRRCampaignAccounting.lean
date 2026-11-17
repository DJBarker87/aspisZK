import AspisRRHonestIdeal
import AspisRRS2Plus
import AspisRRRootCoverage

/-! Candidate accounting distinguishes digest-tested candidates from a final
submission whose challenge was never queried by the adversary. No source
classifier or probability transport is postulated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.CampaignAccounting
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.HonestIdeal AspisRR.LazyContext
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling

/-- A digest entry is charged to at most one candidate. Repeats are removed.
Instantiating decode with the actual transcript grammar remains a source join. -/
def tested {Candidate : Type} [DecidableEq Candidate]
    (decode : Bytes → Option Candidate) (queries : List Bytes) : Finset Candidate :=
  (queries.filterMap decode).toFinset

theorem tested_le_queries {Candidate : Type} [DecidableEq Candidate]
    (decode : Bytes → Option Candidate) (queries : List Bytes) :
    (tested decode queries).card ≤ queries.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

theorem tested_le_Q_H {Candidate : Type} [DecidableEq Candidate]
    (decode : Bytes → Option Candidate) (queries : List Bytes) (Q_H : Nat)
    (hq : queries.length ≤ Q_H) : (tested decode queries).card ≤ Q_H :=
  (tested_le_queries decode queries).trans hq

/-- The final submitted candidate is allowed even when it was never tested.
Thus this accounting gives Q_H+1, without silently removing that candidate. -/
theorem including_final_le {Candidate : Type} [DecidableEq Candidate]
    (decode : Bytes → Option Candidate) (queries : List Bytes) (final : Candidate) :
    (insert final (tested decode queries)).card ≤ queries.length + 1 := by
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    (tested_le_queries decode queries) 1)

/-- Counterexample to charging EVERY submitted candidate to an adversary
query: the output constructor is legal and makes zero such queries. This is
an accounting counterexample, not a claim of an accepted forgery. -/
theorem output_costs_zero {Seed : Type}
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (nc pc : Nat → Seed) (f : AspisR1.OraclePortStoredExperimentC4.Input)
    (H : Bytes → State) :
    (eval H (game sample entry nc pc (.output f) 0 [] [] 0)).2.hashCalls = 0 ∧
    (eval H (game sample entry nc pc (.output f) 0 [] [] 0)).2.forgery = f := by
  exact ⟨rfl,rfl⟩

theorem unqueried_final_counterexample :
    ¬ (insert () (tested (fun _ : Bytes => (none : Option Unit)) [])).card ≤ 0 := by
  simp [tested]

/-- A finite union charge. It allows arbitrary dependence between candidates;
conditional bounds must first be averaged to the individual mass estimates. -/
theorem finite_campaign_union {I : Type} [Fintype I]
    (events : Finset I) (mass : I → ℚ) (e : ℚ)
    (bounds : ∀ i ∈ events, mass i ≤ e) (T Q_H : Nat)
    (hc : events.card = T) (ht : T ≤ Q_H) (he : 0 ≤ e) :
    ∑ i ∈ events, mass i ≤ (Q_H : ℚ) * e := by
  calc
    _ ≤ ∑ _i ∈ events, e := Finset.sum_le_sum bounds
    _ = (T : ℚ) * e := by simp [hc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) he

/-- Union bound in an actual finite probability space, with no independence
assumption between the events. -/
theorem probability_union {I Ω : Type} [Fintype Ω] [Nonempty Ω]
    (events : Finset I) (E : I → Ω → Prop) :
    mean (fun ω => indicator (fun ω => ∃ i ∈ events, E i ω) ω) ≤
      ∑ i ∈ events, mean (indicator (E i)) := by
  classical
  induction events using Finset.induction_on with
  | empty => simp [indicator, mean_const]
  | @insert i events hi ih =>
    have pt : ∀ ω : Ω,
        indicator (fun ω => ∃ j ∈ insert i events, E j ω) ω ≤
          indicator (E i) ω + indicator (fun ω => ∃ j ∈ events, E j ω) ω := by
      intro ω
      by_cases h : E i ω <;> by_cases h' : ∃ j ∈ events, E j ω <;>
        simp [indicator, h, h']
    have hm := mean_mono pt
    rw [mean_add] at hm
    have hs := add_le_add (le_refl (mean (indicator (E i)))) ih
    simpa only [Finset.sum_insert hi] using hm.trans hs

/-- Each folded leaf at u/4 covers four original query indices. This is a
pullback bound, not a claim that four separate leaves are opened per root. -/
def foldedPullback (opened : Finset Nat) : Finset Nat :=
  opened.biUnion fun u => (Finset.range 4).image (fun r => 4*u+r)

theorem foldedPullback_card (opened : Finset Nat) :
    (foldedPullback opened).card ≤ opened.card * 4 := by
  calc
    _ ≤ ∑ u ∈ opened, ((Finset.range 4).image (fun r => 4*u+r)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ opened, 4 := Finset.sum_le_sum (fun u _ =>
      (Finset.card_image_le).trans (by simp))
    _ = _ := by simp

#check @tested_le_queries
#print axioms tested_le_queries
#check @tested_le_Q_H
#print axioms tested_le_Q_H
#check @including_final_le
#print axioms including_final_le
#check @output_costs_zero
#print axioms output_costs_zero
#check @unqueried_final_counterexample
#print axioms unqueried_final_counterexample
#check @finite_campaign_union
#print axioms finite_campaign_union
#check @probability_union
#print axioms probability_union
#check @foldedPullback_card
#print axioms foldedPullback_card
end AspisRR.CampaignAccounting
end
