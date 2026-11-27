import AspisWeightedFirstRead

/-! Round 216: the weighted decoded-first-read bound in expectation form.

`AspisPerStep.WeightedFirstRead.weighted_decoded_first_read_bound` bounds the hit mass of the
decoded chains by a pathwise budget `W`, the bound that `weightedReadsBound_of_traces` supplies
from a trace bound valid for every oracle.  The same induction proves a stronger statement with
the expected weight on the right:

* `weighted_decoded_first_read_mean`: for every causal decoder, every program and every table,
  the lazy mean of the indicator that some decoded chain hits its bad set is at most the lazy
  mean of the weighted count of fresh decoded starts of the trace.

The hypothesis is the one of the pathwise theorem: each decoded start's bad mass is at most its
charge.  The proof is the proof of the pathwise theorem with the budget `W - wt` replaced by the
expected weight of the rest of the run; nothing else changes.  With it, a trace weight bound that
holds outside an event of small mass bounds the hit mass by the bound plus the event's mass. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round216
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1.DecodedFirstReadUnionBound
open AspisPerStep.WeightedFirstRead
attribute [local instance] Classical.propDecidable

theorem weighted_decoded_first_read_mean {X M C Pf I A Y : Type} [DecidableEq I]
    [Inhabited A] [Fintype A] [Nonempty A]
    (dec : Dec X M C I A Y) (bad : Prefix X M C → M → Table I A → C → Prop)
    (wt : I → Table I A → ℚ) (q : Program I A (Pf × Bool)) (t : Table I A)
    (hbad : ∀ (a : I) (T : Table I A) own pend g, dec a T = some (own, pend, g) →
      blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ wt a T) :
    lazyMean q t (fun v => indicator (hitsChain3 dec bad t v.1)) ≤
      lazyMean q t (fun v => decoderFirstWeight dec wt t v.1) := by
  induction q generalizing t with
  | done o =>
      change indicator (hitsChain3 dec bad t []) ≤ decoderFirstWeight dec wt t []
      simp only [hitsChain3, indicator_false, decoderFirstWeight]
      exact le_rfl
  | ask i next ih =>
      cases ht : t i with
      | some a =>
          simp only [lazyMean, ht]
          calc lazyMean (next a) t (fun r => indicator (hitsChain3 dec bad t ((i, a) :: r.1)))
              = lazyMean (next a) t (fun r => indicator (hitsChain3 dec bad t r.1)) := by
                apply lazyMean_congr
                intro v
                apply indicator_iff
                simp only [hitsChain3, put_self t i a ht, ht]
                simp
            _ ≤ lazyMean (next a) t (fun r => decoderFirstWeight dec wt t r.1) := ih a t
            _ = lazyMean (next a) t (fun r => decoderFirstWeight dec wt t ((i, a) :: r.1)) := by
                apply lazyMean_congr
                intro v
                simp only [decoderFirstWeight, ht, reduceCtorEq, false_and, if_false, zero_add,
                  put_self t i a ht]
      | none =>
          simp only [lazyMean, ht]
          by_cases hdnone : dec i t = none
          · have e1 : (mean fun a => lazyMean (next a) (put t i a)
                  fun r => indicator (hitsChain3 dec bad t ((i, a) :: r.1))) =
                mean (fun a => lazyMean (next a) (put t i a)
                  (fun v => indicator (hitsChain3 dec bad (put t i a) v.1))) := by
              apply mean_congr
              intro a
              apply lazyMean_congr
              intro v
              apply indicator_iff
              simp only [hitsChain3, ht, true_and, hdnone, reduceCtorEq, false_and]
              simp
            have e2 : (mean fun a => lazyMean (next a) (put t i a)
                  fun r => decoderFirstWeight dec wt t ((i, a) :: r.1)) =
                mean (fun a => lazyMean (next a) (put t i a)
                  (fun v => decoderFirstWeight dec wt (put t i a) v.1)) := by
              apply mean_congr
              intro a
              apply lazyMean_congr
              intro v
              simp only [decoderFirstWeight, ht, hdnone, ne_eq, not_true_eq_false, and_false,
                if_false, zero_add]
            rw [e1, e2]
            exact mean_mono (fun a => ih a (put t i a))
          · obtain ⟨⟨own, pend, g⟩, hS⟩ : ∃ r, dec i t = some r :=
              Option.ne_none_iff_exists'.mp hdnone
            let start : A → View I A (Pf × Bool) → Prop := fun a v =>
              ∃ own pend g P m c, dec i t = some (own, pend, g) ∧
                bfollow g ((i, a) :: v.1) own pend t = some (P, m, c) ∧ bad P m t c
            have hs : ∀ a v, start a v ↔
                ∃ out, bfollow g ((i, a) :: v.1) own pend t = some out ∧
                  bad out.1 out.2.1 t out.2.2 := by
              intro a v
              constructor
              · rintro ⟨own', pend', g', P, m, c, hS', hf, hb⟩
                rw [hS] at hS'
                cases hS'
                exact ⟨(P, m, c), hf, hb⟩
              · rintro ⟨⟨P, m, c⟩, hf, hb⟩
                exact ⟨own, pend, g, P, m, c, hS, hf, hb⟩
            have key : mean (fun a => lazyMean (next a) (put t i a)
                (fun v => indicator (∃ out, bfollow g ((i, a) :: v.1) own pend t = some out ∧
                  bad out.1 out.2.1 t out.2.2))) ≤
                blaw g (fun out => indicator (bad out.1 out.2.1 t out.2.2)) own pend := by
              have hfull := chainB g (fun out => bad out.1 out.2.1 t out.2.2) (.ask i next) t own pend
              simp only [lazyMean, ht] at hfull
              exact hfull
            have hchain : mean (fun a => lazyMean (next a) (put t i a)
                (fun v => indicator (start a v))) ≤ wt i t :=
              calc mean (fun a => lazyMean (next a) (put t i a) (fun v => indicator (start a v)))
                  = mean (fun a => lazyMean (next a) (put t i a)
                      (fun v => indicator (∃ out, bfollow g ((i, a) :: v.1) own pend t = some out ∧
                        bad out.1 out.2.1 t out.2.2))) :=
                    mean_congr fun a => lazyMean_congr _ _ fun v => indicator_iff (hs a v)
                _ ≤ _ := key
                _ ≤ wt i t := hbad i t own pend g hS
            have step : ∀ a : A,
                lazyMean (next a) (put t i a) (fun r => indicator (hitsChain3 dec bad t ((i, a) :: r.1))) ≤
                  lazyMean (next a) (put t i a) (fun v => indicator (start a v)) +
                    lazyMean (next a) (put t i a) (fun v => decoderFirstWeight dec wt (put t i a) v.1) := by
              intro a
              calc lazyMean (next a) (put t i a) (fun r => indicator (hitsChain3 dec bad t ((i, a) :: r.1)))
                  ≤ lazyMean (next a) (put t i a)
                      (fun v => indicator (start a v) + indicator (hitsChain3 dec bad (put t i a) v.1)) := by
                    apply lazyMean_mono
                    intro v
                    simp only [hitsChain3, ht, true_and]
                    exact indicator_or_le _ _
                _ = lazyMean (next a) (put t i a) (fun v => indicator (start a v)) +
                      lazyMean (next a) (put t i a) (fun v => indicator (hitsChain3 dec bad (put t i a) v.1)) :=
                    lazyMean_add _ _ _ _
                _ ≤ lazyMean (next a) (put t i a) (fun v => indicator (start a v)) +
                      lazyMean (next a) (put t i a) (fun v => decoderFirstWeight dec wt (put t i a) v.1) :=
                    add_le_add le_rfl (ih a (put t i a))
            have hrhs : ∀ a : A,
                lazyMean (next a) (put t i a) (fun r => decoderFirstWeight dec wt t ((i, a) :: r.1)) =
                  wt i t + lazyMean (next a) (put t i a)
                    (fun v => decoderFirstWeight dec wt (put t i a) v.1) := by
              intro a
              calc lazyMean (next a) (put t i a) (fun r => decoderFirstWeight dec wt t ((i, a) :: r.1))
                  = lazyMean (next a) (put t i a)
                      (fun r => wt i t + decoderFirstWeight dec wt (put t i a) r.1) := by
                    apply lazyMean_congr
                    intro v
                    simp only [decoderFirstWeight, ht, hdnone, ne_eq, not_false_eq_true, and_self,
                      if_true]
                _ = lazyMean (next a) (put t i a) (fun _ => wt i t) +
                      lazyMean (next a) (put t i a)
                        (fun v => decoderFirstWeight dec wt (put t i a) v.1) :=
                    lazyMean_add _ _ _ _
                _ = _ := by rw [lazyMean_const]
            calc mean (fun a => lazyMean (next a) (put t i a)
                    (fun r => indicator (hitsChain3 dec bad t ((i, a) :: r.1))))
                ≤ mean (fun a => lazyMean (next a) (put t i a) (fun v => indicator (start a v)) +
                    lazyMean (next a) (put t i a)
                      (fun v => decoderFirstWeight dec wt (put t i a) v.1)) := mean_mono step
              _ = mean (fun a => lazyMean (next a) (put t i a) (fun v => indicator (start a v))) +
                    mean (fun a => lazyMean (next a) (put t i a)
                      (fun v => decoderFirstWeight dec wt (put t i a) v.1)) := mean_add _ _
              _ ≤ wt i t + mean (fun a => lazyMean (next a) (put t i a)
                      (fun v => decoderFirstWeight dec wt (put t i a) v.1)) :=
                    add_le_add hchain le_rfl
              _ = mean (fun a => wt i t + lazyMean (next a) (put t i a)
                      (fun v => decoderFirstWeight dec wt (put t i a) v.1)) := by
                    rw [mean_add, mean_const]
              _ = _ := by
                    apply mean_congr
                    intro a
                    exact (hrhs a).symm

#print axioms weighted_decoded_first_read_mean
end AspisRR.Round216
end
