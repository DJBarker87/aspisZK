import AspisWeightedFirstRead

/-! RR-KS round 7, step 1a: the decoded first-read union bound against the EXPECTED weight of the
trace.

`AspisPerStep.WeightedFirstRead.weighted_decoded_first_read_bound` bounds the hit mass by a
pathwise budget `W` (every oracle, every branch).  The charge of a decoded start is a function of
its address and of the table before its answer is drawn, so the same induction gives the stronger
statement with the budget replaced by the expectation, under the lazy-oracle law, of the weight of
the trace actually read (`decoderFirstWeight`):

* `weighted_first_read_bound_expect`: hit mass `<=` `lazyMean q t (decoderFirstWeight dec wt t ·.1)`,
  with the same hypothesis `hbad` as the pathwise theorem and no other.

A pathwise bound `W` on the trace weight is the special case (`lazyMean_const`), so nothing is lost;
what is gained is that the weight of a read may depend on earlier oracle answers (such as the running
digest of a Merkle path) and be averaged over them.  This is a generic probability theorem; it says
nothing about the Aspis verifier by itself. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS7
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1.DecodedFirstReadUnionBound
open AspisPerStep.WeightedFirstRead
attribute [local instance] Classical.propDecidable

/-- THE EXPECTED-WEIGHT FORM of the weighted decoded first-read bound. -/
theorem weighted_first_read_bound_expect {X M C Pf I A Y : Type} [DecidableEq I]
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
          have e1 : lazyMean (next a) t (fun r => indicator (hitsChain3 dec bad t ((i, a) :: r.1))) =
              lazyMean (next a) t (fun r => indicator (hitsChain3 dec bad t r.1)) := by
            apply lazyMean_congr
            intro v
            apply indicator_iff
            simp only [hitsChain3, put_self t i a ht, ht]
            simp
          have e2 : lazyMean (next a) t (fun r => decoderFirstWeight dec wt t ((i, a) :: r.1)) =
              lazyMean (next a) t (fun r => decoderFirstWeight dec wt t r.1) := by
            apply lazyMean_congr
            intro v
            simp only [decoderFirstWeight, ht, put_self t i a ht, reduceCtorEq, false_and,
              if_false, zero_add]
          rw [e1, e2]
          exact ih a t
      | none =>
          simp only [lazyMean, ht]
          by_cases hdnone : dec i t = none
          · have e1 : mean (fun a => lazyMean (next a) (put t i a)
                (fun r => indicator (hitsChain3 dec bad t ((i, a) :: r.1)))) =
                mean (fun a => lazyMean (next a) (put t i a)
                  (fun v => indicator (hitsChain3 dec bad (put t i a) v.1))) := by
              apply mean_congr
              intro a
              apply lazyMean_congr
              intro v
              apply indicator_iff
              simp only [hitsChain3, ht, true_and, hdnone, reduceCtorEq, false_and]
              simp
            have e2 : mean (fun a => lazyMean (next a) (put t i a)
                (fun r => decoderFirstWeight dec wt t ((i, a) :: r.1))) =
                mean (fun a => lazyMean (next a) (put t i a)
                  (fun r => decoderFirstWeight dec wt (put t i a) r.1)) := by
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
            have hcond : i = i ∧ t i = none ∧ dec i t ≠ none := ⟨rfl, ht, hdnone⟩
            have e2 : ∀ a : A, lazyMean (next a) (put t i a)
                (fun r => decoderFirstWeight dec wt t ((i, a) :: r.1)) =
                wt i t + lazyMean (next a) (put t i a)
                  (fun r => decoderFirstWeight dec wt (put t i a) r.1) := by
              intro a
              have e : ∀ r : View I A (Pf × Bool),
                  decoderFirstWeight dec wt t ((i, a) :: r.1) =
                    wt i t + decoderFirstWeight dec wt (put t i a) r.1 := by
                intro r
                simp only [decoderFirstWeight, ht, hdnone, ne_eq, not_false_eq_true, and_self,
                  if_true]
              rw [lazyMean_congr _ _ (fun r => e r), lazyMean_add, lazyMean_const]
            have step : ∀ a : A,
                lazyMean (next a) (put t i a)
                    (fun r => indicator (hitsChain3 dec bad t ((i, a) :: r.1))) ≤
                  lazyMean (next a) (put t i a) (fun v => indicator (start a v)) +
                    lazyMean (next a) (put t i a)
                      (fun r => decoderFirstWeight dec wt (put t i a) r.1) := by
              intro a
              calc lazyMean (next a) (put t i a)
                      (fun r => indicator (hitsChain3 dec bad t ((i, a) :: r.1)))
                  ≤ lazyMean (next a) (put t i a)
                      (fun v => indicator (start a v) +
                        indicator (hitsChain3 dec bad (put t i a) v.1)) := by
                    apply lazyMean_mono
                    intro v
                    simp only [hitsChain3, ht, true_and]
                    exact indicator_or_le _ _
                _ = lazyMean (next a) (put t i a) (fun v => indicator (start a v)) +
                      lazyMean (next a) (put t i a)
                        (fun v => indicator (hitsChain3 dec bad (put t i a) v.1)) :=
                    lazyMean_add _ _ _ _
                _ ≤ lazyMean (next a) (put t i a) (fun v => indicator (start a v)) +
                      lazyMean (next a) (put t i a)
                        (fun r => decoderFirstWeight dec wt (put t i a) r.1) := by
                    have := ih a (put t i a)
                    linarith
            have e3 : mean (fun a => lazyMean (next a) (put t i a)
                (fun r => decoderFirstWeight dec wt t ((i, a) :: r.1))) =
                wt i t + mean (fun a => lazyMean (next a) (put t i a)
                  (fun r => decoderFirstWeight dec wt (put t i a) r.1)) := by
              rw [mean_congr e2, mean_add, mean_const]
            rw [e3]
            calc mean (fun a => lazyMean (next a) (put t i a)
                    (fun r => indicator (hitsChain3 dec bad t ((i, a) :: r.1))))
                ≤ mean (fun a => lazyMean (next a) (put t i a) (fun v => indicator (start a v)) +
                    lazyMean (next a) (put t i a)
                      (fun r => decoderFirstWeight dec wt (put t i a) r.1)) := mean_mono step
              _ = mean (fun a => lazyMean (next a) (put t i a) (fun v => indicator (start a v))) +
                    mean (fun a => lazyMean (next a) (put t i a)
                      (fun r => decoderFirstWeight dec wt (put t i a) r.1)) := by
                    rw [mean_add]
              _ ≤ wt i t + mean (fun a => lazyMean (next a) (put t i a)
                      (fun r => decoderFirstWeight dec wt (put t i a) r.1)) := by
                    linarith [hchain]

/-- A pathwise bound on the trace weight gives the same bound on the expectation, at every table. -/
theorem lazyMean_trace_le {X M C I A Y O : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) (p : Program I A O) :
    ∀ (t : Table I A) (W : ℚ), WeightedReadsBound dec wt p t W →
      lazyMean p t (fun v => decoderFirstWeight dec wt t v.1) ≤ W := by
  induction p with
  | done o =>
    intro t W h
    simp only [WeightedReadsBound] at h
    change decoderFirstWeight dec wt t [] ≤ W
    simpa [decoderFirstWeight] using h
  | ask i next ih =>
    intro t W h
    cases ht : t i with
    | some a =>
      simp only [WeightedReadsBound, ht] at h
      simp only [lazyMean, ht]
      have e : lazyMean (next a) t (fun r => decoderFirstWeight dec wt t ((i, a) :: r.1)) =
          lazyMean (next a) t (fun r => decoderFirstWeight dec wt t r.1) := by
        apply lazyMean_congr
        intro v
        simp only [decoderFirstWeight, ht, put_self t i a ht, reduceCtorEq, false_and,
          if_false, zero_add]
      rw [e]
      exact ih a t W h
    | none =>
      by_cases hd : dec i t = none
      · simp only [WeightedReadsBound, ht, hd, if_true] at h
        simp only [lazyMean, ht]
        have e : mean (fun a => lazyMean (next a) (put t i a)
            (fun r => decoderFirstWeight dec wt t ((i, a) :: r.1))) =
            mean (fun a => lazyMean (next a) (put t i a)
              (fun r => decoderFirstWeight dec wt (put t i a) r.1)) := by
          apply mean_congr
          intro a
          apply lazyMean_congr
          intro v
          simp only [decoderFirstWeight, ht, hd, ne_eq, not_true_eq_false, and_false,
            if_false, zero_add]
        rw [e]
        calc _ ≤ mean (fun _ : A => W) := mean_mono (fun a => ih a (put t i a) W (h a))
          _ = W := mean_const _
      · simp only [WeightedReadsBound, ht, if_neg hd] at h
        simp only [lazyMean, ht]
        have e : mean (fun a => lazyMean (next a) (put t i a)
            (fun r => decoderFirstWeight dec wt t ((i, a) :: r.1))) =
            mean (fun a => wt i t + lazyMean (next a) (put t i a)
              (fun r => decoderFirstWeight dec wt (put t i a) r.1)) := by
          apply mean_congr
          intro a
          have e' : ∀ r : View I A O, decoderFirstWeight dec wt t ((i, a) :: r.1) =
              wt i t + decoderFirstWeight dec wt (put t i a) r.1 := by
            intro r
            simp only [decoderFirstWeight, ht, hd, ne_eq, not_false_eq_true, and_self, if_true]
          rw [lazyMean_congr _ _ (fun r => e' r), lazyMean_add, lazyMean_const]
        rw [e]
        calc _ ≤ mean (fun _ : A => W) := by
              apply mean_mono
              intro a
              have := ih a (put t i a) (W - wt i t) (h a)
              linarith
          _ = W := mean_const _

#print axioms weighted_first_read_bound_expect
#print axioms lazyMean_trace_le
end AspisRR.RoundKS7
end
