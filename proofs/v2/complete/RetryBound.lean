import Priv3.Priv.P12.Certificates
import Guard12
import B12P13Scan
import Client14

/-!
# Quantitative V2-PIN-5 Retry-Exhaustion and Non-Publication Bounds (`RetryBound`)

Derives symbolic upper bounds on single-attempt abort probability, 8-attempt retry exhaustion,
and 8-attempt non-publication (exhaustion or query-scan transcript failure) for the balanced
`V2-PIN-5` prover guard `StrictRank.check12` (`2^21` domain, 21 queries, 213 active rows / 811
inactive rows, Option B3 explicit occupancy bit with `delta = 0` sentinel refusal).

All theorems in this module use only Lean's logical axioms (`propext`, `Classical.choice`,
`Quot.sound`) and no large kernel evaluation.
-/

noncomputable section

namespace V2.Complete

open PMF V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.ZK3 V2.ZK3.Honest V2.ZK3.Honest.Trial
open V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.Coupling V2.Coupling.Fourteen.Adaptive
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

/-- Indicator returning `true` for every non-publishing wire result (`failedSeed`, `failedScan`,
or `exhausted`) and `false` for a published proof. -/
def isNonPublished : Wire.Result → Bool
  | .proof _ _ => false
  | _ => true

@[simp] theorem isNonPublished_proof (i : Fin 8) (bs : Exchange.Bytes) :
    isNonPublished (.proof i bs) = false := rfl

@[simp] theorem isNonPublished_exhausted : isNonPublished .exhausted = true := rfl
@[simp] theorem isNonPublished_failedScan : isNonPublished .failedScan = true := rfl
@[simp] theorem isNonPublished_failedSeed : isNonPublished .failedSeed = true := rfl

/-- On V2-PIN-5 Option B3, every `cm[9] == 0` sentinel refusal is removed (`delta = 0`). -/
def optionB3SentinelRefusal : ℝ := 0

/-- Exact symbolic single-attempt abort breakdown on V2-PIN-5 geometry (`2^21` domain, 21 queries,
213 active rows, 811 inactive rows, Option B3 `delta = 0`):
- line-node rank polynomial miss (`deg ≤ 188,190`): `188190 / (2^21 - 20)`
- trace-coordinate polynomial root (`Rate.trace`, `deg ≤ 15,870`)
- extension-field rank polynomials (`Helper`/`Mask`/`D`, total `deg ≤ 8192 + 54176 + 99566`)
- helper-basis singularity (`2 * Sound.atom`)
- out-of-domain circle sampling (`Rate.circle`)
- query-scan failure (`Rate.scan`, non-retrying `Error.Transcript`)
- Option B3 sentinel/occupancy refusal (`0`) -/
theorem check12_cost_formula :
    (Trial.Four.cost : ℝ) + optionB3SentinelRefusal =
      (188190 / (2097152 - 20 : ℚ) : ℝ) +
      (Rate.trace : ℝ) +
      (((8192 + 54176 + 99566 : ℚ) * accepted : ℚ) : ℝ) +
      (2 * Sound.atom : ℝ) +
      (Rate.circle : ℝ) +
      (Rate.scan : ℝ) ∧
    (Trial.Four.cost : ℝ) < 897443 / 10000000 := by
  constructor
  · unfold optionB3SentinelRefusal Trial.Four.cost
    push_cast
    ring
  · have hu : (Trial.Four.cost : ℚ) < 897443 / 10000000 := Trial.Four.upper
    have hu' : ((Trial.Four.cost : ℚ) : ℝ) < ((897443 / 10000000 : ℚ) : ℝ) := Rat.cast_lt.mpr hu
    norm_num at hu'
    exact hu'

/-- Single-attempt abort probabilities for the actual V2-PIN-5 balanced prover guard
`StrictRank.check12` (which equals `Balanced.test` via `V2.Coupling.R3.exactGuard`):
- total single-attempt non-publication probability `≤ Trial.Four.cost < 897443 / 10^7`
- rejection (retry) rate `≤ Trial.Four.cost < 897443 / 10^7`
- non-retrying query-scan (`Error.Transcript`) rate `≤ Rate.scan ≤ 1 / 2^70`
- single-attempt publication probability `> 9102557 / 10^7` (`91.02557%`). -/
theorem check12_single_attempt_bounds (e : Fin orderF ≃ F) :
    let μ := uniformOfFintype Trial.Pool
    let g12 := StrictRank.check12 e Trial.Domain.node
    chance μ (fun i => g12 i ≠ .inr (some i)) ≤ (Trial.Four.cost : ℝ) ∧
    rejectRate μ g12 ≤ (Trial.Four.cost : ℝ) ∧
    rejectRate μ g12 < 897443 / 10000000 ∧
    chance μ (fun i => g12 i = .inr none) ≤ (Rate.scan : ℝ) ∧
    (Rate.scan : ℝ) ≤ 1 / (2 : ℝ) ^ 70 ∧
    9102557 / 10000000 < chance μ (fun i => g12 i = .inr (some i)) := by
  intro μ g12
  have hfail_strict : chance μ (fun i => StrictRank.check e Trial.Domain.node i ≠ .inr (some i)) ≤
      (Trial.Four.cost : ℝ) :=
    Trial.Four.failure e Packed.Eval.tests
  have hfail12 : chance μ (fun i => g12 i ≠ .inr (some i)) ≤ (Trial.Four.cost : ℝ) :=
    (StrictRank.failure12 e Trial.Domain.node μ).trans hfail_strict
  have hup : (Trial.Four.cost : ℝ) < 897443 / 10000000 := check12_cost_formula.2
  have hrej_le : rejectRate μ g12 ≤ chance μ (fun i => g12 i ≠ .inr (some i)) := by
    unfold rejectRate chance avg
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · simp only [ne_eq, not_not] at h2
      rw [h2] at h1
      simp at h1
    · exact zero_le_one
    · exact le_rfl
  have hrej_cost : rejectRate μ g12 ≤ (Trial.Four.cost : ℝ) := hrej_le.trans hfail12
  have hscan12 : chance μ (fun i => g12 i = .inr none) ≤ (Rate.scan : ℝ) := by
    have early (i : Trial.Pool) (h : g12 i = .inr none) : (Trial.model e Trial.Domain.node i).scan = none := by
      simp only [g12, StrictRank.check12] at h
      split_ifs at h <;> first | assumption | cases h
    apply le_trans _ (Trial.scan e (Trial.model e Trial.Domain.node))
    unfold chance avg
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (early i h1) h2
    · exact zero_le_one
    · exact le_rfl
  have htiny : (Rate.scan : ℝ) ≤ 1 / (2 : ℝ) ^ 70 := by
    unfold Rate.scan
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  have hcomp : chance μ (fun i => g12 i = .inr (some i)) +
      chance μ (fun i => g12 i ≠ .inr (some i)) = 1 := by
    unfold chance avg
    rw [← Finset.sum_add_distrib]
    conv_rhs => rw [← mass μ]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : g12 i = .inr (some i) <;>
      simp only [he, ne_eq, not_true_eq_false, ite_true, ite_false, ite_not, mul_one, mul_zero,
        add_zero, zero_add]
  have hpub : 9102557 / 10000000 < chance μ (fun i => g12 i = .inr (some i)) := by
    linarith only [hcomp, hfail12, hup]
  exact ⟨hfail12, hrej_cost, hrej_cost.trans_lt hup, hscan12, htiny, hpub⟩

/-- Exact numerical inequalities for the symbolic 8-attempt retry-exhaustion and non-publication
expressions, including the `620901 / 10^45 + 1 / 2^211` real-prover coupling allowance. -/
theorem numerical_retry_bounds :
    (897443 / 10000000 : ℝ) ^ 8 < 42078 / 10 ^ 13 ∧
    (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 < 42078 / 10 ^ 13 ∧
    (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 + (620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 211) <
      42078 / 10 ^ 13 ∧
    (42078 / 10 ^ 13 : ℝ) < 4208 / 10 ^ 12 ∧
    (4208 / 10 ^ 12 : ℝ) < 33 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Pure 8-attempt retry-exhaustion bound (all 8 attempts return `.inl` rejection) for
`StrictRank.check12` on V2-PIN-5 geometry: `< 420703 / 10^14` (`4.2078 × 10^-9`), strictly
below `4208 / 10^12` and V1's `33 / 10,000`. -/
theorem check12_exhaustion_bound (e : Fin orderF ≃ F) :
    let μ := uniformOfFintype Trial.Pool
    let g12 := StrictRank.check12 e Trial.Domain.node
    yes (retry μ g12 (fun _ t => PMF.pure t.isNone) 8 []) = rejectRate μ g12 ^ 8 ∧
    rejectRate μ g12 ^ 8 < (897443 / 10000000 : ℝ) ^ 8 ∧
    yes (retry μ g12 (fun _ t => PMF.pure t.isNone) 8 []) < 42078 / 10 ^ 13 ∧
    yes (retry μ g12 (fun _ t => PMF.pure t.isNone) 8 []) < 4208 / 10 ^ 12 ∧
    yes (retry μ g12 (fun _ t => PMF.pure t.isNone) 8 []) < 33 / 10000 := by
  intro μ g12
  have heq := exhaustion μ g12 8 []
  have hnonneg : 0 ≤ rejectRate μ g12 := by
    unfold rejectRate avg
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg ENNReal.toReal_nonneg
    dsimp only; split <;> norm_num
  have hlt : rejectRate μ g12 < 897443 / 10000000 := (check12_single_attempt_bounds e).2.2.1
  have hpow : rejectRate μ g12 ^ 8 < (897443 / 10000000 : ℝ) ^ 8 :=
    pow_lt_pow_left₀ hlt hnonneg (by decide)
  have hnum := numerical_retry_bounds
  exact ⟨heq, hpow,
    heq ▸ hpow.trans hnum.1,
    heq ▸ hpow.trans (hnum.1.trans hnum.2.2.2.1),
    heq ▸ hpow.trans (hnum.1.trans (hnum.2.2.2.1.trans hnum.2.2.2.2))⟩

/-- Combined 8-attempt non-publication bound (either all 8 attempts reject OR any reached attempt
hits a non-retrying query-scan `Error.Transcript` abort) for `StrictRank.check12` on V2-PIN-5:
`≤ (897443 / 10^7)^8 + 8 / 2^70 < 420703 / 10^14 < 4208 / 10^12 < 33 / 10,000`. -/
theorem check12_noPublication_bound (e : Fin orderF ≃ F) :
    let μ := uniformOfFintype Trial.Pool
    let g12 := StrictRank.check12 e Trial.Domain.node
    yes (retry μ g12 noPublication 8 []) ≤ (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 ∧
    yes (retry μ g12 noPublication 8 []) < 42078 / 10 ^ 13 ∧
    yes (retry μ g12 noPublication 8 []) < 4208 / 10 ^ 12 ∧
    yes (retry μ g12 noPublication 8 []) < 33 / 10000 := by
  intro μ g12
  have hb := check12_single_attempt_bounds e
  have hle : yes (retry μ g12 noPublication 8 []) ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 * (1 / (2 : ℝ) ^ 70) :=
    allErrors μ g12 8 [] (by norm_num) (by norm_num) (by positivity)
      hb.2.2.1.le (hb.2.2.2.1.trans hb.2.2.2.2.1)
  have hle' : yes (retry μ g12 noPublication 8 []) ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 := by
    linarith only [hle]
  have hnum := numerical_retry_bounds
  exact ⟨hle',
    hle'.trans_lt hnum.2.1,
    hle'.trans_lt (hnum.2.1.trans hnum.2.2.2.1),
    hle'.trans_lt (hnum.2.1.trans (hnum.2.2.2.1.trans hnum.2.2.2.2))⟩

private theorem renderPayment_isNonPublished_false (e : Fin orderF ≃ F) (a : Online.Input)
    (u : Forest.Derivation.Extended.Schedule.Rest) (rs : List Reason)
    (w : Trial.Pool) (hscan : chooseSet w.1.2 ≠ none) (b : Base M) (y : V F 600 × V F 270) :
    isNonPublished (Wire.serialise (Wire.renderPayment e a u rs w b y)) = false := by
  unfold Wire.renderPayment Wire.assemble Online.conclude
  dsimp only
  have h1 := Wire.assembledScan e (Wire.tape u w)
    (Wire.decode e (replies (Wire.nodes (Wire.tape u w)) (Fin.ofNat 8 rs.length)) a w b y)
    a (Fin.ofNat 8 rs.length)
  have h2 : challenges (replies (Wire.nodes (Wire.tape u w)) (Fin.ofNat 8 rs.length)) = w := by
    change challenges (fun j => Wire.tape u w (Forest.Derivation.Extended.Schedule.hashAt (Fin.ofNat 8 rs.length, j))) = w
    exact Wire.challenged u w (Fin.ofNat 8 rs.length)
  rw [h1, h2]
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hscan
  rw [hs]
  rfl

private theorem retry_bind_isNonPublished (e : Fin orderF ≃ F) (a : Online.Input)
    (u : Forest.Derivation.Extended.Schedule.Rest) :
    ∀ (n : ℕ) (rs : List Reason),
      (retry (uniformOfFintype Trial.Pool) (StrictRank.check12 e Trial.Domain.node)
        (simulated (publicData (Trial.model e Trial.Domain.node))
          (fun rs i b v => PMF.pure (Wire.renderPayment e a u rs i b v))
          (fun rs z => PMF.pure (Online.failed rs z))) n rs).bind
        (fun o => PMF.pure (isNonPublished (Wire.serialise o))) =
      retry (uniformOfFintype Trial.Pool) (StrictRank.check12 e Trial.Domain.node)
        noPublication n rs := by
  intro n
  induction n with
  | zero =>
    intro rs
    simp only [retry, simulated, terminal, PMF.pure_bind, Online.failed, Wire.serialise,
      isNonPublished, noPublication, Option.join, Option.isNone]
    rfl
  | succ n ih =>
    intro rs
    rw [retry, retry, PMF.bind_bind]
    apply congrArg (PMF.bind (uniformOfFintype Trial.Pool))
    funext i
    cases h : StrictRank.check12 e Trial.Domain.node i with
    | inl r => exact ih (rs ++ [r])
    | inr t =>
      cases t with
      | none =>
        simp only [simulated, terminal, PMF.pure_bind, Online.failed, Wire.serialise,
          isNonPublished, noPublication, Option.join, Option.isNone]
        rfl
      | some w =>
        have hscan : chooseSet w.1.2 ≠ none := by
          obtain ⟨⟨_, hs, _, _⟩, _, _, hw⟩ := (StrictRank.publishes12 e Trial.Domain.node i w).mp h
          subst hw
          exact hs
        simp only [simulated, terminal, simTape, dummy, PMF.bind_bind, PMF.pure_bind,
          noPublication, Option.join, Option.isNone,
          renderPayment_isNonPublished_false e a u rs w hscan, PMF.bind_const]
        rfl

/-- Exact equality between non-publication probability in the balanced public simulator
`Fourteen.Adaptive.simulate e a` and `yes (retry μ g12 noPublication 8 [])`. -/
theorem simulate_noPublication_eq (e : Fin orderF ≃ F) (a : Online.Input) :
    yes ((Fourteen.Adaptive.simulate e a).bind fun o =>
      PMF.pure (isNonPublished (Wire.serialise o))) =
    yes (retry (uniformOfFintype Trial.Pool) (StrictRank.check12 e Trial.Domain.node)
      noPublication 8 []) := by
  unfold Fourteen.Adaptive.simulate Fourteen.Adaptive.generate
  rw [PMF.bind_bind]
  have hfn : (fun u =>
      (retry (uniformOfFintype Trial.Pool) (StrictRank.check12 e Trial.Domain.node)
        (simulated (publicData (Trial.model e Trial.Domain.node))
          (fun rs i b v => PMF.pure (Wire.renderPayment e a u rs i b v))
          (fun rs z => PMF.pure (Online.failed rs z))) 8 []).bind
        (fun o => PMF.pure (isNonPublished (Wire.serialise o)))) =
      (fun _ => retry (uniformOfFintype Trial.Pool) (StrictRank.check12 e Trial.Domain.node)
        noPublication 8 []) :=
    funext fun u => retry_bind_isNonPublished e a u 8 []
  rw [hfn, PMF.bind_const]

/-- Quantitative 8-attempt non-publication bound for the balanced public simulator
`Fourteen.Adaptive.simulate e a` on V2-PIN-5 geometry. -/
theorem simulate_noPublication_bound (e : Fin orderF ≃ F) (a : Online.Input) :
    yes ((Fourteen.Adaptive.simulate e a).bind fun o =>
      PMF.pure (isNonPublished (Wire.serialise o))) ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 ∧
    yes ((Fourteen.Adaptive.simulate e a).bind fun o =>
      PMF.pure (isNonPublished (Wire.serialise o))) < 42078 / 10 ^ 13 ∧
    yes ((Fourteen.Adaptive.simulate e a).bind fun o =>
      PMF.pure (isNonPublished (Wire.serialise o))) < 4208 / 10 ^ 12 ∧
    yes ((Fourteen.Adaptive.simulate e a).bind fun o =>
      PMF.pure (isNonPublished (Wire.serialise o))) < 33 / 10000 := by
  rw [simulate_noPublication_eq]
  exact check12_noPublication_bound e

#print axioms check12_cost_formula
#print axioms check12_single_attempt_bounds
#print axioms numerical_retry_bounds
#print axioms check12_exhaustion_bound
#print axioms check12_noPublication_bound
#print axioms simulate_noPublication_eq
#print axioms simulate_noPublication_bound

end V2.Complete
