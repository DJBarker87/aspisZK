import Driver
import Priv3.Priv.P12.Certificates
import Priv3.Priv.P13.Publication
import Priv3.P6.Failure

/-!
Eight-attempt failure probability bounds for the translated `V2-PIN-5` prover
driver (`AspisV2Prover.f5w24_prover.prove_f5w24_with_master_seed`, `6dd16b61...`).

This module connects `V2.Retry5.driver_failure_eq_stop` (from `Driver.lean`) to:
1. `V2.ZK3.Hybrid.Lazy.attempts` and `V2.ZK3.retry` (`Priv3.Priv.P5.RawRows`);
2. `V2.ZK3.Packed.Eval.uniform` (`Priv3.Priv.P12.Certificates`), the
   unconditional four-minor publication bound on the exact `V2-PIN-5` Option B3
   schedule (`213` active rows, `811` inactive rows, `138` copy links);
3. `V2.ZK3.Honest.Trial.Four.slack` (`Priv3.Priv.P13.Publication`) together with
   the `|S| ≤ 2^97` hash-table loss `V2.ZK3.dy 130`;
4. `V2.ZK3.Honest.publication` (`Priv3.P5.Liveness`) and `V2.Sound.RO.Rate`
   (the earlier conditional three-minor model, including exact proofs that
   `9387089 / 10^7 < 94 / 100` and `1 - 128520 / (2^21 - 20) < 94 / 100`);
5. V1's completeness exhaustion bound `33 / 10000` (`docs/COVERAGE.md`).
-/

namespace V2.Retry5
open Aeneas Aeneas.Std AspisV2Prover
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace f5w24_prover
open PMF V2.ZK3 V2.ZK3.Hybrid.Lazy
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-! ### 1. Exact rational comparisons (no external declarations) -/

/-- The earlier three-minor model gives `< 1992 / 10^13`, strictly below `2 * 10^-10`. -/
theorem three_minor_eight_lt_2e10 :
    (612911 / 10000000 : ℚ) ^ 8 < 1992 / 10 ^ 13 ∧
    (1992 / 10 ^ 13 : ℚ) < 2 / 10 ^ 10 := by
  constructor <;> norm_num

/-- The proved three-minor single-attempt lower bound `9387089 / 10^7` is strictly below `0.94`. -/
theorem three_minor_first_lt_094 :
    (9387089 / 10000000 : ℚ) < 94 / 100 ∧
    (1 - 128520 / (2 ^ 21 - 20) : ℚ) < 94 / 100 := by
  constructor <;> norm_num

/-- Helper: `2^-679 ≤ 2^-130 ≤ 1/10^38` without expanding `2^679`. -/
private theorem inv_pow_679_le_inv_pow_130 : ((2 : ℝ)⁻¹) ^ 679 ≤ ((2 : ℝ)⁻¹) ^ 130 := by
  rw [inv_pow, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 130 ≤ 679))

private theorem inv_pow_130_le_ten : ((2 : ℝ)⁻¹) ^ 130 ≤ 1 / 10 ^ 38 := by
  rw [inv_pow, one_div]
  exact inv_anti₀ (by positivity) (by norm_num : (10 : ℝ) ^ 38 ≤ 2 ^ 130)

/-- Exact tight eight-attempt arithmetic for the four-minor `V2-PIN-5` Option B3 cost bound
`Trial.Four.cost < 8974429 / 10^8` (`Priv3.Priv.P13.Publication.slack`). -/
theorem four_minor_eight_tight :
    (8974429 / 100000000 : ℚ) ^ 8 + 8 / (2 : ℚ) ^ 679 < 4207796 / 10 ^ 15 ∧
    (4207796 / 10 ^ 15 : ℚ) < 4208 / 10 ^ 12 := by
  constructor
  · have h679 : 1 / (2 : ℚ) ^ 679 ≤ 1 / (2 : ℚ) ^ 130 :=
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by decide : 130 ≤ 679))
    have hmul : 8 / (2 : ℚ) ^ 679 ≤ 8 / (2 : ℚ) ^ 130 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by decide : 130 ≤ 679))
    exact lt_of_le_of_lt (add_le_add le_rfl hmul) (by norm_num)
  · norm_num

/-- Tight arithmetic including a per-attempt hash-table loss `2^-130` (`|S| ≤ 2^97` in `P13`). -/
theorem four_minor_eight_with_hash_loss_lt :
    (8974429 / 100000000 + (2 : ℝ)⁻¹ ^ 130) ^ 8 + 8 * ((2 : ℝ)⁻¹ ^ 679 + (2 : ℝ)⁻¹ ^ 130) <
      4208 / 10 ^ 12 := by
  have h130 := inv_pow_130_le_ten
  have h679 : ((2 : ℝ)⁻¹) ^ 679 ≤ 1 / 10 ^ 38 := inv_pow_679_le_inv_pow_130.trans h130
  have hb : (0 : ℝ) ≤ 8974429 / 100000000 + ((2 : ℝ)⁻¹) ^ 130 := by positivity
  have hpow : (8974429 / 100000000 + ((2 : ℝ)⁻¹) ^ 130) ^ 8 ≤
      (8974429 / 100000000 + 1 / 10 ^ 38 : ℝ) ^ 8 :=
    pow_le_pow_left₀ hb (by linarith only [h130]) 8
  have hlin : 8 * (((2 : ℝ)⁻¹) ^ 679 + ((2 : ℝ)⁻¹) ^ 130) ≤ 16 / (10 : ℝ) ^ 38 := by
    have : (16 : ℝ) / 10 ^ 38 = 8 * (1 / 10 ^ 38 + 1 / 10 ^ 38) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (add_le_add h679 h130) (by norm_num)
  exact lt_of_le_of_lt (add_le_add hpow hlin) (by norm_num)

/-- Direct rational comparison to V1's completeness exhaustion bound `33 / 10000`. -/
theorem v2_vs_v1_exhaustion :
    (4208 / 10 ^ 12 : ℚ) < (33 / 10000 : ℚ) / 784220 ∧
    (4208 / 10 ^ 12 : ℚ) < 33 / 10000 ∧
    (1992 / 10 ^ 13 : ℚ) < (33 / 10000 : ℚ) / 16566265 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- The four-minor first-attempt bound is `9102557 / 10^7` (strictly below `0.94`). -/
theorem four_minor_first_lt_094 :
    (9102557 / 10000000 : ℚ) < 94 / 100 ∧
    (1 - 188190 / (2 ^ 21 - 20) : ℚ) < 9103 / 10000 := by
  constructor <;> norm_num

/-! ### 2. Single-attempt refinement interface and `stop`-to-`retry` transport -/

/-- Minimal soundness condition relating one translated attempt `trial a` to one model
guard evaluation `g a`:
- when the model publishes (`g a = .inr (some t)`), the translated attempt publishes
  (`.ok (.Ok _)`);
- when the model rejects for retry (`g a = .inl r`), the translated attempt either
  rejects for retry (`.ok (.Err .Rejected)`) or publishes (`.ok (.Ok _)`);
- when the model reports a scan abort (`g a = .inr none`), no condition is imposed
  because `noPublication` already charges probability `1`. -/
def RefinesAttemptAt {A R T : Type} (g : A → R ⊕ Option T) (u : U8 × Trial) (a : A) : Prop :=
  (∀ t, g a = .inr (some t) → ∃ proof ranks, u.2 = .ok (.Ok (proof, ranks))) ∧
  (∀ r, g a = .inl r →
    u.2 = .ok (.Err .Rejected) ∨ ∃ proof ranks, u.2 = .ok (.Ok (proof, ranks)))

/-- Universal version of `RefinesAttemptAt` across a sample space `A`. -/
def RefinesAttempt {A R T : Type} (g : A → R ⊕ Option T) (trial : A → U8 × Trial) : Prop :=
  ∀ a, RefinesAttemptAt g (trial a) a

/-- Helper: `yes` of `stop` is always at most `1`. -/
theorem yes_stop_le_one {α R T : Type} (g : α → R ⊕ Option T)
    (finish : List R → Option (Option T) → PMF Bool) (n : ℕ) (x : Fin n → α) (rs : List R) :
    V2.ZK3.yes (stop g finish n x rs) ≤ 1 := by
  unfold V2.ZK3.yes
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (stop g finish n x rs) true)

/-- Helper: `yes` of `stop` is always nonnegative. -/
theorem yes_stop_nonneg {α R T : Type} (g : α → R ⊕ Option T)
    (finish : List R → Option (Option T) → PMF Bool) (n : ℕ) (x : Fin n → α) (rs : List R) :
    0 ≤ V2.ZK3.yes (stop g finish n x rs) :=
  ENNReal.toReal_nonneg

/-- Pointwise stopping-rule transport: if each step satisfies `RefinesAttemptAt`, the
translated driver's failure indicator is bounded by the model's `noPublication` indicator.
No assumption is required on unused suffixes or on scan-abort samples (`g a = .inr none`). -/
theorem stop_le_model_stop {A R T : Type}
    (g : A → R ⊕ Option T) (n : ℕ) (u : Fin n → U8 × Trial) (x : Fin n → A)
    (href : ∀ i : Fin n, RefinesAttemptAt g (u i) (x i))
    (rs : List U8) (rs' : List R) :
    V2.ZK3.yes (stop classify finishFail n u rs) ≤
      V2.ZK3.yes (stop g V2.ZK3.Honest.noPublication n x rs') := by
  induction n generalizing rs rs' with
  | zero =>
    simp [stop, finishFail, isFailure, V2.ZK3.Honest.noPublication, V2.ZK3.yes]
  | succ n ih =>
    rw [stop, stop]
    have h0 := href 0
    cases hg : g (x 0) with
    | inr ot =>
      cases ot with
      | none =>
        change V2.ZK3.yes (stop classify finishFail (n + 1) _ _) ≤ _
        simpa [V2.ZK3.Honest.noPublication, V2.ZK3.yes] using
          yes_stop_le_one classify finishFail (n + 1) u rs
      | some t =>
        obtain ⟨proof, ranks, hp⟩ := h0.1 t hg
        simp [classify, hp, Result.match.ok, finishFail, isFailure, V2.ZK3.yes]
    | inl r =>
      rcases h0.2 r hg with hrej | ⟨proof, ranks, hp⟩
      · simp only [classify, hrej, Result.match.ok]
        exact ih (Fin.tail u) (Fin.tail x) (fun i => href i.succ) (rs ++ [(u 0).1]) (rs' ++ [r])
      · simp [classify, hp, Result.match.ok, finishFail, isFailure, V2.ZK3.yes]

/-- Quantitative pointwise transport with a per-attempt discrepancy predicate `bad`:
every failed refinement attempt adds at most `1` to the indicator bound. -/
theorem stop_le_model_stop_with_bad {A R T : Type}
    (g : A → R ⊕ Option T) (bad : A → Prop) (n : ℕ)
    (u : Fin n → U8 × Trial) (x : Fin n → A)
    (href : ∀ i : Fin n, ¬ bad (x i) → RefinesAttemptAt g (u i) (x i))
    (rs : List U8) (rs' : List R) :
    V2.ZK3.yes (stop classify finishFail n u rs) ≤
      V2.ZK3.yes (stop g V2.ZK3.Honest.noPublication n x rs') +
        ∑ i : Fin n, (if bad (x i) then (1 : ℝ) else 0) := by
  induction n generalizing rs rs' with
  | zero =>
    simp [stop, finishFail, isFailure, V2.ZK3.Honest.noPublication, V2.ZK3.yes]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have htail : 0 ≤ ∑ i : Fin n, (if bad (x i.succ) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun i _ => by split <;> norm_num
    by_cases hb : bad (x 0)
    · have h1 := yes_stop_le_one classify finishFail (n + 1) u rs
      have hmod := yes_stop_nonneg g V2.ZK3.Honest.noPublication (n + 1) x rs'
      simp only [hb, ↓reduceIte]
      linarith only [h1, htail, hmod]
    · have h0 := href 0 hb
      simp only [hb, ↓reduceIte, zero_add]
      cases hg : g (x 0) with
      | inr ot =>
        cases ot with
        | none =>
          have h1 := yes_stop_le_one classify finishFail (n + 1) u rs
          have h2 : V2.ZK3.yes (stop g V2.ZK3.Honest.noPublication (n + 1) x rs') = 1 := by
            rw [stop, hg]
            simp [V2.ZK3.Honest.noPublication, V2.ZK3.yes]
          rw [h2]
          linarith only [h1, htail]
        | some t =>
          obtain ⟨proof, ranks, hp⟩ := h0.1 t hg
          have h1 : V2.ZK3.yes (stop classify finishFail (n + 1) u rs) = 0 := by
            rw [stop]
            simp [classify, hp, Result.match.ok, finishFail, isFailure, V2.ZK3.yes]
          have h2 : V2.ZK3.yes (stop g V2.ZK3.Honest.noPublication (n + 1) x rs') = 0 := by
            rw [stop, hg]
            simp [V2.ZK3.Honest.noPublication, V2.ZK3.yes]
          rw [h1, h2, zero_add]
          exact htail
      | inl r =>
        rcases h0.2 r hg with hrej | ⟨proof, ranks, hp⟩
        · rw [stop, stop, hg]
          simp only [classify, hrej, Result.match.ok]
          exact ih (Fin.tail u) (Fin.tail x) (fun i hi => href i.succ hi)
            (rs ++ [(u 0).1]) (rs' ++ [r])
        · have h1 : V2.ZK3.yes (stop classify finishFail (n + 1) u rs) = 0 := by
            rw [stop]
            simp [classify, hp, Result.match.ok, finishFail, isFailure, V2.ZK3.yes]
          have hmod := yes_stop_nonneg g V2.ZK3.Honest.noPublication (n + 1) x rs'
          rw [h1]
          linarith only [hmod, htail]

/-- Coordinate marginal of `uniformOfFintype (Fin n → A)` on `i : Fin n`. -/
private theorem uniform_fin_marginal {A : Type} [Fintype A] [Nonempty A]
    (n : ℕ) (i : Fin n) (E : A → Prop) :
    V2.ZK3.Honest.chance (uniformOfFintype (Fin n → A)) (fun x => E (x i)) =
      V2.ZK3.Honest.chance (uniformOfFintype A) E := by
  unfold V2.ZK3.Honest.chance V2.ZK3.avg
  have h1 : ∀ x : Fin n → A,
      (uniformOfFintype (Fin n → A) x).toReal = (Fintype.card (Fin n → A) : ℝ)⁻¹ := by
    intro x
    simp [uniformOfFintype_apply, ENNReal.toReal_inv]
  have h2 : ∀ a : A, (uniformOfFintype A a).toReal = (Fintype.card A : ℝ)⁻¹ := by
    intro a
    simp [uniformOfFintype_apply, ENNReal.toReal_inv]
  simp_rw [h1, h2, ← Finset.mul_sum]
  have hcard : Fintype.card (Fin n → A) = Fintype.card A ^ n := by simp
  rw [hcard]
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have hsplit : (∑ x : Fin (n + 1) → A, if E (x i) then (1 : ℝ) else 0) =
        Fintype.card A ^ n * ∑ a : A, if E a then (1 : ℝ) else 0 := by
      let e1 : (Fin (n + 1) → A) ≃ (Fin (n + 1) → A) :=
        Equiv.piCongrLeft (fun _ => A) (Equiv.swap (0 : Fin (n + 1)) i)
      let e2 : A × (Fin n → A) ≃ (Fin (n + 1) → A) := Fin.consEquiv (fun _ : Fin (n + 1) => A)
      have step1 : (∑ x : Fin (n + 1) → A, if E (x i) then (1 : ℝ) else 0) =
          ∑ y : Fin (n + 1) → A, if E (y 0) then (1 : ℝ) else 0 := by
        refine Fintype.sum_equiv e1.symm _ _ fun x => ?_
        have h := Equiv.piCongrLeft_apply_apply (fun _ => A) (Equiv.swap (0 : Fin (n + 1)) i)
          (e1.symm x) 0
        have heq : e1 (e1.symm x) = x := e1.apply_symm_apply x
        rw [heq] at h
        simp [Equiv.swap_apply_left] at h
        rw [h]
      rw [step1]
      have step2 : (∑ y : Fin (n + 1) → A, if E (y 0) then (1 : ℝ) else 0) =
          ∑ p : A × (Fin n → A), if E p.1 then (1 : ℝ) else 0 :=
        Fintype.sum_equiv e2.symm _ _ fun y => by
          change (if E (y 0) then (1 : ℝ) else 0) = (if E (y 0) then 1 else 0)
          rfl
      rw [step2, Fintype.sum_prod_type]
      have hinner : ∀ a : A,
          (∑ _b : Fin n → A, if E a then (1 : ℝ) else 0) =
            (Fintype.card A ^ n : ℝ) * (if E a then (1 : ℝ) else 0) := by
        intro a
        by_cases ha : E a <;> simp [ha, Finset.sum_const, Fintype.card_pi]
      simp_rw [hinner]
      rw [← Finset.mul_sum]
    rw [hsplit]
    have hpos : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    push_cast
    field_simp [hpos]
    ring

/-- Generic driver-to-model retry theorem for the translated `V2-PIN-5` driver
(`prove_f5w24_with_master_seed`) under `uniformOfFintype (Fin 8 → A)` with an explicit
per-attempt discrepancy predicate `bad` whose marginal probability is at most `ε`. -/
theorem driver_failure_le_retry_with_loss {A R T : Type} [Fintype A] [Nonempty A]
    (p : PairForestTerminalStatement24) (tr : Trace24)
    (lo hi : SharedLoPoints)
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (seedOf : (Fin 8 → A) → Block)
    (g : A → R ⊕ Option T) (bad : A → Prop) (ε : ℝ)
    (hbad : V2.ZK3.Honest.chance (uniformOfFintype A) bad ≤ ε)
    (href : ∀ x : Fin 8 → A, ∀ i : Fin 8, ¬ bad (x i) →
      RefinesAttemptAt g (schedule p tr (seedOf x) lo hi 0#u8 8 rfl i) (x i)) :
    V2.ZK3.yes ((uniformOfFintype (Fin 8 → A)).bind fun x =>
      PMF.pure (isFailure (prove_f5w24_with_master_seed p tr .S2 (seedOf x)))) ≤
      V2.ZK3.yes (V2.ZK3.retry (uniformOfFintype A) g V2.ZK3.Honest.noPublication 8 []) +
        8 * ε := by
  have h1 :
      V2.ZK3.yes ((uniformOfFintype (Fin 8 → A)).bind fun x =>
        PMF.pure (isFailure (prove_f5w24_with_master_seed p tr .S2 (seedOf x)))) =
      V2.ZK3.avg (uniformOfFintype (Fin 8 → A)) fun x =>
        V2.ZK3.yes (stop classify finishFail 8 (schedule p tr (seedOf x) lo hi 0#u8 8 rfl) []) := by
    rw [V2.ZK3.yes_bind]
    apply congrArg (V2.ZK3.avg _)
    funext x
    rw [driver_failure_eq_stop p tr (seedOf x) lo hi hl hh]
  rw [h1, V2.ZK3.Hybrid.Lazy.attempts g V2.ZK3.Honest.noPublication 8 [], V2.ZK3.yes_bind]
  have hstep :
      V2.ZK3.avg (uniformOfFintype (Fin 8 → A)) (fun x =>
        V2.ZK3.yes (stop classify finishFail 8 (schedule p tr (seedOf x) lo hi 0#u8 8 rfl) [])) ≤
      V2.ZK3.avg (uniformOfFintype (Fin 8 → A)) (fun x =>
        V2.ZK3.yes (stop g V2.ZK3.Honest.noPublication 8 x []) +
          ∑ i : Fin 8, (if bad (x i) then (1 : ℝ) else 0)) := by
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left
      (stop_le_model_stop_with_bad g bad 8 _ x (href x) [] []) ENNReal.toReal_nonneg
  refine hstep.trans ?_
  have hadd :
      V2.ZK3.avg (uniformOfFintype (Fin 8 → A)) (fun x =>
        V2.ZK3.yes (stop g V2.ZK3.Honest.noPublication 8 x []) +
          ∑ i : Fin 8, (if bad (x i) then (1 : ℝ) else 0)) =
      V2.ZK3.avg (uniformOfFintype (Fin 8 → A)) (fun x =>
        V2.ZK3.yes (stop g V2.ZK3.Honest.noPublication 8 x [])) +
      ∑ i : Fin 8, V2.ZK3.Honest.chance (uniformOfFintype (Fin 8 → A)) (fun x => bad (x i)) := by
    unfold V2.ZK3.avg V2.ZK3.Honest.chance
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  rw [hadd]
  apply add_le_add le_rfl
  calc
    ∑ i : Fin 8, V2.ZK3.Honest.chance (uniformOfFintype (Fin 8 → A)) (fun x => bad (x i))
      = ∑ _i : Fin 8, V2.ZK3.Honest.chance (uniformOfFintype A) bad := by
          apply Finset.sum_congr rfl
          intro i _
          exact uniform_fin_marginal 8 i bad
    _ ≤ ∑ _i : Fin 8, ε := Finset.sum_le_sum fun _ _ => hbad
    _ = 8 * ε := by simp

/-- Exact (zero-loss) driver-to-model retry theorem for `prove_f5w24_with_master_seed`. -/
theorem driver_failure_le_retry {A R T : Type} [Fintype A] [Nonempty A]
    (p : PairForestTerminalStatement24) (tr : Trace24)
    (lo hi : SharedLoPoints)
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (seedOf : (Fin 8 → A) → Block)
    (g : A → R ⊕ Option T)
    (href : ∀ x : Fin 8 → A, ∀ i : Fin 8,
      RefinesAttemptAt g (schedule p tr (seedOf x) lo hi 0#u8 8 rfl i) (x i)) :
    V2.ZK3.yes ((uniformOfFintype (Fin 8 → A)).bind fun x =>
      PMF.pure (isFailure (prove_f5w24_with_master_seed p tr .S2 (seedOf x)))) ≤
      V2.ZK3.yes (V2.ZK3.retry (uniformOfFintype A) g V2.ZK3.Honest.noPublication 8 []) := by
  have h := driver_failure_le_retry_with_loss p tr lo hi hl hh seedOf g (fun _ => False) 0
    (by unfold V2.ZK3.Honest.chance V2.ZK3.avg; simp) (fun x i _ => href x i)
  linarith only [h]

/-! ### 3. Explicit `V2-PIN-5` Option B3 (`213` active rows, `811` inactive rows) theorems -/

/-- Exact `V2-PIN-5` Option B3 four-minor model bound (re-exporting
`V2.ZK3.Packed.Eval.uniform`, whose `active` mask equals `build_copy_schedule_24_pin5`
bit-for-bit with `213` active rows, `811` inactive rows, and `138` copy links). -/
theorem pin5_four_model_bounds (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) :
    let μ := V2.ZK3.uniformOfFintype V2.ZK3.Honest.Trial.Pool
    let g := V2.ZK3.StrictRank.check e V2.ZK3.Honest.Trial.Domain.node
    9102557 / 10000000 < V2.ZK3.Honest.chance μ (fun i => g i = .inr (some i)) ∧
    V2.ZK3.yes (V2.ZK3.retry μ g V2.ZK3.Honest.noPublication 8 []) < 4208 / 10 ^ 12 :=
  V2.ZK3.Packed.Eval.uniform e

/-- Unconditional four-minor eight-attempt failure bound for the translated `V2-PIN-5`
driver (`prove_f5w24_with_master_seed`) on any `RefinesAttemptAt`-coupled 8-attempt
uniform `Pool` draw: `< 4208 / 10^12 = 4.208 × 10^-9`, over `784,220×` below V1's `33 / 10000`. -/
theorem pin5_four_driver_failure_lt
    (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
    (p : PairForestTerminalStatement24) (tr : Trace24)
    (lo hi : SharedLoPoints)
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (seedOf : (Fin 8 → V2.ZK3.Honest.Trial.Pool) → Block)
    (href : ∀ x i,
      RefinesAttemptAt (V2.ZK3.StrictRank.check e V2.ZK3.Honest.Trial.Domain.node)
        (schedule p tr (seedOf x) lo hi 0#u8 8 rfl i) (x i)) :
    V2.ZK3.yes ((V2.ZK3.uniformOfFintype (Fin 8 → V2.ZK3.Honest.Trial.Pool)).bind fun x =>
      PMF.pure (isFailure (prove_f5w24_with_master_seed p tr .S2 (seedOf x)))) <
      4208 / 10 ^ 12 :=
  (driver_failure_le_retry p tr lo hi hl hh seedOf _ href).trans_lt (pin5_four_model_bounds e).2

/-- Tighter four-minor eight-attempt failure bound for the translated `V2-PIN-5` driver
including a per-attempt discrepancy `ε ≤ dy 130 = 2^-130` (matching `Priv3.Priv.P13.Publication`
at `|S| ≤ 2^97` external oracle entries): the sum remains strictly below `4208 / 10^12`. -/
theorem pin5_four_driver_failure_lt_with_hash_loss
    (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F)
    (p : PairForestTerminalStatement24) (tr : Trace24)
    (lo hi : SharedLoPoints)
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (seedOf : (Fin 8 → V2.ZK3.Honest.Trial.Pool) → Block)
    (bad : V2.ZK3.Honest.Trial.Pool → Prop)
    (hbad : V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype V2.ZK3.Honest.Trial.Pool) bad ≤
      V2.ZK3.dy 130)
    (href : ∀ x i, ¬ bad (x i) →
      RefinesAttemptAt (V2.ZK3.StrictRank.check e V2.ZK3.Honest.Trial.Domain.node)
        (schedule p tr (seedOf x) lo hi 0#u8 8 rfl i) (x i)) :
    V2.ZK3.yes ((V2.ZK3.uniformOfFintype (Fin 8 → V2.ZK3.Honest.Trial.Pool)).bind fun x =>
      PMF.pure (isFailure (prove_f5w24_with_master_seed p tr .S2 (seedOf x)))) <
      4208 / 10 ^ 12 := by
  let μ := V2.ZK3.uniformOfFintype V2.ZK3.Honest.Trial.Pool
  let g := V2.ZK3.StrictRank.check e V2.ZK3.Honest.Trial.Domain.node
  have hdrv := driver_failure_le_retry_with_loss p tr lo hi hl hh seedOf g bad (V2.ZK3.dy 130) hbad href
  have hfail := V2.ZK3.Honest.Trial.Four.failure e V2.ZK3.Packed.Eval.tests
  have hslack := (Rat.cast_lt (K := ℝ)).mpr V2.ZK3.Honest.Trial.Four.slack
  push_cast at hslack
  have hrej : V2.ZK3.rejectRate μ g ≤ V2.ZK3.Honest.chance μ (fun i => g i ≠ .inr (some i)) := by
    unfold V2.ZK3.rejectRate V2.ZK3.Honest.chance V2.ZK3.avg
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split_ifs <;> try norm_num
    rename_i hy hn
    rw [not_ne_iff.mp hn] at hy
    exact False.elim (Bool.false_ne_true hy)
  have hscan : V2.ZK3.Honest.chance μ (fun i => g i = .inr none) ≤ (V2.Sound.RO.Rate.scan : ℝ) := by
    have early (i : V2.ZK3.Honest.Trial.Pool) (h : g i = .inr none) :
        (V2.ZK3.Honest.Trial.model e V2.ZK3.Honest.Trial.Domain.node i).scan = none := by
      change V2.ZK3.StrictRank.check e V2.ZK3.Honest.Trial.Domain.node i = .inr none at h
      simp only [V2.ZK3.StrictRank.check] at h
      split_ifs at h <;> first | assumption | cases h
    apply le_trans _ (V2.ZK3.Honest.Trial.scan e
      (V2.ZK3.Honest.Trial.model e V2.ZK3.Honest.Trial.Domain.node))
    unfold V2.ZK3.Honest.chance V2.ZK3.avg
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split_ifs <;> first | norm_num; done | exact absurd (early _ (by assumption)) (by assumption)
  have hmod := V2.ZK3.Honest.allErrors μ g 8 [] (b := 8974429 / 100000000)
    (e := (V2.Sound.RO.Rate.scan : ℝ)) (by norm_num) (by norm_num)
    (by unfold V2.Sound.RO.Rate.scan; positivity) (hrej.trans (hfail.trans hslack.le)) hscan
  have hscan_eq : (V2.Sound.RO.Rate.scan : ℝ) = ((2 : ℝ)⁻¹) ^ 679 := by
    unfold V2.Sound.RO.Rate.scan
    push_cast
    rw [inv_pow, one_div]
  have hdy : V2.ZK3.dy 130 = ((2 : ℝ)⁻¹) ^ 130 := by
    unfold V2.ZK3.dy
    rw [inv_pow]
  rw [hscan_eq] at hmod
  rw [hdy] at hdrv
  have htight : (8974429 / 100000000 : ℝ) ^ 8 + (8 : ℕ) * ((2 : ℝ)⁻¹) ^ 679 +
      8 * ((2 : ℝ)⁻¹) ^ 130 < 4208 / 10 ^ 12 := by
    have hq := (Rat.cast_lt (K := ℝ)).mpr four_minor_eight_tight.1
    have hq2 := (Rat.cast_lt (K := ℝ)).mpr four_minor_eight_tight.2
    push_cast at hq hq2
    have h679 : ((8 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ 679 = 8 / (2 : ℝ) ^ 679 := by
      push_cast; rw [inv_pow]; ring
    have h130 := inv_pow_130_le_ten
    rw [h679]
    linarith only [hq, h130]
  exact (hdrv.trans (add_le_add hmod le_rfl)).trans_lt htight

/-! ### 4. Connection to the earlier conditional three-minor model (`< 1992 / 10^13 < 2 * 10^-10`) -/

/-- Connects the translated `V2-PIN-5` driver to the earlier conditional three-minor model
(`Priv3.P5.Liveness.missing` + `Priv3.P6.Failure.eightErrors`, degree `128,520`), giving
`< 1992 / 10^13 < 2 * 10^-10` under `V2.ZK3.Honest.Certificate`. -/
theorem pin5_three_driver_failure_lt
    {A K L H E : Type} [Fintype A] [Nonempty A] [Field K] [Field L] [Field H]
    [Fintype K] [Algebra L H] [FiniteDimensional L H] {m : Finset L}
    (draw : A → V2.ZK3.Honest.Tape K L m)
    (cert : V2.ZK3.Honest.Certificate (uniformOfFintype A) draw E H)
    (p : PairForestTerminalStatement24) (tr : Trace24)
    (lo hi : SharedLoPoints)
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (seedOf : (Fin 8 → A) → Block)
    (href : ∀ x i,
      RefinesAttemptAt (V2.ZK3.Honest.guard draw)
        (schedule p tr (seedOf x) lo hi 0#u8 8 rfl i) (x i)) :
    V2.ZK3.yes ((uniformOfFintype (Fin 8 → A)).bind fun x =>
      PMF.pure (isFailure (prove_f5w24_with_master_seed p tr .S2 (seedOf x)))) <
      1992 / 10 ^ 13 := by
  have h1 := driver_failure_le_retry p tr lo hi hl hh seedOf (V2.ZK3.Honest.guard draw) href
  have h2 := V2.ZK3.Honest.eightErrors (uniformOfFintype A) draw
    (V2.ZK3.Honest.missing (uniformOfFintype A) draw cert) cert.scan
  exact h1.trans_lt h2

/-! ### 5. Non-vacuity witnesses -/

/-- `RefinesAttempt` is satisfiable for every model guard `g` (witnessed by a pure trial
that publishes when `g a = .inr (some _)`, rejects on `.inl _`, and rejects on `.inr none`). -/
theorem exists_refinesAttempt {A R T : Type} (g : A → R ⊕ Option T)
    (proof : alloc.vec.Vec U8) (ranks : Array Usize 4#usize) :
    ∃ trial : A → U8 × Trial, RefinesAttempt g trial := by
  refine ⟨fun a => (0#u8, match g a with
    | .inr (some _) => .ok (.Ok (proof, ranks))
    | _ => .ok (.Err .Rejected)), ?_⟩
  intro a
  refine ⟨?_, ?_⟩
  · intro t ht; exact ⟨proof, ranks, by simp [ht]⟩
  · intro r hr; exact .inl (by simp [hr])

/-- Non-vacuity of the driver stopping rule when attempt `0` publishes. -/
theorem nonvacuous_first_ok
    (p : PairForestTerminalStatement24) (tr : Trace24) (master : Block)
    (lo hi : SharedLoPoints) {proof ranks}
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (h0 : attempt p tr master lo hi 0#u8 = .ok (.Ok (proof, ranks))) :
    V2.ZK3.yes (PMF.pure (isFailure (prove_f5w24_with_master_seed p tr .S2 master))) = 0 := by
  rw [(first_attempt_success_driver p tr master lo hi hl hh h0).2]
  simp [V2.ZK3.yes]

/-- Non-vacuity of `AttemptsExhausted`: when all eight attempts reject, the driver's
failure indicator evaluates to `1`. -/
theorem nonvacuous_all_rejected
    (p : PairForestTerminalStatement24) (tr : Trace24) (master : Block)
    (lo hi : SharedLoPoints)
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (hall : ∀ i : Fin 8,
      (schedule p tr master lo hi 0#u8 8 rfl i).2 = .ok (.Err .Rejected)) :
    V2.ZK3.yes (PMF.pure (isFailure (prove_f5w24_with_master_seed p tr .S2 master))) = 1 := by
  rw [(all_eight_rejected_driver p tr master lo hi hl hh hall).2]
  simp [V2.ZK3.yes]

#print axioms three_minor_eight_lt_2e10
#print axioms three_minor_first_lt_094
#print axioms four_minor_eight_tight
#print axioms four_minor_eight_with_hash_loss_lt
#print axioms v2_vs_v1_exhaustion
#print axioms four_minor_first_lt_094
#print axioms yes_stop_le_one
#print axioms yes_stop_nonneg
#print axioms stop_le_model_stop
#print axioms stop_le_model_stop_with_bad
#print axioms driver_failure_le_retry_with_loss
#print axioms driver_failure_le_retry
#print axioms pin5_four_model_bounds
#print axioms pin5_four_driver_failure_lt
#print axioms pin5_four_driver_failure_lt_with_hash_loss
#print axioms pin5_three_driver_failure_lt
#print axioms exists_refinesAttempt
#print axioms nonvacuous_first_ok
#print axioms nonvacuous_all_rejected

end
end V2.Retry5
