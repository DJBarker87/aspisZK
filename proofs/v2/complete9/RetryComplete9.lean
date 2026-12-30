import Priv3.Pin3.Campaign
import Priv3.Priv.P12.Certificates
import Priv3.Priv.P12.Publication
import Rank5.Priv.P12.Certificates
import Rank5.Priv.P12.Publication

/-!
# Per-Step Quantitative Completeness Helpers for V2-PIN-8 (`complete9/RetryComplete9`)

Provides the per-payment-step retry, coupling, and arithmetic ceiling lemmas for V2-PIN-8
(`809` inactive rows, `8,246` relation-free base draws, `151,520,000` internal calls, Option B3
explicit occupancy bit with `delta = 0` sentinel refusal).

Proves (with zero `sorry` and standard Lean axioms `[propext, Classical.choice, Quot.sound]`):
1. `nksplit_layout_draws_9` and `D_NK9_le_campaign`: exact NKSPLIT draw/call counts and
   the coupling bound `D_NK9 n r < 620901 / 10^45 < 1 / 2^130` (used at `n = 1, r = 0` for
   per-payment-step completeness).
2. `guard_8_retry_bounds_9`: for any rank guard `g` with `failureRate ≤ Trial.Four.cost` and
   `scanRate ≤ Rate.scan` (satisfied by `StrictRank.check`, `StrictRank.check12`, and
   `V2.NKWallet.Mask.GuardSZ.checkNK` / `check12NK`), single-attempt acceptance is
   `> 9102557 / 10^7` and 8-attempt per-proof non-publication is
   `≤ (897443 / 10^7)^8 + 8 / 2^70 < 42078 / 10^13 < 4208 / 10^12`.
3. `post_history_step_completeness_9` and `post_history_step_v2_pin8_bound_9`: per-step
   union-bound combinators showing per-proof failure probability `< 42078 / 10^13 < 4208 / 10^12`.
-/

noncomputable section
namespace V2.Complete9

open PMF Finset
open V2.Sound V2.Sound.RO
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-! ## 1. V2-PIN-8 / NKSPLIT Draw Counts and Coupling Distance -/

/-- Exact relation-free base draw count for V2-PIN-8 / NKSPLIT (`809` inactive rows). -/
def drawsNK9 : ℕ := 8246

/-- Reference Option B3 relation-free base draw count (`811` inactive rows). -/
def drawsB3_9 : ℕ := 8254

/-- V2-PIN-8 coupling distance `D_NK n r`. -/
def D_NK9 (n r : ℕ) : ℝ :=
  V2.ZK3.Pin3.privacyBoundOfFree drawsNK9 n r 0 0

/-- Per-payment coupling ceiling `620901 / 10^45`. -/
def couplingLimitNK9 : ℝ := 620901 / 10 ^ 45

/-- Seed-collision loss `2^-211` (`V2.Compose.seedCollisionLoss`). -/
def seedCollisionLoss9 : ℝ := 1 / (2 : ℝ) ^ 211

/-- Honest disclosed-path collision ceiling `2^-179`. -/
def honestCollisionBound9 : ℝ := 1 / (2 : ℝ) ^ 179

/-- Exact NKSPLIT layout draw and internal-call counts. -/
theorem nksplit_layout_draws_9 :
    let inactiveNK := 809
    let helperInactiveNK := 2 * inactiveNK
    let extSamplesNK := 1023 + 2 * (inactiveNK - 1)
    let totalDrawsNK := 21345 + drawsNK9
    let callsNK := V2.ZK3.Pin3.reads drawsNK9
    helperInactiveNK = 1618 ∧
    extSamplesNK = 2639 ∧
    totalDrawsNK = 29591 ∧
    callsNK = 151520000 ∧
    drawsNK9 < drawsB3_9 := by
  decide

/-- Coupling distance ceiling `D_NK9 n r < 620901 / 10^45 < 1 / 2^130` (instantiated at `n = 1, r = 0`
for per-payment-step completeness). -/
theorem D_NK9_le_campaign {n r : ℕ} (hn : n ≤ 2 ^ 20) (hr : r ≤ 2 ^ 96) :
    D_NK9 n r < couplingLimitNK9 ∧ D_NK9 n r < 1 / (2 : ℝ) ^ 130 := by
  have hcost_nn : (0 : ℝ) ≤ (V2.ZK3.Honest.Trial.Four.cost : ℝ) := by
    have hq : (0 : ℚ) ≤ V2.ZK3.Honest.Trial.Four.cost := by
      have ha : 0 ≤ V2.Sound.accepted := V2.Sound.accepted_bound.1
      have hbase : 0 ≤ V2.Sound.base := le_trans (by norm_num) V2.Sound.base_lower
      have hatom : 0 ≤ V2.Sound.atom := V2.Sound.atom_nonneg
      unfold V2.ZK3.Honest.Trial.Four.cost V2.Sound.RO.Rate.trace
        V2.Sound.RO.Rate.circle V2.Sound.RO.Rate.scan V2.Sound.RO.Rate.density
      positivity
    exact_mod_cast hq
  have hg : (0 : ℝ) ≤ ∑ i : Fin 8, (V2.ZK3.Honest.Trial.Four.cost : ℝ) ^ i.val :=
    Finset.sum_nonneg fun _ _ => pow_nonneg hcost_nn _
  have hle : D_NK9 n r ≤ V2.ZK3.Pin3.privacyBoundOfFree drawsNK9 (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) := by
    unfold D_NK9 V2.ZK3.Pin3.privacyBoundOfFree V2.ZK3.Pin3.badAt
      V2.ZK3.Hybrid.Lazy.Secret.cost V2.ZK3.Pin3.Strict.limit V2.ZK3.Pin3.lossAt
    simp only [Nat.mul_zero, Nat.add_zero]
    have hnR : (n : ℝ) ≤ ((2 ^ 20 : ℕ) : ℝ) := by exact_mod_cast hn
    have hrR : (r : ℝ) ≤ ((2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20 : ℕ) : ℝ) := by
      exact_mod_cast (show r ≤ 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20 by omega)
    have hnm : ((n * V2.ZK3.Pin3.reads drawsNK9 : ℕ) : ℝ) ≤
        (((2 ^ 20 : ℕ) * V2.ZK3.Pin3.reads drawsNK9 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right _ hn
    have hlim : V2.ZK3.Pin3.Strict.limit n r 0 0 ≤
        V2.ZK3.Pin3.Strict.limit (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) := by
      unfold V2.ZK3.Pin3.Strict.limit; omega
    have hsec : V2.ZK3.Pin3.reads drawsNK9 * V2.ZK3.Pin3.reads drawsNK9 + 200 * (1 + (r + 1369 * 0 + 2 ^ 28 * 0 + 0)) ≤
        V2.ZK3.Pin3.reads drawsNK9 * V2.ZK3.Pin3.reads drawsNK9 + 200 * (1 + (2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20 + 0)) := by
      omega
    gcongr
    · omega
    · exact Nat.zero_le _
  have hcamp := V2.ZK3.Pin3.campaign
  refine ⟨hle.trans_lt hcamp.2.1, ?_⟩
  have hdy : V2.ZK3.dy 130 = 1 / (2 : ℝ) ^ 130 := by
    unfold V2.ZK3.dy; norm_num
  exact hle.trans_lt (hdy ▸ hcamp.2.2)

/-! ## 2. General 8-Attempt Rank-Guard Retry and Non-Publication Bounds -/

/-- Generic 8-attempt acceptance and non-publication bounds for ANY rank guard `g` on
`V2.ZK5.Honest.Trial.Pool` whose single-attempt failure rate is `≤ Trial.Four.cost` and
whose non-retrying scan-abort rate is `≤ Rate.scan` (satisfied by `V2.ZK5.StrictRank.check`,
and by the V2-PIN-8 NKSPLIT guards `GuardSZ.checkNK` and `GuardSZ.check12NK`). -/
theorem guard_8_retry_bounds_9
    (g : V2.ZK5.Honest.Trial.Pool → V2.ZK5.Honest.Reason ⊕ Option V2.ZK5.Honest.Trial.Pool)
    (hFail : V2.ZK5.Honest.chance (V2.ZK5.uniformOfFintype V2.ZK5.Honest.Trial.Pool)
        (fun i => g i ≠ .inr (some i)) ≤ (V2.ZK5.Honest.Trial.Four.cost : ℝ))
    (hScan : V2.ZK5.Honest.chance (V2.ZK5.uniformOfFintype V2.ZK5.Honest.Trial.Pool)
        (fun i => g i = .inr none) ≤ (V2.Sound.RO.Rate.scan : ℝ)) :
    let μ := V2.ZK5.uniformOfFintype V2.ZK5.Honest.Trial.Pool
    9102557 / 10000000 < V2.ZK5.Honest.chance μ (fun i => g i = .inr (some i)) ∧
    V2.ZK5.yes (V2.ZK5.retry μ g V2.ZK5.Honest.noPublication 8 []) ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 ∧
    V2.ZK5.yes (V2.ZK5.retry μ g V2.ZK5.Honest.noPublication 8 []) < 42078 / 10 ^ 13 ∧
    V2.ZK5.yes (V2.ZK5.retry μ g V2.ZK5.Honest.noPublication 8 []) < 4208 / 10 ^ 12 := by
  intro μ
  have hUpQ : (V2.ZK5.Honest.Trial.Four.cost : ℚ) < 897443 / 10000000 :=
    V2.ZK5.Honest.Trial.Four.upper
  have hUp : (V2.ZK5.Honest.Trial.Four.cost : ℝ) < 897443 / 10000000 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hUpQ
    norm_num at this
    exact this
  have hBound : V2.ZK5.Honest.chance μ (fun i => g i ≠ .inr (some i)) < 897443 / 10000000 :=
    hFail.trans_lt hUp
  have hComp : V2.ZK5.Honest.chance μ (fun i => g i = .inr (some i)) +
      V2.ZK5.Honest.chance μ (fun i => g i ≠ .inr (some i)) = 1 := by
    unfold V2.ZK5.Honest.chance V2.ZK5.avg
    rw [← Finset.sum_add_distrib]
    conv_rhs => rw [← V2.ZK5.mass μ]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : g i = .inr (some i) <;>
      simp only [he, ne_eq, not_true_eq_false, ite_true, ite_false, ite_not,
        mul_one, mul_zero, add_zero, zero_add]
  have hAcc : 9102557 / 10000000 < V2.ZK5.Honest.chance μ (fun i => g i = .inr (some i)) := by
    linarith only [hComp, hBound]
  have hRej : V2.ZK5.rejectRate μ g ≤ V2.ZK5.Honest.chance μ (fun i => g i ≠ .inr (some i)) := by
    unfold V2.ZK5.rejectRate V2.ZK5.Honest.chance V2.ZK5.avg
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
  have hTiny : (V2.Sound.RO.Rate.scan : ℝ) ≤ 1 / (2 : ℝ) ^ 70 := by
    unfold V2.Sound.RO.Rate.scan
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  have hAll : V2.ZK5.yes (V2.ZK5.retry μ g V2.ZK5.Honest.noPublication 8 []) ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 * (1 / (2 : ℝ) ^ 70) :=
    V2.ZK5.Honest.allErrors μ g 8 [] (by norm_num) (by norm_num) (by positivity)
      (hRej.trans hBound.le) (hScan.trans hTiny)
  have hLe : V2.ZK5.yes (V2.ZK5.retry μ g V2.ZK5.Honest.noPublication 8 []) ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 := by
    linarith only [hAll]
  exact ⟨hAcc, hLe, hLe.trans_lt (by norm_num), hLe.trans_lt (by norm_num)⟩

/-- Direct instantiation of `guard_8_retry_bounds_9` for `V2.ZK5.StrictRank.check` using the
certified minors `V2.ZK5.Packed.Eval.tests`. -/
theorem strictRank_check_8_retry_bounds_9 (e : Fin orderF ≃ F) :
    let μ := V2.ZK5.uniformOfFintype V2.ZK5.Honest.Trial.Pool
    let g := V2.ZK5.StrictRank.check e V2.ZK5.Honest.Trial.Domain.node
    9102557 / 10000000 < V2.ZK5.Honest.chance μ (fun i => g i = .inr (some i)) ∧
    V2.ZK5.yes (V2.ZK5.retry μ g V2.ZK5.Honest.noPublication 8 []) ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 ∧
    V2.ZK5.yes (V2.ZK5.retry μ g V2.ZK5.Honest.noPublication 8 []) < 42078 / 10 ^ 13 ∧
    V2.ZK5.yes (V2.ZK5.retry μ g V2.ZK5.Honest.noPublication 8 []) < 4208 / 10 ^ 12 := by
  apply guard_8_retry_bounds_9
  · exact V2.ZK5.Honest.Trial.Four.failure e V2.ZK5.Packed.Eval.tests
  · have hEarly : ∀ i : V2.ZK5.Honest.Trial.Pool,
        V2.ZK5.StrictRank.check e V2.ZK5.Honest.Trial.Domain.node i = .inr none →
        (V2.ZK5.Honest.Trial.model e V2.ZK5.Honest.Trial.Domain.node i).scan = none := by
      intro i h
      simp only [V2.ZK5.StrictRank.check] at h
      split_ifs at h <;> first | assumption | cases h
    apply le_trans _ (V2.ZK5.Honest.Trial.scan e (V2.ZK5.Honest.Trial.model e V2.ZK5.Honest.Trial.Domain.node))
    unfold V2.ZK5.Honest.chance V2.ZK5.avg
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hEarly i h1) h2
    · exact zero_le_one
    · exact le_rfl

/-! ## 3. Per-Step Completeness Combinators via `V2.ZK3.Close` -/

/-- Exact arithmetic ceilings for per-step completeness (and auxiliary finite-sum bounds). -/
theorem post_history_numeric_bounds_9 :
    ((897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70) +
      (couplingLimitNK9 + seedCollisionLoss9) + couplingLimitNK9 + honestCollisionBound9 <
      42078 / 10 ^ 13 ∧
    (1000 : ℝ) * (((897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70) +
      couplingLimitNK9 + honestCollisionBound9) + (couplingLimitNK9 + seedCollisionLoss9) <
      4208 / 10 ^ 9 ∧
    ((2 ^ 20 : ℕ) : ℝ) * (((897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70) +
      couplingLimitNK9 + honestCollisionBound9) + (couplingLimitNK9 + seedCollisionLoss9) <
      442 / 10 ^ 5 := by
  unfold couplingLimitNK9 seedCollisionLoss9 honestCollisionBound9
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Per-step completeness combinator on a finite probability space `(Ω, μ)` coupled within `eps`
to an ideal output distribution `idealOut`. -/
theorem post_history_step_completeness_9
    {Ω Out : Type} [Fintype Ω]
    (μ : PMF Ω)
    (realOut : Ω → Out)
    (idealOut : PMF Out)
    (stepNonPub : Out → Bool)
    (seedRejected collEvent stepAccepted : Ω → Prop)
    (eps idealFail seedBound collBound : ℝ)
    (hClose : V2.ZK3.Close (μ.map realOut) idealOut eps)
    (hIdeal : V2.ZK3.yes (idealOut.bind fun o => PMF.pure (stepNonPub o)) ≤ idealFail)
    (hSeed : V2.ZK3.Honest.chance μ seedRejected ≤ seedBound)
    (hColl : V2.ZK3.Honest.chance μ collEvent ≤ collBound)
    (hAccept : ∀ ω, stepNonPub (realOut ω) = false → ¬ seedRejected ω → ¬ collEvent ω → stepAccepted ω) :
    V2.ZK3.Honest.chance μ (fun ω => ¬ stepAccepted ω) ≤
      idealFail + eps + seedBound + collBound := by
  have hRealNonPub : V2.ZK3.Honest.chance μ (fun ω => stepNonPub (realOut ω) = true) ≤
      idealFail + eps := by
    have htv := hClose (fun o => PMF.pure (stepNonPub o))
    have hEqYes : V2.ZK3.Honest.chance μ (fun ω => stepNonPub (realOut ω) = true) =
        V2.ZK3.yes ((μ.map realOut).bind fun o => PMF.pure (stepNonPub o)) := by
      unfold V2.ZK3.Honest.chance V2.ZK3.avg V2.ZK3.yes
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun ω _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      apply Finset.sum_congr rfl
      intro ω _
      rw [ENNReal.toReal_mul, PMF.pure_apply]
      by_cases h : stepNonPub (realOut ω) = true
      · simp [h]
      · have hf : stepNonPub (realOut ω) = false := Bool.eq_false_iff.mpr h
        simp [hf]
    rw [hEqYes]
    have hle : V2.ZK3.yes ((μ.map realOut).bind fun o => PMF.pure (stepNonPub o)) -
        V2.ZK3.yes (idealOut.bind fun o => PMF.pure (stepNonPub o)) ≤ eps :=
      (le_abs_self _).trans htv
    linarith only [hle, hIdeal]
  have hCover : ∀ ω, ¬ stepAccepted ω →
      (stepNonPub (realOut ω) = true) ∨ (seedRejected ω ∨ collEvent ω) := by
    intro ω hna
    by_cases hnp : stepNonPub (realOut ω) = true
    · exact Or.inl hnp
    · right
      by_cases hs : seedRejected ω
      · exact Or.inl hs
      · by_cases hc : collEvent ω
        · exact Or.inr hc
        · exact absurd (hAccept ω (Bool.eq_false_iff.mpr hnp) hs hc) hna
  have hSC : V2.ZK3.Honest.chance μ (fun ω => seedRejected ω ∨ collEvent ω) ≤ seedBound + collBound :=
    V2.ZK3.Honest.subdivide μ (fun _ h => h) hSeed hColl
  have hTot := V2.ZK3.Honest.subdivide μ hCover hRealNonPub hSC
  linarith only [hTot]

/-- Instantiation of `post_history_step_completeness_9` giving the per-step numerical ceiling
`< 42078 / 10^13 < 4208 / 10^12`. -/
theorem post_history_step_v2_pin8_bound_9
    {Ω Out : Type} [Fintype Ω] {n r : ℕ}
    (hn : n ≤ 2 ^ 20) (hr : r ≤ 2 ^ 96)
    (μ : PMF Ω) (realOut : Ω → Out) (idealOut : PMF Out)
    (stepNonPub : Out → Bool)
    (seedRejected collEvent stepAccepted : Ω → Prop)
    (hClose : V2.ZK3.Close (μ.map realOut) idealOut (D_NK9 n r + seedCollisionLoss9))
    (hIdeal : V2.ZK3.yes (idealOut.bind fun o => PMF.pure (stepNonPub o)) ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70)
    (hSeed : V2.ZK3.Honest.chance μ seedRejected ≤ couplingLimitNK9)
    (hColl : V2.ZK3.Honest.chance μ collEvent ≤ honestCollisionBound9)
    (hAccept : ∀ ω, stepNonPub (realOut ω) = false → ¬ seedRejected ω → ¬ collEvent ω → stepAccepted ω) :
    V2.ZK3.Honest.chance μ (fun ω => ¬ stepAccepted ω) < 42078 / 10 ^ 13 ∧
    V2.ZK3.Honest.chance μ (fun ω => ¬ stepAccepted ω) < 4208 / 10 ^ 12 := by
  have hStep := post_history_step_completeness_9 μ realOut idealOut stepNonPub
    seedRejected collEvent stepAccepted (D_NK9 n r + seedCollisionLoss9)
    ((897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70) couplingLimitNK9 honestCollisionBound9
    hClose hIdeal hSeed hColl hAccept
  have hD := (D_NK9_le_campaign hn hr).1
  have hNum := post_history_numeric_bounds_9.1
  have hlt1 : V2.ZK3.Honest.chance μ (fun ω => ¬ stepAccepted ω) < 42078 / 10 ^ 13 := by
    linarith only [hStep, hD, hNum]
  exact ⟨hlt1, hlt1.trans (by norm_num)⟩

/-- Auxiliary finite union bound over `Fin n` (retained internally, not headlined). -/
theorem all_payments_union_completeness_9
    {Ω Out : Type} [Fintype Ω] {n : ℕ}
    (μ : PMF Ω) (realOut : Ω → Out) (idealOut : PMF Out)
    (stepNonPub : Fin n → Out → Bool)
    (seedRejected collEvent stepAccepted : Fin n → Ω → Prop)
    (eps idealFail seedBound collBound : ℝ)
    (hClose : V2.ZK3.Close (μ.map realOut) idealOut eps)
    (hIdeal : ∀ t : Fin n, V2.ZK3.yes (idealOut.bind fun o => PMF.pure (stepNonPub t o)) ≤ idealFail)
    (hSeed : ∀ t : Fin n, V2.ZK3.Honest.chance μ (seedRejected t) ≤ seedBound)
    (hColl : ∀ t : Fin n, V2.ZK3.Honest.chance μ (collEvent t) ≤ collBound)
    (hAccept : ∀ (t : Fin n) ω, stepNonPub t (realOut ω) = false →
      ¬ seedRejected t ω → ¬ collEvent t ω → stepAccepted t ω) :
    V2.ZK3.Honest.chance μ (fun ω => ∃ t : Fin n, ¬ stepAccepted t ω) ≤
      (n : ℝ) * (idealFail + seedBound + collBound) + eps := by
  let anyNonPub : Out → Bool := fun o => (List.finRange n).any (fun t => stepNonPub t o)
  have hAnyIdeal : V2.ZK3.yes (idealOut.bind fun o => PMF.pure (anyNonPub o)) ≤ (n : ℝ) * idealFail := by
    have htsum_finset : ∀ (s : Finset (Fin n)) (f : Fin n → Out → ENNReal),
        ∑ t ∈ s, ∑' o : Out, f t o = ∑' o : Out, ∑ t ∈ s, f t o := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, ← tsum_add]
        refine tsum_congr fun o => ?_
        rw [Finset.sum_insert ha]
    have hle_enn : ((idealOut.bind fun o => PMF.pure (anyNonPub o)) true) ≤
        ∑ t : Fin n, ((idealOut.bind fun o => PMF.pure (stepNonPub t o)) true) := by
      rw [PMF.bind_apply]
      simp_rw [PMF.bind_apply]
      rw [htsum_finset]
      refine tsum_le_tsum fun o => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      by_cases h : anyNonPub o = true
      · have hex : ∃ t : Fin n, stepNonPub t o = true := by
          unfold anyNonPub at h; rw [List.any_eq_true] at h; obtain ⟨t, _, ht⟩ := h; exact ⟨t, ht⟩
        obtain ⟨t₀, ht₀⟩ := hex
        have h1 : PMF.pure (anyNonPub o) true = PMF.pure (stepNonPub t₀ o) true := by
          simp [PMF.pure_apply, h, ht₀]
        rw [h1]
        exact Finset.single_le_sum (f := fun t : Fin n => PMF.pure (stepNonPub t o) true)
          (fun _ _ => zero_le) (Finset.mem_univ t₀)
      · have hf : anyNonPub o = false := Bool.eq_false_iff.mpr h
        simp [PMF.pure_apply, hf]
    have hFin : ∀ t ∈ (Finset.univ : Finset (Fin n)),
        (idealOut.bind fun o => PMF.pure (stepNonPub t o)) true ≠ ⊤ :=
      fun t _ => PMF.apply_ne_top _ _
    have htoReal : V2.ZK3.yes (idealOut.bind fun o => PMF.pure (anyNonPub o)) ≤
        ∑ t : Fin n, V2.ZK3.yes (idealOut.bind fun o => PMF.pure (stepNonPub t o)) := by
      unfold V2.ZK3.yes
      rw [← ENNReal.toReal_sum hFin]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hFin) hle_enn
    calc V2.ZK3.yes (idealOut.bind fun o => PMF.pure (anyNonPub o))
        ≤ ∑ t : Fin n, V2.ZK3.yes (idealOut.bind fun o => PMF.pure (stepNonPub t o)) := htoReal
      _ ≤ ∑ _t : Fin n, idealFail := Finset.sum_le_sum fun t _ => hIdeal t
      _ = (n : ℝ) * idealFail := by simp
  have hRealAny : V2.ZK3.Honest.chance μ (fun ω => anyNonPub (realOut ω) = true) ≤
      (n : ℝ) * idealFail + eps := by
    have htv := hClose (fun o => PMF.pure (anyNonPub o))
    have hEqYes : V2.ZK3.Honest.chance μ (fun ω => anyNonPub (realOut ω) = true) =
        V2.ZK3.yes ((μ.map realOut).bind fun o => PMF.pure (anyNonPub o)) := by
      unfold V2.ZK3.Honest.chance V2.ZK3.avg V2.ZK3.yes
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun ω _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      apply Finset.sum_congr rfl
      intro ω _
      rw [ENNReal.toReal_mul, PMF.pure_apply]
      by_cases h : anyNonPub (realOut ω) = true
      · simp [h]
      · have hf : anyNonPub (realOut ω) = false := Bool.eq_false_iff.mpr h
        simp [hf]
    rw [hEqYes]
    have hle : V2.ZK3.yes ((μ.map realOut).bind fun o => PMF.pure (anyNonPub o)) -
        V2.ZK3.yes (idealOut.bind fun o => PMF.pure (anyNonPub o)) ≤ eps :=
      (le_abs_self _).trans htv
    linarith only [hle, hAnyIdeal]
  have hUnion : ∀ (E : Fin n → Ω → Prop),
      V2.ZK3.Honest.chance μ (fun ω => ∃ t, E t ω) ≤ ∑ t : Fin n, V2.ZK3.Honest.chance μ (E t) := by
    intro E
    unfold V2.ZK3.Honest.chance V2.ZK3.avg
    rw [Finset.sum_comm (s := Finset.univ (α := Fin n))]
    apply Finset.sum_le_sum
    intro ω _
    dsimp only
    have hnn : ∀ t ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (μ ω).toReal * (if E t ω then 1 else 0) :=
      fun t _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
    by_cases hex : ∃ t, E t ω
    · rw [ite_eq_left hex]
      obtain ⟨t₀, ht₀⟩ := hex
      simpa [ht₀] using Finset.single_le_sum hnn (Finset.mem_univ t₀)
    · rw [ite_eq_right hex, mul_zero]
      exact Finset.sum_nonneg hnn
  have hSeedAll : V2.ZK3.Honest.chance μ (fun ω => ∃ t, seedRejected t ω) ≤ (n : ℝ) * seedBound := by
    calc V2.ZK3.Honest.chance μ (fun ω => ∃ t, seedRejected t ω)
        ≤ ∑ t : Fin n, V2.ZK3.Honest.chance μ (seedRejected t) := hUnion seedRejected
      _ ≤ ∑ _t : Fin n, seedBound := Finset.sum_le_sum fun t _ => hSeed t
      _ = (n : ℝ) * seedBound := by simp
  have hCollAll : V2.ZK3.Honest.chance μ (fun ω => ∃ t, collEvent t ω) ≤ (n : ℝ) * collBound := by
    calc V2.ZK3.Honest.chance μ (fun ω => ∃ t, collEvent t ω)
        ≤ ∑ t : Fin n, V2.ZK3.Honest.chance μ (collEvent t) := hUnion collEvent
      _ ≤ ∑ _t : Fin n, collBound := Finset.sum_le_sum fun t _ => hColl t
      _ = (n : ℝ) * collBound := by simp
  have hCover : ∀ ω, (∃ t : Fin n, ¬ stepAccepted t ω) →
      (anyNonPub (realOut ω) = true) ∨ ((∃ t, seedRejected t ω) ∨ (∃ t, collEvent t ω)) := by
    intro ω ⟨t, hna⟩
    by_cases hnp : anyNonPub (realOut ω) = true
    · exact Or.inl hnp
    · right
      have htf : stepNonPub t (realOut ω) = false := by
        by_contra hne
        have htt : stepNonPub t (realOut ω) = true := Bool.eq_true_of_not_eq_false hne
        apply hnp
        unfold anyNonPub
        rw [List.any_eq_true]
        exact ⟨t, List.mem_finRange t, htt⟩
      by_cases hs : seedRejected t ω
      · exact Or.inl ⟨t, hs⟩
      · by_cases hc : collEvent t ω
        · exact Or.inr ⟨t, hc⟩
        · exact absurd (hAccept t ω htf hs hc) hna
  have hSC := V2.ZK3.Honest.subdivide μ (fun _ h => h) hSeedAll hCollAll
  have hTot := V2.ZK3.Honest.subdivide μ hCover hRealAny hSC
  linarith only [hTot]

#print axioms nksplit_layout_draws_9
#print axioms D_NK9_le_campaign
#print axioms guard_8_retry_bounds_9
#print axioms strictRank_check_8_retry_bounds_9
#print axioms post_history_numeric_bounds_9
#print axioms post_history_step_completeness_9
#print axioms post_history_step_v2_pin8_bound_9
#print axioms all_payments_union_completeness_9

end V2.Complete9
