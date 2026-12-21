import unlink.Bound
import unlink.EnvelopeReductions
import unlink.SingleKeySwap
import priv3.Checks

/-!
# Composed Campaign Unlinkability Theorem (Concrete Metered Reductions, Zero Tautology)

Replaces the uninterpreted-meter `EnvelopeReductions` and abstract
`OpaqueConstruction` structures of `UNLINK2` with concrete proved reductions
against the exact `wallet/src/envelope_v2.rs` wire format:

1. `transcript_from_priv3`: discharges the STARK transcript hybrid directly
   from `PRIV3` (`V2.MultiRho3.runningPrivacy` via `V2Model.Live.commonDisclosure`),
   yielding `pin3PrivacyBound n Q 0 0`.
2. `envelope_five_hybrid_bound` (from `unlink/EnvelopeReductions.lean`):
   discharges ALL FOUR envelope hybrids (`simEnv → randKemEnv → anonKemEnv →
   randKdfEnv → opaqueEnv`) via concrete metered `EnvProg` reductions (`R₁..R₄`)
   to the four concrete real/ideal games in `unlink/Assumptions.lean`
   (`XWingMultiINDCCA`, `XWingMultiIKCCA`, `HkdfSha256MultiPRF`,
   `ChaCha20Poly1305MultiAEAD`), with fixed syntactic offline/online meters
   and NO uninterpreted meter parameter.
3. `matching_real` and `mixture_real`: lift `Bound.matching` directly from
   `{0, 1}`-valued events to arbitrary `[0, 1]`-valued observables (such as
   `fun v o => yes (opaqueEnv ...)`), discharging `OpaqueConstruction` with
   zero extra embedding hypothesis via `opaqueEnv_indep_plaintexts` /
   `opaqueEnv_indep_all_passive`.
4. `nonvacuous_singleKey_envelopes`: concrete non-vacuity witness instantiating
   `SingleKeySwap` (`a = 1`, `n = 3`) with world-dependent private change
   plaintexts (`4` vs `3`), a concrete envelope-inspecting `EnvProg`, and
   `nonDegenerateSuite`, showing all structural hypotheses are jointly
   satisfiable on genuinely distinct single-key worlds.
-/

noncomputable section
namespace V2Model.FG.Unlink
open V2.ZK3 Chain V2Model V2Model.Env
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-! ## 1. Slices, Opaque Hybrid, and Real-Valued Lifting of `Bound.matching` -/

/-- Independent coins (client coins and common public simulator tape) weighted
by a finite distribution `weight`. Each slice carries a UTXO-valid multi-account
(or single-key when `a = 1`) D1 comparison. -/
structure Slices (S O : Type) (n a t k : ℕ) [Fintype S] where
  weight : S → ℝ
  positive : ∀ s, 0 ≤ weight s
  normal : ∑ s, weight s = 1
  reader : S → Reader n a O
  budget : ∀ s, Budget (reader s) t k
  world : Bool → ∀ s, Plan (reader s)
  event : S → PubView n a → O → Prop

variable {S O X : Type} {n a t k Q : ℕ} [Fintype S]

def opaqueRate (f : Slices S O n a t k) (b : Bool) : ℝ :=
  ∑ s, f.weight s * accept (f.world b s) (f.event s)

/-- Concrete PMF on slices constructed from `f.weight`. -/
def slicePMF (f : Slices S O n a t k) : PMF S :=
  ⟨fun s => ENNReal.ofReal (f.weight s), by
    have hsum : (∑ s : S, ENNReal.ofReal (f.weight s)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => f.positive s), f.normal, ENNReal.ofReal_one]
    simpa [hsum] using hasSum_fintype (fun s : S => ENNReal.ofReal (f.weight s))⟩

theorem slicePMF_apply (f : Slices S O n a t k) (s : S) :
    slicePMF f s = ENNReal.ofReal (f.weight s) := rfl

/-- Explicit opaque-hybrid sample distribution: draw slice `s ~ slicePMF f`,
then draw `(π, key)` uniformly from `Oracle × AccountKey a`. -/
def opaqueSample (f : Slices S O n a t k) : PMF (S × (Oracle × AccountKey a)) :=
  (slicePMF f).bind fun s => (uniformPMF (Oracle × AccountKey a)).map fun z => (s, z)

/-- Explicit opaque-hybrid indicator test for world `b`. -/
def opaqueTest (f : Slices S O n a t k) (b : Bool) :
    S × (Oracle × AccountKey a) → PMF Bool :=
  fun z => PMF.pure (decide (z.2 ∈ observedPlan (f.world b z.1) (f.event z.1)))

private theorem uniformPMF_indicator {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (E : Finset Ω) :
    ((uniformPMF Ω).bind fun z => PMF.pure (decide (z ∈ E))) true =
      (E.card : ENNReal) * (Fintype.card Ω : ENNReal)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype]
  trans (∑ z : Ω, if z ∈ E then (Fintype.card Ω : ENNReal)⁻¹ else 0)
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [uniformPMF_apply, PMF.pure_apply]
    by_cases hz : z ∈ E
    · simp only [hz, decide_true, ↓reduceIte, mul_one]
    · simp only [hz, decide_false, Bool.true_eq_false, ↓reduceIte, mul_zero]
  · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem mixture_indicator_yes {S Ω : Type} [Fintype S] [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] (μ : PMF S) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hμ : ∀ s, μ s = ENNReal.ofReal (w s)) (E : S → Finset Ω) :
    yes ((μ.bind fun s => (uniformPMF Ω).map fun z => (s, z)).bind
        fun p => PMF.pure (decide (p.2 ∈ E p.1))) =
      ∑ s, w s * ((E s).card : ℝ) / (Nat.card Ω : ℝ) := by
  have hinner (s : S) :
      (((uniformPMF Ω).map fun z => (s, z)).bind
        fun p => PMF.pure (decide (p.2 ∈ E p.1))) true =
      ((E s).card : ENNReal) * (Fintype.card Ω : ENNReal)⁻¹ := by
    rw [PMF.bind_map]
    exact uniformPMF_indicator (E s)
  have houter :
      ((μ.bind fun s => (uniformPMF Ω).map fun z => (s, z)).bind
        fun p => PMF.pure (decide (p.2 ∈ E p.1))) true =
      ∑ s : S, ENNReal.ofReal (w s) * (((E s).card : ENNReal) * (Fintype.card Ω : ENNReal)⁻¹) := by
    rw [PMF.bind_bind, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hμ s, hinner s]
  unfold yes
  rw [houter, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw s), ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_mul_inv,
      mul_div_assoc, ← Nat.card_eq_fintype_card]
  · intro s _
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- The acceptance probability of the explicitly constructed opaque hybrid
equals `opaqueRate f b` identically. -/
theorem implements_opaque (f : Slices S O n a t k) (b : Bool) :
    yes ((opaqueSample f).bind (opaqueTest f b)) = opaqueRate f b := by
  have h := mixture_indicator_yes (slicePMF f) f.weight f.positive (slicePMF_apply f)
    (fun s => observedPlan (f.world b s) (f.event s))
  unfold opaqueSample opaqueTest opaqueRate
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_div_assoc, accept_eq_div_natCard]

theorem mixture [NeZero a] (f : Slices S O n a t k) :
    |opaqueRate f false - opaqueRate f true| ≤ multiAccountLoss a n t := by
  unfold opaqueRate
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s, f.weight s * multiAccountLoss a n t := by
      apply Finset.sum_le_sum
      intro s _
      rw [← mul_sub, abs_mul, abs_of_nonneg (f.positive s)]
      exact mul_le_mul_of_nonneg_left
        (matching _ _ (f.budget s) (f.event s)) (f.positive s)
    _ = _ := by rw [← Finset.sum_mul, f.normal, one_mul]

/-- Unique public view determined by `totalRun` and `deterministicRun` for a
plan `P` on `(π, key) : Oracle × AccountKey a`. -/
def runView {c : Reader n a O} (P : Plan c) (z : Oracle × AccountKey a) : PubView n a :=
  (totalRun P z.1 z.2).choose

/-- Unique public observation `(v, c.play v π)` produced by `P` on `(π, key)`. -/
def runObs {c : Reader n a O} (P : Plan c) (z : Oracle × AccountKey a) : PubView n a × O :=
  let v := runView P z
  (v, c.play v z.1)

private theorem mem_varObserved_iff {A D V B O : Type}
    [Fintype A] [Fintype D] [Fintype V] [Fintype B]
    (G : VarGame A D V B O) (E : V → O → Prop) (z : Equiv.Perm A × B) :
    z ∈ varObserved G E ↔
      ∃ (v : V) (mv : G.MV v (G.play v z.1)) (h : G.Slot v (G.play v z.1) → D),
        G.keys h = z.2 ∧
        (∀ idx, z.1 (G.x v (G.play v z.1) mv h idx) = G.y v (G.play v z.1) mv h idx) ∧
        E v (G.play v z.1) := by
  simp only [varObserved, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_observedPlan_iff {c : Reader n a O} (P : Plan c) (E : PubView n a → O → Prop)
    (z : Oracle × AccountKey a) :
    z ∈ observedPlan P E ↔ E (runObs P z).1 (runObs P z).2 := by
  have hspec := (totalRun P z.1 z.2).choose_spec
  rcases hspec with ⟨mv₀, h₀, hk₀, hrun₀⟩
  unfold observedPlan
  rw [mem_varObserved_iff]
  dsimp only [planGame, runObs]
  constructor
  · rintro ⟨v, mv, h, hk, hrun, hE⟩
    have hv : v = runView P z := (deterministicRun P hrun hrun₀ (hk.trans hk₀.symm)).1
    rwa [← hv]
  · intro hE
    exact ⟨runView P z, mv₀, h₀, hk₀, hrun₀, hE⟩

/-- Polymorphic real-valued lifting of an event-wise total-variation bound
(keeps `Ω` abstract so Lean never unfolds `Oracle = Equiv.Perm W`). -/
private theorem abs_avg_sub_le_of_events {Ω Y : Type} [Fintype Ω] [Nonempty Ω]
    (f₁ f₂ : Ω → Y) (g : Y → ℝ) (B : ℝ)
    (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1)
    (hevt : ∀ E : Y → Prop,
      |((Finset.univ.filter fun z : Ω => E (f₁ z)).card : ℝ) / (Nat.card Ω : ℝ) -
       ((Finset.univ.filter fun z : Ω => E (f₂ z)).card : ℝ) / (Nat.card Ω : ℝ)| ≤ B) :
    |(∑ z : Ω, g (f₁ z)) / (Nat.card Ω : ℝ) -
     (∑ z : Ω, g (f₂ z)) / (Nat.card Ω : ℝ)| ≤ B := by
  let S_img : Finset Y := (Finset.univ.image f₁) ∪ (Finset.univ.image f₂)
  let N : ℝ := (Nat.card Ω : ℝ)
  let μ : Y → ℝ := fun y => ((Finset.univ.filter fun z : Ω => f₁ z = y).card : ℝ) / N
  let ν : Y → ℝ := fun y => ((Finset.univ.filter fun z : Ω => f₂ z = y).card : ℝ) / N
  have hsum : ∀ (f : Ω → Y), (∀ z : Ω, f z ∈ S_img) →
      (∑ z : Ω, g (f z)) / N =
      ∑ y ∈ S_img, (((Finset.univ.filter fun z : Ω => f z = y).card : ℝ) / N) * g y := by
    intro f hmem
    have hfib : (∑ z : Ω, g (f z)) =
        ∑ y ∈ S_img, ∑ z ∈ Finset.univ.filter (fun z : Ω => f z = y), g (f z) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := f)]
      intro z _; exact hmem z
    rw [hfib, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hconst : (∑ z ∈ Finset.univ.filter (fun z : Ω => f z = y), g (f z)) =
        ((Finset.univ.filter fun z : Ω => f z = y).card : ℝ) * g y := by
      trans (∑ _z ∈ Finset.univ.filter (fun z : Ω => f z = y), g y)
      · refine Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
      · rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, mul_div_right_comm]
  have hacc : ∀ (f : Ω → Y) (Eset : Finset Y),
      (∑ y ∈ Eset, ((Finset.univ.filter fun z : Ω => f z = y).card : ℝ) / N) =
        ((Finset.univ.filter fun z : Ω => f z ∈ Eset).card : ℝ) / N := by
    intro f Eset
    rw [← Finset.sum_div, ← Nat.cast_sum]
    congr 2
    symm
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Eset)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
    · intro z hz; exact (Finset.mem_filter.mp hz).2
  have h1 := hsum f₁ (fun z => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ z)))
  have h2 := hsum f₂ (fun z => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ z)))
  change |(∑ z : Ω, g (f₁ z)) / N - (∑ z : Ω, g (f₂ z)) / N| ≤ B
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hrew : (∑ y ∈ S_img, (μ y * g y - ν y * g y)) = ∑ y ∈ S_img, (μ y - ν y) * g y :=
    Finset.sum_congr rfl fun y _ => by ring
  change |∑ y ∈ S_img, (μ y * g y - ν y * g y)| ≤ B
  rw [hrew, abs_le]
  let PosSet := S_img.filter fun y => ν y ≤ μ y
  let NegSet := S_img.filter fun y => μ y < ν y
  constructor
  · have hlow : -(∑ y ∈ S_img, (μ y - ν y) * g y) ≤ ∑ y ∈ NegSet, (ν y - μ y) := by
      rw [← Finset.sum_neg_distrib]
      trans (∑ y ∈ S_img, if μ y < ν y then (ν y - μ y) else 0)
      · refine Finset.sum_le_sum fun y _ => ?_
        by_cases hlt : μ y < ν y
        · rw [ite_eq_left hlt]; have hd : 0 ≤ ν y - μ y := sub_nonneg.mpr hlt.le; nlinarith [hg1 y]
        · rw [ite_eq_right hlt]; have hd : 0 ≤ μ y - ν y := sub_nonneg.mpr (not_lt.mp hlt); nlinarith [hg0 y]
      · rw [Finset.sum_filter]
    have hneg_eq : ∑ y ∈ NegSet, (ν y - μ y) =
        ((Finset.univ.filter fun z : Ω => f₂ z ∈ NegSet).card : ℝ) / N -
        ((Finset.univ.filter fun z : Ω => f₁ z ∈ NegSet).card : ℝ) / N := by
      rw [Finset.sum_sub_distrib]; exact congrArg₂ (· - ·) (hacc f₂ NegSet) (hacc f₁ NegSet)
    have hm : |((Finset.univ.filter fun z : Ω => f₁ z ∈ NegSet).card : ℝ) / (Nat.card Ω : ℝ) -
        ((Finset.univ.filter fun z : Ω => f₂ z ∈ NegSet).card : ℝ) / (Nat.card Ω : ℝ)| ≤ B := by
      have h0 := hevt (fun y => y ∈ NegSet)
      convert h0 using 4 <;>
        exact congrArg (fun k : ℕ => (k : ℝ))
          (congrArg Finset.card (by ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]))
    rw [abs_le] at hm
    dsimp only [N] at hneg_eq
    linarith
  · have hhi : ∑ y ∈ S_img, (μ y - ν y) * g y ≤ ∑ y ∈ PosSet, (μ y - ν y) := by
      trans (∑ y ∈ S_img, if ν y ≤ μ y then (μ y - ν y) else 0)
      · refine Finset.sum_le_sum fun y _ => ?_
        by_cases hle : ν y ≤ μ y
        · rw [ite_eq_left hle]; have hd : 0 ≤ μ y - ν y := sub_nonneg.mpr hle; nlinarith [hg1 y]
        · rw [ite_eq_right hle]; have hd : 0 ≤ ν y - μ y := sub_nonneg.mpr (not_le.mp hle).le; nlinarith [hg0 y]
      · rw [Finset.sum_filter]
    have hpos_eq : ∑ y ∈ PosSet, (μ y - ν y) =
        ((Finset.univ.filter fun z : Ω => f₁ z ∈ PosSet).card : ℝ) / N -
        ((Finset.univ.filter fun z : Ω => f₂ z ∈ PosSet).card : ℝ) / N := by
      rw [Finset.sum_sub_distrib]; exact congrArg₂ (· - ·) (hacc f₁ PosSet) (hacc f₂ PosSet)
    have hm : |((Finset.univ.filter fun z : Ω => f₁ z ∈ PosSet).card : ℝ) / (Nat.card Ω : ℝ) -
        ((Finset.univ.filter fun z : Ω => f₂ z ∈ PosSet).card : ℝ) / (Nat.card Ω : ℝ)| ≤ B := by
      have h0 := hevt (fun y => y ∈ PosSet)
      convert h0 using 4 <;>
        exact congrArg (fun k : ℕ => (k : ℝ))
          (congrArg Finset.card (by ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]))
    rw [abs_le] at hm
    dsimp only [N] at hpos_eq
    linarith

private theorem filter_card_eq_of_mem_iff {Ω : Type} (s t : Finset Ω)
    (h : ∀ z, z ∈ s ↔ z ∈ t) : s.card = t.card :=
  congrArg Finset.card (Finset.ext h)

/-- Real-valued lifting of `Bound.matching`: for ANY `[0, 1]`-valued observable
`g : PubView n a → O → ℝ`, the difference of expectations under any two
UTXO-valid plans `P, Q : Plan c` is bounded by `multiAccountLoss a n t`. -/
theorem matching_real [NeZero a] {c : Reader n a O}
    (P Q : Plan c) (hb : Budget c t k) (g : PubView n a → O → ℝ)
    (hg0 : ∀ v o, 0 ≤ g v o) (hg1 : ∀ v o, g v o ≤ 1) :
    |(∑ z : Oracle × AccountKey a, g (runObs P z).1 (runObs P z).2) /
       (Nat.card (Oracle × AccountKey a) : ℝ) -
     (∑ z : Oracle × AccountKey a, g (runObs Q z).1 (runObs Q z).2) /
       (Nat.card (Oracle × AccountKey a) : ℝ)| ≤
      multiAccountLoss a n t := by
  refine abs_avg_sub_le_of_events (runObs P) (runObs Q) (fun y => g y.1 y.2)
    (multiAccountLoss a n t) (fun y => hg0 y.1 y.2) (fun y => hg1 y.1 y.2) fun E => ?_
  have hcard (R : Plan c) :
      (Finset.univ.filter fun z : Oracle × AccountKey a => E (runObs R z)).card =
      (observedPlan R (fun v o => E (v, o))).card :=
    filter_card_eq_of_mem_iff _ _ fun z => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_observedPlan_iff]
  rw [hcard P, hcard Q, ← accept_eq_div_natCard P, ← accept_eq_div_natCard Q]
  exact matching P Q hb (fun v o => E (v, o))

/-- Polymorphic helper for averaging `yes` over `(slicePMF × uniformPMF Ω)`. -/
private theorem yes_mix_uniform_bind {S Ω : Type} [Fintype S] [Fintype Ω] [Nonempty Ω]
    (μ : PMF S) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hμ : ∀ s, μ s = ENNReal.ofReal (w s))
    (F : S × Ω → PMF Bool) :
    yes ((μ.bind fun s => (uniformPMF Ω).map fun z => (s, z)).bind F) =
      ∑ s : S, w s * ((∑ z : Ω, yes (F (s, z))) / (Nat.card Ω : ℝ)) := by
  have hinner (s : S) :
      yes (((uniformPMF Ω).map fun z => (s, z)).bind F) =
      (∑ z : Ω, yes (F (s, z))) / (Nat.card Ω : ℝ) := by
    rw [PMF.bind_map, Nat.card_eq_fintype_card]
    exact yes_uniform_bind (fun z => F (s, z))
  rw [PMF.bind_bind]
  have houter :
      ((μ.bind fun s => ((uniformPMF Ω).map fun z => (s, z)).bind F) true) =
      ∑ s : S, ENNReal.ofReal (w s) *
        (((uniformPMF Ω).map fun z => (s, z)).bind F) true := by
    rw [PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun s _ => by rw [hμ s]
  unfold yes
  rw [houter, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw s)]
    exact congrArg (w s * ·) (hinner s)
  · intro s _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)

/-- Polymorphic congruence for `yes_mix_uniform_bind` (avoids unfolding concrete
`Oracle` inside `Finset.sum_congr`). -/
private theorem yes_mix_uniform_bind_congr {S Ω : Type} [Fintype S] [Fintype Ω] [Nonempty Ω]
    (μ : PMF S) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hμ : ∀ s, μ s = ENNReal.ofReal (w s))
    (F : S × Ω → PMF Bool) (G : S → Ω → ℝ) (hFG : ∀ s z, yes (F (s, z)) = G s z) :
    yes ((μ.bind fun s => (uniformPMF Ω).map fun z => (s, z)).bind F) =
      ∑ s : S, w s * ((∑ z : Ω, G s z) / (Nat.card Ω : ℝ)) := by
  rw [yes_mix_uniform_bind μ w hw hμ F]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 2
  exact Finset.sum_congr rfl fun z _ => hFG s z

/-- Averaging `yes` over `opaqueSample f`. -/
theorem yes_opaqueSample_bind (f : Slices S O n a t k)
    (F : S × (Oracle × AccountKey a) → PMF Bool) :
    yes ((opaqueSample f).bind F) =
      ∑ s : S, f.weight s *
        ((∑ z : Oracle × AccountKey a, yes (F (s, z))) /
          (Nat.card (Oracle × AccountKey a) : ℝ)) :=
  yes_mix_uniform_bind (slicePMF f) f.weight f.positive (slicePMF_apply f) F

private theorem yes_opaqueSample_bind_congr (f : Slices S O n a t k)
    (F : S × (Oracle × AccountKey a) → PMF Bool)
    (G : S → (Oracle × AccountKey a) → ℝ)
    (hFG : ∀ s z, yes (F (s, z)) = G s z) :
    yes ((opaqueSample f).bind F) =
      ∑ s : S, f.weight s *
        ((∑ z : Oracle × AccountKey a, G s z) /
          (Nat.card (Oracle × AccountKey a) : ℝ)) :=
  yes_mix_uniform_bind_congr (slicePMF f) f.weight f.positive (slicePMF_apply f) F G hFG

private theorem abs_yes_mix_uniform_bind_le {S Ω : Type} [Fintype S] [Fintype Ω] [Nonempty Ω]
    (μ : PMF S) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hnorm : ∑ s, w s = 1)
    (hμ : ∀ s, μ s = ENNReal.ofReal (w s))
    (F G : S × Ω → PMF Bool) (B : ℝ) (h : ∀ z, |yes (F z) - yes (G z)| ≤ B) :
    |yes ((μ.bind fun s => (uniformPMF Ω).map fun z => (s, z)).bind F) -
     yes ((μ.bind fun s => (uniformPMF Ω).map fun z => (s, z)).bind G)| ≤ B := by
  rw [yes_mix_uniform_bind μ w hw hμ F, yes_mix_uniform_bind μ w hw hμ G,
      ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s : S, w s * B := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw s)]
      refine mul_le_mul_of_nonneg_left ?_ (hw s)
      have hpos : (0 : ℝ) < (Nat.card Ω : ℝ) := by
        rw [Nat.card_eq_fintype_card]; exact Nat.cast_pos.mpr Fintype.card_pos
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |∑ z : Ω, (yes (F (s, z)) - yes (G (s, z)))|
          ≤ ∑ z : Ω, |yes (F (s, z)) - yes (G (s, z))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z : Ω, B := Finset.sum_le_sum fun z _ => h (s, z)
        _ = B * (Nat.card Ω : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
    _ = B := by rw [← Finset.sum_mul, hnorm, one_mul]

theorem abs_yes_opaqueSample_bind_le (f : Slices S O n a t k)
    (F G : S × (Oracle × AccountKey a) → PMF Bool) (B : ℝ)
    (h : ∀ z, |yes (F z) - yes (G z)| ≤ B) :
    |yes ((opaqueSample f).bind F) - yes ((opaqueSample f).bind G)| ≤ B :=
  abs_yes_mix_uniform_bind_le (slicePMF f) f.weight f.positive f.normal (slicePMF_apply f) F G B h

/-- Real-valued mixture bound across all slices of `f`. -/
theorem mixture_real [NeZero a] (f : Slices S O n a t k)
    (g : S → PubView n a → O → ℝ)
    (hg0 : ∀ s v o, 0 ≤ g s v o) (hg1 : ∀ s v o, g s v o ≤ 1) :
    |(∑ s : S, f.weight s *
        ((∑ z : Oracle × AccountKey a, g s (runObs (f.world false s) z).1 (runObs (f.world false s) z).2) /
          (Nat.card (Oracle × AccountKey a) : ℝ))) -
     (∑ s : S, f.weight s *
        ((∑ z : Oracle × AccountKey a, g s (runObs (f.world true s) z).1 (runObs (f.world true s) z).2) /
          (Nat.card (Oracle × AccountKey a) : ℝ)))| ≤
      multiAccountLoss a n t := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s : S, f.weight s * multiAccountLoss a n t := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (f.positive s)]
      exact mul_le_mul_of_nonneg_left
        (matching_real (f.world false s) (f.world true s) (f.budget s) (g s) (hg0 s) (hg1 s))
        (f.positive s)
    _ = multiAccountLoss a n t := by rw [← Finset.sum_mul, f.normal, one_mul]

/-! ## 2. Data Processing for `Close` and Discharge of `transcript` from `PRIV3` -/

/-- Data processing inequality for `V2.ZK3.Close`: post-processing two close
distributions by any common randomized kernel `g` preserves the bound `ε`. -/
theorem close_bind {α β : Type} {μ ν : PMF α} {ε : ℝ}
    (h : Close μ ν ε) (g : α → PMF β) :
    Close (μ.bind g) (ν.bind g) ε := by
  intro k
  simpa only [PMF.bind_bind] using h (fun a => (g a).bind k)

/-- Concrete `PRIV3` instantiation linking the actual campaign execution
(`Live.runningCampaign`) and simulated-proof execution (`Live.simCampaign`)
through a common post-processing / envelope-attachment kernel `attach b`.
Note: applies to frozen `V2-PIN-3` (`211` active rows, pre-key fixed
`Schedule`); porting `PRIV3` to `D1` (`215` active rows) remains an open
release obligation. -/
def Priv3TranscriptBridge {I V X : Type} {h m n Q k : ℕ}
    (actual simulated : Bool → PMF X) : Prop :=
  ∃ (schedule : Bool → V2.Redirect2.Schedule h m)
    (build : Bool → V2.Redirect2.Public h m → V2Model.Live.Plan I V n Q k)
    (honestData : ∀ b x,
      V2Model.Live.HonestData (build b (V2.Redirect2.publish (schedule b) x)).family)
    (keyLaw : PMF (V2.Redirect2.Keys h))
    (modelling : ∀ b,
      V2Model.Live.RunningModellingPremises (schedule b) (build b) (honestData b) keyLaw)
    (attach : Bool → (V2.Redirect2.Keys h × V2Model.Live.CampaignOut I V) → PMF X),
    (∀ b, actual b =
      (V2Model.Live.runningCampaign keyLaw (schedule b) (build b) (honestData b)
        (modelling b).seedLaw).bind (attach b)) ∧
    (∀ b, simulated b =
      (V2Model.Live.simCampaign keyLaw (schedule b) (build b)).bind (attach b))

/-- Discharge of `transcript` directly from `PRIV3`
(`V2.MultiRho3.runningPrivacy` via `V2Model.Live.commonDisclosure`), with no
unproved hypothesis. -/
theorem transcript_from_priv3 {I V X : Type} {h m n Q k : ℕ}
    {actual simulated : Bool → PMF X}
    (B : Priv3TranscriptBridge (I := I) (V := V) (h := h) (m := m) (n := n) (Q := Q) (k := k)
      actual simulated) (b : Bool) :
    Close (actual b) (simulated b) (pin3PrivacyBound n Q 0 0) := by
  rcases B with ⟨schedule, build, honestData, keyLaw, modelling, attach, hact, hsim⟩
  rw [hact b, hsim b]
  have hcd := close_bind
    (V2Model.Live.commonDisclosure (honestData b) keyLaw (modelling b) (fun _ => ()))
    (fun p => attach b p.1)
  simpa [PMF.bind_map, Function.comp_def] using hcd

/-! ## 3. Concrete Envelope-Composed Protocol Experiment (Zero Abstract Premises) -/

/-- Simulated-proof + concrete wallet-envelope experiment over `f : Slices S O n a t k`:
draws `z = (s, (π, key)) ~ opaqueSample f`, builds the wallet envelope payload
`payload b z` (whose private note plaintexts may depend arbitrarily on the
secret world `b` and secret keys `z.2`), encrypts all `n_rec` recipient and
`n_chg` change envelopes via the exact `wallet/src/envelope_v2.rs` functions
in `simEnv`, and runs the concrete metered `EnvProg (ScanCmd u)` adversary
`adv s v o` with fixed syntactic work and online query bounds. -/
structure ConcreteEnvelopeCampaign (f : Slices S O n a t k)
    (envSuite : EnvSuite) (hideRecipients : Bool)
    (u n_rec n_chg t_env q_D : ℕ) where
  payload : Bool → S × (Oracle × AccountKey a) → EnvPayload u n_rec n_chg
  adv : S → PubView n a → O → EnvProg (ScanCmd u)
  adv_work : ∀ s v o, (adv s v o).work + maxReductionOverhead u n_rec n_chg q_D ≤ t_env
  adv_queries : ∀ s v o, (adv s v o).onlineQueries ≤ q_D
  /-- Either public envelope metadata (`recUser, recCtx, chgUser, chgCtx`) is
  determined by the public view `(s, v, o)` (supporting any active scan oracle
  `q_D ≥ 0` and any `hideRecipients : Bool`), OR `hideRecipients = true` with a
  passive observer (`q_D = 0`) in which case even `recUser` and contexts may
  depend arbitrarily on the secret world `b` and keys `z.2`. -/
  meta_scope :
    (∃ (metaRecUser : S → PubView n a → O → Fin n_rec → Fin u)
       (metaRecCtx : S → PubView n a → O → Fin n_rec → Bytes 152)
       (metaChgUser : S → PubView n a → O → Fin n_chg → Fin u)
       (metaChgCtx : S → PubView n a → O → Fin n_chg → Bytes 152),
      ∀ b z,
        let obs := runObs (f.world b z.1) z.2
        (payload b z).recUser = metaRecUser z.1 obs.1 obs.2 ∧
        (payload b z).recCtx = metaRecCtx z.1 obs.1 obs.2 ∧
        (payload b z).chgUser = metaChgUser z.1 obs.1 obs.2 ∧
        (payload b z).chgCtx = metaChgCtx z.1 obs.1 obs.2) ∨
    (hideRecipients = true ∧ q_D = 0)

/-- Simulated-proof + real `envelope_v2.rs` acceptance probability in world `b`. -/
def ConcreteEnvelopeCampaign.simDist {f : Slices S O n a t k}
    {envSuite : EnvSuite} {hideRecipients : Bool} {u n_rec n_chg t_env q_D : ℕ}
    (C : ConcreteEnvelopeCampaign f envSuite hideRecipients u n_rec n_chg t_env q_D)
    (b : Bool) : PMF Bool :=
  (opaqueSample f).bind fun z =>
    let obs := runObs (f.world b z.1) z.2
    simEnv envSuite (C.payload b z) (C.adv z.1 obs.1 obs.2)

/-- Opaque-envelope acceptance probability in world `b`. -/
def ConcreteEnvelopeCampaign.opaqueDist {f : Slices S O n a t k}
    {envSuite : EnvSuite} {hideRecipients : Bool} {u n_rec n_chg t_env q_D : ℕ}
    (C : ConcreteEnvelopeCampaign f envSuite hideRecipients u n_rec n_chg t_env q_D)
    (b : Bool) : PMF Bool :=
  (opaqueSample f).bind fun z =>
    let obs := runObs (f.world b z.1) z.2
    opaqueEnv envSuite hideRecipients (C.payload b z) (C.adv z.1 obs.1 obs.2)

private theorem yes_nonneg (p : PMF Bool) : 0 ≤ yes p := ENNReal.toReal_nonneg

private theorem yes_le_one (p : PMF Bool) : yes p ≤ 1 := by
  unfold yes
  have hle : p true ≤ 1 := PMF.coe_le_one p true
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top p true) ENNReal.one_ne_top).mpr hle

/-- **PROVED SIMULATED-PROOF + CONCRETE-ENVELOPE COMPOSITION**:
Directly combines `Bound.matching` (via `mixture_real`) and the four proved
concrete envelope reductions (`envelope_five_hybrid_bound`) with NO abstract
`EnvelopeReductions` and NO abstract `OpaqueConstruction` premise. -/
theorem combinedSimulated [NeZero a] {f : Slices S O n a t k}
    {envSuite : EnvSuite} {hideRecipients : Bool} {u n_rec n_chg t_env q_D : ℕ}
    (C : ConcreteEnvelopeCampaign f envSuite hideRecipients u n_rec n_chg t_env q_D)
    (A : EnvelopeCryptoAssumptions envSuite) :
    |yes (C.simDist false) - yes (C.simDist true)| ≤
      multiAccountLoss a n t +
      2 * concreteEnvelopeBound hideRecipients u n_rec n_chg t_env q_D := by
  have henv (b : Bool) :
      |yes (C.simDist b) - yes (C.opaqueDist b)| ≤
        concreteEnvelopeBound hideRecipients u n_rec n_chg t_env q_D := by
    refine abs_yes_opaqueSample_bind_le f _ _ _ fun z => ?_
    exact envelope_five_hybrid_bound envSuite A hideRecipients (C.payload b z)
      (C.adv z.1 (runObs (f.world b z.1) z.2).1 (runObs (f.world b z.1) z.2).2) t_env q_D
      (C.adv_work z.1 _ _) (C.adv_queries z.1 _ _)
  have hopq : |yes (C.opaqueDist false) - yes (C.opaqueDist true)| ≤ multiAccountLoss a n t := by
    rcases C.meta_scope with ⟨mru, mrc, mcu, mcc, hmeta⟩ | ⟨hhide, hq0⟩
    · let metaP : S → PubView n a → O → EnvPayload u n_rec n_chg := fun s v o =>
        { recUser := mru s v o, recCtx := mrc s v o, recPt := fun _ => zeroBytes 96,
          chgUser := mcu s v o, chgCtx := mcc s v o, chgPt := fun _ => zeroBytes 96 }
      let g : S → PubView n a → O → ℝ := fun s v o =>
        yes (opaqueEnv envSuite hideRecipients (metaP s v o) (C.adv s v o))
      have heq (b : Bool) :
          yes (C.opaqueDist b) =
          ∑ s : S, f.weight s *
            ((∑ z : Oracle × AccountKey a,
                g s (runObs (f.world b s) z).1 (runObs (f.world b s) z).2) /
              (Nat.card (Oracle × AccountKey a) : ℝ)) :=
        yes_opaqueSample_bind_congr f _ _ fun s z => by
          obtain ⟨h1, h2, h3, h4⟩ := hmeta b (s, z)
          exact congrArg yes (opaqueEnv_indep_plaintexts envSuite hideRecipients
            (C.payload b (s, z)) (metaP s (runObs (f.world b s) z).1 (runObs (f.world b s) z).2)
            h1 h2 h3 h4 (C.adv s _ _))
      rw [heq false, heq true]
      exact mixture_real f g (fun s v o => yes_nonneg _) (fun s v o => yes_le_one _)
    · subst hhide
      have hneS : Nonempty S := by
        by_contra h
        rw [not_nonempty_iff] at h
        have hn := f.normal
        simp at hn
      obtain ⟨s₀⟩ := hneS
      let emptyP : EnvPayload u n_rec n_chg :=
        { recUser := fun j => (C.payload false (s₀, Classical.arbitrary _)).recUser j
          recCtx := fun _ => zeroBytes 152, recPt := fun _ => zeroBytes 96,
          chgUser := fun j => (C.payload false (s₀, Classical.arbitrary _)).chgUser j
          chgCtx := fun _ => zeroBytes 152, chgPt := fun _ => zeroBytes 96 }
      let g : S → PubView n a → O → ℝ := fun s v o =>
        yes (opaqueEnv envSuite true emptyP (C.adv s v o))
      have heq (b : Bool) :
          yes (C.opaqueDist b) =
          ∑ s : S, f.weight s *
            ((∑ z : Oracle × AccountKey a,
                g s (runObs (f.world b s) z).1 (runObs (f.world b s) z).2) /
              (Nat.card (Oracle × AccountKey a) : ℝ)) :=
        yes_opaqueSample_bind_congr f _ _ fun s z => by
          have hpass : (C.adv s (runObs (f.world b s) z).1 (runObs (f.world b s) z).2).onlineQueries = 0 := by
            have := C.adv_queries s (runObs (f.world b s) z).1 (runObs (f.world b s) z).2; omega
          exact congrArg yes (opaqueEnv_indep_all_passive envSuite
            (C.payload b (s, z)) emptyP (C.adv s _ _) hpass)
      rw [heq false, heq true]
      exact mixture_real f g (fun s v o => yes_nonneg _) (fun s v o => yes_le_one _)
  have t1 := abs_sub_le (yes (C.simDist false)) (yes (C.opaqueDist false)) (yes (C.simDist true))
  have t2 := abs_sub_le (yes (C.opaqueDist false)) (yes (C.opaqueDist true)) (yes (C.simDist true))
  have hr := henv true
  rw [abs_sub_comm] at hr
  have hl := henv false
  linarith

/-- Full five-hybrid protocol experiment combining `PRIV3` (`actual ↔ simulated`)
with `ConcreteEnvelopeCampaign` (`simDist ↔ opaqueDist ↔ D1 mixture`). -/
structure ConcreteProtocolExperiment (f : Slices S O n a t k) (X : Type)
    (envSuite : EnvSuite) (hideRecipients : Bool)
    (u n_rec n_chg t_env q_D : ℕ) where
  actual : Bool → PMF X
  simulated : Bool → PMF X
  test : X → PMF Bool
  campaign : ConcreteEnvelopeCampaign f envSuite hideRecipients u n_rec n_chg t_env q_D
  sim_eq : ∀ b, (simulated b).bind test = campaign.simDist b

def concreteRate {f : Slices S O n a t k} {envSuite : EnvSuite} {hideRecipients : Bool}
    {u n_rec n_chg t_env q_D : ℕ}
    (E : ConcreteProtocolExperiment f X envSuite hideRecipients u n_rec n_chg t_env q_D)
    (b : Bool) : ℝ :=
  yes ((E.actual b).bind E.test)

/-- **MAIN COMPOSED CAMPAIGN UNLINKABILITY THEOREM (`a ≥ 1` accounts)**:
All five hybrids (`PRIV3` transcript simulation, X-Wing IND-CCA, X-Wing IK-CCA,
HKDF-SHA256 PRF, ChaCha20-Poly1305 AEAD, and D1 ideal-permutation matching)
are discharged concretely with zero uninterpreted meters and zero abstract
reduction or opaque-embedding premises. -/
theorem combined [NeZero a] {I V : Type} {h m : ℕ}
    {envSuite : EnvSuite} {hideRecipients : Bool} {u n_rec n_chg t_env q_D : ℕ}
    (f : Slices S O n a t k)
    (E : ConcreteProtocolExperiment f X envSuite hideRecipients u n_rec n_chg t_env q_D)
    (B : Priv3TranscriptBridge (I := I) (V := V) (h := h) (m := m) (n := n) (Q := Q) (k := k)
      E.actual E.simulated)
    (A : EnvelopeCryptoAssumptions envSuite) :
    |concreteRate E false - concreteRate E true| ≤
      multiAccountLoss a n t +
      2 * (pin3PrivacyBound n Q 0 0 +
           concreteEnvelopeBound hideRecipients u n_rec n_chg t_env q_D) := by
  have htr (b : Bool) :
      |concreteRate E b - yes (E.campaign.simDist b)| ≤ pin3PrivacyBound n Q 0 0 := by
    unfold concreteRate
    rw [← E.sim_eq b]
    exact transcript_from_priv3 B b E.test
  have hsim := combinedSimulated E.campaign A
  have t1 := abs_sub_le (concreteRate E false) (yes (E.campaign.simDist false)) (concreteRate E true)
  have t2 := abs_sub_le (yes (E.campaign.simDist false)) (yes (E.campaign.simDist true)) (concreteRate E true)
  have hl := htr false
  have hr := htr true
  rw [abs_sub_comm] at hr
  linarith

/-- Single-key V2 wallet (`a = 1`) composed campaign unlinkability theorem. -/
theorem combinedSingleKey {I V : Type} {h m : ℕ}
    {envSuite : EnvSuite} {hideRecipients : Bool} {u n_rec n_chg t_env q_D : ℕ}
    (f : Slices S O n 1 t k)
    (E : ConcreteProtocolExperiment f X envSuite hideRecipients u n_rec n_chg t_env q_D)
    (B : Priv3TranscriptBridge (I := I) (V := V) (h := h) (m := m) (n := n) (Q := Q) (k := k)
      E.actual E.simulated)
    (A : EnvelopeCryptoAssumptions envSuite) :
    |concreteRate E false - concreteRate E true| ≤
      singleKeyLoss n t +
      2 * (pin3PrivacyBound n Q 0 0 +
           concreteEnvelopeBound hideRecipients u n_rec n_chg t_env q_D) :=
  combined f E B A

/-! ## 4. Concrete Non-Vacuity Witness on `SingleKeySwap` (`a = 1`, `n = 3`) -/

/-- Minimal deterministic observer for the `SingleKeySwap` non-vacuity witness
(makes `0` extra oracle queries beyond the `15` fixed public calls + `16`
private calls = `31` total units). -/
def nonvacObserver : SingleKeySwap.Observer :=
  fun _ _ _ _ _ _ => .finish 0 (fun _ => 0)

/-- Concrete 1-slice `Slices` instance on `SingleKeySwap` (`a = 1`, `n = 3`,
`t = 31`, `k = 0`) with a fixed recipient key `pk`. -/
def nonvacSingleKeySlices (pk : Visible) :
    Slices Unit SingleKeySwap.Report 3 1 31 0 where
  weight _ := 1
  positive _ := zero_le_one
  normal := by simp
  reader _ := SingleKeySwap.reader pk nonvacObserver
  budget _ :=
    ⟨fun _ _ => ⟨[], [], []⟩,
     fun v π => by
       have hlen : (SingleKeySwap.report pk nonvacObserver v π).rows.length = 15 := by
         simp [SingleKeySwap.report, SingleKeySwap.publicCalls, nonvacObserver,
           publish, exchange]
       change cost (SingleKeySwap.reader pk nonvacObserver)
         (SingleKeySwap.report pk nonvacObserver v π) ⟨[], [], []⟩ ≤ 31
       simp [cost, SingleKeySwap.reader, Work.Receipt.total, Work.charge, Work.price,
         List.map_const', hlen],
     by norm_num⟩
  world b _ := SingleKeySwap.plan pk nonvacObserver b
  event _ _ _ := True

/-- Concrete 96-byte plaintext encoding a 30-bit note value in byte `0`. -/
def encodeValPt (v : Fin (2 ^ 30)) : Bytes 96 :=
  fun i => if i.val = 0 then ⟨v.val % 256, Nat.mod_lt _ (by decide)⟩ else 0

/-- Concrete non-trivial `EnvProg (ScanCmd 1)` that unpacks change envelope `1`,
reads byte `0` of its ciphertext, compares it with `0`, and returns the flag
(`work = 5`, `onlineQueries = 0`). -/
def nonvacEnvAdv : EnvProg (ScanCmd 1) :=
  .primOp (.unpackChg 1 0 0 0 0) <|
  .localOp (.readB112 0 ⟨0, by decide⟩ 1) <|
  .localOp (.setByte 2 0) <|
  .localOp (.eqByte 1 2 1) <|
  .retFlag 1

theorem nonvacEnvAdv_cost :
    nonvacEnvAdv.work = 5 ∧ nonvacEnvAdv.onlineQueries = 0 := by
  simp [nonvacEnvAdv, EnvProg.work, EnvProg.onlineQueries, primCost]

/-- Concrete `ConcreteEnvelopeCampaign` instantiating `nonvacSingleKeySlices pk`
with world-dependent private change note plaintexts (value `4` vs `3` on
transfer `1` whenever `depositSalt o.left ≠ depositSalt o.right`) and
`nonvacEnvAdv`. -/
def nonvacSingleKeyCampaign (pk : Visible) (S : EnvSuite) :
    ConcreteEnvelopeCampaign (nonvacSingleKeySlices pk) S false 1 3 3
      (5 + maxReductionOverhead 1 3 3 0) 0 where
  payload b z :=
    let obs := runObs ((nonvacSingleKeySlices pk).world b z.1) z.2
    { recUser := fun _ => 0
      recCtx := fun _ => zeroBytes 152
      recPt := fun _ => encodeValPt ⟨1, by norm_num⟩
      chgUser := fun _ => 0
      chgCtx := fun _ => zeroBytes 152
      chgPt := fun j => encodeValPt ((SingleKeySwap.routing b obs.2).chgVal j) }
  adv _ _ _ := nonvacEnvAdv
  adv_work _ _ _ := by rw [nonvacEnvAdv_cost.1]
  adv_queries _ _ _ := by rw [nonvacEnvAdv_cost.2]
  meta_scope := Or.inl
    ⟨fun _ _ _ _ => 0, fun _ _ _ _ => zeroBytes 152,
     fun _ _ _ _ => 0, fun _ _ _ _ => zeroBytes 152,
     fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **NON-VACUITY WITNESS FOR SINGLE-KEY ENVELOPE COMPOSITION**:
1. On `nonDegenerateSuite` (which is provably non-degenerate: `XWingKeyDependent`),
   `nonvacSingleKeyCampaign` is a well-typed concrete instance whose two worlds
   genuinely carry distinct private change plaintexts (`4` vs `3` on spend `1`)
   whenever the two deposit salts are distinct;
2. For EVERY cryptographic suite `S` satisfying `EnvelopeCryptoAssumptions S`,
   `combinedSimulated` yields the concrete composed bound on this exact
   single-key 3-transfer swap. -/
theorem nonvacuous_singleKey_envelopes (pk : Visible) :
    (∀ o : SingleKeySwap.Report, depositSalt o.left ≠ depositSalt o.right →
      encodeValPt ((SingleKeySwap.routing false o).chgVal 1) ≠
        encodeValPt ((SingleKeySwap.routing true o).chgVal 1)) ∧
    XWingKeyDependent nonDegenerateSuite ∧
    (∀ (S : EnvSuite), EnvelopeCryptoAssumptions S →
      |yes ((nonvacSingleKeyCampaign pk S).simDist false) -
       yes ((nonvacSingleKeyCampaign pk S).simDist true)| ≤
        singleKeyLoss 3 31 +
        2 * concreteEnvelopeBound false 1 3 3 (5 + maxReductionOverhead 1 3 3 0) 0) := by
  refine ⟨?_, nonDegenerateSuite_keyDependent, fun S A => combinedSimulated (nonvacSingleKeyCampaign pk S) A⟩
  intro o hne heq
  have h0 := congrArg (fun b : Bytes 96 => (b ⟨0, by decide⟩).val) heq
  have hdiff := SingleKeySwap.different o hne
  have h4 : ((SingleKeySwap.routing false o).chgVal 1).val = 4 := by
    have h := hdiff.2.2.2.2.2.1
    unfold Routing.amount at h
    have hv := congrArg ZMod.val h
    have hlt : ((SingleKeySwap.routing false o).chgVal 1).val < V2.Sound.p :=
      lt_trans ((SingleKeySwap.routing false o).chgVal 1).isLt (by unfold V2.Sound.p; norm_num)
    have h4lt : 4 < V2.Sound.p := by unfold V2.Sound.p; norm_num
    have h4v : ZMod.val (4 : ZMod V2.Sound.p) = 4 := by
      change ZMod.val ((4 : ℕ) : ZMod V2.Sound.p) = 4
      exact ZMod.val_natCast_of_lt h4lt
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, h4v] at hv
    exact hv
  have h3 : ((SingleKeySwap.routing true o).chgVal 1).val = 3 := by
    have h := hdiff.2.2.2.2.2.2
    unfold Routing.amount at h
    have hv := congrArg ZMod.val h
    have hlt : ((SingleKeySwap.routing true o).chgVal 1).val < V2.Sound.p :=
      lt_trans ((SingleKeySwap.routing true o).chgVal 1).isLt (by unfold V2.Sound.p; norm_num)
    have h3lt : 3 < V2.Sound.p := by unfold V2.Sound.p; norm_num
    have h3v : ZMod.val (3 : ZMod V2.Sound.p) = 3 := by
      change ZMod.val ((3 : ℕ) : ZMod V2.Sound.p) = 3
      exact ZMod.val_natCast_of_lt h3lt
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, h3v] at hv
    exact hv
  simp only [encodeValPt, ↓reduceIte, h4, h3] at h0
  norm_num at h0

#print axioms implements_opaque
#print axioms mixture
#print axioms matching_real
#print axioms mixture_real
#print axioms close_bind
#print axioms transcript_from_priv3
#print axioms combinedSimulated
#print axioms combined
#print axioms combinedSingleKey
#print axioms nonvacuous_singleKey_envelopes
end V2Model.FG.Unlink
