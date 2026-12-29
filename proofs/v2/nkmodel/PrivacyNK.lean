import nkmodel.RankNK
import nkmodel.Copy
import funds12.ComposedSoundness

/-!
# Certified Balanced Masking, Tape Coupling, and Privacy Distance (`< 2^-130.24`) for `V2-PIN-8` / `NKSPLIT`

Proves the privacy core for the split-nullifier-key layout (`215` active rows,
`809` inactive rows, `1,618` inactive helper entries, `2,362` spare columns,
`8,246` relation-free base draws, `29,591` total base draws, `151,520,000`
internal calls):

1. **Exact NKSPLIT draw/call accounting and proved comparison with Option B3**
   (`nksplit_draws_lt_b3`, `D_NK_le_b3`):
   defines `drawsNK := 8246` and `D_NK n r := V2.ZK3.Pin3.privacyBoundOfFree drawsNK n r 0 0`
   directly from NKSPLIT's `809`-inactive-row draw count (rather than aliasing B3's
   `8,254`-draw bound), and proves explicitly by monotonicity of `reads`, `lossAt`,
   `Secret.cost`, and `badAt` that `D_NK n r ≤ D_B3 n r`.
2. **Certified linear section and balanced masking shift invariance**
   (`sectionDNK`, `translate_nk`, `equal_nk`):
   derives the linear masking section directly from the four-minor rank condition
   `fourNK (blocksNK p)`, `spare_zero_nk p`, `constant_unit_nk p`, and
   `characteristicNK` (`(2 : F) ≠ 0`), proving shift invariance across all `600`
   joint openings and all `1,618` inactive helper entries without taking a section
   as a hypothesis.
3. **Tape-injection coupling and 8-attempt retry bound**
   (`matchTapesNK`, `publishNK`, `splitCostsNK`, `tapes_close_nk`):
   combines the sampler, seed, 8-attempt retry publication (`pin3RetryGeom`), and
   tree-path bad events with balanced masking shifts (`ChangesNK`) to prove
   `V2.ZK3.Close (μ.bind real) (μ.bind sim) (D_NK n r)`.
4. **Per-payment privacy (`< 2^-130.24`) and fresh honest acceptance (`< 4208 / 10^12`)**
   (`campaign_privacy_nk`, `privacy_single_nk`, `privacy_bits_nk`, `fresh_acceptance_nk`).
-/

noncomputable section
namespace V2Model.NK.Privacy

open PMF LinearMap Module Finset
open V2.Sound V2.Sound.IOP.Payment.NKCopy V2.Sound.RO
open V2.ZK5.Concrete V2.ZK5.Concrete.Fibre V2.ZK5.Packed V2.ZK5.Honest
open V2Model.NK.Rank
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Exact NKSPLIT draw/call counts, `D_NK`, and proved comparison with B3 -/

/-- Exact relation-free base draw count for NKSPLIT (`809` inactive rows, `1,618`
inactive helper coordinates, `29,591 = 21,345 + 8,246` total base draws). -/
def drawsNK : ℕ := 8246

/-- Reference Option B3 relation-free draw count (`811` inactive rows, `1,622`
inactive helper coordinates, `29,599 = 21,345 + 8,254` total base draws). -/
def drawsB3 : ℕ := 8254

/-- Exact NKSPLIT sample counts compared to the Option B3 layout. -/
theorem nksplit_draws_lt_b3 :
    let inactiveNK := 809
    let inactiveB3 := 811
    let helperInactiveNK := 2 * inactiveNK
    let helperInactiveB3 := 2 * inactiveB3
    let extSamplesNK := 1023 + 2 * (inactiveNK - 1)
    let extSamplesB3 := 1023 + 2 * (inactiveB3 - 1)
    let totalDrawsNK := 21345 + drawsNK
    let totalDrawsB3 := 21345 + drawsB3
    let callsNK := V2.ZK3.Pin3.reads drawsNK
    let callsB3 := V2.ZK3.Pin3.reads drawsB3
    inactiveNK < inactiveB3 ∧
    helperInactiveNK = 1618 ∧ helperInactiveNK < helperInactiveB3 ∧
    extSamplesNK = 2639 ∧ extSamplesNK < extSamplesB3 ∧
    drawsNK < drawsB3 ∧
    totalDrawsNK = 29591 ∧ totalDrawsNK < totalDrawsB3 ∧
    callsNK = 151520000 ∧ callsB3 = 151520128 ∧ callsNK < callsB3 := by
  decide

/-- Eight-attempt rank-guard retry geometric sum `∑_{i=0}^7 (Trial.Four.cost)^i`. -/
def retryGeomNK : ℝ :=
  ∑ i : Fin 8, (V2.ZK3.Honest.Trial.Four.cost : ℝ) ^ i.val

theorem retryGeomNK_nonneg : 0 ≤ retryGeomNK :=
  Finset.sum_nonneg fun _ _ => pow_nonneg V2.ZK3.Campaign.Seeded.Online.Wire.Joint.four_cost_nonneg _

/-- Exact NKSPLIT campaign privacy distance (`8,246` relation-free draws,
`151,520,000` internal calls, `8`-attempt retry geometric sum). -/
def D_NK (n r : ℕ) : ℝ :=
  V2.ZK3.Pin3.privacyBoundOfFree drawsNK n r 0 0

/-- Reference Option B3 campaign privacy distance (`8,254` relation-free draws,
`151,520,128` internal calls). -/
def D_B3 (n r : ℕ) : ℝ :=
  V2.ZK3.Pin3.privacyBoundOfFree drawsB3 n r 0 0

/-- Per-payment transcript privacy ceiling (`620901 / 10^45`). -/
def privacyLimitNK : ℝ := 620901 / 10 ^ 45

/-- Seed collision loss (`2^-211`, matching `V2.Compose.seedCollisionLoss`). -/
def seedCollisionLossNK : ℝ := 1 / (2 : ℝ) ^ 211

/-- Combined per-payment privacy ceiling including seed collision (`620901 / 10^45 + 2^-211`). -/
def privacyLimitWithSeedNK : ℝ := privacyLimitNK + seedCollisionLossNK

/-- Sampler loss component of `D_NK n r` for `n` payments (`drawsNK = 8,246`). -/
def samplingNK (n : ℕ) : ℝ :=
  (n : ℝ) * V2.ZK3.Pin3.lossAt drawsNK

/-- Lazy secret-key collision cost component of `D_NK n r` (`drawsNK = 8,246`). -/
def keysCostNK (n r : ℕ) : ℝ :=
  (n : ℝ) * V2.ZK3.Hybrid.Lazy.Secret.cost (V2.ZK3.Pin3.reads drawsNK) 200
    (V2.ZK3.Pin3.Strict.limit n r 0 0) radix

/-- Fixed + retry-publication collision cost component of `D_NK n r` (`drawsNK = 8,246`). -/
def publicationNK (n r : ℕ) : ℝ :=
  let m := V2.ZK3.Pin3.reads drawsNK
  ((n * m : ℝ) ^ 2 + 126 * n * r + 491 * retryGeomNK * n * r) / (radix : ℝ)

/-- Merkle tree-path collision cost component of `D_NK n r` (`drawsNK = 8,246`). -/
def treeCostNK (n r : ℕ) : ℝ :=
  let m := V2.ZK3.Pin3.reads drawsNK
  (n : ℝ) * 24 * (3 * ((N / 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 + ((N - 1 : ℕ) : ℝ) * r +
    N * r * ((n * m : ℕ) : ℝ) + N * (r : ℝ) ^ 2) / (radix : ℝ) ^ 2

/-- Exact decomposition of `D_NK n r - samplingNK n` into seed, publication, and path costs. -/
theorem splitCostsNK (n r : ℕ) :
    keysCostNK n r + (publicationNK n r + treeCostNK n r) = D_NK n r - samplingNK n := by
  unfold keysCostNK publicationNK treeCostNK D_NK samplingNK
    V2.ZK3.Pin3.privacyBoundOfFree V2.ZK3.Pin3.badAt retryGeomNK
  simp only [Nat.mul_zero, Nat.add_zero]
  ring

theorem samplingNK_nonneg (n : ℕ) : 0 ≤ samplingNK n := by
  unfold samplingNK V2.ZK3.Pin3.lossAt
  positivity

theorem keysCostNK_nonneg (n r : ℕ) : 0 ≤ keysCostNK n r := by
  unfold keysCostNK V2.ZK3.Hybrid.Lazy.Secret.cost
  positivity

theorem publicationNK_nonneg (n r : ℕ) : 0 ≤ publicationNK n r := by
  have hg := retryGeomNK_nonneg
  unfold publicationNK
  positivity

theorem treeCostNK_nonneg (n r : ℕ) : 0 ≤ treeCostNK n r := by
  unfold treeCostNK
  positivity

theorem D_NK_nonneg (n r : ℕ) : 0 ≤ D_NK n r := by
  have h1 := samplingNK_nonneg n
  have h2 := keysCostNK_nonneg n r
  have h3 := publicationNK_nonneg n r
  have h4 := treeCostNK_nonneg n r
  linarith [splitCostsNK n r]

/-- Monotonicity of `V2.ZK3.Pin3.privacyBoundOfFree` in the relation-free draw count `free`. -/
theorem privacyBoundOfFree_mono_free {f₁ f₂ : ℕ} (hf : f₁ ≤ f₂) (n q k p : ℕ) :
    V2.ZK3.Pin3.privacyBoundOfFree f₁ n q k p ≤
      V2.ZK3.Pin3.privacyBoundOfFree f₂ n q k p := by
  have hreads : V2.ZK3.Pin3.reads f₁ ≤ V2.ZK3.Pin3.reads f₂ := by
    unfold V2.ZK3.Pin3.reads; omega
  have hreadsR : (V2.ZK3.Pin3.reads f₁ : ℝ) ≤ (V2.ZK3.Pin3.reads f₂ : ℝ) := by
    exact_mod_cast hreads
  have hloss : V2.ZK3.Pin3.lossAt f₁ ≤ V2.ZK3.Pin3.lossAt f₂ := by
    unfold V2.ZK3.Pin3.lossAt
    have h1 : ((21345 + f₁ : ℕ) : ℝ) ≤ ((21345 + f₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 21345 + f₁ ≤ 21345 + f₂)
    gcongr
  have hsec : V2.ZK3.Hybrid.Lazy.Secret.cost (V2.ZK3.Pin3.reads f₁) 200
        (V2.ZK3.Pin3.Strict.limit n q k p) radix ≤
      V2.ZK3.Hybrid.Lazy.Secret.cost (V2.ZK3.Pin3.reads f₂) 200
        (V2.ZK3.Pin3.Strict.limit n q k p) radix := by
    unfold V2.ZK3.Hybrid.Lazy.Secret.cost
    gcongr
  have hbad : V2.ZK3.Pin3.badAt f₁ n (q + 1369 * k + 2 ^ 28 * p) ≤
      V2.ZK3.Pin3.badAt f₂ n (q + 1369 * k + 2 ^ 28 * p) := by
    unfold V2.ZK3.Pin3.badAt
    have hnm : ((n * V2.ZK3.Pin3.reads f₁ : ℕ) : ℝ) ≤ ((n * V2.ZK3.Pin3.reads f₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left n hreads
    gcongr
  unfold V2.ZK3.Pin3.privacyBoundOfFree
  gcongr

/-- **Proved comparison with Option B3**: because NKSPLIT has strictly fewer relation-free
base draws (`8,246 < 8,254`) and strictly fewer internal calls (`151,520,000 < 151,520,128`),
`D_NK n r ≤ D_B3 n r` for all `(n, r)`. -/
theorem D_NK_le_b3 (n r : ℕ) : D_NK n r ≤ D_B3 n r :=
  privacyBoundOfFree_mono_free (by decide : drawsNK ≤ drawsB3) n r 0 0

/-- Monotonicity of `D_NK` in `(n, r)`. -/
theorem D_NK_mono {n r n' r' : ℕ} (hn : n ≤ n') (hr : r ≤ r') :
    D_NK n r ≤ D_NK n' r' := by
  have hg := retryGeomNK_nonneg
  unfold D_NK V2.ZK3.Pin3.privacyBoundOfFree V2.ZK3.Pin3.badAt
    V2.ZK3.Hybrid.Lazy.Secret.cost V2.ZK3.Pin3.Strict.limit
    V2.ZK3.Pin3.lossAt
  simp only [Nat.mul_zero, Nat.add_zero]
  have hnR : (n : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn
  have hrR : (r : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr
  have hnm : ((n * V2.ZK3.Pin3.reads drawsNK : ℕ) : ℝ) ≤ ((n' * V2.ZK3.Pin3.reads drawsNK : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right _ hn
  have hsum : (0 : ℝ) ≤ ∑ i : Fin 8, (V2.ZK3.Honest.Trial.Four.cost : ℝ) ^ i.val := hg
  gcongr

/-- Monotonicity of `V2.ZK3.Pin3.privacyBoundOfFree 8246` into the full campaign `(2^20, 2^96, 2^20, 2^20)`. -/
theorem D_NK_le_full_campaign {n r : ℕ} (hn : n ≤ 2 ^ 20) (hr : r ≤ 2 ^ 96) :
    D_NK n r ≤ V2.ZK3.Pin3.privacyBoundOfFree drawsNK (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) := by
  have hg := retryGeomNK_nonneg
  unfold D_NK V2.ZK3.Pin3.privacyBoundOfFree V2.ZK3.Pin3.badAt
    V2.ZK3.Hybrid.Lazy.Secret.cost V2.ZK3.Pin3.Strict.limit
    V2.ZK3.Pin3.lossAt
  simp only [Nat.mul_zero, Nat.add_zero]
  have hnR : (n : ℝ) ≤ ((2 ^ 20 : ℕ) : ℝ) := by exact_mod_cast hn
  have hrR : (r : ℝ) ≤ ((2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20 : ℕ) : ℝ) := by
    exact_mod_cast (show r ≤ 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20 by omega)
  have hnm : ((n * V2.ZK3.Pin3.reads drawsNK : ℕ) : ℝ) ≤
      (((2 ^ 20 : ℕ) * V2.ZK3.Pin3.reads drawsNK : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right _ hn
  have hsum : (0 : ℝ) ≤ ∑ i : Fin 8, (V2.ZK3.Honest.Trial.Four.cost : ℝ) ^ i.val := hg
  have hlim : V2.ZK3.Pin3.Strict.limit n r 0 0 ≤
      V2.ZK3.Pin3.Strict.limit (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) := by
    unfold V2.ZK3.Pin3.Strict.limit; omega
  have hsec : V2.ZK3.Pin3.reads drawsNK * V2.ZK3.Pin3.reads drawsNK + 200 * (1 + (r + 1369 * 0 + 2 ^ 28 * 0 + 0)) ≤
      V2.ZK3.Pin3.reads drawsNK * V2.ZK3.Pin3.reads drawsNK + 200 * (1 + (2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20 + 0)) := by
    omega
  gcongr
  · omega
  · exact Nat.zero_le _

/-- Full-campaign NKSPLIT privacy distance (`2^20` payments, `2^96` external queries):
strictly below `620901 / 10^45` and strictly below `2^-130`. -/
theorem campaign_privacy_nk :
    D_NK (2 ^ 20) (2 ^ 96) < privacyLimitNK ∧
    D_NK (2 ^ 20) (2 ^ 96) < 1 / (2 : ℝ) ^ 130 := by
  have hle := D_NK_le_full_campaign (le_refl (2 ^ 20)) (le_refl (2 ^ 96))
  have hcamp := V2.ZK3.Pin3.campaign
  refine ⟨hle.trans_lt hcamp.2.1, ?_⟩
  have hdy : V2.ZK3.dy 130 = 1 / (2 : ℝ) ^ 130 := by
    unfold V2.ZK3.dy; norm_num
  exact hle.trans_lt (hdy ▸ hcamp.2.2)

/-- Single-payment privacy distance (`1` payment, `r ≤ 1,369` oracle reads) plus seed collision
is bounded by `privacyLimitWithSeedNK`. -/
theorem privacy_single_nk {r : ℕ} (hr : r ≤ 1369) :
    D_NK 1 r + seedCollisionLossNK ≤ privacyLimitWithSeedNK := by
  have hmono : D_NK 1 r ≤ D_NK (2 ^ 20) (2 ^ 96) :=
    D_NK_mono (by decide) (by omega)
  have hlt := campaign_privacy_nk.1
  unfold privacyLimitWithSeedNK
  linarith

/-- **Per-payment privacy bound (`< 2^-130.24`)** for the split-nullifier-key layout:
`privacyLimitWithSeedNK = 620901 / 10^45 + 1 / 2^211 < 2^(-3256 / 25) = 2^-130.24`. -/
theorem privacy_bits_nk : privacyLimitWithSeedNK < (2 : ℝ) ^ (-(3256 : ℝ) / 25) := by
  have h : privacyLimitWithSeedNK * (2 : ℝ) ^ 130 < (846 : ℝ) / 1000 := by
    norm_num [privacyLimitWithSeedNK, privacyLimitNK, seedCollisionLossNK]
  have p : 0 ≤ privacyLimitWithSeedNK := by
    unfold privacyLimitWithSeedNK privacyLimitNK seedCollisionLossNK; positivity
  have a := pow_le_pow_left₀ (mul_nonneg p (by positivity)) h.le 25
  have small : (846 / 1000 : ℝ) ^ 25 < 1 / (2 : ℝ) ^ 6 := by norm_num
  have eq : ((2 : ℝ) ^ (-(3256 : ℝ) / 25) * (2 : ℝ) ^ 130) ^ 25 = 1 / (2 : ℝ) ^ 6 := by
    rw [← Real.rpow_natCast (2 : ℝ) 130, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast _ 25, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg]
  by_contra! ge
  have b := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ge
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 130)) 25
  rw [eq] at b
  exact small.not_ge (b.trans a)

/-- Fresh acceptance bound: 8-attempt rank-check retry exhaustion is strictly below
`4208 / 10^12` (`≈ 4.21 × 10^-9`, matching `V2.ZK5.Packed.Eval.uniform`). -/
theorem fresh_acceptance_nk (e : Fin V2.Sound.RO.orderF ≃ F) :
    let μ := V2.ZK5.uniformOfFintype V2.ZK5.Honest.Trial.Pool
    let g := V2.ZK5.StrictRank.check e V2.ZK5.Honest.Trial.Domain.node
    9102557 / 10000000 < V2.ZK5.Honest.chance μ (fun i => g i = .inr (some i)) ∧
    V2.ZK5.yes (V2.ZK5.retry μ g V2.ZK5.Honest.noPublication 8 []) < 4208 / 10 ^ 12 :=
  V2.ZK5.Packed.Eval.uniform e

/-! ## 2. Certified NK rank condition → linear section `sectionDNK` → `translate_nk` / `equal_nk` -/

/-- Full random input space of the NKSPLIT joint system: `2,362` spare coordinates
(`1,618` inactive helper entries + `744` spare mask entries) and `280` selected mask entries. -/
abbrev RandomNK := (Fin 2362 → F) × (Fin 280 → F)

/-- Projection of the `2,362` spare coordinates onto the `1,618 = 2 × 809` inactive helper entries. -/
def helpersNK : (Fin 2362 → F) →ₗ[F] (Fin 1618 → F) :=
  LinearMap.pi fun i => LinearMap.proj ⟨i.val, by omega⟩

/-- Spare `D`-column image (`744` spare mask coordinates, inactive helpers zero). -/
def spareDNK (O : BlocksNK F) : Submodule F (Fin 600 → F) :=
  range (O.spare.domRestrict (ker helpersNK))

/-- Joint `D`-column image (`744` spare + `280` selected mask coordinates). -/
def allDNK (O : BlocksNK F) : Submodule F (Fin 600 → F) :=
  spareDNK O ⊔ range O.selected

/-- Exact four-minor NKSPLIT rank condition on `O : BlocksNK F` (mirroring
`V2.ZK5.StrictRank.four` for the `809`-inactive-row partition):
1. Adding the `280` selected mask columns increases the `D`-column rank by exactly `1`
   (the unavoidable terminal evaluation `terminal`);
2. The `430` active helper columns lie in the column space of the `2,362 + 280` random columns. -/
def fourNK (O : BlocksNK F) : Prop :=
  finrank F (allDNK O) = finrank F (spareDNK O) + 1 ∧
  finrank F (range O.whole) = finrank F (range O.random)

theorem spareDNK_sub (O : BlocksNK F) : spareDNK O ≤ range O.spare := by
  rintro _ ⟨x, rfl⟩
  exact mem_range_self _ x.val

/-- `fourNK (blocksNK p)` implies `(blocksNK p).Pass` (using `joint_strict_nk p`). -/
theorem joint_of_fourNK (p : Points) (hfour : fourNK (blocksNK p)) :
    (blocksNK p).Pass := by
  have rise := joint_strict_nk p
  have sub : range (blocksNK p).random ≤ range (blocksNK p).whole := by
    rw [BlocksNK.whole, range_coprod]; exact le_sup_left
  have heq : range (blocksNK p).random = range (blocksNK p).whole :=
    Submodule.eq_of_le_of_finrank_eq sub hfour.2.symm
  refine ⟨?_, rise⟩
  rw [heq, BlocksNK.whole, range_coprod]
  exact le_sup_right

/-- Balanced random subspace for `blocksNK p` under the 3-row balance map `V2.ZK5.Concrete.balance`
(zero sum on inactive H1, inactive H2, and inactive D). -/
abbrev BalancedNK (p : Points) :=
  LinearMap.ker (V2.ZK5.Concrete.balance.comp (blocksNK p).random)

/-- Joint openings (`600` coordinates over `F`) restricted to `BalancedNK p`. -/
def openingsNK (p : Points) : BalancedNK p →ₗ[F] (Fin 600 → F) :=
  (blocksNK p).random.comp (Submodule.subtype _)

/-- Inactive helper vector (`1,618` entries) restricted to `BalancedNK p`. -/
def keepBalNK (p : Points) : BalancedNK p →ₗ[F] (Fin 1618 → F) :=
  helpersNK.comp ((LinearMap.fst F (Fin 2362 → F) (Fin 280 → F)).comp (Submodule.subtype _))

/-- Positive mask projection (`270` entries) restricted to `BalancedNK p`. -/
def maskBalNK (p : Points) : BalancedNK p →ₗ[F] (Fin 270 → F) :=
  positive.comp ((LinearMap.snd F (Fin 2362 → F) (Fin 280 → F)).comp (Submodule.subtype _))

private theorem cancelNK {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    (S R : Submodule F Y) (T : Y →ₗ[F] F) (sub : S ≤ R) (vanish : S ≤ ker T)
    (hit : ∃ y ∈ R, T y ≠ 0) (step : finrank F R ≤ finrank F S + 1) :
    S = R ⊓ ker T := by
  have hle : S ≤ R ⊓ ker T := le_inf sub vanish
  have hlt : R ⊓ ker T < R := by
    refine lt_of_le_of_ne inf_le_left fun heq => ?_
    obtain ⟨y, hyR, hyT⟩ := hit
    rw [← heq] at hyR
    exact hyT hyR.2
  have hfinlt : finrank F (R ⊓ LinearMap.ker T : Submodule F Y) < finrank F R :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hfineq : finrank F S = finrank F (R ⊓ LinearMap.ker T : Submodule F Y) := by
    have h1 := Submodule.finrank_mono hle
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hfineq

/-- **Certified linear masking section for NKSPLIT (`809` inactive rows / `1,618` inactive helpers)**:
derives a linear section `D : (Fin 270 → F) →ₗ[F] BalancedNK p` clearing all `600` joint
openings and all `1,618` inactive helper entries while realizing any shift on the `270`
positive mask coordinates, directly from `fourNK (blocksNK p)`, `spare_zero_nk p`,
`constant_unit_nk p`, and `characteristicNK`. -/
theorem sectionDNK (p : Points) (ok : fourNK (blocksNK p)) :
    ∃ D : (Fin 270 → F) →ₗ[F] BalancedNK p,
      (∀ u, openingsNK p (D u) = 0) ∧
      (∀ u, keepBalNK p (D u) = 0) ∧
      (maskBalNK p).comp D = LinearMap.id := by
  have two : (2 : F) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using characteristicNK 2 (by decide) (by decide)
  obtain ⟨z, hz, one⟩ := constant_unit_nk p
  have mem : ∀ x, (blocksNK p).selected x ∈ allDNK (blocksNK p) :=
    fun x => Submodule.mem_sup_right (mem_range_self _ x)
  have image : spareDNK (blocksNK p) = allDNK (blocksNK p) ⊓ LinearMap.ker terminal :=
    cancelNK (spareDNK (blocksNK p)) (allDNK (blocksNK p)) terminal le_sup_left
      ((spareDNK_sub (blocksNK p)).trans (spare_zero_nk p))
      ⟨_, mem z, one.trans_ne one_ne_zero⟩ ok.1.le
  let N : Submodule F (BalancedNK p) := LinearMap.ker (openingsNK p) ⊓ LinearMap.ker (keepBalNK p)
  let f : N →ₗ[F] (Fin 270 → F) := (maskBalNK p).comp N.subtype
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨v, hv⟩ := V2.ZK5.Honest.positive_onto two u
    let x := v - terminal ((blocksNK p).selected v) • z
    have hx : positive x = u := by simp [x, hz, hv]
    have ht : terminal ((blocksNK p).selected x) = 0 := by simp [x, one]
    have hs : (blocksNK p).selected x ∈ spareDNK (blocksNK p) := by
      rw [image]; exact ⟨mem x, ht⟩
    obtain ⟨y, hy⟩ := hs
    change (blocksNK p).spare y.val = (blocksNK p).selected x at hy
    have clear : (blocksNK p).random (-y.val, x) = 0 := by
      simp [BlocksNK.random, hy]
    let b : BalancedNK p := ⟨(-y.val, x), by
      change V2.ZK5.Concrete.balance ((blocksNK p).random (-y.val, x)) = 0
      rw [clear, map_zero]⟩
    have same : keepBalNK p b = 0 := by
      change helpersNK (-y.val) = 0
      rw [map_neg, show helpersNK y.val = 0 from y.property, neg_zero]
    exact ⟨⟨b, clear, same⟩, hx⟩
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (range_eq_top.mpr onto)
  exact ⟨N.subtype.comp s, fun u => (s u).property.1, fun u => (s u).property.2, hs⟩

/-- Decoder observing all `600` joint openings, all `1,618` inactive helper entries, and the
translated `270` positive mask coefficients. -/
abbrev DecoderNK (Y : Type) := (Fin 600 → F) → (Fin 1618 → F) → (Fin 270 → F) → PMF Y

/-- Induced observation distribution under uniform balanced NKSPLIT masking with witness shift `b`. -/
def observedNK {Y : Type} (p : Points) (f : DecoderNK Y) (b : Fin 270 → F) : PMF Y :=
  (V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun x =>
    f (openingsNK p x) (keepBalNK p x) (maskBalNK p x + b)

/-- **Balanced masking invariance for NKSPLIT (`809` inactive rows / `1,618` inactive helpers)**:
whenever `fourNK (blocksNK p)` holds, shifting the positive mask offset from `b` to `c`
leaves the joint distribution of `(openings, inactiveHelpers, maskedPositive)` identically
unchanged. -/
theorem translate_nk {Y : Type} (p : Points) (ok : fourNK (blocksNK p))
    (f : DecoderNK Y) (b c : Fin 270 → F) :
    observedNK p f b = observedNK p f c := by
  obtain ⟨D, clearOpenings, clearHelpers, unitMask⟩ := sectionDNK p ok
  let d : BalancedNK p := D (b - c)
  have hdelta : maskBalNK p d = b - c := LinearMap.congr_fun unitMask (b - c)
  let read := fun (a : Fin 270 → F) (x : BalancedNK p) =>
    f (openingsNK p x) (keepBalNK p x) (maskBalNK p x + a)
  have eq := V2.ZK5.reindex (Equiv.addRight d) (read b) (read c) (by
    intro x
    change read b x = read c (x + d)
    unfold read
    rw [map_add, map_add, map_add, hdelta, add_assoc, sub_add_cancel,
      clearOpenings _, clearHelpers _, add_zero, add_zero])
  simpa only [PMF.bind_map, Function.id_comp, observedNK, read] using
    congrArg (fun q : PMF (PMF Y) => q.bind _root_.id) eq

/-- Multi-step shift equivalence on fixed NKSPLIT points passing `fourNK (blocksNK p)`. -/
inductive ChangesNK {Y : Type} : PMF Y → PMF Y → Prop
  | same (q) : ChangesNK q q
  | step (p : Points) (ok : fourNK (blocksNK p)) (f : DecoderNK Y) (b c : Fin 270 → F) :
      ChangesNK (observedNK p f b) (observedNK p f c)
  | trans {q r s} : ChangesNK q r → ChangesNK r s → ChangesNK q s

/-- Every sequence of balanced NKSPLIT masking shifts preserves the output distribution identically. -/
theorem equal_nk {Y : Type} {q r : PMF Y} (h : ChangesNK q r) : q = r := by
  induction h with
  | same => rfl
  | step p ok f b c => exact translate_nk p ok f b c
  | trans _ _ a b => exact a.trans b

/-! ## 3. Tape-injection coupling and 8-attempt retry bound (`matchTapesNK`, `publishNK`, `tapes_close_nk`) -/

private theorem extendInjection_nk {A : Type} [Fintype A] (P : A → Prop) (f : A → A)
    (hinj : ∀ a b, P a → P b → f a = f b → a = b) :
    ∃ π : Equiv.Perm A, ∀ a, P a → π a = f a := by
  let S := Finset.univ.filter P
  let T := S.image f
  have hcard : S.card = T.card := by
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    exact hinj a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
  have hcompl : Fintype.card {a : A // a ∉ S} = Fintype.card {a : A // a ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe, hcard]
  obtain ⟨eRest⟩ := Fintype.card_eq.mp hcompl
  let g : A → A := fun a =>
    if h : a ∈ S then f a else (eRest ⟨a, h⟩).val
  have hginj : Function.Injective g := by
    intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact hinj a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have hmem : f a ∈ T := Finset.mem_image_of_mem f ha
      rw [hab] at hmem
      exact ((eRest ⟨b, hb⟩).property hmem).elim
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have hmem : f b ∈ T := Finset.mem_image_of_mem f hb
      rw [← hab] at hmem
      exact ((eRest ⟨a, ha⟩).property hmem).elim
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact congrArg Subtype.val (eRest.injective (Subtype.ext hab))
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), fun a ha => ?_⟩
  have hmem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
  simp [g, hmem]

private theorem yes_bind_uniform {A : Type} [Fintype A] [Nonempty A]
    (a : A → PMF Bool) :
    V2.ZK3.yes ((V2.ZK3.uniformOfFintype A).bind a) =
      ∑ i : A, ((V2.ZK3.uniformOfFintype A) i).toReal * V2.ZK3.yes (a i) := by
  rw [V2.ZK3.yes_bind]
  rfl

/-- Tape-injection coupling lemma in `V2.ZK3.Close`: if `move` injects good tapes (`¬ bad`)
and matches `a i = b (move i)` on every good tape, then `μ.bind a` and `μ.bind b` are
within `cost` in total variation distance. -/
theorem matchTapesNK {T Y : Type} [Fintype T] [Nonempty T]
    (a b : T → PMF Y) (move : T → T) (bad : T → Prop) (cost : ℝ)
    (inj : ∀ i j, ¬ bad i → ¬ bad j → move i = move j → i = j)
    (matchesOn : ∀ i, ¬ bad i → a i = b (move i))
    (rare : V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) bad ≤ cost) :
    V2.ZK3.Close ((V2.ZK3.uniformOfFintype T).bind a)
      ((V2.ZK3.uniformOfFintype T).bind b) cost := by
  obtain ⟨π, hπ⟩ := extendInjection_nk (fun i => ¬ bad i) move inj
  let μ := V2.ZK3.uniformOfFintype T
  intro k
  have hperm : μ.bind (fun i => (b (π i)).bind k) = μ.bind (fun i => (b i).bind k) := by
    ext v
    simp only [PMF.bind_apply, tsum_fintype]
    have hconst : ∀ i : T, μ i = μ (π i) := fun _ => rfl
    calc ∑ i : T, μ i * ((b (π i)).bind k) v
        = ∑ i : T, μ (π i) * ((b (π i)).bind k) v :=
          Finset.sum_congr rfl fun i _ => by rw [hconst i]
      _ = ∑ j : T, μ j * ((b j).bind k) v :=
          Equiv.sum_comp π (fun j => μ j * ((b j).bind k) v)
  rw [PMF.bind_bind, PMF.bind_bind, ← hperm, yes_bind_uniform, yes_bind_uniform,
    ← Finset.sum_sub_distrib]
  have hstep :
      |∑ i : T, ((μ i).toReal * V2.ZK3.yes ((a i).bind k) -
        (μ i).toReal * V2.ZK3.yes ((b (π i)).bind k))| ≤
      ∑ i : T, (μ i).toReal * (if bad i then 1 else 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    by_cases hb : bad i
    · simp only [hb, ↓reduceIte, mul_one]
      have h1 : 0 ≤ V2.ZK3.yes ((a i).bind k) := ENNReal.toReal_nonneg
      have h2 : V2.ZK3.yes ((a i).bind k) ≤ 1 := by
        unfold V2.ZK3.yes
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one ((a i).bind k) true)
      have h3 : 0 ≤ V2.ZK3.yes ((b (π i)).bind k) := ENNReal.toReal_nonneg
      have h4 : V2.ZK3.yes ((b (π i)).bind k) ≤ 1 := by
        unfold V2.ZK3.yes
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one ((b (π i)).bind k) true)
      have habs : |V2.ZK3.yes ((a i).bind k) - V2.ZK3.yes ((b (π i)).bind k)| ≤ 1 :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg habs
    · simp only [hb, ↓reduceIte, mul_zero]
      rw [hπ i hb, matchesOn i hb, sub_self, abs_zero, mul_zero]
  exact hstep.trans rare

/-- NKSPLIT rank-guard miss event on a trial pool draw (`V2.ZK5.StrictRank.check`). -/
abbrev PoolNK := V2.ZK5.Honest.Trial.Pool
abbrev EnumerationNK := Fin orderF ≃ F

def missNK (e : EnumerationNK) (i : PoolNK) : Prop :=
  V2.ZK5.StrictRank.check e V2.ZK5.Honest.Trial.Domain.node i ≠ .inr (some i)

def probPoolNK (E : PoolNK → Prop) : ℝ :=
  V2.ZK5.Honest.chance (V2.ZK5.uniformOfFintype PoolNK) E

theorem missNK_bound (e : EnumerationNK) :
    probPoolNK (missNK e) ≤ (V2.ZK3.Honest.Trial.Four.cost : ℝ) := by
  exact V2.ZK5.Pin3.failure e

/-- Eight-attempt publication trial decomposition for `drawsNK = 8,246` (`reads 8246 = 151,520,000`). -/
structure TrialsNK (T : Type) [Fintype T] [Nonempty T] (n r : ℕ)
    (e : EnumerationNK) (bad : T → Prop) where
  fixed : T → Prop
  reach : Fin n → ℕ → T → Prop
  pool : Fin n → Fin 8 → T → PoolNK
  hit : Fin n → Fin 8 → T → Prop
  cover : ∀ t, bad t → fixed t ∨ ∃ j i, hit j i t
  fixedCost : V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) fixed ≤
    (((n : ℝ) * V2.ZK3.Pin3.reads drawsNK) ^ 2 + 126 * n * r) / (radix : ℝ)
  fresh : ∀ j (i : Fin 8) (E : PoolNK → Prop),
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (fun t => reach j i.val t ∧ E (pool j i t)) =
      V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (reach j i.val) * probPoolNK E
  next : ∀ j (i : Fin 8) t, reach j (i.val + 1) t → reach j i.val t ∧ missNK e (pool j i t)
  localCost : ∀ j i, V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (hit j i) ≤
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (reach j i.val) * (491 * r / (radix : ℝ))

private theorem union_chance_nk {T J : Type} [Fintype T] [Fintype J]
    (p : PMF T) (E : J → T → Prop) :
    V2.ZK3.Honest.chance p (fun t => ∃ i, E i t) ≤ ∑ i, V2.ZK3.Honest.chance p (E i) := by
  unfold V2.ZK3.Honest.chance V2.ZK3.avg
  rw [Finset.sum_comm (s := Finset.univ (α := J))]
  apply Finset.sum_le_sum
  intro t _
  have nn (i : J) (_ : i ∈ Finset.univ) :
      0 ≤ (p t).toReal * (if E i t then 1 else 0) :=
    mul_nonneg ENNReal.toReal_nonneg (by split <;> simp)
  dsimp only
  split
  · next h =>
    obtain ⟨i, hi⟩ := h
    simpa only [ite_eq_left hi] using Finset.single_le_sum nn (Finset.mem_univ i)
  · rw [mul_zero]
    exact Finset.sum_nonneg nn

theorem reachesNK {T : Type} [Fintype T] [Nonempty T] {n r : ℕ}
    {e : EnumerationNK} {bad : T → Prop} (a : TrialsNK T n r e bad)
    (j : Fin n) (i : ℕ) (hi : i < 8) :
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (a.reach j i) ≤
      (V2.ZK3.Honest.Trial.Four.cost : ℝ) ^ i := by
  let c : ℝ := V2.ZK3.Honest.Trial.Four.cost
  have hc : 0 ≤ c := V2.ZK3.Campaign.Seeded.Online.Wire.Joint.four_cost_nonneg
  have hbound : probPoolNK (missNK e) ≤ c := missNK_bound e
  induction i with
  | zero =>
    rw [pow_zero, ← V2.ZK3.mass (V2.ZK3.uniformOfFintype T)]
    apply Finset.sum_le_sum
    intro t _
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (by dsimp only; split <;> simp)
  | succ i ih =>
    let k : Fin 8 := ⟨i, by omega⟩
    have lower : 0 ≤ V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (a.reach j i) := by
      apply Finset.sum_nonneg
      intro t _
      exact mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split <;> simp)
    rw [pow_succ]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hbound lower).trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) hc))
    rw [show V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (a.reach j i) * probPoolNK (missNK e) = _
      from (a.fresh j k (missNK e)).symm]
    apply Finset.sum_le_sum
    intro t _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split
    · next h => exact le_of_eq (ite_eq_left (a.next j k t h)).symm
    · split <;> simp

theorem publishNK {T : Type} [Fintype T] [Nonempty T] {n r : ℕ}
    {e : EnumerationNK} {bad : T → Prop} (a : TrialsNK T n r e bad) :
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) bad ≤ publicationNK n r := by
  have per (j : Fin n) :
      V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (fun t => ∃ i, a.hit j i t) ≤
        retryGeomNK * (491 * r / (radix : ℝ)) := by
    apply (union_chance_nk (V2.ZK3.uniformOfFintype T) (a.hit j)).trans
    unfold retryGeomNK
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (a.localCost j i).trans
      (mul_le_mul_of_nonneg_right (reachesNK a j i.val i.isLt) (by positivity))
  have both := (union_chance_nk (V2.ZK3.uniformOfFintype T) (fun j t => ∃ i, a.hit j i t)).trans
    (Finset.sum_le_sum fun j _ => per j)
  apply (V2.ZK3.Honest.subdivide (V2.ZK3.uniformOfFintype T) a.cover a.fixedCost both).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold publicationNK
  apply le_of_eq
  ring

/-- Tape-coupling witness for a single key in the NKSPLIT masking model:
every good tape matches the ideal simulator via a finite chain of balanced NKSPLIT
masking shifts (`ChangesNK`, discharged via `sectionDNK` → `translate_nk` → `equal_nk`). -/
structure KeyTapeMatchingNK (T Y : Type) [Fintype T] [Nonempty T] (n r : ℕ) (e : EnumerationNK) where
  real : T → PMF Y
  fresh : T → PMF Y
  sim : T → PMF Y
  samplerBad : T → Prop
  samplerCost : V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) samplerBad ≤ samplingNK n
  resample : T → T
  inject : ∀ i j, ¬ samplerBad i → ¬ samplerBad j → resample i = resample j → i = j
  same : ∀ i, ¬ samplerBad i → real i = fresh (resample i)
  seedHit : T → Prop
  publishHit : T → Prop
  pathHit : T → Prop
  seeds : V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) seedHit ≤ keysCostNK n r
  trials : TrialsNK T n r e publishHit
  paths : V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) pathHit ≤ treeCostNK n r
  swap : T → T
  injectSwap : ∀ i j, ¬ (seedHit i ∨ publishHit i ∨ pathHit i) →
    ¬ (seedHit j ∨ publishHit j ∨ pathHit j) → swap i = swap j → i = j
  shifts : ∀ i, ¬ (seedHit i ∨ publishHit i ∨ pathHit i) → ChangesNK (fresh i) (sim (swap i))

/-- **Proved per-key NKSPLIT privacy from balanced masking shifts (`tapes_close_nk`)**:
composes `matchTapesNK`, `publishNK`, `splitCostsNK`, and `equal_nk` (which applies
`sectionDNK` and `translate_nk`) to prove `V2.ZK3.Close (μ.bind M.real) (μ.bind M.sim) (D_NK n r)`. -/
theorem tapes_close_nk {T Y : Type} [Fintype T] [Nonempty T] {n r : ℕ} {e : EnumerationNK}
    (M : KeyTapeMatchingNK T Y n r e) :
    V2.ZK3.Close ((V2.ZK3.uniformOfFintype T).bind M.real)
      ((V2.ZK3.uniformOfFintype T).bind M.sim) (D_NK n r) := by
  have h1 : V2.ZK3.Close ((V2.ZK3.uniformOfFintype T).bind M.real)
      ((V2.ZK3.uniformOfFintype T).bind M.fresh) (samplingNK n) :=
    matchTapesNK M.real M.fresh M.resample M.samplerBad (samplingNK n) M.inject M.same M.samplerCost
  have hbad : V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T)
      (fun i => M.seedHit i ∨ M.publishHit i ∨ M.pathHit i) ≤ D_NK n r - samplingNK n := by
    rw [← splitCostsNK n r]
    exact V2.ZK3.Honest.subdivide (V2.ZK3.uniformOfFintype T) (fun _ h => h) M.seeds
      (V2.ZK3.Honest.subdivide (V2.ZK3.uniformOfFintype T) (fun _ h => h)
        (publishNK M.trials) M.paths)
  have h2 : V2.ZK3.Close ((V2.ZK3.uniformOfFintype T).bind M.fresh)
      ((V2.ZK3.uniformOfFintype T).bind M.sim) (D_NK n r - samplingNK n) :=
    matchTapesNK M.fresh M.sim M.swap (fun i => M.seedHit i ∨ M.publishHit i ∨ M.pathHit i)
      (D_NK n r - samplingNK n) M.injectSwap (fun i hi => equal_nk (M.shifts i hi)) hbad
  exact (h1.trans h2).mono (by linarith)

#print axioms nksplit_draws_lt_b3
#print axioms splitCostsNK
#print axioms D_NK_le_b3
#print axioms D_NK_mono
#print axioms campaign_privacy_nk
#print axioms privacy_single_nk
#print axioms privacy_bits_nk
#print axioms fresh_acceptance_nk
#print axioms joint_of_fourNK
#print axioms sectionDNK
#print axioms translate_nk
#print axioms equal_nk
#print axioms matchTapesNK
#print axioms publishNK
#print axioms tapes_close_nk
end V2Model.NK.Privacy
