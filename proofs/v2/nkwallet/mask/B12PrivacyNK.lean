import nkwallet.mask.B12P14MeasureNK
import nkwallet.mask.HeaderTransportNK

/-!
# Top-Level NK Masking Privacy, `KeyTapeMatchingFourNK`, and PIN-8 Header Transport (`B12PrivacyNK`)

Assembles the full LANE `mask` deliverable for the `V2-PIN-8` / `NKSPLIT` split-nullifier-key
layout (`215` active rows, `809` inactive rows, `1,618` inactive helper entries, `2,362` spare
columns, `139` copy links, `drawsNK = 8,246`, `151,520,000` internal calls, transcript domain
tag `"v2-f5h-a2t-gaff-b21-q21-nk1"`):

1. **`KeyTapeMatchingFourNK` and `tapes_close_fourNK`**:
   pure-NK tape-matching contract replacing B3's `TrialsNK` (`V2.ZK5.StrictRank.check`) with
   `GuardSZ.TrialsFourNK` (`check12NK`, `fourNK`, `ColumnsNK.passes`, `GuardSZ.failure12NK`),
   proving `V2.ZK3.Close (μ.bind M.real) (μ.bind M.sim) (D_NK n r)` from `matchTapesNK`,
   `publishFourNK`, `splitCostsNK`, and `equal_nk` (`sectionDNK` → `translate_nk`).
2. **Concrete constructors `keyTapeMatchingFourNK_of_frontier` and `keyTapeMatchingFourNK_direct`**:
   build `KeyTapeMatchingFourNK (CoinsForNK n r) V n r e` directly from `trialsFourNK`,
   `prob_pathHitNK`, `swapCoinsNK`, `swapCoinsNK_inj`, and `ChangesNK` shifts.
3. **Campaign & owner privacy bounds**:
   - `campaignPrivacyNK`: `Close (μ.bind realExec) (interact12NK ...) (D_NK n r)` directly from
     `observableFrontierNK` and `goodIdealNK_compl_bound`.
   - `wallet_matching_privacy_nk`: per-key composition over `Keys h` adding `seedCollisionLossNK`
     (`2^-211`) to yield `Close expLaw simLaw (D_NK n r + seedCollisionLossNK)`.
   - `ownerPrivacyNK` & `ownerPrivacyWithSeedNK`: exact concrete bounds for `n ≤ 2^20`, `r ≤ 2^96`:
     `D_NK n r < 620901 / 10^45 < 2^-130` and `D_NK n r + seedCollisionLossNK < 2^(-3256 / 25) = 2^-130.24`.
4. **PIN-8 header transport (`pin8Header_privacy_nk`)**:
   transports any `Close` privacy statement across the involutive bijection `swapHeader8`
   (`"v2-f5h-a2t-gaff-b21-q21-nk1"` ↔ `"v2-f5h-a2t-gaff-b21-q21-fg5"`) with zero additional loss.
-/

noncomputable section
namespace V2.NKWallet.Mask.PrivacyNK

open PMF Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK5 V2.ZK5.Concrete
open V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.RealArithNK
open V2.NKWallet.Mask.AttemptedNK V2.NKWallet.Mask.CausalNK
open V2.NKWallet.Mask.MatchNK V2.NKWallet.Mask.InjectNK
open V2.NKWallet.Mask.FrontierNK V2.NKWallet.Mask.HybridNK
open V2.NKWallet.Mask.MeasureNK V2.NKWallet.Mask.HeaderTransport
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

/-! ## 1. Pure-NK `KeyTapeMatchingFourNK` and `tapes_close_fourNK` -/

/-- Pure-NK per-key tape-coupling witness driven by the certified `fourNK` rank guard
`check12NK` (`TrialsFourNK`, `GuardSZ.failure12NK`) and balanced masking shifts (`ChangesNK`,
discharged via `sectionDNK` → `translate_nk` → `equal_nk`). -/
structure KeyTapeMatchingFourNK (T Y : Type) [Fintype T] [Nonempty T] (n r : ℕ)
    (e : EnumerationNK) where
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
  trials : TrialsFourNK T n r e publishHit
  paths : V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) pathHit ≤ treeCostNK n r
  swap : T → T
  injectSwap : ∀ i j, ¬ (seedHit i ∨ publishHit i ∨ pathHit i) →
    ¬ (seedHit j ∨ publishHit j ∨ pathHit j) → swap i = swap j → i = j
  shifts : ∀ i, ¬ (seedHit i ∨ publishHit i ∨ pathHit i) → ChangesNK (fresh i) (sim (swap i))

/-- **Pure-NK per-key tape privacy (`tapes_close_fourNK`)**:
composes `matchTapesNK`, `publishFourNK` (certified for `fourNK`), `splitCostsNK`, and `equal_nk`
(`sectionDNK` → `translate_nk`) to prove `V2.ZK3.Close (μ.bind M.real) (μ.bind M.sim) (D_NK n r)`. -/
theorem tapes_close_fourNK {T Y : Type} [Fintype T] [Nonempty T] {n r : ℕ} {e : EnumerationNK}
    (M : KeyTapeMatchingFourNK T Y n r e) :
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
        (publishFourNK M.trials) M.paths)
  have h2 : V2.ZK3.Close ((V2.ZK3.uniformOfFintype T).bind M.fresh)
      ((V2.ZK3.uniformOfFintype T).bind M.sim) (D_NK n r - samplingNK n) :=
    matchTapesNK M.fresh M.sim M.swap (fun i => M.seedHit i ∨ M.publishHit i ∨ M.pathHit i)
      (D_NK n r - samplingNK n) M.injectSwap (fun i hi => equal_nk (M.shifts i hi)) hbad
  exact (h1.trans h2).mono (by linarith)

/-! ## 2. Concrete constructors over `CoinsForNK n r` from the NK frontier & measure stack -/

theorem goodIdealNK_of_not_hits {I V : Type} {n r : ℕ}
    (U : Finset Bytes) (e : EnumerationNK) (family : I → PublicPayment)
    (w8 : ∀ i, Witness8NK (statement (family i))) (t : Client I V n r)
    {y : CoinsForNK n r}
    (hnp : ¬ publishHitNK U e family w8 t y)
    (hnt : ¬ pathHitNK U e family w8 t y) :
    GoodIdealNK U e family w8 t y := by
  unfold publishHitNK at hnp
  unfold pathHitNK at hnt
  push Not at hnp hnt
  exact ⟨hnp.1, hnp.2.1, hnp.2.2, hnt.1, hnt.2.1, hnt.2.2.1, hnt.2.2.2.1, hnt.2.2.2.2⟩

/-- **Concrete `KeyTapeMatchingFourNK` constructor over `CoinsForNK n r`** supplying `publishHitNK`,
`pathHitNK`, `trialsFourNK` (`≤ publicationNK n r`), `prob_pathHitNK` (`≤ treeCostNK n r`),
`swapCoinsNK`, and `swapCoinsNK_inj` automatically from the LANE `mask` stack. -/
def keyTapeMatchingFourNK_of_frontier {I V : Type} {n r : ℕ}
    (U : Finset Bytes) (e : EnumerationNK) (family : I → PublicPayment)
    (w8 : ∀ i, Witness8NK (statement (family i))) (actOf : ∀ _ : I, ActiveFnNK)
    (hw8f : ∀ idx, (w8 idx).f = realFamilyNK e (statement (family idx)) (w8 idx).D (actOf idx))
    (t : Client I V n r)
    (lk : I → AllWords → Event → Option Bytes)
    (hc : LeafKeyContractNK U e family w8 t lk)
    (realSum : CoinsForNK n r → ExecSummaryNK I n r)
    (hcoupl : ∀ y, GoodIdealNK U e family w8 t y →
      realSum (swapCoinsNK U e family w8 t lk y) = idealSummaryNK U e (statement ∘ family) w8 t start y)
    (realOut freshOut simOut : CoinsForNK n r → PMF V)
    (samplerBad : CoinsForNK n r → Prop)
    (samplerCost : V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype (CoinsForNK n r)) samplerBad ≤ samplingNK n)
    (resample : CoinsForNK n r → CoinsForNK n r)
    (inject : ∀ i j, ¬ samplerBad i → ¬ samplerBad j → resample i = resample j → i = j)
    (same : ∀ i, ¬ samplerBad i → realOut i = freshOut (resample i))
    (seedHit : CoinsForNK n r → Prop)
    (seeds : V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype (CoinsForNK n r)) seedHit ≤ keysCostNK n r)
    (hshifts : ∀ y, GoodIdealNK U e family w8 t y →
      ChangesNK (freshOut y) (simOut (swapCoinsNK U e family w8 t lk y))) :
    KeyTapeMatchingFourNK (CoinsForNK n r) V n r e where
  real := realOut
  fresh := freshOut
  sim := simOut
  samplerBad := samplerBad
  samplerCost := samplerCost
  resample := resample
  inject := inject
  same := same
  seedHit := seedHit
  publishHit := publishHitNK U e family w8 t
  pathHit := pathHitNK U e family w8 t
  seeds := seeds
  trials := trialsFourNK U e family w8 actOf t hw8f
  paths := prob_pathHitNK U e family w8 actOf t hw8f
  swap := swapCoinsNK U e family w8 t lk
  injectSwap := fun y₁ y₂ h₁ h₂ heq => by
    push Not at h₁ h₂
    exact swapCoinsNK_inj U e family w8 t lk hc realSum hcoupl
      (goodIdealNK_of_not_hits U e family w8 t h₁.2.1 h₁.2.2)
      (goodIdealNK_of_not_hits U e family w8 t h₂.2.1 h₂.2.2) heq
  shifts := fun y hy => by
    push Not at hy
    exact hshifts y (goodIdealNK_of_not_hits U e family w8 t hy.2.1 hy.2.2)

/-- Direct `KeyTapeMatchingFourNK` instantiation on `CoinsForNK n r` with trivial sampler/seed bad
events (`samplerBad := False`, `seedHit := False`, `resample := id`), ready for any caller that
already reduced private seed derivation and sampler loss separately. -/
def keyTapeMatchingFourNK_direct {I V : Type} {n r : ℕ}
    (U : Finset Bytes) (e : EnumerationNK) (family : I → PublicPayment)
    (w8 : ∀ i, Witness8NK (statement (family i))) (actOf : ∀ _ : I, ActiveFnNK)
    (hw8f : ∀ idx, (w8 idx).f = realFamilyNK e (statement (family idx)) (w8 idx).D (actOf idx))
    (t : Client I V n r)
    (lk : I → AllWords → Event → Option Bytes)
    (hc : LeafKeyContractNK U e family w8 t lk)
    (realSum : CoinsForNK n r → ExecSummaryNK I n r)
    (hcoupl : ∀ y, GoodIdealNK U e family w8 t y →
      realSum (swapCoinsNK U e family w8 t lk y) = idealSummaryNK U e (statement ∘ family) w8 t start y)
    (freshOut simOut : CoinsForNK n r → PMF V)
    (hshifts : ∀ y, GoodIdealNK U e family w8 t y →
      ChangesNK (freshOut y) (simOut (swapCoinsNK U e family w8 t lk y))) :
    KeyTapeMatchingFourNK (CoinsForNK n r) V n r e :=
  keyTapeMatchingFourNK_of_frontier U e family w8 actOf hw8f t lk hc realSum hcoupl
    freshOut freshOut simOut
    (fun _ => False)
    (by
      rw [chance_uniform_eq]
      simp only [Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
      exact samplingNK_nonneg n)
    id (fun _ _ _ _ h => h) (fun _ _ => rfl)
    (fun _ => False)
    (by
      rw [chance_uniform_eq]
      simp only [Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
      exact keysCostNK_nonneg n r)
    hshifts

/-! ## 3. Campaign privacy (`campaignPrivacyNK`), per-key composition, and owner bounds -/

/-- **Main NK campaign privacy theorem (`campaignPrivacyNK`)**:
under the NK frontier coupling (`LeafKeyContractNK`, `realSum` agreement, and `ChangesNK` shifts
between `execIdeal8NK` and `realExec ∘ swapCoinsNK` on `GoodIdealNK`), the real execution over
`CoinsForNK n r` is within `D_NK n r` of the witness-independent NK simulator `interact12NK`. -/
theorem campaignPrivacyNK {I V : Type} {n r : ℕ}
    (U : Finset Bytes) (e : EnumerationNK) (family : I → PublicPayment)
    (w8 : ∀ i, Witness8NK (statement (family i))) (actOf : ∀ _ : I, ActiveFnNK)
    (hw8f : ∀ idx, (w8 idx).f = realFamilyNK e (statement (family idx)) (w8 idx).D (actOf idx))
    (t : Client I V n r)
    (lk : I → AllWords → Event → Option Bytes)
    (hc : LeafKeyContractNK U e family w8 t lk)
    (realSum : CoinsForNK n r → ExecSummaryNK I n r)
    (hcoupl : ∀ y, GoodIdealNK U e family w8 t y →
      realSum (swapCoinsNK U e family w8 t lk y) = idealSummaryNK U e (statement ∘ family) w8 t start y)
    (realExec : CoinsForNK n r → PMF V)
    (hshifts : ∀ y, GoodIdealNK U e family w8 t y →
      ChangesNK (execIdeal8NK U e (statement ∘ family) w8 t start y)
        (realExec (swapCoinsNK U e family w8 t lk y))) :
    V2.ZK3.Close ((V2.ZK3.uniformOfFintype (CoinsForNK n r)).bind realExec)
      (interact12NK U e (statement ∘ family) t start) (D_NK n r) := by
  have hfront := observableFrontierNK U e family w8 t lk realExec
    (fun y₁ y₂ hg₁ hg₂ heq => swapCoinsNK_inj U e family w8 t lk hc realSum hcoupl hg₁ hg₂ heq)
    hshifts
  have hbad := goodIdealNK_compl_bound U e family w8 actOf t hw8f
  have hsplit := splitCostsNK n r
  have hkeys := keysCostNK_nonneg n r
  exact hfront.2.mono (by linarith)

/-- **Per-key wallet composition theorem (`wallet_matching_privacy_nk`)**:
for any key space `K` and per-key pure-NK `KeyTapeMatchingFourNK` family `M`, if the real
experiment joint law `(key, out)` is within `seedCollisionLossNK` of the tape-level wallet
`(uniform K) >>= fun x => ((uniform T) >>= (M x).real).map (x, ·)`, then the experiment is
within `D_NK n r + seedCollisionLossNK` of the ideal simulator law. -/
theorem wallet_matching_privacy_nk {K T Y : Type} [Fintype K] [Nonempty K] [Fintype T] [Nonempty T]
    {n r : ℕ} {e : EnumerationNK}
    (expLaw : PMF (K × Y))
    (M : K → KeyTapeMatchingFourNK T Y n r e)
    (hseed : V2.ZK3.Close expLaw
      ((V2.ZK.uniformOfFintype K).bind fun x =>
        ((V2.ZK3.uniformOfFintype T).bind (M x).real).map fun o => (x, o))
      seedCollisionLossNK) :
    V2.ZK3.Close expLaw
      ((V2.ZK.uniformOfFintype K).bind fun x =>
        ((V2.ZK3.uniformOfFintype T).bind (M x).sim).map fun o => (x, o))
      (D_NK n r + seedCollisionLossNK) := by
  have htape : V2.ZK3.Close
      ((V2.ZK.uniformOfFintype K).bind fun x =>
        ((V2.ZK3.uniformOfFintype T).bind (M x).real).map fun o => (x, o))
      ((V2.ZK.uniformOfFintype K).bind fun x =>
        ((V2.ZK3.uniformOfFintype T).bind (M x).sim).map fun o => (x, o))
      (D_NK n r) := by
    refine V2.SimSound3.Close.bind_right (V2.ZK.uniformOfFintype K) _ _
      (D_NK n r) (D_NK_nonneg n r) fun x _ => ?_
    exact V2.SimSound3.Close.map (tapes_close_fourNK (M x)) (fun o => (x, o))
  exact (hseed.trans htape).mono (by linarith)

/-- **Owner campaign privacy ceiling (`ownerPrivacyNK`)**:
for any `n ≤ 2^20` payments and `r ≤ 2^96` external queries, `D_NK n r < 620901 / 10^45 < 2^-130`. -/
theorem ownerPrivacyNK {n r : ℕ} (hn : n ≤ 2 ^ 20) (hr : r ≤ 2 ^ 96) :
    D_NK n r < 620901 / 10 ^ 45 ∧ D_NK n r < 1 / (2 : ℝ) ^ 130 := by
  have hmono := D_NK_mono hn hr
  have hcamp := campaign_privacy_nk
  exact ⟨lt_of_le_of_lt hmono hcamp.1, lt_of_le_of_lt hmono hcamp.2⟩

/-- **Owner privacy with seed collision (`ownerPrivacyWithSeedNK`, `< 2^-130.24`)**:
for any `n ≤ 2^20` payments and `r ≤ 2^96` external queries,
`D_NK n r + seedCollisionLossNK < 2^(-3256 / 25) = 2^-130.24`. -/
theorem ownerPrivacyWithSeedNK {n r : ℕ} (hn : n ≤ 2 ^ 20) (hr : r ≤ 2 ^ 96) :
    D_NK n r + seedCollisionLossNK < (2 : ℝ) ^ (-(3256 : ℝ) / 25) := by
  have hlt := (ownerPrivacyNK hn hr).1
  have hbits := privacy_bits_nk
  unfold privacyLimitWithSeedNK privacyLimitNK at hbits
  linarith

/-! ## 4. Zero-loss PIN-8 header transport (`"v2-f5h-a2t-gaff-b21-q21-nk1"`) -/

/-- **PIN-8 header transport (`pin8Header_privacy_nk`)**:
any eager-oracle real/ideal campaign pair running under the V2-PIN-8 transcript header
`"v2-f5h-a2t-gaff-b21-q21-nk1"` that equals a `swapTable8`-relabelled V2-PIN-7-header pair
inherits the exact NK `D_NK n r` privacy bound with zero additional error. -/
theorem pin8Header_privacy_nk {U : Finset Bytes} (hU : HeaderClosed U) {n r : ℕ} {Y : Type}
    (real8 sim8 real7 sim7 : Deferred.Table U × (Fin n → V2.Sound.RO.Digest) → PMF Y)
    (hreal : ∀ t s, real8 (t, s) = real7 (swapTable8 hU t, s))
    (hsim : ∀ t s, sim8 (t, s) = sim7 (swapTable8 hU t, s))
    (hclose : V2.ZK3.Close
      ((V2.ZK3.uniformOfFintype (Deferred.Table U)).bind fun t =>
        (V2.ZK3.uniformOfFintype (Fin n → V2.Sound.RO.Digest)).bind fun s => real7 (t, s))
      ((V2.ZK3.uniformOfFintype (Deferred.Table U)).bind fun t =>
        (V2.ZK3.uniformOfFintype (Fin n → V2.Sound.RO.Digest)).bind fun s => sim7 (t, s))
      (D_NK n r)) :
    V2.ZK3.Close
      ((V2.ZK3.uniformOfFintype (Deferred.Table U)).bind fun t =>
        (V2.ZK3.uniformOfFintype (Fin n → V2.Sound.RO.Digest)).bind fun s => real8 (t, s))
      ((V2.ZK3.uniformOfFintype (Deferred.Table U)).bind fun t =>
        (V2.ZK3.uniformOfFintype (Fin n → V2.Sound.RO.Digest)).bind fun s => sim8 (t, s))
      (D_NK n r) :=
  close_swapTable8 hU real8 sim8 real7 sim7 (D_NK n r) hreal hsim hclose

#print axioms tapes_close_fourNK
#print axioms keyTapeMatchingFourNK_of_frontier
#print axioms keyTapeMatchingFourNK_direct
#print axioms campaignPrivacyNK
#print axioms wallet_matching_privacy_nk
#print axioms ownerPrivacyNK
#print axioms ownerPrivacyWithSeedNK
#print axioms pin8Header_privacy_nk

end V2.NKWallet.Mask.PrivacyNK
