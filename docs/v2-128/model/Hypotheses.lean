import Bound
import Priv.P14.Owner
import Aborts
import model.NoDuplicateNotes

/-!
# Unified Hypothesis Classification, Free-Cell & PIN-3 Privacy Bounds, and Derived PIN-3 Ledger

Provides the cleanly separated hypothesis bundles for `V2Model.secure`:
1. `Setting`: benign campaign dimensions, adaptive attacker `Plan`, public schedule `d`,
   general same-nullifier redirect predicate, honest witnesses on `v2Geometry`, pool deposit
   rules (`AS2D` v2 valid positions `lane < 8 ∧ pairIdx < 2^20`, derived deposit salts,
   non-empty sentinels), proved prior settled PIN-3 spends, and pool-accepted campaign
   spend indices with distinct nullifiers (pool B1 marker uniqueness). No `ledgerPin3Valid`,
   no work-meter assumptions, and no dead `prefixBudget` appear in `Setting`.
2. `RunningModellingPremises` / `SourceModellingPremises` (and `ModellingPremises` kept
   intact for `V2Model.secure_pin2`): `WalletKeysIndependentUniform keyLaw`, `CSPRNGUniform`
   from `multirho`, `ProverRefine2.rustActOf` real masking (`IsRealMasked`), and
   `V2.MultiRho.RefinesUntilFailure` for conditional implementation privacy.
3. `WorkAccounting`: external classical reduction-cost accounting (`ownerAccounted`,
   `nfAccounted`, `saltAccounted`), separated explicitly from `Setting`.
4. `Pin2ToPin3RelationBridge`: ONE explicit named open obligation bridging witnesses
   extracted by PIN-2 `V2.Campaign.batchOK` (`Valid (Payment.relation s v2Geometry) y`)
   to the PIN-3 AIR spend relation (`Pin3AirRelation` and `ProfileSpendRelation (pin3Profile ...)`),
   from which `derivedLedgerOfTape_pin3_valid` **derives** `LedgerValid (pin3Profile ...)`.
5. `CryptoAssumptions`: named standard cryptographic assumptions (`OwnerNfPre`,
   `GeneralNullifierCR`, and the repaired `FaerieSaltCR` enforcing `ValidDepositPos`).

Also proves:
* `not_valid_depositSalt_wraparound` and `valid_depositSalt_distinct_M31` (ruling out all
  mod-`p` wraparound collisions in `FaerieSaltCR v2FaerieSaltSpec`);
* `faerieSaltCR_refuted_unbounded` (non-circularity of `FaerieSaltCR v2FaerieSaltSpec` by
  pigeonhole);
* `pin3PrivacyBound` (`freeCells = 8246`, `pin3RetryGeom`, matching `docs/v2-128/lean436/Pin3/`
  and `PIN3-RANK.md`) and `pin3PrivacyBound_le_pin2`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model

open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound V2.Cost2 V2.Cost2.Security
open V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.Forest
open V2.ZK.Campaign.Seeded V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire V2.ZK.Campaign.Seeded.Online.Wire.Joint
open V2.ZK.Campaign.Seeded.Online.Wire.Attempted
open V2.ProverRefine2 V2.MultiRho
open V2.Funds.BoundedCollision V2.Funds.UtxoConservation24
open PMF
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-! ## 1. Free-Cell-Parameterised Privacy Bound (PIN-2 and PIN-3 Certified Ranks) -/

/-- Number of private internal SHA-256 calls per payment across 8 attempts as a function of
the relation-free base-column cell count `freeCells`.
At PIN-2 (`freeCells = 8250`), this equals `151,520,064 = internal`.
At PIN-3 (`freeCells = 8246`, `Pin3/Campaign.lean`), this equals `151,520,000`. -/
def internalOfFree (freeCells : ℕ) : ℕ :=
  151388064 + 16 * freeCells

theorem internalOfFree_pin2 : internalOfFree 8250 = internal := by
  decide

theorem internalOfFree_pin3 : internalOfFree 8246 = 151520000 := by
  decide

/-- Single-payment sampling tail loss across 8 attempts as a function of `freeCells`
(`Priv/P6/Attempts.lean`, `Priv/P11/Numerics.lean`, `Pin3/Campaign.lean`):
`21345 + freeCells` base-field two-block `TRACE-NOISE` draws per attempt. -/
def samplingLossOfFree (freeCells : ℕ) : ℝ :=
  8 * (3 / (2 : ℝ) ^ 256 + ((21345 + freeCells : ℕ) : ℝ) / (2 : ℝ) ^ 496) +
  24576 * (381116250383543610507298442165971595567872 / (2 : ℝ) ^ 256) ^ 2

theorem samplingLossOfFree_pin2 : samplingLossOfFree 8250 = Strict.loss := by
  rw [Strict.floorValue]
  unfold samplingLossOfFree
  norm_num

/-- PIN-2 retry geometric sum `∑_{i=0}^7 (Trial.Four.cost)^i` from `Priv/P14/Measure.lean`. -/
def pin2RetryGeom : ℝ :=
  ∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val

/-- PIN-3 retry geometric sum `∑_{i=0}^7 (Trial.Four.cost)^i`.
In `docs/v2-128/lean436/Pin3/Ranks.lean` (`V2.ZK.Pin3.traceAtNodes`, `helperAtNodes`,
`dAtNodes`, `surviving`, `failure`), the four PIN-3 kernel determinant certificates
(`119 × 220`, `254 × 813`, `91 × 91`, `319 × 744`) establish the exact same four-minor
degree bound `(119 + 209 + 91 + 319) * 255 = 188,190` and single-attempt failure bound
`Trial.Four.cost < 897,443 / 10^7`, yielding the exact same 8-attempt geometric sum. -/
def pin3RetryGeom : ℝ :=
  ∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val

/-- Campaign privacy bound parameterised by the relation-free cell count `freeCells` and
the 8-attempt rank-guard retry geometric sum `g`. -/
def privacyBoundOfFree (freeCells : ℕ) (g : ℝ) (n q k p : ℕ) : ℝ :=
  let intr := internalOfFree freeCells
  let r : ℕ := q + 1369 * k + 2 ^ 28 * p
  (n : ℝ) * (Secret.cost intr 200 (Strict.limit n q k p) radix + samplingLossOfFree freeCells) +
  ((n * intr : ℝ) ^ 2) / (radix : ℝ) +
  126 * (n : ℝ) * (r : ℝ) / (radix : ℝ) +
  491 * g * (n : ℝ) * (r : ℝ) / (radix : ℝ) +
  (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 / ((radix : ℝ) ^ 2) +
  2 * (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 / ((radix : ℝ) ^ 2) +
  (n : ℝ) * 24 * ((N - 1 : ℕ) : ℝ) * (r : ℝ) / ((radix : ℝ) ^ 2) +
  (n : ℝ) * 24 * (N : ℝ) * (r : ℝ) * ((n * intr : ℕ) : ℝ) / ((radix : ℝ) ^ 2) +
  (r : ℝ) ^ 2 * (n : ℝ) * 24 * (N : ℝ) / ((radix : ℝ) ^ 2)

/-- Exact PIN-3 campaign privacy formula (`8,246` free cells, `151,520,000` internal hashes,
certified `pin3RetryGeom`), matching `V2.ZK.Pin3.privacyBoundOfFree 8246` in
`docs/v2-128/lean436/Pin3/generated/Pin3/Campaign.lean`. -/
def pin3PrivacyBound (n q k p : ℕ) : ℝ :=
  privacyBoundOfFree 8246 pin3RetryGeom n q k p

theorem privacyBoundOfFree_pin2_eq (n q k p : ℕ) :
    privacyBoundOfFree 8250 pin2RetryGeom n q k p = Joint.campaignBound n q k p := by
  unfold privacyBoundOfFree pin2RetryGeom Joint.campaignBound Joint.badBound
  rw [internalOfFree_pin2, samplingLossOfFree_pin2]
  dsimp only
  ring

theorem privacyBoundOfFree_pin3_le_pin2 {g : ℝ} (n q k p : ℕ) :
    privacyBoundOfFree 8246 g n q k p ≤ privacyBoundOfFree 8250 g n q k p := by
  unfold privacyBoundOfFree
  dsimp only
  have hint : (internalOfFree 8246 : ℝ) ≤ (internalOfFree 8250 : ℝ) := by
    unfold internalOfFree; norm_num
  have hloss : samplingLossOfFree 8246 ≤ samplingLossOfFree 8250 := by
    unfold samplingLossOfFree
    have hnum : ((21345 + 8246 : ℕ) : ℝ) ≤ ((21345 + 8250 : ℕ) : ℝ) := by norm_num
    have hdiv := div_le_div_of_nonneg_right hnum (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 496)
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv) (by norm_num)) le_rfl
  have hsec : Secret.cost (internalOfFree 8246) 200 (Strict.limit n q k p) radix ≤
      Secret.cost (internalOfFree 8250) 200 (Strict.limit n q k p) radix := by
    unfold Secret.cost
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.add_le_add_right
      (Nat.mul_le_mul (show internalOfFree 8246 ≤ internalOfFree 8250 by decide)
        (show internalOfFree 8246 ≤ internalOfFree 8250 by decide)) _
  have hterm1 : (n : ℝ) * (Secret.cost (internalOfFree 8246) 200 (Strict.limit n q k p) radix +
        samplingLossOfFree 8246) ≤
      (n : ℝ) * (Secret.cost (internalOfFree 8250) 200 (Strict.limit n q k p) radix +
        samplingLossOfFree 8250) :=
    mul_le_mul_of_nonneg_left (add_le_add hsec hloss) (Nat.cast_nonneg _)
  have hterm2 : ((n * internalOfFree 8246 : ℝ) ^ 2) / (radix : ℝ) ≤
      ((n * internalOfFree 8250 : ℝ) ^ 2) / (radix : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg _)) 2
  have hterm8 : (n : ℝ) * 24 * (N : ℝ) * ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) *
        ((n * internalOfFree 8246 : ℕ) : ℝ) / ((radix : ℝ) ^ 2) ≤
      (n : ℝ) * 24 * (N : ℝ) * ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) *
        ((n * internalOfFree 8250 : ℕ) : ℝ) / ((radix : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast Nat.mul_le_mul_left n (show internalOfFree 8246 ≤ internalOfFree 8250 by decide)
  linarith

theorem pin3PrivacyBound_le_pin2 (n q k p : ℕ) :
    pin3PrivacyBound n q k p ≤ privacyBoundOfFree 8250 pin2RetryGeom n q k p :=
  privacyBoundOfFree_pin3_le_pin2 n q k p

/-! ## 2. Named Standard Cryptographic Assumptions (with Deposit-Position Bounds) -/

/-- Explicit candidate pair for two-input Poseidon2-24 nullifier collision resistance. -/
structure NullifierPair where
  x₁ : Input20
  x₂ : Input20

def NullifierPair.valid (p : NullifierPair) : Prop :=
  p.x₁ ≠ p.x₂ ∧ nf p.x₁ = nf p.x₂

/-- Explicit candidate collision witness for Faerie Gold derived-salt collision resistance. -/
inductive SaltCollisionPair where
  | changeSalt (x₁ x₂ : Input20)
  | recipientSalt (x₁ x₂ : Input20)
  | changeRecipient (x₁ x₂ : Input20)
  | depositSalt (l₁ i₁ l₂ i₂ : ℕ)
  | depositOutput (l i : ℕ) (x : Input20) (isRecipient : Bool)

/-- Validity of a `SaltCollisionPair`, enforcing `ValidDepositPos` (`lane < 8 ∧ pairIdx < 2^20`,
matching `FAERIE-V2.md` §2.3 `is_valid_deposit_position_24`) on both `.depositSalt` and
`.depositOutput` so mod-`p` wraparound pairs are excluded. -/
def SaltCollisionPair.valid (spec : FaerieSaltSpec) : SaltCollisionPair → Prop
  | .changeSalt x₁ x₂ =>
      x₁ ≠ x₂ ∧ spec.changeSalt (keyPart x₁) (saltPart x₁) = spec.changeSalt (keyPart x₂) (saltPart x₂)
  | .recipientSalt x₁ x₂ =>
      x₁ ≠ x₂ ∧ spec.recipientSalt (keyPart x₁) (saltPart x₁) = spec.recipientSalt (keyPart x₂) (saltPart x₂)
  | .changeRecipient x₁ x₂ =>
      x₁ ≠ x₂ ∧ spec.changeSalt (keyPart x₁) (saltPart x₁) = spec.recipientSalt (keyPart x₂) (saltPart x₂)
  | .depositSalt l₁ i₁ l₂ i₂ =>
      ValidDepositPos l₁ i₁ ∧ ValidDepositPos l₂ i₂ ∧
      (l₁, i₁) ≠ (l₂, i₂) ∧ spec.depositSalt l₁ i₁ = spec.depositSalt l₂ i₂
  | .depositOutput l i x isRec =>
      ValidDepositPos l i ∧
      spec.depositSalt l i =
        if isRec then spec.recipientSalt (keyPart x) (saltPart x)
        else spec.changeSalt (keyPart x) (saltPart x)

/-- Direct refutation of the referee's wraparound probe `(0, 0)` vs `(2^31 - 1, 0)`:
because `ValidDepositPos` requires `lane < 8`, `2^31 - 1` is not a valid deposit lane. -/
theorem not_valid_depositSalt_wraparound :
    ¬ SaltCollisionPair.valid v2FaerieSaltSpec (.depositSalt 0 0 (2 ^ 31 - 1) 0) := by
  intro h
  have hlt : 2 ^ 31 - 1 < 8 := h.2.1.1
  omega

/-- Every valid `.depositSalt` collision pair has genuinely distinct `M × M` sponge inputs
modulo `p = 2^31 - 1`, ruling out all mod-`p` wraparound collisions. -/
theorem valid_depositSalt_distinct_M31 {l₁ i₁ l₂ i₂ : ℕ}
    (h : SaltCollisionPair.valid v2FaerieSaltSpec (.depositSalt l₁ i₁ l₂ i₂)) :
    ((l₁ : M), (i₁ : M)) ≠ ((l₂ : M), (i₂ : M)) := by
  intro heq
  rcases Prod.mk.inj heq with ⟨hL, hI⟩
  exact h.2.2.1 (validDepositPos_cast_injective h.1 h.2.1 hL hI)

/-- Generic work meter for any classical randomized algorithm over sample space `Ω`
returning an `Option Ans`. -/
abbrev WorkMeter (Ω Ans : Type) :=
  PMF Ω → (Ω → Option Ans) → (Ω → ℕ) → Prop

def withinWork {Ω Ans : Type} (meter : WorkMeter Ω Ans) (μ : PMF Ω)
    (a : Ω → Option Ans) (t : ℕ) : Prop :=
  ∃ cost, meter μ a cost ∧ ∀ ω, cost ω ≤ t

/-- Named standard cryptographic assumption: two-input collision resistance of the fixed
Plonky3 0.6.1 Mersenne31 width-24 Poseidon2 nullifier sponge (`V2.Redirect.nf`, domain
`0x41530002`, length `20`, `R_F = 8`, `R_P = 22`, `r = 14`, `c = 10`). -/
def GeneralNullifierCR {Ω : Type} (meter : WorkMeter Ω NullifierPair) : Prop :=
  ∀ μ a t, withinWork meter μ a t →
    mass μ (fun ω => ∃ pr, a ω = some pr ∧ pr.valid) ≤ (crBound t : ℝ)

/-- Ideal-permutation upper bound for `FaerieSaltCR` on width-24 Plonky3 Poseidon2:
`(9 * C(t, 2) + 2 * t) * p^14 / (p^24 - t)` for `t < p^10`, else `1`. -/
def saltCRBound (t : ℕ) : ℚ :=
  if (t : ℚ) < pM ^ 10 then
    min 1 ((9 * (t.choose 2 : ℚ) + 2 * (t : ℚ)) * (pM ^ 14 / (pM ^ 24 - t)))
  else 1

theorem saltCRBound_nonneg (t : ℕ) : (0 : ℚ) ≤ saltCRBound t := by
  unfold saltCRBound
  split_ifs with hc
  · have h4 : (0 : ℚ) ≤ pM ^ 24 - t := by
      have : (pM : ℚ) ^ 10 ≤ (pM : ℚ) ^ 24 :=
        pow_le_pow_right₀ (by norm_num [pM]) (by decide)
      linarith
    exact le_min zero_le_one (by positivity)
  · norm_num

/-- Named standard cryptographic assumption: collision resistance across the Faerie Gold
derived-salt primitives (`spec.changeSalt`, `spec.recipientSalt`, `spec.depositSalt` on
valid deposit positions `lane < 8 ∧ pairIdx < 2^20`) built on Plonky3 0.6.1 width-24
Poseidon2 (`R_F = 8`, `R_P = 22`, `r = 14`, `c = 10`). -/
def FaerieSaltCR (spec : FaerieSaltSpec) {Ω : Type} (meter : WorkMeter Ω SaltCollisionPair) : Prop :=
  ∀ μ a t, withinWork meter μ a t →
    mass μ (fun ω => ∃ pr, a ω = some pr ∧ pr.valid spec) ≤ (saltCRBound t : ℝ)

private theorem exists_fin20_collision {α : Type} [Fintype α] (h : 1 < Fintype.card α)
    (f : (Fin 20 → α) → (Fin 10 → α)) :
    ∃ x₁ x₂, x₁ ≠ x₂ ∧ f x₁ = f x₂ := by
  apply Fintype.exists_ne_map_eq_of_card_lt f
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_lt_pow_right h (by decide)

/-- Non-circularity of `FaerieSaltCR spec` (for any `spec : FaerieSaltSpec`, in particular
`v2FaerieSaltSpec`): by pigeonhole (`p^10 < p^20`), `spec.changeSalt` admits a genuine
unequal-input collision, so `FaerieSaltCR spec` is false for the unbounded meter
`fun _ _ _ => True` (even at `t = 0`), confirming it is a genuine computational assumption
rather than a tautology. -/
theorem faerieSaltCR_refuted_unbounded (spec : FaerieSaltSpec) :
    ¬ FaerieSaltCR spec (Ω := Unit) (fun _ _ _ => True) := by
  have hM : 1 < Fintype.card M :=
    Fintype.one_lt_card_iff.mpr ⟨(0 : M), (1 : M), zero_ne_one⟩
  obtain ⟨x₁, x₂, hne, heq⟩ :=
    exists_fin20_collision hM (fun x : Fin 20 → M => spec.changeSalt (keyPart x) (saltPart x))
  intro hcr
  let a : Unit → Option SaltCollisionPair := fun _ => some (.changeSalt x₁ x₂)
  have hmet : withinWork (fun _ _ _ => True) (PMF.pure ()) a 0 :=
    ⟨fun _ => 0, trivial, fun _ => le_rfl⟩
  have hle := hcr (PMF.pure ()) a 0 hmet
  have h1 : mass (PMF.pure ()) (fun ω => ∃ pr, a ω = some pr ∧ pr.valid spec) = 1 := by
    unfold V2.Campaign.mass V2.ZK.yes
    rw [PMF.map, PMF.pure_bind]
    have hsat : ∃ pr, a () = some pr ∧ pr.valid spec := ⟨.changeSalt x₁ x₂, rfl, hne, heq⟩
    simp [hsat]
  have h0 : (saltCRBound 0 : ℝ) = 0 := by
    have hppos : (0 : ℚ) < pM ^ 10 := pow_pos (by unfold pM; norm_num) 10
    have hq : saltCRBound 0 = 0 := by
      unfold saltCRBound
      rw [ite_eq_left (by simpa using hppos)]
      simp
    exact_mod_cast hq
  linarith

/-! ## 3. Pool Rules, Witness Extraction, and Derived PIN-3 Campaign Ledger -/

/-- Pool `AS2D` v2 deposit-list invariant (`FAERIE-V2.md` §5.2): every deposit satisfies
`ProfileDepositValid (pin3Profile modelPoseidon24Ops spec)` (`0 < value`, `lane < 8`,
`pairIdx < 2^20`, derived deposit salt, `cm[9] ≠ 0`), and distinct deposits occupy distinct
`(lane, pairIdx)` positions. -/
structure PoolDepositsValid (spec : FaerieSaltSpec) (deps : List DepositNote) : Prop where
  valid : ∀ i (hi : i < deps.length),
    ProfileDepositValid (pin3Profile modelPoseidon24Ops spec) (deps[i]'hi)
  distinctPos : ∀ i j (hi : i < deps.length) (hj : j < deps.length),
    i ≠ j → ((deps[i]'hi).lane, (deps[i]'hi).pairIdx) ≠ ((deps[j]'hj).lane, (deps[j]'hj).pairIdx)

/-- Validity of prior settled PIN-3 spends (proved concretely for any non-empty initial
pool state, empty when the campaign starts from a fresh pool). -/
structure PriorSpendsValid (spec : FaerieSaltSpec) (spends : List SpendEntry) : Prop where
  valid : ∀ i (hi : i < spends.length),
    ProfileSpendRelation (pin3Profile modelPoseidon24Ops spec) (spends[i]'hi).pub (spends[i]'hi).wit
  distinctNf : ∀ i j (hi : i < spends.length) (hj : j < spends.length),
    i ≠ j → (spends[i]'hi).pub.nullifier ≠ (spends[j]'hj).pub.nullifier

/-- Deterministic witness extraction for submitted offer `i : Fin k` on simulator tape `sw`:
* If `submit v i` is fresh (`fresh family v a`), runs the `Cost3` byte extractor
  `runBatch (sim ... sw).tr_pure_final (submit v)` and returns slot `i`.
* If `submit v i` replays an honest payment `j ∈ v.2`, recovers the honest witness
  `(w x j).2.1.val`. -/
def extractedWitnessOfTape {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (w : ∀ x, HonestData (build (publish d x)).family)
    (x : Keys h) (sw : Tape n Q) (i : Fin k) : Option (Witness M) :=
  let b := build (publish d x)
  let v := seen b.family b.client sw
  let a := b.submit v i
  if fresh b.family v a then
    (runBatch (sim b.family b.client sw).tr_pure_final (b.submit v)).val i
  else
    match v.2.find? fun j =>
        decide (publicBytes a.pay a.env = publicBytes (b.family j).data (b.family j).envelope) with
    | some j => some (w x j).2.1.val
    | none => none

/-- On every `batchOK` simulator tape, `extractedWitnessOfTape` succeeds for every accepted
offer `i : Fin k` and returns a concrete `Witness M` satisfying PIN-2 `Payment.relation`. -/
theorem extractedWitnessOfTape_valid {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (w : ∀ x, HonestData (build (publish d x)).family)
    (geom : ∀ x j, (w x j).1 = v2Geometry)
    (x : Keys h) (sw : Tape n Q) (i : Fin k)
    (hok : batchOK (build (publish d x)).family (build (publish d x)).client k sw)
    (hacc : accepts Q (seen (build (publish d x)).family (build (publish d x)).client sw).1
      ((build (publish d x)).submit
        (seen (build (publish d x)).family (build (publish d x)).client sw) i)) :
    ∃ y, extractedWitnessOfTape d build w x sw i = some y ∧
      Valid (Payment.relation ((build (publish d x)).submit
        (seen (build (publish d x)).family (build (publish d x)).client sw) i).pay.toStatement
        v2Geometry) y := by
  let b := build (publish d x)
  let v := seen b.family b.client sw
  let a := b.submit v i
  unfold extractedWitnessOfTape
  dsimp only
  by_cases hfr : fresh b.family v a
  · rw [ite_eq_left hfr]
    have hbatch := hok 1 (by have := i.isLt; omega) (fun _ => a) (fun _ => ⟨hfr, hacc⟩)
    obtain ⟨_, y, hgot, hval, _⟩ := hbatch.1 0
    have heq : (runBatch (sim b.family b.client sw).tr_pure_final (b.submit v)).val i = some y := by
      rw [runBatch, V2.Cost.CostM.bind_val, V2.Cost.CostM.tabM_val] at hgot ⊢
      exact hgot
    exact ⟨y, heq, hval⟩
  · rw [ite_eq_right hfr]
    let pred : I → Bool := fun j =>
      decide (publicBytes a.pay a.env = publicBytes (b.family j).data (b.family j).envelope)
    have hex : ∃ j ∈ v.2, pred j = true := by
      by_contra hno
      apply hfr
      intro j hj heq
      exact hno ⟨j, hj, decide_eq_true heq⟩
    have hfind : ∃ j, v.2.find? pred = some j := by
      cases hf : v.2.find? pred with
      | some j => exact ⟨j, rfl⟩
      | none =>
        obtain ⟨j, hj, hpt⟩ := hex
        exact absurd hpt (List.find?_eq_none.mp hf j hj)
    obtain ⟨j, hj⟩ := hfind
    refine ⟨(w x j).2.1.val, ?_, ?_⟩
    · change (match v.2.find? pred with | some j => some (w x j).2.1.val | none => none) = _
      rw [hj]
    · have hp : pred j = true := List.find?_some hj
      have hjeq : publicBytes a.pay a.env = publicBytes (b.family j).data (b.family j).envelope :=
        of_decide_eq_true hp
      have hv := (Payment.validated a.pay _).mp hacc.1
      have hnorm := normStmt_eq_of_publicBytes_eq (v₁ := a.env) (v₂ := (b.family j).envelope)
        hv.1 (b.family j).valid hjeq
      have her : Payment.relation a.pay.toStatement v2Geometry =
          Payment.relation (b.family j).data.toStatement v2Geometry :=
        (relation_normStmt _ _).symm.trans
          ((congrArg (fun s => Payment.relation s v2Geometry) hnorm).trans (relation_normStmt _ _))
      rw [her]
      have hval : Valid (Payment.relation (b.family j).data.toStatement (w x j).1) (w x j).2.1.val :=
        (w x j).2.1.property
      exact (congrArg (fun D => Valid (Payment.relation (b.family j).data.toStatement D) (w x j).2.1.val)
        (geom x j)).mp hval

/-- **ONE Explicit Named Open Obligation (`Pin2ToPin3RelationBridge`)**:
Because `campaign/Batch.lean`'s `batchOK` extracts witnesses for the PIN-2 133-link AIR
(`Payment.relation`), upgrading extracted spend witnesses to the PIN-3 139-link Faerie Gold
AIR (`Pin3AirRelation` from `FAERIE-V2.md` §§2–3) and mapping them to `SpendEntry` values
satisfying `ProfileSpendRelation (pin3Profile modelPoseidon24Ops spec)` is isolated here as
ONE explicit open obligation (not disguised inside `Setting`). -/
structure Pin2ToPin3RelationBridge {I V : Type} {h m n Q k : ℕ}
    (schedule : Schedule h m)
    (build : Public h m → Plan I V n Q k)
    (w : ∀ x, HonestData (build (publish schedule x)).family)
    (acceptedSpends : Keys h → View I → List (Fin k))
    (spec : FaerieSaltSpec) where
  /-- Deterministic extraction of a `SpendEntry` from an offer and its extracted `Witness M`. -/
  extractEntry : Offer → Witness M → SpendEntry
  entry_nullifier : ∀ a y, (extractEntry a y).pub.nullifier = a.pay.nullifier
  entry_change : ∀ a y, (extractEntry a y).pub.changeCommitment = a.pay.change
  entry_recipient : ∀ a y, a.pay.transfer = true →
    (extractEntry a y).pub.recipientCommitment = some a.pay.recipient
  /-- Open PIN-2 → PIN-3 AIR gap: on every `batchOK` simulator tape, for every pool-accepted
  campaign spend `i ∈ acceptedSpends x v`, the witness `y` extracted by `runBatch` or honest
  replay satisfies `Pin3AirRelation` (`FAERIE-V2.md` §§2–3) and produces a PIN-3 valid `SpendEntry`. -/
  extracted_pin3_valid : ∀ x sw i y,
    batchOK (build (publish schedule x)).family (build (publish schedule x)).client k sw →
    i ∈ acceptedSpends x (seen (build (publish schedule x)).family (build (publish schedule x)).client sw) →
    extractedWitnessOfTape schedule build w x sw i = some y →
    let b := build (publish schedule x)
    let v := seen b.family b.client sw
    let a := b.submit v i
    Pin3AirRelation a.pay.toStatement v2Geometry y ∧
    ProfileSpendRelation (pin3Profile modelPoseidon24Ops spec)
      (extractEntry a y).pub (extractEntry a y).wit

/-- Attacker's optional duplicate-note claim on view `v`: two distinct created notes in the
campaign ledger together with spending keys `sk₁, sk₂` claimed to produce equal nullifiers. -/
abbrev DupClaim := Option (CreatedNote × Digest24 × CreatedNote × Digest24)

/-- Category 1 — **Setting**: genuinely benign campaign parameters only (no `ledgerPin3Valid`,
no work meters, no dead `prefixBudget`). -/
structure Setting {I V : Type} {h m n Q k : ℕ}
    (schedule : Schedule h m)
    (build : Public h m → Plan I V n Q k)
    (spec : FaerieSaltSpec) where
  /-- Any same-nullifier redirect predicate (covering all 7 statement/envelope redirect classes). -/
  redirectTarget : Keys h → I → Offer → Prop
  redirectTarget_same_nullifier :
    ∀ x j a, redirectTarget x j a →
      a.pay.nullifier = ((build (publish schedule x)).family j).data.nullifier
  /-- Honest witnesses for all `I`-indexed payments on `v2Geometry`, linked to `schedule`. -/
  honestData : ∀ x, HonestData (build (publish schedule x)).family
  honestGeom : ∀ x j, (honestData x j).1 = v2Geometry
  honestLink : ∀ x j, ∃ l, opening (honestData x j).2.1.val = input schedule x l
  /-- Pool `AS2D` v2 deposits settled in the campaign (valid positions `< 8 × 2^20`, derived
  deposit salts, non-empty sentinels, distinct positions). -/
  poolDeposits : Keys h → View I → List DepositNote
  poolDepositsValid : ∀ x v, PoolDepositsValid spec (poolDeposits x v)
  /-- Optional prior settled PIN-3 spends (empty for a fresh pool; concretely proved in `NonVacuity`). -/
  priorSpends : Keys h → View I → List SpendEntry
  priorSpendsValid : ∀ x v, PriorSpendsValid spec (priorSpends x v)
  /-- Indices of campaign submissions accepted by the pool's `ASQ2` handler (each passes
  verification and carries a pairwise distinct nullifier disjoint from `priorSpends`,
  enforced by the pool's B1 nullifier marker account). -/
  acceptedSpends : Keys h → View I → List (Fin k)
  acceptedSpendsValid : ∀ x v, ∀ i ∈ acceptedSpends x v,
    accepts Q v.1 ((build (publish schedule x)).submit v i)
  acceptedSpendsDistinctNf : ∀ x v, ∀ a b
    (ha : a < (acceptedSpends x v).length) (hb : b < (acceptedSpends x v).length),
    a ≠ b →
    ((build (publish schedule x)).submit v ((acceptedSpends x v)[a]'ha)).pay.nullifier ≠
      ((build (publish schedule x)).submit v ((acceptedSpends x v)[b]'hb)).pay.nullifier
  acceptedSpendsDisjointPrior : ∀ x v, ∀ e ∈ priorSpends x v, ∀ i ∈ acceptedSpends x v,
    e.pub.nullifier ≠ ((build (publish schedule x)).submit v i).pay.nullifier
  /-- Attacker's optional duplicate-note claim (depends only on public view `v`). -/
  dupClaim : View I → DupClaim

/-- Campaign spend entries **derived** directly from `priorSpends` and the extracted witnesses
of `acceptedSpends` on simulator tape `sw` (via `runBatch` / honest replay and `B.extractEntry`). -/
def derivedSpendsOfTape {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k} {spec : FaerieSaltSpec}
    (S : Setting schedule build spec)
    (B : Pin2ToPin3RelationBridge schedule build S.honestData S.acceptedSpends spec)
    (x : Keys h) (sw : Tape n Q) : List SpendEntry :=
  let b := build (publish schedule x)
  let v := seen b.family b.client sw
  S.priorSpends x v ++
  (S.acceptedSpends x v).filterMap fun i =>
    match extractedWitnessOfTape schedule build S.honestData x sw i with
    | some y => some (B.extractEntry (b.submit v i) y)
    | none => none

/-- Campaign ledger **derived** directly from pool deposits, prior proved spends, and the
extracted witnesses of all accepted campaign spends on tape `sw`. -/
def derivedLedgerOfTape {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k} {spec : FaerieSaltSpec}
    (S : Setting schedule build spec)
    (B : Pin2ToPin3RelationBridge schedule build S.honestData S.acceptedSpends spec)
    (x : Keys h) (sw : Tape n Q) : CampaignLedger :=
  let b := build (publish schedule x)
  let v := seen b.family b.client sw
  ⟨S.poolDeposits x v, derivedSpendsOfTape S B x sw⟩

private theorem filterMap_of_all_some {α β : Type*} (xs : List α) (f : α → Option β)
    (g : α → β) (hall : ∀ a ∈ xs, f a = some (g a)) :
    xs.filterMap f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons, List.map_cons, hall a List.mem_cons_self]
    exact congrArg (g a :: ·) (ih fun b hb => hall b (List.mem_cons_of_mem a hb))

/-- **DERIVED PIN-3 Ledger Validity (`derivedLedgerOfTape_pin3_valid`)**:
On every `batchOK` simulator tape `sw`, `derivedLedgerOfTape S B x sw` satisfies
`LedgerValid (pin3Profile modelPoseidon24Ops spec)` — derived from `S.poolDepositsValid`,
`S.priorSpendsValid`, `S.acceptedSpendsValid`, `S.acceptedSpendsDistinctNf`,
`S.acceptedSpendsDisjointPrior`, `extractedWitnessOfTape_valid`, and `B`. -/
theorem derivedLedgerOfTape_pin3_valid {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k} {spec : FaerieSaltSpec}
    (S : Setting schedule build spec)
    (B : Pin2ToPin3RelationBridge schedule build S.honestData S.acceptedSpends spec)
    (x : Keys h) (sw : Tape n Q)
    (hok : batchOK (build (publish schedule x)).family (build (publish schedule x)).client k sw) :
    LedgerValid (pin3Profile modelPoseidon24Ops spec) (derivedLedgerOfTape S B x sw) := by
  let b := build (publish schedule x)
  let v := seen b.family b.client sw
  have hall : ∀ i ∈ S.acceptedSpends x v,
      ∃ y, extractedWitnessOfTape schedule build S.honestData x sw i = some y := fun i hi => by
    obtain ⟨y, hy, _⟩ := extractedWitnessOfTape_valid schedule build S.honestData S.honestGeom
      x sw i hok (S.acceptedSpendsValid x v i hi)
    exact ⟨y, hy⟩
  let g : Fin k → SpendEntry := fun i =>
    match extractedWitnessOfTape schedule build S.honestData x sw i with
    | some y => B.extractEntry (b.submit v i) y
    | none =>
      -- unreachable for `i ∈ S.acceptedSpends x v`
      B.extractEntry (b.submit v i) (fun _ _ => 0)
  have hmap :
      ((S.acceptedSpends x v).filterMap fun i =>
        match extractedWitnessOfTape schedule build S.honestData x sw i with
        | some y => some (B.extractEntry (b.submit v i) y)
        | none => none) = (S.acceptedSpends x v).map g := by
    apply filterMap_of_all_some
    intro i hi
    obtain ⟨y, hy⟩ := hall i hi
    simp [g, hy]
  have hgValid : ∀ i ∈ S.acceptedSpends x v,
      ProfileSpendRelation (pin3Profile modelPoseidon24Ops spec) (g i).pub (g i).wit := by
    intro i hi
    obtain ⟨y, hy⟩ := hall i hi
    have hpin3 := (B.extracted_pin3_valid x sw i y hok hi hy).2
    simpa [g, hy] using hpin3
  have hgNf : ∀ i ∈ S.acceptedSpends x v, (g i).pub.nullifier = (b.submit v i).pay.nullifier := by
    intro i hi
    obtain ⟨y, hy⟩ := hall i hi
    simp only [g, hy]
    exact B.entry_nullifier (b.submit v i) y
  refine
    { depositsValid := (S.poolDepositsValid x v).valid
      depositsDistinctPos := (S.poolDepositsValid x v).distinctPos
      spendsValid := ?_
      spendsDistinctNullifiers := ?_ }
  · intro idx hidx
    change ProfileSpendRelation (pin3Profile modelPoseidon24Ops spec)
      ((S.priorSpends x v ++ _)[idx]'hidx).pub ((S.priorSpends x v ++ _)[idx]'hidx).wit
    have hspEq : derivedSpendsOfTape S B x sw = S.priorSpends x v ++ (S.acceptedSpends x v).map g := by
      unfold derivedSpendsOfTape; dsimp only; rw [hmap]
    by_cases hlt : idx < (S.priorSpends x v).length
    · have hidx' : idx < (S.priorSpends x v ++ (S.acceptedSpends x v).map g).length := by
        rwa [← hspEq]
      have hget : (derivedSpendsOfTape S B x sw)[idx]'hidx = (S.priorSpends x v)[idx]'hlt := by
        have h1 : (derivedSpendsOfTape S B x sw)[idx]'hidx =
            (S.priorSpends x v ++ (S.acceptedSpends x v).map g)[idx]'hidx' := by simp [hspEq]
        rw [h1, List.getElem_append_left hlt]
      change ProfileSpendRelation (pin3Profile modelPoseidon24Ops spec)
        ((derivedSpendsOfTape S B x sw)[idx]'hidx).pub ((derivedSpendsOfTape S B x sw)[idx]'hidx).wit
      rw [hget]
      exact (S.priorSpendsValid x v).valid idx hlt
    · have hidx' : idx < (S.priorSpends x v ++ (S.acceptedSpends x v).map g).length := by
        rwa [← hspEq]
      have hge : (S.priorSpends x v).length ≤ idx := Nat.le_of_not_lt hlt
      have hsub : idx - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hidx'; omega
      have hget : (derivedSpendsOfTape S B x sw)[idx]'hidx =
          g ((S.acceptedSpends x v)[idx - (S.priorSpends x v).length]'hsub) := by
        have : (derivedSpendsOfTape S B x sw)[idx]'hidx =
            (S.priorSpends x v ++ (S.acceptedSpends x v).map g)[idx]'hidx' := by
          simp [hspEq]
        rw [this, List.getElem_append_right hge, List.getElem_map]
      change ProfileSpendRelation (pin3Profile modelPoseidon24Ops spec)
        ((derivedSpendsOfTape S B x sw)[idx]'hidx).pub ((derivedSpendsOfTape S B x sw)[idx]'hidx).wit
      rw [hget]
      exact hgValid _ (List.getElem_mem hsub)
  · intro i₁ i₂ hi₁ hi₂ hne
    have hspEq : derivedSpendsOfTape S B x sw = S.priorSpends x v ++ (S.acceptedSpends x v).map g := by
      unfold derivedSpendsOfTape; dsimp only; rw [hmap]
    have hi₁' : i₁ < (S.priorSpends x v ++ (S.acceptedSpends x v).map g).length := by rwa [← hspEq]
    have hi₂' : i₂ < (S.priorSpends x v ++ (S.acceptedSpends x v).map g).length := by rwa [← hspEq]
    change ((derivedSpendsOfTape S B x sw)[i₁]'hi₁).pub.nullifier ≠
      ((derivedSpendsOfTape S B x sw)[i₂]'hi₂).pub.nullifier
    have heq1 : (derivedSpendsOfTape S B x sw)[i₁]'hi₁ =
        (S.priorSpends x v ++ (S.acceptedSpends x v).map g)[i₁]'hi₁' := by simp [hspEq]
    have heq2 : (derivedSpendsOfTape S B x sw)[i₂]'hi₂ =
        (S.priorSpends x v ++ (S.acceptedSpends x v).map g)[i₂]'hi₂' := by simp [hspEq]
    rw [heq1, heq2]
    by_cases h1 : i₁ < (S.priorSpends x v).length <;> by_cases h2 : i₂ < (S.priorSpends x v).length
    · rw [List.getElem_append_left h1, List.getElem_append_left h2]
      exact (S.priorSpendsValid x v).distinctNf i₁ i₂ h1 h2 hne
    · have hge2 : (S.priorSpends x v).length ≤ i₂ := Nat.le_of_not_lt h2
      have hsub2 : i₂ - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hi₂'; omega
      rw [List.getElem_append_left h1, List.getElem_append_right hge2, List.getElem_map]
      rw [hgNf _ (List.getElem_mem hsub2)]
      exact S.acceptedSpendsDisjointPrior x v _ (List.getElem_mem h1) _ (List.getElem_mem hsub2)
    · have hge1 : (S.priorSpends x v).length ≤ i₁ := Nat.le_of_not_lt h1
      have hsub1 : i₁ - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hi₁'; omega
      rw [List.getElem_append_right hge1, List.getElem_map, List.getElem_append_left h2]
      rw [hgNf _ (List.getElem_mem hsub1)]
      exact Ne.symm (S.acceptedSpendsDisjointPrior x v _ (List.getElem_mem h2) _ (List.getElem_mem hsub1))
    · have hge1 : (S.priorSpends x v).length ≤ i₁ := Nat.le_of_not_lt h1
      have hge2 : (S.priorSpends x v).length ≤ i₂ := Nat.le_of_not_lt h2
      have hsub1 : i₁ - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hi₁'; omega
      have hsub2 : i₂ - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hi₂'; omega
      rw [List.getElem_append_right hge1, List.getElem_map,
          List.getElem_append_right hge2, List.getElem_map]
      rw [hgNf _ (List.getElem_mem hsub1), hgNf _ (List.getElem_mem hsub2)]
      exact S.acceptedSpendsDistinctNf x v _ _ hsub1 hsub2 (by omega)

/-! ## 4. Constructive CR Reductions from Redirect Clashes and Duplicate-Note Claims -/

/-- Game-based duplicate-note attack event: the attacker exhibits two created spendable
notes in `L` with distinct creation origins that share a nullifier. -/
def dupNoteHit (ops : HashOps24) (L : CampaignLedger) (claim : DupClaim) : Prop :=
  ∃ n₁ sk₁ n₂ sk₂,
    claim = some (n₁, sk₁, n₂, sk₂) ∧
    n₁ ∈ createdNotes ops L ∧
    n₂ ∈ createdNotes ops L ∧
    n₁.origin ≠ n₂.origin ∧
    SpendableBy ops n₁ sk₁ ∧
    SpendableBy ops n₂ sk₂ ∧
    ops.nullifierHash sk₁ n₁.salt = ops.nullifierHash sk₂ n₂.salt

/-- Constructive nullifier collision finder combining redirect clashes (`clash`) and
duplicate-note nullifier collisions (`dupNoteHit`) into a single `Option NullifierPair`
algorithm over `(Keys h × Tape n Q)`. -/
def nfReduction {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (dupClaim : View I → DupClaim) : Keys h × Tape n Q → Option NullifierPair
  | (x, sw) =>
    let b := build (publish d x)
    let ans := algorithm build (publish d x) sw
    let fromRedirect : Option NullifierPair :=
      (List.finRange k).findSome? fun i =>
        match ans i with
        | some y =>
          (List.finRange m).findSome? fun j =>
            if y ≠ input d x j ∧ nf y = nf (input d x j) then some ⟨y, input d x j⟩ else none
        | none => none
    match fromRedirect with
    | some pr => some pr
    | none =>
      match dupClaim (seen b.family b.client sw) with
      | some (n₁, sk₁, n₂, sk₂) =>
        let x₁ := joinInput sk₁ n₁.salt
        let x₂ := joinInput sk₂ n₂.salt
        if x₁ ≠ x₂ ∧ nf x₁ = nf x₂ then some ⟨x₁, x₂⟩ else none
      | none => none

/-- Constructive salt collision finder extracting an explicit `SaltCollisionPair` from
`dupClaim` and `L` whenever two distinct PIN-3 created notes share the same salt. -/
def extractSaltCollisionFromOrigins (L : CampaignLedger) (o₁ o₂ : NoteOrigin) :
    Option SaltCollisionPair :=
  match o₁, o₂ with
  | .deposit i₁ _ _, .deposit i₂ _ _ =>
    match L.deposits[i₁]?, L.deposits[i₂]? with
    | some d₁, some d₂ => some (.depositSalt d₁.lane d₁.pairIdx d₂.lane d₂.pairIdx)
    | _, _ => none
  | .deposit i₁ _ _, .transferRecipient i₂ =>
    match L.deposits[i₁]?, L.spends[i₂]? with
    | some d₁, some e₂ => some (.depositOutput d₁.lane d₁.pairIdx (joinInput e₂.wit.sk e₂.wit.salt) true)
    | _, _ => none
  | .deposit i₁ _ _, .spendChange i₂ =>
    match L.deposits[i₁]?, L.spends[i₂]? with
    | some d₁, some e₂ => some (.depositOutput d₁.lane d₁.pairIdx (joinInput e₂.wit.sk e₂.wit.salt) false)
    | _, _ => none
  | .transferRecipient i₁, .deposit i₂ _ _ =>
    match L.spends[i₁]?, L.deposits[i₂]? with
    | some e₁, some d₂ => some (.depositOutput d₂.lane d₂.pairIdx (joinInput e₁.wit.sk e₁.wit.salt) true)
    | _, _ => none
  | .transferRecipient i₁, .transferRecipient i₂ =>
    match L.spends[i₁]?, L.spends[i₂]? with
    | some e₁, some e₂ =>
      some (.recipientSalt (joinInput e₁.wit.sk e₁.wit.salt) (joinInput e₂.wit.sk e₂.wit.salt))
    | _, _ => none
  | .transferRecipient i₁, .spendChange i₂ =>
    match L.spends[i₁]?, L.spends[i₂]? with
    | some e₁, some e₂ =>
      some (.changeRecipient (joinInput e₂.wit.sk e₂.wit.salt) (joinInput e₁.wit.sk e₁.wit.salt))
    | _, _ => none
  | .spendChange i₁, .deposit i₂ _ _ =>
    match L.spends[i₁]?, L.deposits[i₂]? with
    | some e₁, some d₂ => some (.depositOutput d₂.lane d₂.pairIdx (joinInput e₁.wit.sk e₁.wit.salt) false)
    | _, _ => none
  | .spendChange i₁, .transferRecipient i₂ =>
    match L.spends[i₁]?, L.spends[i₂]? with
    | some e₁, some e₂ =>
      some (.changeRecipient (joinInput e₁.wit.sk e₁.wit.salt) (joinInput e₂.wit.sk e₂.wit.salt))
    | _, _ => none
  | .spendChange i₁, .spendChange i₂ =>
    match L.spends[i₁]?, L.spends[i₂]? with
    | some e₁, some e₂ =>
      some (.changeSalt (joinInput e₁.wit.sk e₁.wit.salt) (joinInput e₂.wit.sk e₂.wit.salt))
    | _, _ => none

/-- Constructive Faerie Gold derived-salt collision finder over `(Keys h × Tape n Q)`,
reading extracted spend witnesses from `ledgerOfTape x sw` (derived from `runBatch`). -/
def saltReduction {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (ledgerOfTape : Keys h → Tape n Q → CampaignLedger)
    (dupClaim : View I → DupClaim) : Keys h × Tape n Q → Option SaltCollisionPair
  | (x, sw) =>
    let b := build (publish d x)
    let v := seen b.family b.client sw
    match dupClaim v with
    | some (n₁, _, n₂, _) => extractSaltCollisionFromOrigins (ledgerOfTape x sw) n₁.origin n₂.origin
    | none => none

private theorem findSome?_isSome_iff {α β : Type*} {xs : List α} {f : α → Option β} :
    (∃ b, xs.findSome? f = some b) ↔ ∃ a ∈ xs, ∃ b, f a = some b := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.findSome?_cons, List.mem_cons]
    cases hfa : f a with
    | none =>
      simp only [ih]
      constructor
      · rintro ⟨x, hx, b, hfx⟩; exact ⟨x, Or.inr hx, b, hfx⟩
      · rintro ⟨x, rfl | hx, b, hfx⟩
        · simp [hfa] at hfx
        · exact ⟨x, hx, b, hfx⟩
    | some b =>
      constructor
      · intro _; exact ⟨a, Or.inl rfl, b, hfa⟩
      · intro _; exact ⟨b, rfl⟩

private theorem findSome?_sound {α β : Type*} {xs : List α} {f : α → Option β} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.findSome?_cons] at h
    cases hfa : f a with
    | none =>
      rw [hfa] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
    | some b' =>
      rw [hfa] at h
      cases h
      exact ⟨a, List.mem_cons_self, hfa⟩

theorem nfReduction_of_clash {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (dupClaim : View I → DupClaim) (x : Keys h) (sw : Tape n Q)
    (hcl : clash d x (algorithm build (publish d x) sw)) :
    ∃ pr, nfReduction d build dupClaim (x, sw) = some pr ∧ pr.valid := by
  obtain ⟨i, y, hiy, j, hne, heq⟩ := hcl
  unfold nfReduction
  dsimp only
  set f : Fin k → Option NullifierPair := fun i' =>
    match algorithm build (publish d x) sw i' with
    | some y' =>
      (List.finRange m).findSome? fun j' =>
        if y' ≠ input d x j' ∧ nf y' = nf (input d x j') then some ⟨y', input d x j'⟩ else none
    | none => none
  have hinner : ∃ pr, f i = some pr := by
    simp only [f, hiy]
    rw [findSome?_isSome_iff]
    exact ⟨j, List.mem_finRange j, ⟨y, input d x j⟩, by simp [hne, heq]⟩
  have houter : ∃ pr, (List.finRange k).findSome? f = some pr := by
    rw [findSome?_isSome_iff]
    exact ⟨i, List.mem_finRange i, hinner⟩
  obtain ⟨pr, hpr⟩ := houter
  refine ⟨pr, by simp [hpr], ?_⟩
  obtain ⟨i', _, hfi'⟩ := findSome?_sound hpr
  simp only [f] at hfi'
  cases hai' : algorithm build (publish d x) sw i' with
  | none => rw [hai'] at hfi'; cases hfi'
  | some y' =>
    rw [hai'] at hfi'
    obtain ⟨j', _, hgj'⟩ := findSome?_sound hfi'
    split_ifs at hgj' with hcond
    · cases hgj'; exact hcond

/-- Soundness of `nfReduction` + `saltReduction` on `dupNoteHit`: on any PIN-3 valid ledger
`ledgerOfTape x sw`, if the attacker exhibits a duplicate-nullifier pair (`dupNoteHit`),
then either `nfReduction` returns a valid `NullifierPair` or `saltReduction` returns a valid
`SaltCollisionPair` (satisfying `ValidDepositPos` on every deposit branch). -/
theorem dupHit_gives_reduction {I V : Type} {h m n Q k : ℕ}
    (spec : FaerieSaltSpec)
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (ledgerOfTape : Keys h → Tape n Q → CampaignLedger)
    (dupClaim : View I → DupClaim) (x : Keys h) (sw : Tape n Q)
    (hL : LedgerValid (pin3Profile modelPoseidon24Ops spec) (ledgerOfTape x sw))
    (hhit : dupNoteHit modelPoseidon24Ops (ledgerOfTape x sw)
      (dupClaim (seen (build (publish d x)).family (build (publish d x)).client sw))) :
    (∃ pr, nfReduction d build dupClaim (x, sw) = some pr ∧ pr.valid) ∨
    (∃ pr, saltReduction d build ledgerOfTape dupClaim (x, sw) = some pr ∧ pr.valid spec) := by
  let b := build (publish d x)
  let v := seen b.family b.client sw
  let L := ledgerOfTape x sw
  obtain ⟨n₁, sk₁, n₂, sk₂, hcl, hn₁, hn₂, horig, _, _, hnf⟩ := hhit
  by_cases hinp : joinInput sk₁ n₁.salt = joinInput sk₂ n₂.salt
  · right
    have hsaltEq : n₁.salt = n₂.salt := (joinInput_injective hinp).2
    have hsrc : ∀ n ∈ createdNotes modelPoseidon24Ops L,
        (∃ (i : ℕ) (hi : i < L.deposits.length),
          n.origin = .deposit i (L.deposits[i]'hi).lane (L.deposits[i]'hi).pairIdx ∧
          n.salt = (L.deposits[i]'hi).salt) ∨
        (∃ (i : ℕ) (hi : i < L.spends.length),
          (L.spends[i]'hi).pub.kind = .privateTransfer ∧
          n.origin = .transferRecipient i ∧
          n.salt = (L.spends[i]'hi).wit.recipientSalt) ∨
        (∃ (i : ℕ) (hi : i < L.spends.length),
          n.origin = .spendChange i ∧
          n.salt = (L.spends[i]'hi).wit.changeSalt) := by
      intro n hn
      unfold createdNotes at hn
      rcases List.mem_append.mp hn with hdep | hsp
      · rcases List.mem_map.mp hdep with ⟨⟨dep, i⟩, hmem, rfl⟩
        rw [List.mem_iff_getElem] at hmem
        rcases hmem with ⟨j, hj, heq⟩
        simp only [List.length_zipIdx] at hj
        simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact Or.inl ⟨j, hj, rfl, rfl⟩
      · rcases List.mem_flatMap.mp hsp with ⟨⟨e, i⟩, hmem, hn'⟩
        rw [List.mem_iff_getElem] at hmem
        rcases hmem with ⟨j, hj, heq⟩
        simp only [List.length_zipIdx] at hj
        simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        cases hk : (L.spends[j]'hj).pub.kind with
        | privateTransfer =>
          simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hn'
          rcases hn' with rfl | rfl
          · exact Or.inr (Or.inl ⟨j, hj, hk, rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩)
        | withdrawal =>
          simp only [hk, List.mem_singleton] at hn'
          subst hn'
          exact Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩)
    have hspNe : ∀ {i j : ℕ} (hi : i < L.spends.length) (hj : j < L.spends.length),
        i ≠ j →
        joinInput (L.spends[i]'hi).wit.sk (L.spends[i]'hi).wit.salt ≠
          joinInput (L.spends[j]'hj).wit.sk (L.spends[j]'hj).wit.salt := by
      intro i j hi hj hne hjeq
      obtain ⟨hsk, hsa⟩ := joinInput_injective hjeq
      have h1 := (hL.spendsValid i hi).1.nullifierEq
      have h2 := (hL.spendsValid j hj).1.nullifierEq
      exact hL.spendsDistinctNullifiers i j hi hj hne (by rw [h1, h2, hsk, hsa])
    have hsr : saltReduction d build ledgerOfTape dupClaim (x, sw) =
        extractSaltCollisionFromOrigins L n₁.origin n₂.origin := by
      unfold saltReduction; dsimp only
      change (match dupClaim v with | some (a, _, c, _) => _ | none => _) = _
      rw [hcl]
    rw [hsr]
    rcases hsrc n₁ hn₁ with ⟨i₁, hi₁, ho₁, hs₁⟩ | ⟨i₁, hi₁, hk₁, ho₁, hs₁⟩ | ⟨i₁, hi₁, ho₁, hs₁⟩ <;>
    rcases hsrc n₂ hn₂ with ⟨i₂, hi₂, ho₂, hs₂⟩ | ⟨i₂, hi₂, hk₂, ho₂, hs₂⟩ | ⟨i₂, hi₂, ho₂, hs₂⟩
    · -- deposit vs deposit
      have hneIdx : i₁ ≠ i₂ := fun h => by subst h; exact horig (ho₁.trans ho₂.symm)
      have hnePos := hL.depositsDistinctPos i₁ i₂ hi₁ hi₂ hneIdx
      have hv₁ := (hL.depositsValid i₁ hi₁).2.1
      have hv₂ := (hL.depositsValid i₂ hi₂).2.1
      have hd₁ := (hL.depositsValid i₁ hi₁).2.2.1
      have hd₂ := (hL.depositsValid i₂ hi₂).2.2.1
      refine ⟨.depositSalt (L.deposits[i₁]'hi₁).lane (L.deposits[i₁]'hi₁).pairIdx
        (L.deposits[i₂]'hi₂).lane (L.deposits[i₂]'hi₂).pairIdx, ?_, hv₁, hv₂, hnePos,
        by rw [← hd₁, ← hd₂, ← hs₁, ← hs₂, hsaltEq]⟩
      rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂]
    · -- deposit vs recipient
      have hv₁ := (hL.depositsValid i₁ hi₁).2.1
      have hd₁ := (hL.depositsValid i₁ hi₁).2.2.1
      have hr₂ := (hL.spendsValid i₂ hi₂).2.2.1 hk₂
      refine ⟨.depositOutput (L.deposits[i₁]'hi₁).lane (L.deposits[i₁]'hi₁).pairIdx
        (joinInput (L.spends[i₂]'hi₂).wit.sk (L.spends[i₂]'hi₂).wit.salt) true, ?_, hv₁, ?_⟩
      · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hi₂]
      · simp only [keyPart_joinInput, saltPart_joinInput, ↓reduceIte]
        rw [← hd₁, ← hr₂, ← hs₁, ← hs₂, hsaltEq]
    · -- deposit vs change
      have hv₁ := (hL.depositsValid i₁ hi₁).2.1
      have hd₁ := (hL.depositsValid i₁ hi₁).2.2.1
      have hc₂ := (hL.spendsValid i₂ hi₂).2.1
      refine ⟨.depositOutput (L.deposits[i₁]'hi₁).lane (L.deposits[i₁]'hi₁).pairIdx
        (joinInput (L.spends[i₂]'hi₂).wit.sk (L.spends[i₂]'hi₂).wit.salt) false, ?_, hv₁, ?_⟩
      · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hi₂]
      · simp only [keyPart_joinInput, saltPart_joinInput, Bool.false_eq_true, ↓reduceIte]
        rw [← hd₁, ← hc₂, ← hs₁, ← hs₂, hsaltEq]
    · -- recipient vs deposit
      have hr₁ := (hL.spendsValid i₁ hi₁).2.2.1 hk₁
      have hv₂ := (hL.depositsValid i₂ hi₂).2.1
      have hd₂ := (hL.depositsValid i₂ hi₂).2.2.1
      refine ⟨.depositOutput (L.deposits[i₂]'hi₂).lane (L.deposits[i₂]'hi₂).pairIdx
        (joinInput (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt) true, ?_, hv₂, ?_⟩
      · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hi₂]
      · simp only [keyPart_joinInput, saltPart_joinInput, ↓reduceIte]
        rw [← hd₂, ← hr₁, ← hs₁, ← hs₂, hsaltEq]
    · -- recipient vs recipient
      have hneIdx : i₁ ≠ i₂ := fun h => by subst h; exact horig (ho₁.trans ho₂.symm)
      have hr₁ := (hL.spendsValid i₁ hi₁).2.2.1 hk₁
      have hr₂ := (hL.spendsValid i₂ hi₂).2.2.1 hk₂
      refine ⟨.recipientSalt
        (joinInput (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt)
        (joinInput (L.spends[i₂]'hi₂).wit.sk (L.spends[i₂]'hi₂).wit.salt),
        ?_, hspNe hi₁ hi₂ hneIdx, ?_⟩
      · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hi₂]
      · simp only [keyPart_joinInput, saltPart_joinInput]
        rw [← hr₁, ← hr₂, ← hs₁, ← hs₂, hsaltEq]
    · -- recipient vs change
      by_cases hsame : i₁ = i₂
      · subst hsame
        have hr₁ := (hL.spendsValid i₁ hi₁).2.2.1 hk₁
        have hc₂ := (hL.spendsValid i₁ hi₂).2.1
        exact absurd (by rw [← hc₂, ← hr₁, ← hs₁, ← hs₂, hsaltEq])
          (spec.output_disjoint (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt)
      · have hr₁ := (hL.spendsValid i₁ hi₁).2.2.1 hk₁
        have hc₂ := (hL.spendsValid i₂ hi₂).2.1
        refine ⟨.changeRecipient
          (joinInput (L.spends[i₂]'hi₂).wit.sk (L.spends[i₂]'hi₂).wit.salt)
          (joinInput (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt),
          ?_, hspNe hi₂ hi₁ (Ne.symm hsame), ?_⟩
        · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
            List.getElem?_eq_getElem hi₂]
        · simp only [keyPart_joinInput, saltPart_joinInput]
          rw [← hc₂, ← hr₁, ← hs₁, ← hs₂, hsaltEq]
    · -- change vs deposit
      have hc₁ := (hL.spendsValid i₁ hi₁).2.1
      have hv₂ := (hL.depositsValid i₂ hi₂).2.1
      have hd₂ := (hL.depositsValid i₂ hi₂).2.2.1
      refine ⟨.depositOutput (L.deposits[i₂]'hi₂).lane (L.deposits[i₂]'hi₂).pairIdx
        (joinInput (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt) false, ?_, hv₂, ?_⟩
      · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hi₂]
      · simp only [keyPart_joinInput, saltPart_joinInput, Bool.false_eq_true, ↓reduceIte]
        rw [← hd₂, ← hc₁, ← hs₁, ← hs₂, hsaltEq]
    · -- change vs recipient
      by_cases hsame : i₁ = i₂
      · subst hsame
        have hc₁ := (hL.spendsValid i₁ hi₁).2.1
        have hr₂ := (hL.spendsValid i₁ hi₂).2.2.1 hk₂
        exact absurd (by rw [← hc₁, ← hr₂, ← hs₁, ← hs₂, hsaltEq])
          (spec.output_disjoint (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt)
      · have hc₁ := (hL.spendsValid i₁ hi₁).2.1
        have hr₂ := (hL.spendsValid i₂ hi₂).2.2.1 hk₂
        refine ⟨.changeRecipient
          (joinInput (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt)
          (joinInput (L.spends[i₂]'hi₂).wit.sk (L.spends[i₂]'hi₂).wit.salt),
          ?_, hspNe hi₁ hi₂ hsame, ?_⟩
        · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
            List.getElem?_eq_getElem hi₂]
        · simp only [keyPart_joinInput, saltPart_joinInput]
          rw [← hc₁, ← hr₂, ← hs₁, ← hs₂, hsaltEq]
    · -- change vs change
      have hneIdx : i₁ ≠ i₂ := fun h => by subst h; exact horig (ho₁.trans ho₂.symm)
      have hc₁ := (hL.spendsValid i₁ hi₁).2.1
      have hc₂ := (hL.spendsValid i₂ hi₂).2.1
      refine ⟨.changeSalt
        (joinInput (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt)
        (joinInput (L.spends[i₂]'hi₂).wit.sk (L.spends[i₂]'hi₂).wit.salt),
        ?_, hspNe hi₁ hi₂ hneIdx, ?_⟩
      · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hi₂]
      · simp only [keyPart_joinInput, saltPart_joinInput]
        rw [← hc₁, ← hc₂, ← hs₁, ← hs₂, hsaltEq]
  · left
    unfold nfReduction
    dsimp only
    set f : Fin k → Option NullifierPair := fun i' =>
      match algorithm build (publish d x) sw i' with
      | some y' =>
        (List.finRange m).findSome? fun j' =>
          if y' ≠ input d x j' ∧ nf y' = nf (input d x j') then some ⟨y', input d x j'⟩ else none
      | none => none
    cases hfr : (List.finRange k).findSome? f with
    | some pr =>
      refine ⟨pr, rfl, ?_⟩
      obtain ⟨i', _, hfi'⟩ := findSome?_sound hfr
      simp only [f] at hfi'
      cases hai' : algorithm build (publish d x) sw i' with
      | none => rw [hai'] at hfi'; cases hfi'
      | some y' =>
        rw [hai'] at hfi'
        obtain ⟨j', _, hgj'⟩ := findSome?_sound hfi'
        split_ifs at hgj' with hcond
        · cases hgj'; exact hcond
    | none =>
      have hnf' : nf (joinInput sk₁ n₁.salt) = nf (joinInput sk₂ n₂.salt) := hnf
      refine ⟨NullifierPair.mk (joinInput sk₁ n₁.salt) (joinInput sk₂ n₂.salt), ?_, hinp, hnf'⟩
      change (match dupClaim v with
        | some (a, b1, c, d1) =>
          let x₁ := joinInput b1 a.salt
          let x₂ := joinInput d1 c.salt
          if x₁ ≠ x₂ ∧ nf x₁ = nf x₂ then some (NullifierPair.mk x₁ x₂) else none
        | none => none) = _
      rw [hcl]
      simp [hinp, hnf']

/-! ## 5. Single Unified Model-Level Security Bound -/

/-- **One unified bound** for the entire V2 model-level security theorem (`V2Model.secure`). -/
def modelBound (n Q k U h m : ℕ) : ℝ :=
  overhead n Q +
  (ownerBound (work n Q k U) h m : ℝ) +
  (crBound (work n Q k U) : ℝ) +
  (saltCRBound (work n Q k U) : ℝ)

/-- PIN-2 subset bound (conclusions (a), (b), (c); without Faerie Gold `saltCRBound`). -/
def pin2ModelBound (n Q k U h m : ℕ) : ℝ :=
  overhead n Q + openingBound (work n Q k U) h m

theorem pin2ModelBound_le_modelBound (n Q k U h m : ℕ) :
    pin2ModelBound n Q k U h m ≤ modelBound n Q k U h m := by
  unfold pin2ModelBound modelBound openingBound
  have hs : (0 : ℝ) ≤ (saltCRBound (work n Q k U) : ℝ) := by
    exact_mod_cast saltCRBound_nonneg (work n Q k U)
  have hmin : min (1 : ℝ) ((ownerBound (work n Q k U) h m : ℝ) + (crBound (work n Q k U) : ℝ)) ≤
      (ownerBound (work n Q k U) h m : ℝ) + (crBound (work n Q k U) : ℝ) := min_le_right _ _
  linarith

/-! ## 6. Separated Hypothesis Bundles (Modelling, External Work Accounting, Crypto) -/

attribute [local irreducible] v2Geometry v2EquivF_comp simWorldLaw modelPoseidon24Ops

/-- Joint simulator-tape distribution `(x, sw) ~ keyLaw × simWorldLaw`. -/
def simTapeJoint {h : ℕ} (keyLaw : PMF (Keys h)) (n Q : ℕ) :
    PMF (Keys h × Tape n Q) :=
  keyLaw.bind fun x => (simWorldLaw v2EquivF_comp n Q).map fun sw => (x, sw)

/-- Category 2a — **PIN-2 Modelling premises** (kept intact for `V2Model.secure_pin2`). -/
structure ModellingPremises {I V : Type} {h m n Q k : ℕ}
    (schedule : Schedule h m) (build : Public h m → Plan I V n Q k)
    (honestData : ∀ x, HonestData (build (publish schedule x)).family)
    (keyLaw : PMF (Keys h)) where
  keysUniform : WalletKeysIndependentUniform keyLaw
  active : Keys h → I → ActiveFn
  realWitnesses : ∀ x,
    RealWitnesses v2EquivF_comp (build (publish schedule x)).family (honestData x) (active x)

/-- Category 2b — **Multi-payment seeded running-counter modelling premises** (composing
refereed `multirho/RunningPrivacy.lean` into `V2Model.secure`):
1. `keysUniform`: independent uniform wallet keys (`M^10`).
2. `seedLaw` + `seedEntropy`: `CSPRNGUniform` (uniform shared oracle table × `n` independent
   uniform 32-byte master seeds per payment, conditional on wallet keys).
3. `rustMasked`: honest witnesses masked with `ProverRefine2.rustActOf` (exact skip-on-pole
   copy helper). -/
structure RunningModellingPremises {I V : Type} {h m n Q k : ℕ}
    (schedule : Schedule h m) (build : Public h m → Plan I V n Q k)
    (honestData : ∀ x, HonestData (build (publish schedule x)).family)
    (keyLaw : PMF (Keys h)) where
  keysUniform : WalletKeysIndependentUniform keyLaw
  seedLaw : ∀ x, PMF (V2.MultiRho.Randomness
    (V2.MultiRho.universeFor V2.MultiRho.traceOrder v2EquivF_comp
      (build (publish schedule x)).family (honestData x)
      (record (build (publish schedule x)).client [] [])) n)
  seedEntropy : ∀ x, V2.MultiRho.CSPRNGUniform (seedLaw x)
  rustMasked : ∀ x j,
    IsRealMasked v2EquivF_comp
      (statement ((build (publish schedule x)).family j))
      (coeffWitness (honestData x j).2.1.1)
      (rustActOf (statement ((build (publish schedule x)).family j)).statement
        (coeffWitness (honestData x j).2.1.1))
      (honestData x j).2.2.2

/-- Category 2c — **Conditional implementation modelling premises** (composing refereed
`multirho/Aborts.lean` `sourcePrivacy` with `RefinesUntilFailure` permitting arbitrary
continuation after `.failedSeed`). -/
structure SourceModellingPremises {I V : Type} {h m n Q k : ℕ}
    (schedule : Schedule h m) (build : Public h m → Plan I V n Q k)
    (honestData : ∀ x, HonestData (build (publish schedule x)).family)
    (keyLaw : PMF (Keys h)) where
  keysUniform : WalletKeysIndependentUniform keyLaw
  srcLaw : ∀ x, PMF (V2.MultiRho.SourceCoins v2EquivF_comp
    (build (publish schedule x)).family
    (record (build (publish schedule x)).client [] []) (honestData x))
  srcEntropy : ∀ x, V2.MultiRho.CSPRNGUniform (srcLaw x)
  actual : ∀ x, V2.MultiRho.SourceCoins v2EquivF_comp
    (build (publish schedule x)).family
    (record (build (publish schedule x)).client [] []) (honestData x) →
    PMF (Exchange.Trace × List I × V)
  refines : ∀ x, V2.MultiRho.RefinesUntilFailure v2EquivF_comp
    (build (publish schedule x)).family
    (record (build (publish schedule x)).client [] []) (honestData x) (actual x)
  rustMasked : ∀ x j,
    IsRealMasked v2EquivF_comp
      (statement ((build (publish schedule x)).family j))
      (coeffWitness (honestData x j).2.1.1)
      (rustActOf (statement ((build (publish schedule x)).family j)).statement
        (coeffWitness (honestData x j).2.1.1))
      (honestData x j).2.2.2

/-- Category 3 — **External classical reduction work accounting** (explicitly separated from
`Setting`): bounds classical work of `algorithm`, `nfReduction`, and `saltReduction` (over
the derived ledger `ledgerOfTape`) within `work n Q k U`. -/
structure WorkAccounting {I V : Type} {h m n Q k : ℕ}
    (schedule : Schedule h m)
    (build : Public h m → Plan I V n Q k)
    (ledgerOfTape : Keys h → Tape n Q → CampaignLedger)
    (dupClaim : View I → DupClaim)
    (ownerMeter : Meter h m k (Tape n Q))
    (nfMeter : WorkMeter (Keys h × Tape n Q) NullifierPair)
    (saltMeter : WorkMeter (Keys h × Tape n Q) SaltCollisionPair)
    (U : ℕ) : Prop where
  ownerAccounted : accounted schedule build ownerMeter U
  nfAccounted : ∀ keyLaw : PMF (Keys h),
    withinWork nfMeter (simTapeJoint keyLaw n Q)
      (nfReduction schedule build dupClaim) (work n Q k U)
  saltAccounted : ∀ keyLaw : PMF (Keys h),
    withinWork saltMeter (simTapeJoint keyLaw n Q)
      (saltReduction schedule build ledgerOfTape dupClaim) (work n Q k U)

/-- Category 4 — **Named standard cryptographic assumptions** (each with explicit bound
and literature citation; SHA-256 ROM is built into `runningCampaign`/`simWorldLaw`, and
`BCH25_Theorem_4_6 G` is already proved via `BCHLink.Proximity.v2_proximity`). -/
structure CryptoAssumptions {h m k n Q : ℕ} (spec : FaerieSaltSpec)
    (ownerMeter : Meter h m k (Tape n Q))
    (nfMeter : WorkMeter (Keys h × Tape n Q) NullifierPair)
    (saltMeter : WorkMeter (Keys h × Tape n Q) SaltCollisionPair) : Prop where
  ownerNfPre : OwnerNfPre ownerMeter
  nullifierCR : GeneralNullifierCR nfMeter
  faerieSaltCR : FaerieSaltCR spec saltMeter

#print axioms internalOfFree_pin2
#print axioms internalOfFree_pin3
#print axioms samplingLossOfFree_pin2
#print axioms privacyBoundOfFree_pin2_eq
#print axioms privacyBoundOfFree_pin3_le_pin2
#print axioms pin3PrivacyBound_le_pin2
#print axioms not_valid_depositSalt_wraparound
#print axioms valid_depositSalt_distinct_M31
#print axioms saltCRBound_nonneg
#print axioms faerieSaltCR_refuted_unbounded
#print axioms extractedWitnessOfTape_valid
#print axioms derivedLedgerOfTape_pin3_valid
#print axioms nfReduction_of_clash
#print axioms dupHit_gives_reduction
#print axioms pin2ModelBound_le_modelBound
end V2Model
