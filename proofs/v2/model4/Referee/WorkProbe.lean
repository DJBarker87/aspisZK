import model4.WorkBounds

/-!
# Independent Referee Probes for `docs/v2-128/WORK.md`

Proves (zero `sorry`, standard Lean axioms only):
1. `cached_comparison_cost_le` and `cached_comparison_result`: tightened nullifier-collision
   comparison loop reusing the `m` already-published nullifiers `publish d x` and evaluating
   `nf (a i)` once per `i : Fin k`, reducing permutation cost from `4 * k * m + 4`
   (`Comparisons.lean`) to `2 * k + 4` (`2^21x` tightening at `m = 2^20`) with identical output.
2. `secureCombined`: single-reduction combined-game bound on the shared simulated execution
   `(x, sw)`, yielding `min 1 (error n Q + rate t)` without the `3x` union factor when one
   combined Poseidon2 game is assumed.
3. `worst_case_sha_blocks`: exact worst-case PIN-3 verifier SHA-256 compression count
   (`2,972` blocks across `1,369` requests) and exact reconciliation with the measured PIN-3
   withdrawal (`2,863` blocks across `1,287` requests).
4. `saturation_exact_cause`, `common_allowance_saturates_at_115`, `direct_saturates_at_126`:
   exact cause of `WorkBounds.saturation` (`birthday (2^128) < 1/2` while `1 < marked (2^128)`),
   premature saturation of `T = 3840*Q + 5912*s + 99014419355*k` (`2^128 < T` at `Q = 2^115`),
   and saturation of `WORK.md`'s direct linear bound at `Q = 2^126`.
5. `tight_enclosures_96` and `tight_budget_stays_below_128_at_127`: tightened primitive-call
   enclosures at `Q = 2^96` across ideal-permutation capacity, 128-bit quadratic collision +
   256-bit preimage, three linear games (`126..127` bits), and one combined linear game
   (`127..128` bits), and proof that the tightened primitive budget stays strictly below
   `2^128` through `Q = 2^127`.
-/

noncomputable section
namespace V2Model.Work.Referee

open V2.Redirect V2.Redirect2 V2.Campaign V2.Cost2 V2.Cost2.Security
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.SimSound3
open V2.ZK3 V2.ZK.P15 V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2Model V2Model.Work
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

/-! ## 1. Tightened nullifier comparison (`2*k + 4` instead of `4*k*m + 4`) -/

private def serialOnce (x : Input20) : Payment.Digest × ℕ :=
  let a := ((blockState initial25 (first x) 11, 1) : StateM × ℕ)
  let b := ((blockState a.1 (second x) 11, 1) : StateM × ℕ)
  (fun i => b.1 i.val, a.2 + b.2)

private def matchSerial {h m : ℕ} (d : Schedule h m) (x : Keys h)
    (y : Input20) (ny : Payment.Digest) (pub : Public h m) :
    List (Fin m) → Option NullifierPair
  | [] => none
  | j :: js =>
    if y ≠ input d x j ∧ ny = pub.serial j then some ⟨y, input d x j⟩
    else matchSerial d x y ny pub js

private theorem matchSerial_eq {h m : ℕ} (d : Schedule h m) (x : Keys h)
    (y : Input20) (js : List (Fin m)) :
    matchSerial d x y (nf y) (publish d x) js =
      js.findSome? (fun j =>
        if y ≠ input d x j ∧ nf y = nf (input d x j) then some ⟨y, input d x j⟩ else none) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [matchSerial, List.findSome?_cons]
    change (if y ≠ input d x j ∧ nf y = nf (input d x j) then some ⟨y, input d x j⟩
      else matchSerial d x y (nf y) (publish d x) js) = _
    by_cases hc : y ≠ input d x j ∧ nf y = nf (input d x j) <;> simp [hc, ih]

private def cachedCandidate {h m k : ℕ} (d : Schedule h m) (x : Keys h)
    (a : Answers k) (i : Fin k) : Option NullifierPair × ℕ :=
  match a i with
  | none => (none, 0)
  | some y =>
    let s := serialOnce y
    (matchSerial d x y s.1 (publish d x) (List.finRange m), s.2)

private def cachedSearch {α β : Type} (f : α → Option β × ℕ) : List α → Option β × ℕ
  | [] => (none, 0)
  | i :: is =>
    let a := f i
    match a.1 with
    | some _ => a
    | none =>
      let b := cachedSearch f is
      (b.1, a.2 + b.2)

private theorem cachedSearch_fst {α β : Type} (f : α → Option β × ℕ) (xs : List α) :
    (cachedSearch f xs).1 = xs.findSome? (fun i => (f i).1) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [cachedSearch, List.findSome?_cons]
    cases hi : (f i).1 <;> simp [hi, ih]

private theorem cachedSearch_snd {α β : Type} (f : α → Option β × ℕ) (xs : List α)
    (c : ℕ) (cap : ∀ i, (f i).2 ≤ c) : (cachedSearch f xs).2 ≤ xs.length * c := by
  induction xs with
  | nil => simp [cachedSearch]
  | cons i xs ih =>
    rw [cachedSearch, List.length_cons, Nat.succ_mul]
    have := cap i
    cases (f i).1 <;> simp only <;> omega

private def cachedFallback : DupClaim → Option NullifierPair × ℕ
  | none => (none, 0)
  | some (n₁, s₁, n₂, s₂) =>
    let x := joinInput s₁ n₁.salt
    let y := joinInput s₂ n₂.salt
    let a := serialOnce x
    let b := serialOnce y
    (if x ≠ y ∧ a.1 = b.1 then some ⟨x, y⟩ else none, a.2 + b.2)

/-- Tightened nullifier collision finder: reuses the `m` already-published nullifiers
`publish d x` and evaluates `nf (a i)` at most once per `i : Fin k`, costing at most
`2 * k + 4` Poseidon2-24 permutations instead of `4 * k * m + 4`. -/
def cachedComparisons {h m k : ℕ} (d : Schedule h m) (x : Keys h) (a : Answers k)
    (claim : DupClaim) : Option NullifierPair × ℕ :=
  let z := cachedSearch (cachedCandidate d x a) (List.finRange k)
  match z.1 with
  | some _ => z
  | none => ((cachedFallback claim).1, z.2 + (cachedFallback claim).2)

theorem cached_comparison_cost_le {h m k : ℕ} (d : Schedule h m) (x : Keys h) (a : Answers k)
    (claim : DupClaim) :
    (cachedComparisons d x a claim).2 ≤ 2 * k + 4 := by
  have each (i : Fin k) : (cachedCandidate d x a i).2 ≤ 2 := by
    unfold cachedCandidate
    cases a i with
    | none => exact Nat.zero_le _
    | some y => exact le_rfl
  have top := cachedSearch_snd (cachedCandidate d x a) (List.finRange k) 2 each
  rw [List.length_finRange, show k * 2 = 2 * k by ring] at top
  have last : (cachedFallback claim).2 ≤ 4 := by
    cases claim with
    | none => exact Nat.zero_le _
    | some t => obtain ⟨_, _, _, _⟩ := t; exact le_rfl
  unfold cachedComparisons
  dsimp only
  split
  · exact top.trans (Nat.le_add_right _ _)
  · exact Nat.add_le_add top last

theorem cached_comparison_result {I V : Type} {h m n r k : ℕ}
    (d : Schedule h m) (x : Keys h) (build : Public h m → Live.Plan I V n r k)
    (claim : View I → DupClaim) (sw : Live.Tape n r) :
    let b := build (publish d x)
    (cachedComparisons d x (Live.algorithm build (publish d x) sw)
      (claim (Live.seen b.family b.client sw))).1 =
    Live.nfReduction d build claim (x, sw) := by
  intro b
  have row (i : Fin k) :
      (cachedCandidate d x (Live.algorithm build (publish d x) sw) i).1 =
      match Live.algorithm build (publish d x) sw i with
      | some y => (List.finRange m).findSome? fun j =>
        if y ≠ input d x j ∧ nf y = nf (input d x j) then some ⟨y, input d x j⟩ else none
      | none => none := by
    unfold cachedCandidate
    cases Live.algorithm build (publish d x) sw i with
    | none => rfl
    | some y => exact matchSerial_eq d x y (List.finRange m)
  unfold cachedComparisons
  dsimp only
  have eq := cachedSearch_fst (cachedCandidate d x (Live.algorithm build (publish d x) sw))
    (List.finRange k)
  simp only [row] at eq
  have rhs : Live.nfReduction d build claim (x, sw) =
      match (cachedSearch (cachedCandidate d x (Live.algorithm build (publish d x) sw))
        (List.finRange k)).1 with
      | some z => some z
      | none => (cachedFallback (claim (Live.seen b.family b.client sw))).1 := by
    rw [eq, Live.nfReduction]
    dsimp only
    split <;> rename_i hfound <;> erw [hfound]
    unfold b
    cases claim (Live.seen (build (publish d x)).family (build (publish d x)).client sw) with
    | none => rfl
    | some t => obtain ⟨_, _, _, _⟩ := t; rfl
  rw [rhs]
  cases hz : (cachedSearch (cachedCandidate d x (Live.algorithm build (publish d x) sw))
      (List.finRange k)).1 with
  | some z => exact hz
  | none => rfl

/-! ## 2. Single-reduction combined Poseidon2 game (no 3x union factor) -/

/-- Outcome of a single combined reduction running once on `(x, sw)`. -/
structure CombinedOut (k : ℕ) where
  ans : Answers k
  nfPair : Option NullifierPair
  saltPair : Option SaltCollisionPair

def CombinedOut.valid {h k : ℕ} (x : Keys h) (o : CombinedOut k) : Prop :=
  guessed x o.ans ∨
  (∃ pr, o.nfPair = some pr ∧ pr.valid) ∨
  (∃ pr, o.saltPair = some pr ∧ pr.valid v2FaerieSaltSpec)

def combinedReduction {I V : Type} {h m n r k : ℕ}
    {d : Schedule h m} {build : Public h m → Live.Plan I V n r k}
    (S : Live.Setting d build) (z : Keys h × Live.Tape n r) : Option (CombinedOut k) :=
  some {
    ans := Live.algorithm build (publish d z.1) z.2
    nfPair := Live.nfReduction d build S.dupClaim z
    saltPair := Live.saltReduction d build (Live.derivedLedgerOfTape S) S.dupClaim z
  }

/-- Single-game Poseidon2-128 hypothesis for one combined reduction running once. -/
def CombinedPoseidon128 {h m n r k : ℕ} (E : Executions h m n r k) : Prop :=
  ∀ μ (a : Keys h × Live.Tape n r → Option (CombinedOut k)) t,
    withinWork (pairMeter E) μ a t →
    mass μ (fun z => ∃ out, a z = some out ∧ out.valid z.1) ≤ rate t

private theorem mass_mono_support {α : Type} (μ : PMF α) (P B : α → Prop)
    (sub : ∀ z ∈ μ.support, P z → B z) : V2.Campaign.mass μ P ≤ V2.Campaign.mass μ B := by
  unfold V2.Campaign.mass V2.ZK.yes
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_le_tsum
  intro z
  by_cases hz : μ z = 0
  · simp [hz]
  by_cases hp : P z
  · simp [hp, sub z hz hp]
  · simp [hp]

/-- One combined reduction on the shared simulated execution `(x, sw)` avoids the `3x`
union factor, giving `min 1 (error n Q + rate t)` instead of `min 1 (error n Q + 3 * rate t)`. -/
theorem secureCombined {I V : Type} {h m n r k Q t : ℕ}
    (E : Executions h m n r k)
    {d : Schedule h m} {build : Public h m → Live.Plan I V n r k}
    (S : Live.Setting d build) (law : PMF (Keys h))
    (M : Live.RunningModellingPremises d build S.honestData law)
    {runs : PMF ((Keys h × Live.CampaignOut I V) × List (Call k))}
    (A : WorkAccounting S law M Q runs)
    (P : CombinedPoseidon128 E)
    (ht : withinWork (pairMeter E) (Live.simTapeJoint law n r) (combinedReduction S) t) :
    mass (run S law M) (loss S) ≤ min 1 (error n Q + rate t) := by
  let plan := fun x => build (publish d x)
  let dist := fun x => V2.MultiRho3.runWith V2.MultiRho3.traceOrder v2EquivF_comp (plan x).family
    (S.honestData x) (V2.SimSound3.record (plan x).client [] []) (M.seedLaw x)
  let μ₀ := simWorldLaw v2EquivF_comp n r
  let hit := fun x sw => ∃ out, combinedReduction S (x, sw) = some out ∧ out.valid x
  have hcomb : avg (fun x => mass μ₀ (hit x)) ≤ rate t := by
    rw [← Live.mass_simTapeJoint_eq_avg M.keysUniform]
    exact P _ _ _ ht
  change mass (Live.jointCampaign law dist) _ ≤ _
  let fail' : Keys h → View I → Prop := fun x v =>
    let b := build (publish d x)
    ¬ Live.explained b.family b.client b.submit (S.honestData x) v ∨
      Live.redirect (Q := r) b.family b.submit (S.redirectTarget x) v ∨
      ¬ Live.derivedPin3Safe S x v
  rw [Live.mass_jointCampaign_of_iff law dist (loss S) fail' (fun _ => Iff.rfl),
    jointMass_eq_avg M.keysUniform]
  refine le_min ((avg_mono (fun _ => yes_le_one _)).trans_eq (avg_const 1)) ?_
  have toHit : ∀ x sw, sw ∈ μ₀.support →
      fail' x (Live.seen (plan x).family (plan x).client sw) →
      Live.batchOK (plan x).family (plan x).client k sw → hit x sw := by
    intro x sw hs bad ok
    refine ⟨_, rfl, ?_⟩
    unfold CombinedOut.valid
    dsimp only
    rcases bad with no | redir | failure
    · exact (no ⟨Live.replayValid _ _ (S.honestData x) (S.honestGeom x) (S.honestExtra x) _,
        sw, hs, rfl, ok⟩).elim
    · have hhit := Live.general_diverted_hit (plan x).family (plan x).client (plan x).submit
        (S.redirectTarget x) (S.redirectTarget_same_nullifier x) sw ⟨ok, redir⟩
      have links := Live.covers_of_openings d build S.honestData S.honestLink
      rcases Live.hit_game d build links x sw hhit with guess | clash
      · exact .inl guess
      · exact .inr (.inl (Live.nfReduction_of_clash d build S.dupClaim x sw clash))
    · have valid := Live.derivedLedgerOfTape_pin3_valid S x sw ok
      have dup : dupNoteHit modelPoseidon24Ops (Live.derivedLedgerOfTape S x sw)
          (S.dupClaim (Live.seen (plan x).family (plan x).client sw)) := by
        by_contra no
        exact failure ⟨sw, hs, rfl, ok, valid, pin3_no_empty_commitment _ _ _ valid, no⟩
      rcases Live.dupHit_gives_reduction v2FaerieSaltSpec d build (Live.derivedLedgerOfTape S)
          S.dupClaim x sw valid dup with hnf | hsalt
      · exact .inr (.inl hnf)
      · exact .inr (.inr hsalt)
  have per (x : Keys h) : mass ((dist x).map projectView) (fail' x) ≤
      mass μ₀ (hit x) + Live.overhead n r := by
    have priv := V2.MultiRho3.runningPrivacy v2EquivF_comp (plan x).family (S.honestData x)
      (V2.SimSound3.record (plan x).client [] []) (M.seedLaw x) (M.seedEntropy x)
      r 0 0 (by omega) (M.rustMasked x)
    refine (Live.simulate_of_close (plan x).family (plan x).client k (dist x) priv _).trans ?_
    exact add_le_add (mass_mono_support μ₀ _ _ (fun sw h z => toHit x sw h z.1 z.2)) le_rfl
  refine (avg_mono per).trans ?_
  rw [avg_add, avg_const, exactError]
  have hr := A.reads S law M
  refine (add_le_add hcomb (increase n hr)).trans_eq ?_
  ring

/-! ## 3. Exact worst-case SHA-256 blocks & fixture reconciliation -/

theorem worst_case_sha_blocks :
    let txMax :=
      blocks 2142 +
      15 * blocks 39 + blocks 71 + blocks 59 + 10 * blocks 579 + 54 * blocks 33 +
      blocks 2439 + 48 * blocks 35 + blocks 36 + blocks 66 +
      blocks 1838 + 58 * blocks 35 + blocks 33 +
      blocks 78 + 2 * blocks 33 + blocks 278 + 2 * blocks 34 + blocks 33 +
      blocks 310 + 2 * blocks 34 + blocks 33 + blocks 38 + 2 * blocks 33 +
      blocks 2598 + 16 * blocks 33 + 7 * blocks 118 + 14 * blocks 33
    let mkMax := 21 * blocks 546 + 42 * blocks 194 + 1061 * blocks 66
    txMax = 493 ∧ mkMax = 2479 ∧ txMax + mkMax = 2972 ∧
    txMax - 55 = 438 ∧ mkMax - 2 * 27 = 2425 ∧ (txMax + mkMax) - 55 - 2 * 27 = 2863 := by
  decide

/-! ## 4. Exact saturation analysis -/

local notation "N₀" => (2^20 : ℕ)
local notation "Q₀" => (2^96 : ℕ)

/-- At `s = 2^128`, the birthday term alone is strictly below `1/2`, while `marked` exceeds `1`. -/
theorem saturation_exact_cause :
    birthday (2^128) < (1 : ℝ) / 2 ∧ (1 : ℝ) < marked (2^128) := by
  constructor <;> norm_num [birthday, marked, Nat.choose_two_right, radix]

/-- `WORK.md`'s common allowance `T = work N₀ Q N₀ (3839*Q)` already crosses `2^128` at `Q = 2^115`,
13 bits prematurely due to mixing elementary `OpCost` operations into primitive calls. -/
theorem common_allowance_saturates_at_115 :
    (2^128 : ℕ) < work N₀ (2^115) N₀ (3839 * 2^115) ∧
    rate (work N₀ (2^115) N₀ (3839 * 2^115)) = 1 := by
  constructor
  · unfold work; decide
  · unfold rate
    apply min_eq_left
    have h : (2^128 : ℝ) ≤ (work N₀ (2^115) N₀ (3839 * 2^115) : ℝ) := by
      exact_mod_cast (show (2^128 : ℕ) ≤ work N₀ (2^115) N₀ (3839 * 2^115) by unfold work; decide)
    exact (one_le_div (by positivity)).mpr h

/-- `WORK.md`'s direct linear bound (`3 * R(2Q)`) saturates at `1` already at `Q = 2^126`,
explaining why `log2(Q / min 1 B)` rises artificially to `126, 127, 128` in `WORK.md`. -/
theorem direct_saturates_at_126 :
    direct N₀ (2^126) N₀ (2^126 + N₀ + 2 * N₀ + 4) N₀ = 1 := by
  have he : 0 ≤ error N₀ (2^126) := by
    have h0 : 0 ≤ error N₀ 0 := by
      have hpos : (0 : ℝ) < error N₀ Q₀ := lt_trans (by positivity) error96.1
      -- prove directly from nonnegativity of each summand
      unfold error
      have hp : 0 ≤ pin3PrivacyBound N₀ 0 0 0 := by
        rw [Live.pin3PrivacyBound_eq]
        refine le_trans ?_ (V2.ZK3.Campaign.Seeded.Online.Wire.Joint.campaignBound_mono
          (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl)
        simp [V2.ZK3.Campaign.Seeded.Online.Wire.Joint.campaignBound,
              V2.ZK3.Campaign.Seeded.Online.Wire.Joint.badBound]
      have ha : 0 ≤ algebra (0 + 1124 * N₀) := by
        unfold algebra
        have hf : (0 : ℚ) ≤ V2.Sound.RO.factor := le_max_of_le_left (le_max_of_le_left zero_le_one)
        have hr : (0 : ℚ) ≤ V2.Sound.readLimit := by
          unfold V2.Sound.readLimit V2.Sound.unit133; positivity
        exact mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr (mul_nonneg hf hr))
      exact add_nonneg (add_nonneg hp (by unfold coupling; positivity))
        (add_nonneg ha (add_nonneg (by unfold birthday; positivity) (by unfold marked; positivity)))
    exact h0.trans (increase N₀ (Nat.zero_le _))
  unfold direct
  apply min_eq_left
  have hsum : (1 : ℝ) ≤
      rate (2^126 + (2^126 + N₀ + 2 * N₀ + 4)) +
      rate (2^126 + (2^126 + N₀ + 2 * N₀ + 4) + 4 * N₀ * N₀ + 4) +
      rate (2^126 + (2^126 + N₀ + 2 * N₀ + 4)) := by
    norm_num [rate, min_def]
  linarith

/-! ## 5. Tightened primitive-call budgets and enclosures -/

/-- Actual primitive-call overhead outside caller's `Q`:
`2,972*n` worst-case simulated SHA-256 compressions + `(h + 2*m)` schedule publication +
`57*k` witness verification permutations + `(2*k + 4)` cached nullifier check +
`(2*k + h + 4)` salt check. At `n = k = h = m = 2^20`, `uTight = 3,184,525,320 < 2^32`. -/
def uTight (n k h m : ℕ) : ℕ :=
  2972 * n + (h + 2 * m) + 57 * k + (2 * k + 4) + (2 * k + h + 4)

theorem tight_budget_stays_below_128_at_127 :
    uTight N₀ N₀ N₀ N₀ = 3184525320 ∧
    2^127 + uTight N₀ N₀ N₀ N₀ < 2^128 := by
  unfold uTight; decide

private theorem error96_tight : error N₀ Q₀ < (7 / 10 : ℝ) / 2^37 := by
  have priv : pin3PrivacyBound N₀ Q₀ 0 0 < dy 130 := by
    rw [Live.pin3PrivacyBound_eq]
    exact (campaignBound_mono le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le _)).trans_lt
      owner_campaignBound_bits.2
  have hup : V2.Sound.RO.factor < 1 + 1 / (2 : ℚ) ^ 95 := by linarith only [V2.Sound.RO.factor_small]
  have hpos : 0 < V2.Sound.readLimit := by unfold V2.Sound.readLimit V2.Sound.unit133; positivity
  have hq : V2.Sound.RO.factor * V2.Sound.readLimit < (6590001 / 10000000 : ℚ) / 2 ^ 133 :=
    (mul_lt_mul_of_pos_right hup hpos).trans_le (by norm_num [V2.Sound.readLimit, V2.Sound.unit133])
  have hread : ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) <
      (6590001 / 10000000 : ℝ) / 2 ^ 133 := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hq
  have high := mul_lt_mul_of_pos_left hread
    (show (0 : ℝ) < ((Q₀ + 1124 * N₀ : ℕ) : ℝ) by positivity)
  unfold error algebra
  refine lt_trans (add_lt_add (add_lt_add_left priv _) (add_lt_add_left high _)) ?_
  norm_num [dy, birthday, marked, coupling, Nat.choose_two_right, radix]

theorem tight_enclosures_96 :
    let t := Q₀ + uTight N₀ N₀ N₀ N₀
    -- 1. Ideal-permutation capacity model at tightened primitive budget `t`:
    (ownerBound t N₀ N₀ : ℝ) < (1 : ℝ) / 2^192 ∧
    (crBound t : ℝ) < (1 : ℝ) / 2^117 ∧
    (saltCRBound t : ℝ) < (1 : ℝ) / 2^115 ∧
    (error N₀ Q₀ + (ownerBound t N₀ N₀ : ℝ) + (crBound t : ℝ) + (saltCRBound t : ℝ)) / (Q₀ : ℝ) <
      (1 : ℝ) / 2^133 ∧
    -- 2. 128-bit quadratic collision (2 games) + 256-bit preimage at `t`:
    (error N₀ Q₀ + 2 * ((t.choose 2 : ℝ) / 2^255) + ((N₀ : ℝ) * t / 2^256)) / (Q₀ : ℝ) <
      (1 : ℝ) / 2^133 ∧
    -- 3. Three separate linear `R(t)` games at tightened `t` (`126.41` bits, +1 bit over WORK.md):
    (1 : ℝ) / 2^127 < min 1 (error N₀ Q₀ + 3 * rate t) / (Q₀ : ℝ) ∧
    min 1 (error N₀ Q₀ + 3 * rate t) / (Q₀ : ℝ) < (1 : ℝ) / 2^126 ∧
    -- 4. One combined linear `R(t)` game at tightened `t` (`127.97` bits):
    (1 : ℝ) / 2^128 < min 1 (error N₀ Q₀ + rate t) / (Q₀ : ℝ) ∧
    min 1 (error N₀ Q₀ + rate t) / (Q₀ : ℝ) < (1 : ℝ) / 2^127 := by
  intro t
  have hpos : (0 : ℝ) < Q₀ := by positivity
  have hdom : (t : ℚ) < pM ^ 10 := by unfold t uTight pM; norm_num
  have hhm : N₀ + 2 * N₀ ≤ t := by unfold t uTight; decide
  have how : (ownerBound t N₀ N₀ : ℝ) < (1 : ℝ) / 2^192 := by
    have hq : ownerBound t N₀ N₀ < (1 : ℚ) / 2^192 := by
      rw [ownerBound, ite_eq_left ⟨hhm, hdom⟩]
      refine (min_le_right _ _).trans_lt ?_
      unfold t uTight pM; norm_num
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hq
  have hcr : (crBound t : ℝ) < (1 : ℝ) / 2^117 := by
    have hq : crBound t < (1 : ℚ) / 2^117 := by
      rw [crBound, ite_eq_left hdom]
      refine (min_le_right _ _).trans_lt ?_
      unfold t uTight pM; norm_num [Nat.choose_two_right]
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hq
  have hsa : (saltCRBound t : ℝ) < (1 : ℝ) / 2^115 := by
    have hq : saltCRBound t < (1 : ℚ) / 2^115 := by
      rw [saltCRBound, ite_eq_left hdom]
      refine (min_le_right _ _).trans_lt ?_
      unfold t uTight pM; norm_num [Nat.choose_two_right]
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hq
  refine ⟨how, hcr, hsa, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (div_lt_iff₀ hpos).mpr ?_
    have he := error96_tight
    have hsum : (7 / 10 : ℝ) / 2^37 + 1 / 2^192 + 1 / 2^117 + 1 / 2^115 <
        (1 : ℝ) / 2^133 * (Q₀ : ℝ) := by norm_num
    linarith
  · refine (div_lt_iff₀ hpos).mpr ?_
    have he := error96_tight
    have hq : 2 * ((t.choose 2 : ℝ) / 2^255) + ((N₀ : ℝ) * t / 2^256) < (1 : ℝ) / 2^60 := by
      unfold t uTight; norm_num [Nat.choose_two_right]
    have hsum : (7 / 10 : ℝ) / 2^37 + 1 / 2^60 < (1 : ℝ) / 2^133 * (Q₀ : ℝ) := by norm_num
    linarith
  · refine (lt_div_iff₀ hpos).mpr (lt_min (by norm_num) ?_)
    have he := error96.1
    have hr : (1 : ℝ) / 2^127 * (Q₀ : ℝ) < 3 * rate t := by
      unfold t uTight rate; norm_num [min_def]
    linarith
  · refine (div_lt_iff₀ hpos).mpr ((min_le_right _ _).trans_lt ?_)
    have he := error96.2
    have hr : (1 : ℝ) / 2^37 + 3 * rate t < (1 : ℝ) / 2^126 * (Q₀ : ℝ) := by
      unfold t uTight rate; norm_num [min_def]
    linarith
  · refine (lt_div_iff₀ hpos).mpr (lt_min (by norm_num) ?_)
    have he := error96.1
    have hr : (1 : ℝ) / 2^128 * (Q₀ : ℝ) ≤ rate t := by
      unfold t uTight rate; norm_num [min_def]
    linarith
  · refine (div_lt_iff₀ hpos).mpr ((min_le_right _ _).trans_lt ?_)
    have he := error96.2
    have hr : (1 : ℝ) / 2^37 + rate t < (1 : ℝ) / 2^127 * (Q₀ : ℝ) := by
      unfold t uTight rate; norm_num [min_def]
    linarith

#print axioms cached_comparison_cost_le
#print axioms cached_comparison_result
#print axioms secureCombined
#print axioms worst_case_sha_blocks
#print axioms saturation_exact_cause
#print axioms common_allowance_saturates_at_115
#print axioms direct_saturates_at_126
#print axioms tight_budget_stays_below_128_at_127
#print axioms tight_enclosures_96
end V2Model.Work.Referee
