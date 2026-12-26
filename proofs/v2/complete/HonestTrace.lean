import ArithDecision
import ArithPublish
import fwd8.DecoderBridge
import iff.InterfaceBridge
import ReadReservations

/-!
# Honest Prover Trace, `CleanTrace`, `Run.Recorded`, `parseProof`, and `StopsMinimal`

For any honest V2-PIN-5 payment `pay : Wire.PublicPayment`, valid witness
`valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement v2Geometry)`,
hash function `H : MultiRho3.Hash`, master seed `s : Digest`, and live non-aborting
attempt `i : Fin 8` (where `Online.live e₀ W L i` and
`Online.verdict e₀ L i = .inr (some (challenges (replies L i)))` with
`chooseSet (challenges (replies L i)).1.2 = some q`):

1. Proves `v2EquivF_comp_eq_basisF : V2.Cost2.v2EquivF_comp = V2.Refine.OnlineProof.basisF`.
2. Proves `encode_release_eq : Wire.encode (release L i q) i = Wire.encode L i`.
3. Constructs the chronological query list `honestKeys L i` (deduplicated Merkle leaf
   and branch preimages on the 21 queried paths, followed by active transcript slots
   in strictly increasing schedule order `0..244`) and its newest-first trace
   `honestTrace H L i := Refine.history (block ∘ H) (honestKeys L i)`.
4. Under collision-freeness `Set.InjOn H {k | k ∈ honestKeys L i}`:
   - proves `honestKeys_nodup` and `honestTrace_cleanTrace : CleanTrace ...`,
   - constructs `honestChain` and proves `honestRecorded : Run.Recorded ...`,
   - proves `honest_parseProof_some`, `honest_stopsMinimal`, `honest_success`,
     and `honest_ordOf_eq`.
-/

noncomputable section
namespace V2.Complete

open Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Honest.Trial V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling V2.Coupling.Fifteen V2.Coupling.Fifteen.Arith V2.Coupling.R3 V2.Coupling.R3.FieldOrder
open V2.Helper3 V2.MultiRho3
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "D₀" => v2Geometry
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry
local instance : NeZero (2 * V2.Sound.N - 1) := ⟨by decide⟩

attribute [local irreducible] V2.Cost2.v2EquivF_comp V2.Refine.OnlineProof.basisF
  MultiRho3.logOf Wire.Joint.realArith Online.stops
  Wire.Attempted.coeffWitness V2.Helper3.rustActOf V2.Coupling.Fifteen.bundle

/-! ### 1. Exact agreement `v2EquivF_comp = basisF` -/

theorem v2EquivF_comp_eq_basisF : e₀ = bF := by
  have h1 : bF = v2EquivFDec := basisF_eq_v2EquivFDec
  apply Equiv.ext; intro i
  rw [h1]
  exact V2.Cost2.Referee.v2EquivF_comp_eq_v2EquivFDec i

theorem reduce_e0_eq_basisF (v : Digest) : RO.reduce e₀ v = RO.reduce bF v := by
  rw [v2EquivF_comp_eq_basisF]

/-! ### 2. Honest context and `Wire.encode (release L i q) i = Wire.encode L i` -/

def honestRows {s : Payment.Statement} (valid : ValidTrace (Payment.Pin3.relation s D₀)) :
    R3.Witness.Rows :=
  fun c r => valid.1 c (Payment.number.symm r)

def honestCoeffWitness {s : Payment.Statement}
    (valid : ValidTrace (Payment.Pin3.relation s D₀)) : IOP.Witness M :=
  Wire.Attempted.coeffWitness (R3.Witness.logical (R3.Witness.clean (honestRows valid)))

def honestReq (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀)) :
    Online.Request :=
  let t := honestCoeffWitness valid
  ⟨(Wire.statement pay).bytes,
    realArith e₀ (Wire.statement pay) t (Helper3.rustActOf (Wire.statement pay).statement t)⟩

def honestW (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) : Online.Coins :=
  V2.Coupling.Fifteen.bundle H s e₀ R3.FieldOrder.layout (honestReq pay valid)

def honestL (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) : Online.Log :=
  MultiRho3.logOf e₀ H (honestReq pay valid) (honestW pay valid H s)

attribute [local irreducible] honestReq honestW honestL

theorem honestCoeffWitness_normal {s : Payment.Statement}
    (valid : ValidTrace (Payment.Pin3.relation s D₀)) :
    normal (honestCoeffWitness valid) :=
  R3.Witness.normalised (honestRows valid)

theorem honestValidPayment (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀)) :
    ValidPayment (Wire.statement pay) (honestCoeffWitness valid)
      (Helper3.rustActOf (Wire.statement pay).statement (honestCoeffWitness valid)) := by
  have hdec : R3.Witness.logical (honestRows valid) = valid.1 := by
    funext c r; simp only [R3.Witness.logical, honestRows, Equiv.symm_apply_apply]
  let hvb : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀) :=
    ⟨R3.Witness.logical (R3.Witness.clean (honestRows valid)),
     (R3.Witness.validity D₀ (honestRows valid) (Wire.statement pay).statement).mpr
       (by rw [hdec]; exact valid.2)⟩
  exact Helper3.validPayment_of_valid_rustSkipOnPole (Wire.statement pay) D₀ hvb

/-- Consequences of `Online.verdict e₀ L i = .inr (some z)`: OOD draw succeeds (3 distinct
points) and query scan succeeds (`chooseSet = some q`). -/
theorem verdict_inr_some_parts (L : Online.Log) (i : Fin 8)
    (hverd : Online.verdict e₀ L i = .inr (some (challenges (replies L i)))) :
    circles e₀ (challenges (replies L i)).1.1 ≠ none ∧
    ∃ q : Sample, chooseSet (challenges (replies L i)).1.2 = some q := by
  unfold Online.verdict StrictRank.check12 at hverd
  dsimp only at hverd
  by_cases hc : (Trial.model e₀ Trial.Domain.node (challenges (replies L i))).circle = none
  · rw [ite_eq_left hc] at hverd; cases hverd
  · rw [ite_eq_right hc] at hverd
    by_cases hs : (Trial.model e₀ Trial.Domain.node (challenges (replies L i))).scan = none
    · rw [ite_eq_left hs] at hverd; cases hverd
    · refine ⟨hc, ?_⟩
      exact Option.ne_none_iff_exists'.mp hs

/-- From `circles e₀ x ≠ none`, each of the 3 OOD lanes hits an element outside `Record.excluded`. -/
theorem circles_ne_none_exists_outside {x : Fin 3 → Fin 16 → Digest}
    (hc : circles e₀ x ≠ none) (k : Fin 3) :
    ∃ m : Fin 16, RO.reduce e₀ (x k m) ∉ Record.excluded := by
  have hdraw : ∀ (f : Fin 16 → Digest) (p : Outside Record.excluded),
      RO.outsideDraw Record.excluded (RO.reduce e₀) 16 f = some p →
      ∃ m : Fin 16, RO.reduce e₀ (f m) ∉ Record.excluded := by
    intro f p hp
    have haux : ∀ (n : ℕ) (g : Fin n → Digest) (q : Outside Record.excluded),
        RO.outsideDraw Record.excluded (RO.reduce e₀) n g = some q →
        ∃ m : Fin n, RO.reduce e₀ (g m) ∉ Record.excluded := by
      intro n; induction n with
      | zero => intro g q hq; cases hq
      | succ n ih =>
        intro g q hq
        unfold RO.outsideDraw at hq
        split_ifs at hq with hmem
        · obtain ⟨m, hm⟩ := ih (Fin.tail g) q hq
          exact ⟨m.succ, hm⟩
        · exact ⟨0, hmem⟩
    exact haux 16 f p hp
  unfold circles RO.triple at hc
  split_ifs at hc with h
  · obtain ⟨y, hy⟩ := h
    exact hdraw (x k) (y k) (hy k)
  · exact absurd rfl hc

theorem honest_needed_all (W : Online.Coins) (L : Online.Log) (i : Fin 8)
    (hlive : Online.live e₀ W L i)
    (hverd : Online.verdict e₀ L i = .inr (some (challenges (replies L i))))
    (m : ℕ) : Online.needed e₀ W L i m := by
  obtain ⟨hcirc, q, hq⟩ := verdict_inr_some_parts L i hverd
  refine ⟨hlive, fun k _ => ?_, fun _ => hcirc, fun _ => by rw [hq]; simp, fun _ => hverd⟩
  exact circles_ne_none_exists_outside hcirc k

theorem encode_release_eq (L : Online.Log) (i : Fin 8) (q : Sample)
    (hq : chooseSet (challenges (replies L i)).1.2 = some q) :
    Wire.encode (release L i q) i = Wire.encode L i :=
  V2.Coupling.Fifteen.Arith.publish_encode i L q hq

/-! ### 3. Active schedule slots and chronological `honestKeys` -/

def slotActive (st : Stops) (j : Fin 245) : Bool :=
  match operation st j.val with
  | .skip => false
  | _ => true

def slotIsProducer (st : Stops) (j : Fin 245) : Bool :=
  match operation st j.val with
  | .start => true
  | .reseedAt => true
  | .absorb _ => true
  | .readAt tail => tail.head? == some 2
  | .skip => false

def activeSlots (st : Stops) : List (Fin 245) :=
  (List.finRange 245).filter (slotActive st)

def producerSlots (st : Stops) : List (Fin 245) :=
  (List.finRange 245).filter (slotIsProducer st)

attribute [local irreducible] activeSlots producerSlots

/-- All Merkle leaf and ancestor keys on the 21 queried paths across all 3 trees, deduplicated. -/
def honestMerkleKeys (L : Online.Log) (i : Fin 8) : List Bytes :=
  ((List.finRange 3).flatMap fun tr =>
    (List.finRange 21).flatMap fun k =>
      (List.finRange 22).map fun d =>
        let u := Online.location tr (Wire.indices L i k)
        Wire.keyAt L (.inl ((i, tr), Fin.ofNat (2 * V2.Sound.N - 1) ((V2.Sound.N + u) / 2 ^ d.val - 1)))).dedup

/-- Chronological list of active transcript keys for attempt `i`. -/
def honestTranscriptKeys (L : Online.Log) (i : Fin 8) : List Bytes :=
  (activeSlots (Online.stops e₀ (replies L i))).map fun j => Wire.keyAt L (.inr (i, j))

/-- Full chronological oracle query list for honest attempt `i`: Merkle nodes first,
then active transcript queries in strictly increasing schedule order `0..244`. -/
def honestKeys (L : Online.Log) (i : Fin 8) : List Bytes :=
  honestMerkleKeys L i ++ honestTranscriptKeys L i

/-- Newest-first `Exchange.Trace` for honest attempt `i` under hash `H`. -/
def honestTrace (H : MultiRho3.Hash) (L : Online.Log) (i : Fin 8) : Exchange.Trace :=
  Refine.history (V2.Coupling.block ∘ H) (honestKeys L i)

attribute [local irreducible] honestMerkleKeys honestTranscriptKeys honestKeys honestTrace

theorem refine_value_block (d : Digest) : Refine.value (V2.Coupling.block d) = d :=
  V2.Coupling.roundtrip d

/-! ### 4. Key-length & operation classification lemmas -/

theorem activeSlots_mem (st : Stops) (j : Fin 245) :
    j ∈ activeSlots st ↔ slotActive st j = true := by
  unfold activeSlots; simp [List.mem_filter, List.mem_finRange]

theorem activeSlots_nodup (st : Stops) : (activeSlots st).Nodup := by
  unfold activeSlots; exact (List.nodup_finRange 245).filter _

theorem activeSlots_sorted (st : Stops) : (activeSlots st).Pairwise (· < ·) := by
  unfold activeSlots; apply List.Pairwise.filter
  exact List.pairwise_lt_finRange 245

theorem producerSlots_mem (st : Stops) (j : Fin 245) :
    j ∈ producerSlots st ↔ slotIsProducer st j = true := by
  unfold producerSlots; simp [List.mem_filter, List.mem_finRange]

theorem producerSlots_sub_active (st : Stops) (j : Fin 245)
    (hp : slotIsProducer st j = true) : slotActive st j = true := by
  unfold slotIsProducer at hp; unfold slotActive
  cases h : operation st j.val <;> simp [h] at hp ⊢

private theorem operation_eq_start_imp (st : Stops) {n : ℕ} (h : operation st n = .start) : n = 0 := by
  by_contra h0
  unfold operation at h
  rw [ite_eq_right h0] at h
  by_cases h1 : n < 82
  · rw [ite_eq_left h1] at h; unfold tripleAt at h; split_ifs at h
  rw [ite_eq_right h1] at h
  by_cases h2 : n = 82
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : n < 131
  · rw [dite_eq_left h3] at h; dsimp only at h; split_ifs at h
  rw [dite_eq_right h3] at h
  by_cases h4 : n = 131
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  by_cases h5 : n = 132
  · rw [ite_eq_left h5] at h; cases h
  rw [ite_eq_right h5] at h
  by_cases h6 : n = 133
  · rw [ite_eq_left h6] at h; cases h
  rw [ite_eq_right h6] at h
  by_cases h7 : n < 192
  · rw [ite_eq_left h7] at h; cases h
  rw [ite_eq_right h7] at h
  by_cases h8 : n = 192
  · rw [ite_eq_left h8] at h; cases h
  rw [ite_eq_right h8] at h
  by_cases h9 : n < 196
  · rw [ite_eq_left h9] at h; unfold tripleAt at h; split_ifs at h
  rw [ite_eq_right h9] at h
  by_cases h10 : n < 200
  · rw [ite_eq_left h10] at h; unfold foldAt at h; split_ifs at h
  rw [ite_eq_right h10] at h
  by_cases h11 : n < 204
  · rw [ite_eq_left h11] at h; unfold foldAt at h; split_ifs at h
  rw [ite_eq_right h11] at h
  by_cases h12 : n = 204
  · rw [ite_eq_left h12] at h; cases h
  rw [ite_eq_right h12] at h
  by_cases h13 : n < 221
  · rw [ite_eq_left h13] at h; split_ifs at h
  rw [ite_eq_right h13] at h
  by_cases h14 : n < 224
  · rw [ite_eq_left h14] at h; unfold tripleAt at h; split_ifs at h
  rw [ite_eq_right h14] at h; unfold tripleAt at h; split_ifs at h

private theorem operation_eq_reseed_imp (st : Stops) {n : ℕ} (h : operation st n = .reseedAt) : n = 132 := by
  by_contra h132
  unfold operation at h
  by_cases h0 : n = 0
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h
  by_cases h1 : n < 82
  · rw [ite_eq_left h1] at h; unfold tripleAt at h; split_ifs at h
  rw [ite_eq_right h1] at h
  by_cases h2 : n = 82
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : n < 131
  · rw [dite_eq_left h3] at h; dsimp only at h; split_ifs at h
  rw [dite_eq_right h3] at h
  by_cases h4 : n = 131
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  rw [ite_eq_right h132] at h
  by_cases h6 : n = 133
  · rw [ite_eq_left h6] at h; cases h
  rw [ite_eq_right h6] at h
  by_cases h7 : n < 192
  · rw [ite_eq_left h7] at h; cases h
  rw [ite_eq_right h7] at h
  by_cases h8 : n = 192
  · rw [ite_eq_left h8] at h; cases h
  rw [ite_eq_right h8] at h
  by_cases h9 : n < 196
  · rw [ite_eq_left h9] at h; unfold tripleAt at h; split_ifs at h
  rw [ite_eq_right h9] at h
  by_cases h10 : n < 200
  · rw [ite_eq_left h10] at h; unfold foldAt at h; split_ifs at h
  rw [ite_eq_right h10] at h
  by_cases h11 : n < 204
  · rw [ite_eq_left h11] at h; unfold foldAt at h; split_ifs at h
  rw [ite_eq_right h11] at h
  by_cases h12 : n = 204
  · rw [ite_eq_left h12] at h; cases h
  rw [ite_eq_right h12] at h
  by_cases h13 : n < 221
  · rw [ite_eq_left h13] at h; split_ifs at h
  rw [ite_eq_right h13] at h
  by_cases h14 : n < 224
  · rw [ite_eq_left h14] at h; unfold tripleAt at h; split_ifs at h
  rw [ite_eq_right h14] at h; unfold tripleAt at h; split_ifs at h

private theorem operation_absorb_cases (st : Stops) {n r : ℕ} (hn : n < 245) (h : operation st n = .absorb r) :
    (r < 27 ∧ n = 1 + 3 * r) ∨ (r = 27 ∧ n = 82) ∨ (r = 30 ∧ n = 133) ∨
    (r = 31 ∧ n = 193) ∨ (r = 32 ∧ n = 196) ∨ (r = 33 ∧ n = 200) ∨
    (r = 34 ∧ n = 204) ∨ (r = 35 ∧ n = 221) ∨ (49 ≤ r ∧ r < 56 ∧ n = 224 + 3 * (r - 49)) := by
  unfold operation at h
  by_cases h0 : n = 0
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h
  by_cases h1 : n < 82
  · rw [ite_eq_left h1] at h; unfold tripleAt at h; split_ifs at h with hm0
    cases h; left; omega
  rw [ite_eq_right h1] at h
  by_cases h2 : n = 82
  · rw [ite_eq_left h2] at h; cases h; right; left; exact ⟨rfl, h2⟩
  rw [ite_eq_right h2] at h
  by_cases h3 : n < 131
  · rw [dite_eq_left h3] at h; dsimp only at h; split_ifs at h
  rw [dite_eq_right h3] at h
  by_cases h4 : n = 131
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  by_cases h5 : n = 132
  · rw [ite_eq_left h5] at h; cases h
  rw [ite_eq_right h5] at h
  by_cases h6 : n = 133
  · rw [ite_eq_left h6] at h; cases h; right; right; left; exact ⟨rfl, h6⟩
  rw [ite_eq_right h6] at h
  by_cases h7 : n < 192
  · rw [ite_eq_left h7] at h; cases h
  rw [ite_eq_right h7] at h
  by_cases h8 : n = 192
  · rw [ite_eq_left h8] at h; cases h
  rw [ite_eq_right h8] at h
  by_cases h9 : n < 196
  · rw [ite_eq_left h9] at h; unfold tripleAt at h; split_ifs at h with hm0
    cases h; right; right; right; left; omega
  rw [ite_eq_right h9] at h
  by_cases h10 : n < 200
  · rw [ite_eq_left h10] at h; unfold foldAt at h; split_ifs at h with hm0
    cases h; right; right; right; right; left; omega
  rw [ite_eq_right h10] at h
  by_cases h11 : n < 204
  · rw [ite_eq_left h11] at h; unfold foldAt at h; split_ifs at h with hm0
    cases h; right; right; right; right; right; left; omega
  rw [ite_eq_right h11] at h
  by_cases h12 : n = 204
  · rw [ite_eq_left h12] at h; cases h; right; right; right; right; right; right; left; exact ⟨rfl, h12⟩
  rw [ite_eq_right h12] at h
  by_cases h13 : n < 221
  · rw [ite_eq_left h13] at h; split_ifs at h
  rw [ite_eq_right h13] at h
  by_cases h14 : n < 224
  · rw [ite_eq_left h14] at h; unfold tripleAt at h; split_ifs at h with hm0
    cases h; right; right; right; right; right; right; right; left; omega
  rw [ite_eq_right h14] at h; unfold tripleAt at h; split_ifs at h with hm0
  cases h; right; right; right; right; right; right; right; right; omega

private theorem operation_readAt_props (st : Stops) {n : ℕ} {tail : Bytes} (h : operation st n = .readAt tail) :
    1 ≤ tail.length ∧ tail.length ≤ 4 ∧ tail.head? ≠ some 0 := by
  unfold operation at h
  by_cases h0 : n = 0
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h
  by_cases h1 : n < 82
  · rw [ite_eq_left h1] at h; unfold tripleAt at h; split_ifs at h <;> (cases h; decide)
  rw [ite_eq_right h1] at h
  by_cases h2 : n = 82
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : n < 131
  · rw [dite_eq_left h3] at h; dsimp only at h; split_ifs at h; cases h; simp
  rw [dite_eq_right h3] at h
  by_cases h4 : n = 131
  · rw [ite_eq_left h4] at h; cases h; simp
  rw [ite_eq_right h4] at h
  by_cases h5 : n = 132
  · rw [ite_eq_left h5] at h; cases h
  rw [ite_eq_right h5] at h
  by_cases h6 : n = 133
  · rw [ite_eq_left h6] at h; cases h
  rw [ite_eq_right h6] at h
  by_cases h7 : n < 192
  · rw [ite_eq_left h7] at h; cases h; simp
  rw [ite_eq_right h7] at h
  by_cases h8 : n = 192
  · rw [ite_eq_left h8] at h; cases h; decide
  rw [ite_eq_right h8] at h
  by_cases h9 : n < 196
  · rw [ite_eq_left h9] at h; unfold tripleAt at h; split_ifs at h <;> (cases h; decide)
  rw [ite_eq_right h9] at h
  by_cases h10 : n < 200
  · rw [ite_eq_left h10] at h; unfold foldAt at h; split_ifs at h <;> (cases h; simp)
  rw [ite_eq_right h10] at h
  by_cases h11 : n < 204
  · rw [ite_eq_left h11] at h; unfold foldAt at h; split_ifs at h <;> (cases h; simp)
  rw [ite_eq_right h11] at h
  by_cases h12 : n = 204
  · rw [ite_eq_left h12] at h; cases h
  rw [ite_eq_right h12] at h
  by_cases h13 : n < 221
  · rw [ite_eq_left h13] at h; split_ifs at h <;> (cases h; decide)
  rw [ite_eq_right h13] at h
  by_cases h14 : n < 224
  · rw [ite_eq_left h14] at h; unfold tripleAt at h; split_ifs at h <;> (cases h; decide)
  rw [ite_eq_right h14] at h; unfold tripleAt at h; split_ifs at h <;> (cases h; decide)

private theorem shape_lt_56 {r : ℕ} {sh : Bytes × ℕ} (h : Exchange.shape r = some sh) : r < 56 := by
  by_contra hge
  unfold Exchange.shape at h
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h
  split at h <;> first | omega | cases h

/-- For every active slot `j > 0`, its `parentAt st j.val` is also active. -/
theorem parentAt_active (st : Stops) (j : Fin 245) (hj : j.val ≠ 0)
    (ha : slotActive st j = true) :
    slotActive st ⟨parentAt st j.val, (Forest.Derivation.Extended.Schedule.backwards st j.val hj).trans j.isLt⟩ = true := by
  unfold slotActive at ha ⊢
  dsimp only
  unfold parentAt
  have hlt := j.isLt
  by_cases h1 : j.val ≤ 192
  · rw [ite_eq_left h1]; unfold beginAt
    by_cases h2 : j.val < 82
    · rw [ite_eq_left h2]
      have hp82 : j.val - 1 - (if (j.val - 1) % 3 = 2 then 1 else 0) < 82 := by omega
      unfold operation; by_cases hp0 : j.val - 1 - (if (j.val - 1) % 3 = 2 then 1 else 0) = 0
      · rw [ite_eq_left hp0]
      · rw [ite_eq_right hp0, ite_eq_left hp82]; unfold tripleAt; split_ifs <;> rfl
    · rw [ite_eq_right h2]
      by_cases h3 : j.val = 82
      · rw [ite_eq_left h3]; unfold operation; simp [tripleAt]
      · rw [ite_eq_right h3]
        by_cases h4 : j.val ≤ 131
        · rw [ite_eq_left h4]; unfold operation; simp
        · rw [ite_eq_right h4]
          by_cases h5 : j.val ≤ 133
          · rw [ite_eq_left h5]
            have hc : j.val = 132 ∨ j.val = 133 := by omega
            rcases hc with h132 | h133
            · rw [h132]; unfold operation; simp
            · rw [h133]; unfold operation; simp
          · rw [ite_eq_right h5]; unfold operation; simp
  · rw [ite_eq_right h1]
    by_cases h2 : j.val < 204
    · rw [ite_eq_left h2]; unfold middleAt
      have hc : j.val = 193 ∨ j.val = 194 ∨ j.val = 195 ∨ j.val = 196 ∨
          j.val = 197 ∨ j.val = 198 ∨ j.val = 199 ∨ j.val = 200 ∨
          j.val = 201 ∨ j.val = 202 ∨ j.val = 203 := by omega
      rcases hc with h | h | h | h | h | h | h | h | h | h | h <;>
        (rw [h]; unfold operation; simp [tripleAt, foldAt])
    · rw [ite_eq_right h2]; unfold endAt
      by_cases h3 : j.val = 204
      · rw [ite_eq_left h3]; unfold operation; simp [foldAt]
      · rw [ite_eq_right h3]
        by_cases h4 : j.val < 221
        · rw [ite_eq_left h4]
          have hsub : (j.val - 205) / 2 ≤ st.scan.val := by
            unfold operation at ha
            have hn0 : j.val ≠ 0 := by omega
            have hn82 : ¬ j.val < 82 := by omega
            have hn82e : j.val ≠ 82 := by omega
            have hn131 : ¬ j.val < 131 := by omega
            have hn131e : j.val ≠ 131 := by omega
            have hn132 : j.val ≠ 132 := by omega
            have hn133 : j.val ≠ 133 := by omega
            have hn192 : ¬ j.val < 192 := by omega
            have hn192e : j.val ≠ 192 := by omega
            have hn196 : ¬ j.val < 196 := by omega
            have hn200 : ¬ j.val < 200 := by omega
            have hn204 : ¬ j.val < 204 := by omega
            have hn204e : j.val ≠ 204 := by omega
            simp only [hn0, hn82, hn82e, hn131, hn131e, hn132, hn133, hn192, hn192e, hn196,
              hn200, hn204, hn204e, h4, ↓reduceIte, ↓reduceDIte] at ha
            by_contra hgt
            simp only [hgt, ↓reduceIte] at ha
            cases ha
          have hp204 : 204 + 2 * ((j.val - 205) / 2) = 204 ∨
              (204 < 204 + 2 * ((j.val - 205) / 2) ∧ 204 + 2 * ((j.val - 205) / 2) < 221) := by omega
          rcases hp204 with heq | ⟨hgt204, hlt221⟩
          · rw [heq]; unfold operation; simp
          · unfold operation
            have hle_s : (204 + 2 * ((j.val - 205) / 2) - 205) / 2 ≤ st.scan.val := by omega
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_left hlt221, ite_eq_left hle_s]
        · rw [ite_eq_right h4]
          by_cases h5 : j.val = 221
          · rw [ite_eq_left h5]
            have hsc := st.scan.isLt
            unfold operation
            have hle_s : (206 + 2 * st.scan.val - 205) / 2 ≤ st.scan.val := by omega
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hle_s]
          · rw [ite_eq_right h5]
            by_cases h6 : j.val < 224
            · rw [ite_eq_left h6]; unfold operation; simp [tripleAt]
            · rw [ite_eq_right h6]
              have hp221 : j.val - 1 - (if (j.val - 224) % 3 = 2 then 1 else 0) = 223 ∨
                  224 ≤ j.val - 1 - (if (j.val - 224) % 3 = 2 then 1 else 0) := by
                split_ifs <;> omega
              rcases hp221 with heq | hge
              · rw [heq]; rfl
              · unfold operation
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
                unfold tripleAt; split_ifs <;> rfl

/-- For every active slot `j`, `Online.next` succeeds and agrees with `Wire.keyAt` and `replies`. -/
theorem active_slot_key_and_reply
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (j : Fin 245) (ha : slotActive (Online.stops e₀ (replies (honestL pay valid H s) i)) j = true) :
    let req := honestReq pay valid
    let W := honestW pay valid H s
    let L := honestL pay valid H s
    let k := Wire.keyAt L (.inr (i, j))
    Online.next e₀ req W L (.inr (i, j)) = some k ∧
    L (.inr (i, j)) = some (k, H k) ∧
    replies L i j = H k := by
  intro req W L k
  have hneed := honest_needed_all W L i hlive hverd j.val
  have htr_some : (Online.transcript e₀ req W L i j).isSome := by
    unfold Online.transcript
    dsimp only
    unfold slotActive at ha
    cases hop : operation (Online.stops e₀ (replies L i)) j.val with
    | start => rfl
    | reseedAt => rfl
    | readAt tail => rfl
    | skip => rw [hop] at ha; cases ha
    | absorb r =>
      have hr : (Exchange.shape r).isSome := by
        have hrg := operation_absorb_cases (Online.stops e₀ (replies L i)) j.isLt hop
        rcases hrg with ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨h1, h2, _⟩
        · interval_cases r <;> (unfold Exchange.shape; simp)
        · unfold Exchange.shape; simp
        · unfold Exchange.shape; simp
        · unfold Exchange.shape; simp
        · unfold Exchange.shape; simp
        · unfold Exchange.shape; simp
        · unfold Exchange.shape; simp
        · unfold Exchange.shape; simp
        · interval_cases r <;> (unfold Exchange.shape; simp)
      obtain ⟨sh, hsh⟩ := Option.isSome_iff_exists.mp hr
      simp [hsh]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp htr_some
  have hnext : Online.next e₀ req W L (.inr (i, j)) = some b := by
    unfold Online.next; dsimp only; rw [ite_eq_left hneed, hb]
  have hfix := logOf_fixpoint e₀ H (Wire.statement pay) (honestCoeffWitness valid)
    (Helper3.rustActOf (Wire.statement pay).statement (honestCoeffWitness valid))
    (honestValidPayment pay valid) W (.inr (i, j))
  have hL : L = MultiRho3.logOf e₀ H req W := by unfold L honestL; rfl
  have hreq : req = ⟨(Wire.statement pay).bytes,
      realArith e₀ (Wire.statement pay) (honestCoeffWitness valid)
        (Helper3.rustActOf (Wire.statement pay).statement (honestCoeffWitness valid))⟩ := by
    unfold req honestReq; rfl
  dsimp only at hfix
  rw [← hreq, ← hL] at hfix
  rw [hnext, Option.map_some] at hfix
  have hk : k = b := by unfold k Wire.keyAt; rw [hfix]; rfl
  subst hk
  exact ⟨hnext, hfix, by unfold replies answer; rw [hfix]; rfl⟩

/-- Every Merkle tree node in attempt `i` (all 3 trees) is populated in `honestL` with `(k, H k)`. -/
theorem merkle_node_key_and_reply
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (tr : Fin 3) (v : Forest.Vertex) :
    let req := honestReq pay valid
    let W := honestW pay valid H s
    let L := honestL pay valid H s
    let k := Online.treeKey req W L (i, tr) v
    L (.inl ((i, tr), v)) = some (k, H k) ∧
    Wire.keyAt L (.inl ((i, tr), v)) = k ∧
    answer L (.inl ((i, tr), v)) = H k := by
  intro req W L k
  have hneed := honest_needed_all W L i hlive hverd (if tr = 2 then 200 else 0)
  have hnext : Online.next e₀ req W L (.inl ((i, tr), v)) = some k := by
    unfold Online.next; dsimp only; rw [ite_eq_left hneed]
  have hfix := logOf_fixpoint e₀ H (Wire.statement pay) (honestCoeffWitness valid)
    (Helper3.rustActOf (Wire.statement pay).statement (honestCoeffWitness valid))
    (honestValidPayment pay valid) W (.inl ((i, tr), v))
  have hL : L = MultiRho3.logOf e₀ H req W := by unfold L honestL; rfl
  have hreq : req = ⟨(Wire.statement pay).bytes,
      realArith e₀ (Wire.statement pay) (honestCoeffWitness valid)
        (Helper3.rustActOf (Wire.statement pay).statement (honestCoeffWitness valid))⟩ := by
    unfold req honestReq; rfl
  dsimp only at hfix
  rw [← hreq, ← hL] at hfix
  rw [hnext, Option.map_some] at hfix
  exact ⟨hfix, by unfold Wire.keyAt; rw [hfix]; rfl, by unfold answer; rw [hfix]; rfl⟩

/-- Every key in `honestMerkleKeys L i` is either a leaf (`546` or `194` bytes, starting with `0x10`)
or a branch (`66` bytes, starting with `[82, 2]`). -/
theorem merkleKey_shape
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    {k : Bytes} (hk : k ∈ honestMerkleKeys (honestL pay valid H s) i) :
    (k.length ∈ [546, 194, 66]) ∧
    (k.length = 66 → k.take 2 = [82, 2]) ∧
    (k.length ≠ 66 → leaf k) := by
  unfold honestMerkleKeys at hk
  have hk' := List.mem_dedup.mp hk
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hk'
  obtain ⟨tr, kk, d, rfl⟩ := hk'
  let v : Forest.Vertex := Fin.ofNat (2 * V2.Sound.N - 1)
    ((V2.Sound.N + Online.location tr (Wire.indices (honestL pay valid H s) i kk)) / 2 ^ d.val - 1)
  rw [(merkle_node_key_and_reply pay valid H s i hlive hverd tr v).2.1]
  unfold Online.treeKey
  cases hsym : Forest.Derivation.Extended.vertex.symm v with
  | inl u =>
    dsimp only
    have htag : Forest.tag (i, tr) =
        if tr.val = 0 then 0x71 else if tr.val = 1 then 0xf1 else 0x72 := by
      fin_cases tr <;> rfl
    have hlen_leaf : (List.ofFn (leafBytes (honestReq pay valid).arithmetic
        ((honestW pay valid H s).expansion i) (replies (honestL pay valid H s) i) (i, tr) u)).length =
        Forest.width (i, tr) := List.length_ofFn
    have hlen_oct : (octets ((honestW pay valid H s).salt (i, tr) u)).length = 32 := by simp [octets]
    have hlen : ([0x10, Forest.tag (i, tr)] ++
        List.ofFn (leafBytes (honestReq pay valid).arithmetic
          ((honestW pay valid H s).expansion i) (replies (honestL pay valid H s) i) (i, tr) u) ++
        octets ((honestW pay valid H s).salt (i, tr) u)).length =
        2 + Forest.width (i, tr) + 32 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hlen_leaf, hlen_oct]
    fin_cases tr
    · dsimp only at hlen htag ⊢
      have hw : Forest.width (i, ⟨0, by decide⟩) = 512 := rfl
      have h546 : ([0x10, Forest.tag (i, ⟨0, by decide⟩)] ++
          List.ofFn (leafBytes (honestReq pay valid).arithmetic
            ((honestW pay valid H s).expansion i) (replies (honestL pay valid H s) i) (i, ⟨0, by decide⟩) u) ++
          octets ((honestW pay valid H s).salt (i, ⟨0, by decide⟩) u)).length = 546 :=
        hlen.trans (by rw [hw])
      refine ⟨by rw [h546]; decide, fun h66 => by rw [h546] at h66; omega, fun _ => ?_⟩
      unfold Exchange.leaf; rw [h546]; simp; rfl
    · dsimp only at hlen htag ⊢
      have hw : Forest.width (i, ⟨1, by decide⟩) = 160 := rfl
      have h194 : ([0x10, Forest.tag (i, ⟨1, by decide⟩)] ++
          List.ofFn (leafBytes (honestReq pay valid).arithmetic
            ((honestW pay valid H s).expansion i) (replies (honestL pay valid H s) i) (i, ⟨1, by decide⟩) u) ++
          octets ((honestW pay valid H s).salt (i, ⟨1, by decide⟩) u)).length = 194 :=
        hlen.trans (by rw [hw])
      refine ⟨by rw [h194]; decide, fun h66 => by rw [h194] at h66; omega, fun _ => ?_⟩
      unfold Exchange.leaf; rw [h194]; simp; exact Or.inl rfl
    · dsimp only at hlen htag ⊢
      have hw : Forest.width (i, ⟨2, by decide⟩) = 160 := rfl
      have h194 : ([0x10, Forest.tag (i, ⟨2, by decide⟩)] ++
          List.ofFn (leafBytes (honestReq pay valid).arithmetic
            ((honestW pay valid H s).expansion i) (replies (honestL pay valid H s) i) (i, ⟨2, by decide⟩) u) ++
          octets ((honestW pay valid H s).salt (i, ⟨2, by decide⟩) u)).length = 194 :=
        hlen.trans (by rw [hw])
      refine ⟨by rw [h194]; decide, fun h66 => by rw [h194] at h66; omega, fun _ => ?_⟩
      unfold Exchange.leaf; rw [h194]; simp; exact Or.inr rfl
  | inr p =>
    dsimp only
    unfold branch
    have ho1 : (octets (answer (honestL pay valid H s) (.inl ((i, tr), Forest.left p)))).length = 32 := by
      simp [octets]
    have ho2 : (octets (answer (honestL pay valid H s) (.inl ((i, tr), Forest.right p)))).length = 32 := by
      simp [octets]
    have hl66 : ([82, 2] ++ octets (answer (honestL pay valid H s) (.inl ((i, tr), Forest.left p))) ++
        octets (answer (honestL pay valid H s) (.inl ((i, tr), Forest.right p)))).length = 66 := by
      simp only [List.length_append, List.length_cons, List.length_nil, ho1, ho2]
    refine ⟨by rw [hl66]; decide, fun _ => rfl, fun hne => (hne hl66).elim⟩

/-- No key of length in `{2143, 546, 194, 66}` is `framed _ r`. -/
theorem not_framed_of_len_mem {k : Bytes} (h : k.length ∈ [2143, 546, 194, 66]) (r : ℕ) :
    ¬ framed k r := by
  rintro ⟨tag, n, hsh, hlen, _⟩
  have hlt : r < 56 := shape_lt_56 hsh
  have hnot : 38 + tag.length + n ∉ [2143, 546, 194, 66] := by
    interval_cases r <;> (unfold Exchange.shape at hsh; simp at hsh; try (obtain ⟨rfl, rfl⟩ := hsh; decide))
  exact hnot (by rw [← hlen]; exact h)

/-- A Merkle key is never a `StateKey` or `Consumer`. -/
theorem merkleKey_not_state_not_consumer
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    {k : Bytes} (hk : k ∈ honestMerkleKeys (honestL pay valid H s) i) :
    ¬ StateKey k ∧ ¬ Consumer k := by
  obtain ⟨hlen, _, _⟩ := merkleKey_shape pay valid H s i hlive hverd hk
  have hmem4 : k.length ∈ [2143, 546, 194, 66] := List.mem_cons_of_mem 2143 hlen
  have hhdr : header.length = 74 := by decide
  constructor
  · rintro (⟨r, hr⟩ | hadv | ⟨h2143, _⟩)
    · exact not_framed_of_len_mem hmem4 r hr
    · have := congrArg List.length hadv
      simp only [List.length_drop, List.length_singleton] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
      rcases hlen with h | h | h <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
      rcases hlen with h | h | h <;> omega
  · rintro (⟨r, hr⟩ | hadv | ⟨_, hle, _⟩)
    · exact not_framed_of_len_mem hmem4 r hr
    · have := congrArg List.length hadv
      simp only [List.length_drop, List.length_singleton] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
      rcases hlen with h | h | h <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
      rcases hlen with h | h | h <;> omega

/-- Length of `Online.body req W L i r n` equals `n` for every active row `r`. -/
theorem honest_body_length
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (r n : ℕ) (h4 : 4 ∣ n) (h31 : r = 31 → n = 40) (h4r : r = 4 → n = 32) (h33 : r = 33 → n = 272) :
    (Online.body (honestReq pay valid) (honestW pay valid H s) (honestL pay valid H s) i r n).length = n := by
  unfold Online.body
  by_cases hr4 : r = 4
  · rw [ite_eq_left hr4, h4r hr4]; simp [octets]
  · rw [ite_eq_right hr4]
    by_cases hr31 : r = 31
    · rw [ite_eq_left hr31, h31 hr31]; simp
    · rw [ite_eq_right hr31]
      by_cases hr33 : r = 33
      · rw [ite_eq_left hr33, h33 hr33, List.length_append]
        have ho : (octets (root (honestL pay valid H s) i 2)).length = 32 := by simp [octets]
        have hw : (Online.words (honestReq pay valid) (honestW pay valid H s) (honestL pay valid H s) i r 60).length = 240 := by
          unfold Online.words
          exact (Wire.lengthOf _ 4 (fun _ => rfl)).trans (by decide)
        rw [ho, hw]
      · rw [ite_eq_right hr33]
        unfold Online.words
        rw [Wire.lengthOf _ 4 (fun _ => rfl)]
        obtain ⟨k, rfl⟩ := h4
        omega

/-- Exact `Online.transcript` characterization for an active slot `j : Fin 245`. -/
theorem transcript_key_shape
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (j : Fin 245) (ha : slotActive (Online.stops e₀ (replies (honestL pay valid H s) i)) j = true) :
    let req := honestReq pay valid
    let W := honestW pay valid H s
    let L := honestL pay valid H s
    let rawP := replies L i
    let st := Online.stops e₀ rawP
    let k := Wire.keyAt L (.inr (i, j))
    match operation st j.val with
    | .start => k = header ++ publicBytes pay.data pay.envelope ++ octets (root L i 0) ∧ k.length = 2143
    | .reseedAt => ∃ hjne : j.val ≠ 0,
        k = reseed ++ octets (rawP ⟨parentAt st j.val, (Forest.Derivation.Extended.Schedule.backwards st j.val hjne).trans j.isLt⟩) ∧
        k.length = 66 ∧ k.take 2 = reseed.take 2
    | .absorb r => ∃ (hjne : j.val ≠ 0) (tag : Bytes) (n : ℕ), Exchange.shape r = some (tag, n) ∧
        k = octets (rawP ⟨parentAt st j.val, (Forest.Derivation.Extended.Schedule.backwards st j.val hjne).trans j.isLt⟩) ++
          [0, (160 + r).toUInt8] ++ tag ++ le32 n ++ Online.body req W L i r n ∧
        framed k r
    | .readAt tail => ∃ hjne : j.val ≠ 0,
        k = octets (rawP ⟨parentAt st j.val, (Forest.Derivation.Extended.Schedule.backwards st j.val hjne).trans j.isLt⟩) ++ tail ∧
        1 ≤ tail.length ∧ tail.length ≤ 4
    | .skip => False := by
  intro req W L rawP st k
  have hact := active_slot_key_and_reply pay valid H s i hlive hverd j ha
  have hnext := hact.1
  have hneed := honest_needed_all W L i hlive hverd j.val
  unfold Online.next at hnext; dsimp only at hnext
  rw [ite_eq_left hneed] at hnext
  unfold Online.transcript at hnext; dsimp only at hnext
  cases hop : operation st j.val with
  | skip =>
    unfold slotActive at ha; rw [hop] at ha; cases ha
  | start =>
    rw [hop] at hnext
    have hj0 : j.val = 0 := operation_eq_start_imp st hop
    rw [dite_eq_left hj0] at hnext
    have hk : k = initialKey req.publicInput ++ octets (root L i 0) := (Option.some.inj hnext).symm
    have hinit : initialKey req.publicInput = header ++ publicBytes pay.data pay.envelope := by
      unfold initialKey req honestReq; dsimp only; rw [Wire.statementBytes pay]
    rw [hinit] at hk
    refine ⟨hk, ?_⟩
    have ho : (octets (root L i 0)).length = 32 := by simp [octets]
    rw [hk, List.length_append, List.length_append, Pin3Wire.header_length,
        (Exchange.Strict.Run.sizes pay.data pay.envelope).2, ho]
  | reseedAt =>
    rw [hop] at hnext
    have hjne : j.val ≠ 0 := by intro h0; rw [h0] at hop; simp [operation] at hop
    rw [dite_eq_right hjne] at hnext
    have hk : k = reseed ++ octets (rawP ⟨parentAt st j.val, (Forest.Derivation.Extended.Schedule.backwards st j.val hjne).trans j.isLt⟩) :=
      (Option.some.inj hnext).symm
    refine ⟨hjne, hk, ?_, ?_⟩
    · rw [hk, List.length_append]
      have hrl : reseed.length = 34 := by decide
      have hol : (octets (rawP ⟨parentAt st j.val, (Forest.Derivation.Extended.Schedule.backwards st j.val hjne).trans j.isLt⟩)).length = 32 := by
        simp [octets]
      rw [hrl, hol]
    · rw [hk, List.take_append_of_le_length (by decide : 2 ≤ reseed.length)]
  | absorb r =>
    rw [hop] at hnext
    have hjne : j.val ≠ 0 := by intro h0; rw [h0] at hop; simp [operation] at hop
    rw [dite_eq_right hjne] at hnext
    rw [Option.map_eq_some_iff] at hnext
    obtain ⟨⟨tag, n⟩, hsh, hk⟩ := hnext
    dsimp only at hk
    have hlt56 : r < 56 := shape_lt_56 hsh
    have h4n : 4 ∣ n ∧ (r = 31 → n = 40) ∧ (r = 4 → n = 32) ∧ (r = 33 → n = 272) := by
      interval_cases r <;> (unfold Exchange.shape at hsh; simp at hsh; try (obtain ⟨rfl, rfl⟩ := hsh; exact ⟨by decide, by decide, by decide, by decide⟩))
    have hblen : (Online.body req W L i r n).length = n :=
      honest_body_length pay valid H s i r n h4n.1 h4n.2.1 h4n.2.2.1 h4n.2.2.2
    have hkeq : k = octets (rawP ⟨parentAt st j.val, (Forest.Derivation.Extended.Schedule.backwards st j.val hjne).trans j.isLt⟩) ++
        [0, (160 + r).toUInt8] ++ tag ++ le32 n ++ Online.body req W L i r n := by
      simpa only [List.append_assoc] using hk.symm
    refine ⟨hjne, tag, n, hsh, hkeq, tag, n, hsh, ?_, ?_⟩
    · rw [hkeq]; simp [octets, le32, hblen]; omega
    · rw [hkeq]
      have ho : (octets (rawP ⟨parentAt st j.val, (Forest.Derivation.Extended.Schedule.backwards st j.val hjne).trans j.isLt⟩)).length = 32 := by simp [octets]
      have hp : ([0, (160 + r).toUInt8] ++ tag ++ le32 n).length = 6 + tag.length := by simp [le32]; omega
      simp only [List.append_assoc]
      rw [List.drop_left' ho]
      rw [← List.append_assoc [0, (160 + r).toUInt8], ← List.append_assoc ([0, (160 + r).toUInt8] ++ tag)]
      rw [show 6 + tag.length = ([0, (160 + r).toUInt8] ++ tag ++ le32 n).length from hp.symm, List.take_left]
      rfl
  | readAt tail =>
    rw [hop] at hnext
    have hjne : j.val ≠ 0 := by intro h0; rw [h0] at hop; simp [operation] at hop
    rw [dite_eq_right hjne] at hnext
    have hk : k = octets (rawP ⟨parentAt st j.val, (Forest.Derivation.Extended.Schedule.backwards st j.val hjne).trans j.isLt⟩) ++ tail :=
      (Option.some.inj hnext).symm
    have htlen := operation_readAt_props st hop
    exact ⟨hjne, hk, htlen.1, htlen.2.1⟩

/-- No Merkle key equals any active transcript key. -/
theorem merkle_disjoint_transcript
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    {k : Bytes}
    (hm : k ∈ honestMerkleKeys (honestL pay valid H s) i)
    (ht : k ∈ honestTranscriptKeys (honestL pay valid H s) i) : False := by
  obtain ⟨hmlen, hm66, _⟩ := merkleKey_shape pay valid H s i hlive hverd hm
  unfold honestTranscriptKeys at ht
  simp only [List.mem_map] at ht
  obtain ⟨j, hj, rfl⟩ := ht
  have ha := (activeSlots_mem _ j).mp hj
  have hsh := transcript_key_shape pay valid H s i hlive hverd j ha
  dsimp only at hsh
  cases hop : operation (Online.stops e₀ (replies (honestL pay valid H s) i)) j.val with
  | skip => rw [hop] at hsh; exact hsh
  | start =>
    rw [hop] at hsh
    exact absurd hsh.2 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmlen; rcases hmlen with h | h | h <;> omega)
  | reseedAt =>
    rw [hop] at hsh
    obtain ⟨_, _, h66, ht2⟩ := hsh
    have h2 := hm66 h66
    rw [ht2] at h2
    exact absurd h2 (by decide)
  | absorb r =>
    rw [hop] at hsh
    obtain ⟨_, _, _, _, _, hfr⟩ := hsh
    exact not_framed_of_len_mem (List.mem_cons_of_mem 2143 hmlen) _ hfr
  | readAt tail =>
    rw [hop] at hsh
    obtain ⟨_, heq, _, h4⟩ := hsh
    have hl : (Wire.keyAt (honestL pay valid H s) (.inr (i, j))).length = 32 + tail.length := by
      rw [heq, List.length_append]; simp [octets]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmlen
    rcases hmlen with h | h | h <;> omega

/-- Helper: two active slots with the same `operation` and the same `parentAt` are equal. -/
theorem slot_eq_of_op_and_parent (st : Stops) (j₁ j₂ : Fin 245)
    (ha₁ : slotActive st j₁ = true) (_ha₂ : slotActive st j₂ = true)
    (hop : operation st j₁.val = operation st j₂.val)
    (hpar : j₁.val ≠ 0 → j₂.val ≠ 0 → parentAt st j₁.val = parentAt st j₂.val) :
    j₁ = j₂ := by
  have hne_skip : operation st j₁.val ≠ .skip := by
    unfold slotActive at ha₁; cases h : operation st j₁.val <;> simp [h] at ha₁ ⊢
  apply Fin.ext
  have h1 := j₁.isLt; have h2 := j₂.isLt
  -- Check by case split on operation st j₁.val
  cases ho : operation st j₁.val with
  | skip => exact (hne_skip ho).elim
  | start =>
    have hj1 : j₁.val = 0 := operation_eq_start_imp st ho
    have hj2 : j₂.val = 0 := operation_eq_start_imp st (hop.symm.trans ho)
    omega
  | reseedAt =>
    have hj1 : j₁.val = 132 := operation_eq_reseed_imp st ho
    have hj2 : j₂.val = 132 := operation_eq_reseed_imp st (hop.symm.trans ho)
    omega
  | absorb r =>
    have u1 := operation_absorb_cases st h1 ho
    have u2 := operation_absorb_cases st h2 (hop.symm.trans ho)
    rcases u1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;>
      rcases u2 with ⟨_, g⟩ | ⟨_, g⟩ | ⟨_, g⟩ | ⟨_, g⟩ | ⟨_, g⟩ | ⟨_, g⟩ | ⟨_, g⟩ | ⟨_, g⟩ | ⟨_, _, g⟩ <;> omega
  | readAt tail =>
    have hj1 : j₁.val ≠ 0 := by intro h0; rw [h0] at ho; simp [operation] at ho
    have ho2 : operation st j₂.val = .readAt tail := hop.symm.trans ho
    have hj2 : j₂.val ≠ 0 := by intro h0; rw [h0] at ho2; simp [operation] at ho2
    have hp := hpar hj1 hj2
    -- Every `.readAt` child of a given parent `p` has a unique `tail`!
    -- Specifically, `parentAt st n` and `tail` uniquely determine `n`.
    have hdet : ∀ n < 245, operation st n = .readAt tail →
        (tail = [1] ∧ (n < 82 ∧ n = parentAt st n + 1 ∨ n = 194 ∧ parentAt st n = 193 ∨
          (205 ≤ n ∧ n < 221 ∧ n % 2 = 1 ∧ n = parentAt st n + 1) ∨
          n = 222 ∧ parentAt st n = 221 ∨ (224 ≤ n ∧ n = parentAt st n + 1))) ∨
        (tail = [2] ∧ (n < 82 ∧ n = parentAt st n + 2 ∨ n = 192 ∧ parentAt st n = 133 ∨
          n = 195 ∧ parentAt st n = 193 ∨ n = 199 ∧ parentAt st n = 196 ∨
          n = 203 ∧ parentAt st n = 200 ∨ (205 ≤ n ∧ n < 221 ∧ n % 2 = 0 ∧ n = parentAt st n + 2) ∨
          n = 223 ∧ parentAt st n = 221 ∨ (224 ≤ n ∧ n = parentAt st n + 2))) ∨
        (tail.length = 3 ∧ 83 ≤ n ∧ n < 131 ∧ n = 83 + 16 * (tail[1]?.getD 0).toNat + (tail[2]?.getD 0).toNat) ∨
        (tail.length = 4 ∧ n = 131) ∨
        (tail.length = 3 ∧ 134 ≤ n ∧ n < 192 ∧ n = 134 + 2 * ((tail[1]?.getD 0).toNat - 1) + (tail[2]?.getD 0).toNat) ∨
        (tail.length = 2 ∧ ((n = 197 + (tail[1]?.getD 0).toNat ∧ parentAt st n = 196) ∨
          (n = 201 + (tail[1]?.getD 0).toNat ∧ parentAt st n = 200))) := by
      intro n hn heq
      unfold operation at heq
      by_cases hn0 : n = 0
      · rw [ite_eq_left hn0] at heq; cases heq
      rw [ite_eq_right hn0] at heq
      by_cases hn82 : n < 82
      · rw [ite_eq_left hn82] at heq; unfold tripleAt at heq
        split_ifs at heq with hm0 hm1
        · cases heq; left; refine ⟨rfl, Or.inl ⟨hn82, ?_⟩⟩
          unfold parentAt beginAt; rw [ite_eq_left (by omega), ite_eq_left hn82]; split_ifs <;> omega
        · cases heq; right; left; refine ⟨rfl, Or.inl ⟨hn82, ?_⟩⟩
          unfold parentAt beginAt; rw [ite_eq_left (by omega), ite_eq_left hn82]; split_ifs <;> omega
      rw [ite_eq_right hn82] at heq
      by_cases hn82e : n = 82
      · rw [ite_eq_left hn82e] at heq; cases heq
      rw [ite_eq_right hn82e] at heq
      by_cases hn131 : n < 131
      · rw [dite_eq_left hn131] at heq; dsimp only at heq
        split_ifs at heq with hle
        cases heq; right; right; left
        refine ⟨rfl, by omega, hn131, ?_⟩
        simp; omega
      rw [dite_eq_right hn131] at heq
      by_cases hn131e : n = 131
      · rw [ite_eq_left hn131e] at heq; cases heq; right; right; right; left; exact ⟨by simp, hn131e⟩
      rw [ite_eq_right hn131e] at heq
      by_cases hn132 : n = 132
      · rw [ite_eq_left hn132] at heq; cases heq
      rw [ite_eq_right hn132] at heq
      by_cases hn133 : n = 133
      · rw [ite_eq_left hn133] at heq; cases heq
      rw [ite_eq_right hn133] at heq
      by_cases hn192 : n < 192
      · rw [ite_eq_left hn192] at heq; cases heq; right; right; right; right; left
        refine ⟨rfl, by omega, hn192, ?_⟩
        simp; omega
      rw [ite_eq_right hn192] at heq
      by_cases hn192e : n = 192
      · rw [ite_eq_left hn192e] at heq; cases heq; right; left; refine ⟨rfl, Or.inr (Or.inl ⟨hn192e, ?_⟩)⟩
        rw [hn192e]; rfl
      rw [ite_eq_right hn192e] at heq
      by_cases hn196 : n < 196
      · rw [ite_eq_left hn196] at heq; unfold tripleAt at heq
        have hc : n = 193 ∨ n = 194 ∨ n = 195 := by omega
        rcases hc with rfl | rfl | rfl <;> simp at heq
        · cases heq; left; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · cases heq; right; left; exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      rw [ite_eq_right hn196] at heq
      by_cases hn200 : n < 200
      · rw [ite_eq_left hn200] at heq; unfold foldAt at heq
        have hc : n = 196 ∨ n = 197 ∨ n = 198 ∨ n = 199 := by omega
        rcases hc with rfl | rfl | rfl | rfl <;> simp at heq
        · cases heq; right; right; right; right; right; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        · cases heq; right; right; right; right; right; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        · cases heq; right; left; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      rw [ite_eq_right hn200] at heq
      by_cases hn204 : n < 204
      · rw [ite_eq_left hn204] at heq; unfold foldAt at heq
        have hc : n = 200 ∨ n = 201 ∨ n = 202 ∨ n = 203 := by omega
        rcases hc with rfl | rfl | rfl | rfl <;> simp at heq
        · cases heq; right; right; right; right; right; exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
        · cases heq; right; right; right; right; right; exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
        · cases heq; right; left; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
      rw [ite_eq_right hn204] at heq
      by_cases hn204e : n = 204
      · rw [ite_eq_left hn204e] at heq; cases heq
      rw [ite_eq_right hn204e] at heq
      by_cases hn221 : n < 221
      · rw [ite_eq_left hn221] at heq
        split_ifs at heq with hle hmod
        · cases heq; left; refine ⟨rfl, Or.inr (Or.inr (Or.inl ⟨by omega, hn221, hmod, ?_⟩))⟩
          unfold parentAt endAt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hn221]; omega
        · cases heq; right; left; refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hn221, by omega, ?_⟩)))))⟩
          unfold parentAt endAt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hn221]; omega
      rw [ite_eq_right hn221] at heq
      by_cases hn224 : n < 224
      · rw [ite_eq_left hn224] at heq; unfold tripleAt at heq
        have hc : n = 221 ∨ n = 222 ∨ n = 223 := by omega
        rcases hc with rfl | rfl | rfl <;> simp at heq
        · cases heq; left; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        · cases heq; right; left; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩
      rw [ite_eq_right hn224] at heq; unfold tripleAt at heq
      split_ifs at heq with hm0 hm1
      · cases heq; left; refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩)))⟩
        unfold parentAt endAt
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        split_ifs <;> omega
      · cases heq; right; left; refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))))))⟩
        unfold parentAt endAt
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        split_ifs <;> omega
    have d1 := hdet j₁.val h1 ho
    have d2 := hdet j₂.val h2 ho2
    rcases d1 with ⟨ht1, h1'⟩ | ⟨ht1, h1'⟩ | ⟨ht1, h1a, h1b, h1c⟩ | ⟨ht1, h1e⟩ | ⟨ht1, h1a, h1b, h1c⟩ | ⟨ht1, h1'⟩
    · rcases d2 with ⟨_, h2'⟩ | ⟨ht2, _⟩ | ⟨ht2, _, _, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _, _, _⟩ | ⟨ht2, _⟩
      · rcases h1' with ⟨_, e1⟩ | ⟨e1, p1⟩ | ⟨_, _, _, e1⟩ | ⟨e1, p1⟩ | ⟨_, e1⟩ <;>
          rcases h2' with ⟨_, e2⟩ | ⟨e2, p2⟩ | ⟨_, _, _, e2⟩ | ⟨e2, p2⟩ | ⟨_, e2⟩ <;> omega
      · rw [ht1] at ht2; simp at ht2
      · rw [ht1] at ht2; simp at ht2
      · rw [ht1] at ht2; simp at ht2
      · rw [ht1] at ht2; simp at ht2
      · rw [ht1] at ht2; simp at ht2
    · rcases d2 with ⟨ht2, _⟩ | ⟨_, h2'⟩ | ⟨ht2, _, _, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _, _, _⟩ | ⟨ht2, _⟩
      · rw [ht1] at ht2; simp at ht2
      · rcases h1' with ⟨_, e1⟩ | ⟨e1, p1⟩ | ⟨e1, p1⟩ | ⟨e1, p1⟩ | ⟨e1, p1⟩ | ⟨_, _, _, e1⟩ | ⟨e1, p1⟩ | ⟨_, e1⟩ <;>
          rcases h2' with ⟨_, e2⟩ | ⟨e2, p2⟩ | ⟨e2, p2⟩ | ⟨e2, p2⟩ | ⟨e2, p2⟩ | ⟨_, _, _, e2⟩ | ⟨e2, p2⟩ | ⟨_, e2⟩ <;> omega
      · rw [ht1] at ht2; simp at ht2
      · rw [ht1] at ht2; simp at ht2
      · rw [ht1] at ht2; simp at ht2
      · rw [ht1] at ht2; simp at ht2
    · rcases d2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, _, _, h2c⟩ | ⟨ht2, _⟩ | ⟨_, h2a, h2b, _⟩ | ⟨ht2, _⟩
      · rw [ht2] at ht1; simp at ht1
      · rw [ht2] at ht1; simp at ht1
      · omega
      · omega
      · have hp1 : parentAt st j₁.val = 82 := by unfold parentAt beginAt; split_ifs <;> omega
        have hp2 : parentAt st j₂.val = 133 := by unfold parentAt beginAt; split_ifs <;> omega
        omega
      · omega
    · rcases d2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _, _, _⟩ | ⟨_, h2e⟩ | ⟨ht2, _, _, _⟩ | ⟨ht2, _⟩
      · rw [ht2] at ht1; simp at ht1
      · rw [ht2] at ht1; simp at ht1
      · omega
      · omega
      · omega
      · omega
    · rcases d2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, h2a, h2b, _⟩ | ⟨ht2, _⟩ | ⟨_, _, _, h2c⟩ | ⟨ht2, _⟩
      · rw [ht2] at ht1; simp at ht1
      · rw [ht2] at ht1; simp at ht1
      · have hp1 : parentAt st j₁.val = 133 := by unfold parentAt beginAt; split_ifs <;> omega
        have hp2 : parentAt st j₂.val = 82 := by unfold parentAt beginAt; split_ifs <;> omega
        omega
      · omega
      · omega
      · omega
    · rcases d2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _, _, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _, _, _⟩ | ⟨_, h2'⟩
      · rw [ht2] at ht1; simp at ht1
      · rw [ht2] at ht1; simp at ht1
      · omega
      · omega
      · omega
      · rcases h1' with ⟨e1, p1⟩ | ⟨e1, p1⟩ <;> rcases h2' with ⟨e2, p2⟩ | ⟨e2, p2⟩ <;> omega

/-- Under `Set.InjOn H {k | k ∈ honestKeys L i}`, distinct active transcript slots have
distinct keys. -/
theorem transcript_key_inj
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    ∀ j₁ j₂ : Fin 245,
      slotActive (Online.stops e₀ (replies (honestL pay valid H s) i)) j₁ = true →
      slotActive (Online.stops e₀ (replies (honestL pay valid H s) i)) j₂ = true →
      Wire.keyAt (honestL pay valid H s) (.inr (i, j₁)) =
        Wire.keyAt (honestL pay valid H s) (.inr (i, j₂)) →
      j₁ = j₂ := by
  let L := honestL pay valid H s
  let st := Online.stops e₀ (replies L i)
  have hmem : ∀ j : Fin 245, slotActive st j = true → Wire.keyAt L (.inr (i, j)) ∈ honestKeys L i := by
    intro j ha
    unfold honestKeys honestTranscriptKeys
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j, (activeSlots_mem st j).mpr ha, rfl⟩)
  -- Strong induction on `max j₁.val j₂.val`
  suffices h : ∀ M : ℕ, ∀ j₁ j₂ : Fin 245, j₁.val ≤ M → j₂.val ≤ M →
      slotActive st j₁ = true → slotActive st j₂ = true →
      Wire.keyAt L (.inr (i, j₁)) = Wire.keyAt L (.inr (i, j₂)) → j₁ = j₂ by
    intro j₁ j₂ ha₁ ha₂ heq
    exact h (max j₁.val j₂.val) j₁ j₂ (le_max_left _ _) (le_max_right _ _) ha₁ ha₂ heq
  intro M
  induction M with
  | zero =>
    intro j₁ j₂ h1 h2 _ _ _
    exact Fin.ext (by omega)
  | succ M ih =>
    intro j₁ j₂ h1 h2 ha₁ ha₂ heq
    have hsh₁ := transcript_key_shape pay valid H s i hlive hverd j₁ ha₁
    have hsh₂ := transcript_key_shape pay valid H s i hlive hverd j₂ ha₂
    dsimp only at hsh₁ hsh₂
    have hop_eq : operation st j₁.val = operation st j₂.val := by
      have habs_ne_read : ∀ (jA jB : Fin 245) (rA : ℕ) (tB : Bytes),
          operation st jA.val = .absorb rA → operation st jB.val = .readAt tB →
          (∃ (hjne : jA.val ≠ 0) (tag : Bytes) (n : ℕ), Exchange.shape rA = some (tag, n) ∧
            Wire.keyAt L (.inr (i, jA)) =
              octets (replies L i ⟨parentAt st jA.val, (Forest.Derivation.Extended.Schedule.backwards st jA.val hjne).trans jA.isLt⟩) ++
                [0, (160 + rA).toUInt8] ++ tag ++ le32 n ++ Online.body (honestReq pay valid) (honestW pay valid H s) L i rA n ∧
            framed (Wire.keyAt L (.inr (i, jA))) rA) →
          (∃ hjne : jB.val ≠ 0, Wire.keyAt L (.inr (i, jB)) =
              octets (replies L i ⟨parentAt st jB.val, (Forest.Derivation.Extended.Schedule.backwards st jB.val hjne).trans jB.isLt⟩) ++ tB ∧
              1 ≤ tB.length ∧ tB.length ≤ 4) →
          Wire.keyAt L (.inr (i, jA)) = Wire.keyAt L (.inr (i, jB)) → False := by
        intro jA jB rA tB _ hoB ⟨hjneA, _, _, _, eA, _⟩ ⟨hjneB, eB, _, _⟩ hAB
        have hb32 : (Wire.keyAt L (.inr (i, jA)))[32]? = some 0 := by
          rw [eA]; simp only [List.append_assoc]
          have ho : (octets (replies L i ⟨parentAt st jA.val, (Forest.Derivation.Extended.Schedule.backwards st jA.val hjneA).trans jA.isLt⟩)).length = 32 := by simp [octets]
          rw [List.getElem?_append_right (by omega), ho]; rfl
        have hb32' : (Wire.keyAt L (.inr (i, jB)))[32]? = tB.head? := by
          rw [eB]
          have ho : (octets (replies L i ⟨parentAt st jB.val, (Forest.Derivation.Extended.Schedule.backwards st jB.val hjneB).trans jB.isLt⟩)).length = 32 := by simp [octets]
          rw [List.getElem?_append_right (by omega), ho, Nat.sub_self, List.head?_eq_getElem?]
        rw [hAB, hb32'] at hb32
        exact (operation_readAt_props st hoB).2.2 hb32
      cases ho1 : operation st j₁.val with
      | skip => rw [ho1] at hsh₁; exact hsh₁.elim
      | start =>
        rw [ho1] at hsh₁
        cases ho2 : operation st j₂.val with
        | skip => rw [ho2] at hsh₂; exact hsh₂.elim
        | start => rfl
        | reseedAt =>
          rw [ho2] at hsh₂; obtain ⟨_, _, h66, _⟩ := hsh₂; exfalso
          have hlen := congrArg List.length heq
          rw [hsh₁.2, h66] at hlen; omega
        | absorb r₂ =>
          rw [ho2] at hsh₂; exfalso; obtain ⟨_, _, _, _, _, hfr⟩ := hsh₂
          exact not_framed_of_len_mem (by rw [← heq, hsh₁.2]; simp) _ hfr
        | readAt t₂ =>
          rw [ho2] at hsh₂; exfalso; obtain ⟨_, e2, _, l4⟩ := hsh₂
          have hl : (Wire.keyAt L (.inr (i, j₂))).length = 32 + t₂.length := by rw [e2, List.length_append]; simp [octets]
          have hlen := congrArg List.length heq
          rw [hsh₁.2, hl] at hlen; omega
      | reseedAt =>
        rw [ho1] at hsh₁
        obtain ⟨_, _, h66₁, _⟩ := hsh₁
        cases ho2 : operation st j₂.val with
        | skip => rw [ho2] at hsh₂; exact hsh₂.elim
        | start =>
          rw [ho2] at hsh₂; exfalso
          have hlen := congrArg List.length heq
          rw [h66₁, hsh₂.2] at hlen; omega
        | reseedAt => rfl
        | absorb r₂ =>
          rw [ho2] at hsh₂; exfalso; obtain ⟨_, _, _, _, _, hfr⟩ := hsh₂
          exact not_framed_of_len_mem (by rw [← heq, h66₁]; simp) _ hfr
        | readAt t₂ =>
          rw [ho2] at hsh₂; exfalso; obtain ⟨_, e2, _, l4⟩ := hsh₂
          have hl : (Wire.keyAt L (.inr (i, j₂))).length = 32 + t₂.length := by rw [e2, List.length_append]; simp [octets]
          have hlen := congrArg List.length heq
          rw [h66₁, hl] at hlen; omega
      | absorb r₁ =>
        rw [ho1] at hsh₁
        cases ho2 : operation st j₂.val with
        | skip => rw [ho2] at hsh₂; exact hsh₂.elim
        | start =>
          rw [ho2] at hsh₂; exfalso; obtain ⟨_, _, _, _, _, hfr⟩ := hsh₁
          exact not_framed_of_len_mem (by rw [heq, hsh₂.2]; simp) _ hfr
        | reseedAt =>
          rw [ho2] at hsh₂; exfalso; obtain ⟨_, _, _, _, _, hfr⟩ := hsh₁; obtain ⟨_, _, h66₂, _⟩ := hsh₂
          exact not_framed_of_len_mem (by rw [heq, h66₂]; simp) _ hfr
        | absorb r₂ =>
          rw [ho2] at hsh₂
          obtain ⟨hjne1, _, _, hsh_r1, e1, _⟩ := hsh₁
          obtain ⟨hjne2, _, _, hsh_r2, e2, _⟩ := hsh₂
          have hb33 : (Wire.keyAt L (.inr (i, j₁)))[33]? = some (160 + r₁).toUInt8 := by
            rw [e1]; simp only [List.append_assoc]
            have ho : (octets (replies L i ⟨parentAt st j₁.val, (Forest.Derivation.Extended.Schedule.backwards st j₁.val hjne1).trans j₁.isLt⟩)).length = 32 := by simp [octets]
            rw [List.getElem?_append_right (by rw [ho]; decide), ho]; rfl
          have hb33' : (Wire.keyAt L (.inr (i, j₂)))[33]? = some (160 + r₂).toUInt8 := by
            rw [e2]; simp only [List.append_assoc]
            have ho : (octets (replies L i ⟨parentAt st j₂.val, (Forest.Derivation.Extended.Schedule.backwards st j₂.val hjne2).trans j₂.isLt⟩)).length = 32 := by simp [octets]
            rw [List.getElem?_append_right (by rw [ho]; decide), ho]; rfl
          rw [heq, hb33'] at hb33
          have hlt1 := shape_lt_56 hsh_r1
          have hlt2 := shape_lt_56 hsh_r2
          have htonat := congrArg UInt8.toNat (Option.some.inj hb33)
          simp only [V2.Refine.nat8] at htonat
          have hr_eq : r₁ = r₂ := by omega
          rw [hr_eq]
        | readAt t₂ =>
          rw [ho2] at hsh₂
          exact (habs_ne_read j₁ j₂ r₁ t₂ ho1 ho2 hsh₁ hsh₂ heq).elim
      | readAt t₁ =>
        rw [ho1] at hsh₁
        cases ho2 : operation st j₂.val with
        | skip => rw [ho2] at hsh₂; exact hsh₂.elim
        | start =>
          rw [ho2] at hsh₂; exfalso; obtain ⟨_, e1, _, l4⟩ := hsh₁
          have hl : (Wire.keyAt L (.inr (i, j₁))).length = 32 + t₁.length := by rw [e1, List.length_append]; simp [octets]
          have hlen := congrArg List.length heq
          rw [hl, hsh₂.2] at hlen; omega
        | reseedAt =>
          rw [ho2] at hsh₂; exfalso; obtain ⟨_, e1, _, l4⟩ := hsh₁; obtain ⟨_, _, h66₂, _⟩ := hsh₂
          have hl : (Wire.keyAt L (.inr (i, j₁))).length = 32 + t₁.length := by rw [e1, List.length_append]; simp [octets]
          have hlen := congrArg List.length heq
          rw [hl, h66₂] at hlen; omega
        | absorb r₂ =>
          rw [ho2] at hsh₂
          exact (habs_ne_read j₂ j₁ r₂ t₁ ho2 ho1 hsh₂ hsh₁ heq.symm).elim
        | readAt t₂ =>
          rw [ho2] at hsh₂
          obtain ⟨_, e1, _, _⟩ := hsh₁; obtain ⟨_, e2, _, _⟩ := hsh₂
          have hdrop := congrArg (List.drop 32) heq
          rw [e1, e2, List.drop_left' (by simp [octets]), List.drop_left' (by simp [octets])] at hdrop
          rw [hdrop]
    apply slot_eq_of_op_and_parent st j₁ j₂ ha₁ ha₂ hop_eq
    intro hj1 hj2
    let p₁ : Fin 245 := ⟨parentAt st j₁.val, (Forest.Derivation.Extended.Schedule.backwards st j₁.val hj1).trans j₁.isLt⟩
    let p₂ : Fin 245 := ⟨parentAt st j₂.val, (Forest.Derivation.Extended.Schedule.backwards st j₂.val hj2).trans j₂.isLt⟩
    have hp1_act := parentAt_active st j₁ hj1 ha₁
    have hp2_act := parentAt_active st j₂ hj2 ha₂
    have hrep_eq : replies L i p₁ = replies L i p₂ := by
      cases ho1 : operation st j₁.val with
      | skip => rw [ho1] at hsh₁; exact hsh₁.elim
      | start => exact absurd (operation_eq_start_imp st ho1) hj1
      | reseedAt =>
        rw [ho1] at hsh₁
        have ho2 : operation st j₂.val = .reseedAt := hop_eq.symm.trans ho1
        rw [ho2] at hsh₂
        obtain ⟨_, e1, _, _⟩ := hsh₁; obtain ⟨_, e2, _, _⟩ := hsh₂
        have hd := congrArg (fun bs => digest bs 34) heq
        rw [e1, e2] at hd
        have hl : reseed.length = 34 := by decide
        simpa only [← hl, List.append_nil] using (Forest.recover reseed [] _).symm.trans (hd.trans (Forest.recover reseed [] _))
      | absorb r₁ =>
        rw [ho1] at hsh₁
        have ho2 : operation st j₂.val = .absorb r₁ := hop_eq.symm.trans ho1
        rw [ho2] at hsh₂
        obtain ⟨_, _, _, _, e1, _⟩ := hsh₁; obtain ⟨_, _, _, _, e2, _⟩ := hsh₂
        have hd := congrArg (fun bs => digest bs 0) heq
        rw [e1, e2] at hd
        simp only [List.append_assoc] at hd
        exact (Forest.recover [] _ _).symm.trans (hd.trans (Forest.recover [] _ _))
      | readAt t₁ =>
        rw [ho1] at hsh₁
        have ho2 : operation st j₂.val = .readAt t₁ := hop_eq.symm.trans ho1
        rw [ho2] at hsh₂
        obtain ⟨_, e1, _, _⟩ := hsh₁; obtain ⟨_, e2, _, _⟩ := hsh₂
        have hd := congrArg (fun bs => digest bs 0) heq
        rw [e1, e2] at hd
        exact (Forest.recover [] _ _).symm.trans (hd.trans (Forest.recover [] _ _))
    have hr1 := (active_slot_key_and_reply pay valid H s i hlive hverd p₁ hp1_act).2.2
    have hr2 := (active_slot_key_and_reply pay valid H s i hlive hverd p₂ hp2_act).2.2
    rw [hr1, hr2] at hrep_eq
    have hkeq := hinj (hmem p₁ hp1_act) (hmem p₂ hp2_act) hrep_eq
    have hpeq := ih p₁ p₂
      (by have := Forest.Derivation.Extended.Schedule.backwards st j₁.val hj1; change parentAt st j₁.val ≤ M; omega)
      (by have := Forest.Derivation.Extended.Schedule.backwards st j₂.val hj2; change parentAt st j₂.val ≤ M; omega)
      hp1_act hp2_act hkeq
    exact congrArg Fin.val hpeq

theorem honestKeys_nodup
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    (honestKeys (honestL pay valid H s) i).Nodup := by
  unfold honestKeys
  rw [List.nodup_append]
  refine ⟨by unfold honestMerkleKeys; exact List.nodup_dedup _, ?_, fun a hm b ht heq => merkle_disjoint_transcript pay valid H s i hlive hverd hm (heq ▸ ht)⟩
  unfold honestTranscriptKeys
  refine (List.nodup_map_iff_inj_on (activeSlots_nodup _)).mpr ?_
  intro j₁ hj₁ j₂ hj₂ heq
  exact transcript_key_inj pay valid H s i hlive hverd hinj j₁ j₂
    ((activeSlots_mem _ j₁).mp hj₁) ((activeSlots_mem _ j₂).mp hj₂) heq

/-! ### 5. Basic accessors for `honestTrace` and `CleanTrace` -/

theorem honestKeys_length (L : Online.Log) (i : Fin 8) :
    (honestKeys L i).length =
      (honestMerkleKeys L i).length + (activeSlots (Online.stops e₀ (replies L i))).length := by
  unfold honestKeys honestTranscriptKeys
  rw [List.length_append, List.length_map]

theorem honestTrace_length (H : MultiRho3.Hash) (L : Online.Log) (i : Fin 8) :
    (honestTrace H L i).length = (honestKeys L i).length := by
  unfold honestTrace Refine.history; simp

theorem honestTrace_entry (H : MultiRho3.Hash) (L : Online.Log) (i : Fin 8)
    (a : Fin (honestKeys L i).length) :
    Exchange.entry (honestTrace H L i) a = some ((honestKeys L i)[a.val], H ((honestKeys L i)[a.val])) := by
  have ha := a.isLt
  unfold Exchange.entry honestTrace Refine.history Refine.event
  rw [← List.map_drop, List.head?_map, List.head?_drop,
      List.getElem?_eq_getElem (by rw [List.length_reverse]; omega), List.getElem_reverse]
  have hidx : (honestKeys L i).length - 1 - ((honestKeys L i).length - (a.val + 1)) = a.val := by omega
  simp only [hidx, Function.comp_apply, refine_value_block, Option.map_some]

theorem honestTrace_mem_iff (H : MultiRho3.Hash) (L : Online.Log) (i : Fin 8)
    (k : Bytes) (d : Digest) :
    (k, d) ∈ honestTrace H L i ↔ k ∈ honestKeys L i ∧ d = H k := by
  unfold honestTrace Refine.history Refine.event
  simp only [List.mem_map, List.mem_reverse, Function.comp_apply, refine_value_block, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk', rfl, rfl⟩; exact ⟨hk', rfl⟩
  · rintro ⟨hk, rfl⟩; exact ⟨k, hk, rfl, rfl⟩

theorem honestTrace_fresh
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H s) i})
    (a : Fin (honestKeys (honestL pay valid H s) i).length) :
    Fresh (honestTrace H (honestL pay valid H s) i) a
      ((honestKeys (honestL pay valid H s) i)[a.val])
      (H ((honestKeys (honestL pay valid H s) i)[a.val])) := by
  let L := honestL pay valid H s
  refine ⟨honestTrace_entry H L i a, ?_⟩
  rw [List.lookup_eq_none_iff]
  intro p hp
  have hnd := honestKeys_nodup pay valid H s i hlive hverd hinj
  unfold beforeRead honestTrace Refine.history Refine.event at hp
  rw [← List.map_drop, List.mem_map] at hp
  obtain ⟨k', hk', rfl⟩ := hp
  have hk'_mem : k' ∈ (honestKeys L i).take a.val := by
    have ha : a.val < (honestKeys L i).length := a.isLt
    have htk : ((honestKeys L i).take a.val).length = a.val := by rw [List.length_take]; omega
    have hrev : (honestKeys L i).reverse.drop ((honestKeys L i).length - a.val) =
        ((honestKeys L i).take a.val).reverse := by
      apply List.ext_getElem
      · rw [List.length_drop, List.length_reverse, List.length_reverse, htk]; omega
      · intro idx hi1 hi2
        rw [List.getElem_drop, List.getElem_reverse, List.getElem_reverse, List.getElem_take]
        congr 1; rw [List.length_reverse, htk] at hi2; rw [htk]; omega
    rw [hrev, List.mem_reverse] at hk'
    exact hk'
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hk'_mem
  rw [List.getElem_take] at *
  have hba : b < a.val := by simp at hb; omega
  rw [bne_iff_ne]
  intro heq
  have := (List.Nodup.getElem_inj_iff hnd).mp heq
  omega

theorem honestTrace_lookup (H : MultiRho3.Hash) (L : Online.Log) (i : Fin 8)
    {k : Bytes} (hk : k ∈ honestKeys L i) :
    (honestTrace H L i).lookup k = some (H k) := by
  have haux : ∀ (xs : List Bytes), k ∈ xs →
      (xs.map fun b => (b, H b)).lookup k = some (H k) := by
    intro xs hmem
    induction xs with
    | nil => cases hmem
    | cons x rest ih =>
      simp only [List.map_cons, List.lookup_cons]
      by_cases hx : k == x
      · rw [hx]; simp [beq_iff_eq.mp hx]
      · simp only [hx]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · simp at hx
        · exact ih hrest
  unfold honestTrace Refine.history Refine.event
  have hfn : (fun b => (b, Refine.value ((V2.Coupling.block ∘ H) b))) = fun b => (b, H b) :=
    funext fun b => by simp only [Function.comp_apply, refine_value_block]
  rw [hfn]
  exact haux (honestKeys L i).reverse (List.mem_reverse.mpr hk)

/-- Index of an active transcript slot `j` inside `honestKeys L i`. -/
def slotPos (L : Online.Log) (i : Fin 8) (j : Fin 245)
    (ha : slotActive (Online.stops e₀ (replies L i)) j = true) :
    Fin (honestKeys L i).length :=
  let acts := activeSlots (Online.stops e₀ (replies L i))
  let idx := acts.idxOf j
  have hlt : idx < acts.length := List.idxOf_lt_length_iff.mpr ((activeSlots_mem _ j).mpr ha)
  ⟨(honestMerkleKeys L i).length + idx, by
    unfold honestKeys honestTranscriptKeys; rw [List.length_append, List.length_map]
    change (honestMerkleKeys L i).length + idx < (honestMerkleKeys L i).length + acts.length
    omega⟩

theorem honestKeys_slotPos (L : Online.Log) (i : Fin 8) (j : Fin 245)
    (ha : slotActive (Online.stops e₀ (replies L i)) j = true) :
    (honestKeys L i)[(slotPos L i j ha).val] = Wire.keyAt L (.inr (i, j)) := by
  unfold slotPos honestKeys honestTranscriptKeys
  dsimp only
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left, List.getElem_map]
  rw [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((activeSlots_mem _ j).mpr ha))]

theorem slotPos_lt_of_lt (L : Online.Log) (i : Fin 8) {j₁ j₂ : Fin 245}
    (ha₁ : slotActive (Online.stops e₀ (replies L i)) j₁ = true)
    (ha₂ : slotActive (Online.stops e₀ (replies L i)) j₂ = true)
    (hlt : j₁ < j₂) :
    slotPos L i j₁ ha₁ < slotPos L i j₂ ha₂ := by
  let acts := activeSlots (Online.stops e₀ (replies L i))
  have hpw := activeSlots_sorted (Online.stops e₀ (replies L i))
  have h1 : acts.idxOf j₁ < acts.length := List.idxOf_lt_length_iff.mpr ((activeSlots_mem _ j₁).mpr ha₁)
  have h2 : acts.idxOf j₂ < acts.length := List.idxOf_lt_length_iff.mpr ((activeSlots_mem _ j₂).mpr ha₂)
  change (honestMerkleKeys L i).length + acts.idxOf j₁ < (honestMerkleKeys L i).length + acts.idxOf j₂
  suffices hidx : acts.idxOf j₁ < acts.idxOf j₂ by omega
  by_contra hge
  have hle : acts.idxOf j₂ ≤ acts.idxOf j₁ := by omega
  rcases Nat.eq_or_lt_of_le hle with heq | hgt
  · have e1 : acts[acts.idxOf j₁]'h1 = j₁ := List.getElem_idxOf h1
    have e2 : acts[acts.idxOf j₂]'h2 = j₂ := List.getElem_idxOf h2
    have e12 : acts[acts.idxOf j₂]'h2 = acts[acts.idxOf j₁]'h1 := by congr 1
    exact (ne_of_lt hlt) (e1.symm.trans (e12.symm.trans e2))
  · have hlt' := (List.pairwise_iff_getElem.mp hpw) _ _ h2 h1 hgt
    rw [List.getElem_idxOf h2, List.getElem_idxOf h1] at hlt'
    exact absurd (lt_trans hlt hlt') (lt_irrefl _)

attribute [local irreducible] slotPos

/-- Abstract elimination of `route bF t a = some res` (keeps `basisF` out of concrete trace proofs). -/
private theorem route_some_elim {Q : ℕ} (t : Trace) (a : Fin Q) (k : Bytes) (d : Digest)
    (res : Reservoir bF Q)
    (he : Exchange.entry t a = some (k, d))
    (hr : route bF t a = some res) :
    ∃ pos r n, Exchange.locate (beforeRead t a) (digest k 0) 0 8 = some (pos, r, n) ∧
      Exchange.slot bF r (k.drop 32) n = some res.2 ∧ pos < a.val := by
  unfold route at hr
  rw [he] at hr
  simp only [Option.bind_eq_bind, Option.bind_some] at hr
  cases hloc : Exchange.locate (beforeRead t a) (digest k 0) 0 8 with
  | none => rw [hloc] at hr; simp at hr
  | some v =>
    rcases v with ⟨pos, r, n⟩
    rw [hloc] at hr; simp only [Option.bind_some] at hr
    cases hsl : Exchange.slot bF r (k.drop 32) n with
    | none => rw [hsl] at hr; simp at hr
    | some addr =>
      rw [hsl] at hr; simp only [Option.bind_some] at hr
      split_ifs at hr with hlt
      have haddr : addr = res.2 := (Prod.mk.inj (Option.some.inj hr)).2
      rw [haddr] at hsl
      exact ⟨pos, r, n, rfl, hsl, hlt⟩

/-- Abstract `route = none ∧ assignment = none` whenever `position` returns `none`. -/
private theorem route_none_of_entry_pos_none {Q : ℕ} (t : Trace) (a : Fin Q) (k : Bytes) (d : Digest)
    (he : Exchange.entry t a = some (k, d))
    (hpos : ∀ r n, Exchange.position r (k.drop 32) n = none) :
    route bF t a = none ∧ assignment bF t a = none := by
  have hrt : route bF t a = none := by
    unfold route; rw [he]; simp only [Option.bind_eq_bind, Option.bind_some]
    cases Exchange.locate (beforeRead t a) (digest k 0) 0 8 with
    | none => rfl
    | some v =>
      rcases v with ⟨_, r, n⟩
      simp only [Option.bind_some]
      have hs : Exchange.slot bF r (k.drop 32) n = none := by unfold Exchange.slot; rw [hpos r n]; rfl
      rw [hs]; rfl
  refine ⟨hrt, ?_⟩
  unfold assignment; rw [hrt]; split_ifs <;> rfl

private theorem pos_of_head_ne_one (r n : ℕ) (b : UInt8) (tl : List UInt8) (hb : b ≠ 1) :
    Exchange.position r (b :: tl) n = none := by
  unfold Exchange.position
  split
  · next h => exact absurd (List.cons.inj h).1 hb
  · next h => exact absurd (List.cons.inj h).1 hb
  · next h => exact absurd (List.cons.inj h).1 hb
  · rfl

private theorem pos_of_len_ge4 (r n : ℕ) (xs : Bytes) (hl : 4 ≤ xs.length) :
    Exchange.position r xs n = none := by
  unfold Exchange.position
  split
  · simp at hl
  · simp at hl
  · simp at hl
  · rfl

/-- Abstract elimination of `Exchange.slot bF r suffix n = some s` (keeps `basisF` out of case splits). -/
private theorem slot_some_elim {r n : ℕ} {suffix : Bytes} {s : Slot bF}
    (h : Exchange.slot bF r suffix n = some s) :
    ∃ i j, Exchange.position r suffix n = some (i, j) ∧
      s.1 = (stageOf r).1 ∧ s.2.1.val = i ∧ s.2.2.val = j := by
  unfold Exchange.slot at h
  cases hp : Exchange.position r suffix n with
  | none => rw [hp] at h; simp at h
  | some p =>
    rcases p with ⟨i, j⟩
    rw [hp] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hlt
    cases h
    exact ⟨i, j, rfl, rfl, rfl, rfl⟩

private def slotTarget (t : Test) (iv jv : ℕ) : ℕ :=
  match t with
  | .copy => 2 + 3 * iv
  | .theta => 14
  | .equality => 17 + 3 * iv
  | .mu => 47
  | .eta => 50
  | .masked => 53 + 3 * iv
  | .ood => 83 + 16 * iv + jv
  | .affineBatch => 134 + iv
  | .kappa => 194
  | .fold₀ => 197 + iv
  | .fold₁ => 201 + iv
  | .queries => 205 + 2 * jv
  | .residual => 222
  | .finalBatch => 225
  | .finalRounds => 228 + 3 * iv

private theorem slotTarget_eq {s : Slot bF} {t : Test} {iv jv : ℕ}
    (ht : s.1 = t) (hi : s.2.1.val = iv) (hj : s.2.2.val = jv) :
    slotTarget s.1 s.2.1.val s.2.2.val = slotTarget t iv jv := by
  cases s with
  | mk t' rest =>
    cases rest with
    | mk i' j' =>
      dsimp only at ht hi hj ⊢
      subst ht
      rw [hi, hj]

private theorem position_some_head_len {r n : ℕ} {xs : Bytes} {p : ℕ × ℕ}
    (h : Exchange.position r xs n = some p) :
    xs.head? = some 1 ∧ 1 ≤ xs.length ∧ xs.length ≤ 3 := by
  unfold Exchange.position at h
  split at h
  · exact ⟨rfl, by simp, by simp⟩
  · exact ⟨rfl, by simp, by simp⟩
  · exact ⟨rfl, by simp, by simp⟩
  · cases h

private theorem slotTarget_of_lt27 {rp si sj : ℕ} (hr : rp < 27)
    (hpos : Exchange.position rp [1] 0 = some (si, sj)) :
    2 + 3 * rp = slotTarget (stageOf rp).1 si sj := by
  interval_cases rp <;> (unfold Exchange.position at hpos; simp at hpos; obtain ⟨rfl, rfl⟩ := hpos; rfl)

private theorem slotTarget_of_final {rp si sj : ℕ} (h1 : 49 ≤ rp) (h2 : rp < 56)
    (hpos : Exchange.position rp [1] 0 = some (si, sj)) :
    225 + 3 * (rp - 49) = slotTarget (stageOf rp).1 si sj := by
  interval_cases rp <;> (unfold Exchange.position at hpos; simp at hpos; obtain ⟨rfl, rfl⟩ := hpos; rfl)

/-- Any index `a` at or past the Merkle prefix corresponds to an abstract active slot `j : Fin 245`.
Factored out so downstream proofs treat `j` as a free `Fin 245` rather than a `let`-bound lookup. -/
private theorem transcript_slot_of_index
    (L : Online.Log) (i : Fin 8)
    (a : Fin (honestKeys L i).length)
    (ham : (honestMerkleKeys L i).length ≤ a.val) :
    let st := Online.stops e₀ (replies L i)
    ∃ (j : Fin 245) (hj_act : slotActive st j = true),
      (honestKeys L i)[a.val] = Wire.keyAt L (.inr (i, j)) ∧
      slotPos L i j hj_act = a := by
  intro st
  let idx := a.val - (honestMerkleKeys L i).length
  have hidx_lt : idx < (activeSlots st).length := by
    have ha : a.val < (honestMerkleKeys L i).length + (activeSlots st).length :=
      Nat.lt_of_lt_of_eq a.isLt (honestKeys_length L i)
    omega
  let j : Fin 245 := (activeSlots st)[idx]'hidx_lt
  have hj_act : slotActive st j = true := (activeSlots_mem st j).mp (List.getElem_mem _)
  have hpos : slotPos L i j hj_act = a := by
    apply Fin.ext; unfold slotPos; dsimp only
    have hidx_eq : (activeSlots st).idxOf j = idx := by
      have hlt2 := List.idxOf_lt_length_iff.mpr (List.getElem_mem hidx_lt)
      exact (List.Nodup.getElem_inj_iff (activeSlots_nodup st)).mp (List.getElem_idxOf hlt2)
    rw [hidx_eq]; omega
  have hkey : (honestKeys L i)[a.val] = Wire.keyAt L (.inr (i, j)) :=
    (congrArg (fun x : Fin (honestKeys L i).length => (honestKeys L i)[x.val]) hpos.symm).trans
      (honestKeys_slotPos L i j hj_act)
  exact ⟨j, hj_act, hkey, hpos⟩

/-- `honestTrace` satisfies `OrderedStates` whenever `H` is injective on `honestKeys L i`. -/
private theorem honestTrace_orderedStates
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    OrderedStates (honestTrace H (honestL pay valid H s) i)
      (honestKeys (honestL pay valid H s) i).length := by
  let L := honestL pay valid H s
  let st := Online.stops e₀ (replies L i)
  have hnd := honestKeys_nodup pay valid H s i hlive hverd hinj
  exact {
    size := honestTrace_length H L i
    first := by
      intro x d hl
      have hmem := (honestTrace_mem_iff H L i x d).mp (by
        have : ∀ {l : List (Bytes × Digest)}, l.lookup x = some d → (x, d) ∈ l := by
          intro l; induction l with
          | nil => intro h; cases h
          | cons p tl ih =>
            rcases p with ⟨k', d'⟩
            intro h; simp only [List.lookup_cons] at h
            cases hx : (x == k') with
            | true => rw [hx] at h; cases h; rw [beq_iff_eq.mp hx]; exact List.mem_cons_self
            | false => rw [hx] at h; exact List.mem_cons_of_mem _ (ih h)
        exact this hl)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem.1
      rw [hmem.2]
      exact ⟨⟨idx, hidx⟩, honestTrace_fresh pay valid H s i hlive hverd hinj ⟨idx, hidx⟩⟩
    separate := by
      intro x y d hx hy _ _
      rw [honestTrace_mem_iff] at hx hy
      exact hinj hx.1 hy.1 (hx.2.symm.trans hy.2)
    earlier := by
      intro a b x y d hfa hfb _ hcons
      have hae := hfa.1; rw [honestTrace_entry] at hae
      have hbe := hfb.1; rw [honestTrace_entry] at hbe
      have hxa : (honestKeys L i)[a.val] = x := (Prod.mk.inj (Option.some.inj hae)).1
      have hda : H ((honestKeys L i)[a.val]) = digest y 0 := (Prod.mk.inj (Option.some.inj hae)).2
      have hyb : (honestKeys L i)[b.val] = y := (Prod.mk.inj (Option.some.inj hbe)).1
      have hbm : b.val ≥ (honestMerkleKeys L i).length := by
        by_contra hlt
        have hmem_m : y ∈ honestMerkleKeys L i := by
          rw [← hyb]; unfold honestKeys
          rw [List.getElem_append_left (by omega)]
          exact List.getElem_mem _
        exact (merkleKey_not_state_not_consumer pay valid H s i hlive hverd hmem_m).2 hcons
      obtain ⟨jb, hjb_act, hkey_b, hpos_b⟩ := transcript_slot_of_index L i b hbm
      have hy_eq : y = Wire.keyAt L (.inr (i, jb)) := hyb.symm.trans hkey_b
      have hsh := transcript_key_shape pay valid H s i hlive hverd jb hjb_act
      dsimp only at hsh
      have hjb_ne0 : jb.val ≠ 0 := by
        intro h0
        have hop0 : operation st jb.val = .start := by rw [h0]; rfl
        rw [hop0] at hsh
        rw [← hy_eq] at hsh
        rcases hcons with ⟨r, hr⟩ | hadv | ⟨_, hle, _⟩
        · exact not_framed_of_len_mem (by rw [hsh.2]; simp) r hr
        · have := congrArg List.length hadv; simp [hsh.2] at this
        · omega
      have hjp_lt : parentAt st jb.val < jb.val := Forest.Derivation.Extended.Schedule.backwards st jb.val hjb_ne0
      obtain ⟨jp, hjp_eq⟩ : ∃ jp : Fin 245, jp = ⟨parentAt st jb.val, hjp_lt.trans jb.isLt⟩ := ⟨_, rfl⟩
      have hjp_act : slotActive st jp = true := hjp_eq ▸ parentAt_active st jb hjb_ne0 hjb_act
      have hdig_y : digest y 0 = replies L i jp := by
        rw [hy_eq, hjp_eq]
        cases hop : operation st jb.val with
        | skip => rw [hop] at hsh; exact hsh.elim
        | start => exact absurd (operation_eq_start_imp st hop) hjb_ne0
        | reseedAt =>
          rw [hop] at hsh
          exfalso
          obtain ⟨_, _, hl66, _⟩ := hsh
          have hl66' : y.length = 66 := by rw [hy_eq]; exact hl66
          rcases hcons with ⟨r, hr⟩ | hadv | ⟨_, hle, _⟩
          · exact not_framed_of_len_mem (by rw [hl66']; simp) r hr
          · have := congrArg List.length hadv; simp [hl66'] at this
          · omega
        | absorb _ =>
          rw [hop] at hsh
          obtain ⟨_, _, _, _, ek, _⟩ := hsh
          rw [ek]; simp only [List.append_assoc]; exact Forest.recover [] _ _
        | readAt _ =>
          rw [hop] at hsh
          obtain ⟨_, ek, _, _⟩ := hsh
          rw [ek]; exact Forest.recover [] _ _
      have hrp := (active_slot_key_and_reply pay valid H s i hlive hverd jp hjp_act).2.2
      rw [hdig_y, hrp] at hda
      have hmem_a : (honestKeys L i)[a.val] ∈ honestKeys L i := List.getElem_mem _
      have hmem_p : Wire.keyAt L (.inr (i, jp)) ∈ honestKeys L i := by
        rw [← honestKeys_slotPos L i jp hjp_act]; exact List.getElem_mem _
      have hka_eq : (honestKeys L i)[a.val] = (honestKeys L i)[(slotPos L i jp hjp_act).val] := by
        rw [honestKeys_slotPos L i jp hjp_act]
        exact hinj hmem_a hmem_p hda
      have ha_eq : a = slotPos L i jp hjp_act :=
        Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hka_eq)
      rw [ha_eq, ← hpos_b]
      exact slotPos_lt_of_lt L i hjp_act hjb_act (by rw [hjp_eq]; exact hjp_lt)
  }

private theorem row_of_framed {x : Bytes} {r : ℕ} (hf : framed x r) (hr56 : r < 56) :
    Exchange.row x = r := by
  rcases hf with ⟨tag, n, _, _, htake⟩
  have hb33 : x[33]? = some (160 + r).toUInt8 := by
    have h1 : (x.drop 32)[1]? = (([0, (160 + r).toUInt8] ++ tag ++ le32 n))[1]? := by
      have ht := congrArg (fun l => l[1]?) htake
      rw [List.getElem?_take_of_lt (by omega)] at ht
      exact ht
    rw [List.getElem?_drop] at h1
    simpa using h1
  unfold Exchange.row
  rw [hb33]; simp only [Option.getD_some, V2.Refine.nat8]
  omega

private theorem bind_triple_some {o : Option ℕ} {r_p c pos r n : ℕ}
    (h : (o.bind fun a => some (a, r_p, c)) = some (pos, r, n)) : r = r_p ∧ n = c := by
  cases o with
  | none => cases h
  | some q => cases h; exact ⟨rfl, rfl⟩

private theorem locate_step_absorb {l : Trace} {d : Digest} {pos_p : ℕ} {x : Bytes}
    {r_p c fuel pos r n : ℕ}
    (hprod : producer l d = some (pos_p, x))
    (hnot2 : x.drop 32 ≠ [2])
    (hrow : Exchange.row x = r_p)
    (hl : Exchange.locate l d c (fuel + 1) = some (pos, r, n)) :
    r = r_p ∧ n = c := by
  unfold Exchange.locate at hl
  rw [hprod] at hl; simp only [Option.bind_eq_bind, Option.bind_some] at hl
  rw [ite_eq_right hnot2, hrow] at hl
  by_cases hbad : ¬framed x r_p ∨ (c ≠ 0 ∧ r_p ≠ 34)
  · rw [ite_eq_left hbad] at hl; cases hl
  · rw [ite_eq_right hbad] at hl
    by_cases h3 : r_p ≤ 3
    · rw [ite_eq_left h3] at hl; exact bind_triple_some hl
    · rw [ite_eq_right h3] at hl
      by_cases h14 : 6 ≤ r_p ∧ r_p ≤ 14
      · rw [ite_eq_left h14] at hl; exact bind_triple_some hl
      · rw [ite_eq_right h14] at hl
        have h1 := Prod.mk.inj (Option.some.inj hl)
        exact ⟨(Prod.mk.inj h1.2).1.symm, (Prod.mk.inj h1.2).2.symm⟩

private theorem locate_step_advance {l : Trace} {d : Digest} {pos_p : ℕ} {x : Bytes}
    {c fuel pos r n : ℕ}
    (hprod : producer l d = some (pos_p, x))
    (h2 : x.drop 32 = [2])
    (hl : Exchange.locate l d c (fuel + 1) = some (pos, r, n)) :
    Exchange.locate l (digest x 0) (c + 1) fuel = some (pos, r, n) := by
  unfold Exchange.locate at hl
  rw [hprod] at hl; simp only [Option.bind_eq_bind, Option.bind_some] at hl
  rw [ite_eq_left h2] at hl
  exact hl

private theorem locate_of_absorb_slot
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H s) i})
    (hord : OrderedStates (honestTrace H (honestL pay valid H s) i)
      (honestKeys (honestL pay valid H s) i).length)
    (a : Fin (honestKeys (honestL pay valid H s) i).length)
    (ja : Fin 245) (hja_act : slotActive (Online.stops e₀ (replies (honestL pay valid H s) i)) ja = true)
    (hpos_a : slotPos (honestL pay valid H s) i ja hja_act = a)
    (pos r n : ℕ)
    (p : Fin 245) (r_p : ℕ) (hp_lt : p < ja)
    (hp_act : slotActive (Online.stops e₀ (replies (honestL pay valid H s) i)) p = true)
    (hop_p : operation (Online.stops e₀ (replies (honestL pay valid H s) i)) p.val = .absorb r_p)
    (hrp56 : r_p < 56) (c fuel : ℕ)
    (hl_eq : Exchange.locate (beforeRead (honestTrace H (honestL pay valid H s) i) a)
      (replies (honestL pay valid H s) i p) c (fuel + 1) = some (pos, r, n)) :
    r = r_p ∧ n = c := by
  let L := honestL pay valid H s
  let st := Online.stops e₀ (replies L i)
  have hsh_p := transcript_key_shape pay valid H s i hlive hverd p hp_act
  dsimp only at hsh_p; rw [hop_p] at hsh_p
  obtain ⟨_, tag_p, n_p, hsh_rp, ek_p, hfr_p⟩ := hsh_p
  have hprod_p : producer (beforeRead (honestTrace H L i) a) (replies L i p) =
      some ((slotPos L i p hp_act).val, Wire.keyAt L (.inr (i, p))) := by
    have hr_p := (active_slot_key_and_reply pay valid H s i hlive hverd p hp_act).2.2
    have hfr_pos := honestTrace_fresh pay valid H s i hlive hverd hinj (slotPos L i p hp_act)
    rw [honestKeys_slotPos L i p hp_act, ← hr_p] at hfr_pos
    have hlt_pos : slotPos L i p hp_act < a := by
      rw [← hpos_a]; exact slotPos_lt_of_lt L i hp_act hja_act hp_lt
    exact first_state hord hfr_pos (Or.inl ⟨r_p, hfr_p⟩) hlt_pos
  have hnot2 : (Wire.keyAt L (.inr (i, p))).drop 32 ≠ [2] := by
    intro h2
    have hb0 := congrArg List.head? h2
    rw [ek_p] at hb0; simp only [List.append_assoc] at hb0
    rw [List.drop_left' (by simp [octets])] at hb0
    simp only [List.cons_append, List.head?_cons] at hb0
    cases hb0
  exact locate_step_absorb hprod_p hnot2 (row_of_framed hfr_p hrp56) hl_eq

private theorem locate_of_scan_slot
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H s) i})
    (hord : OrderedStates (honestTrace H (honestL pay valid H s) i)
      (honestKeys (honestL pay valid H s) i).length)
    (a : Fin (honestKeys (honestL pay valid H s) i).length)
    (ja : Fin 245) (hja_act : slotActive (Online.stops e₀ (replies (honestL pay valid H s) i)) ja = true)
    (hpos_a : slotPos (honestL pay valid H s) i ja hja_act = a)
    (pos r n : ℕ)
    (m : ℕ) (hm : m ≤ (Online.stops e₀ (replies (honestL pay valid H s) i)).scan.val)
    (hm_lt : 204 + 2 * m < ja.val) (c : ℕ) (hc : c + m < 8)
    (hl_eq : Exchange.locate (beforeRead (honestTrace H (honestL pay valid H s) i) a)
      (replies (honestL pay valid H s) i ⟨204 + 2 * m, by have := (Online.stops e₀ (replies (honestL pay valid H s) i)).scan.isLt; omega⟩)
      c (8 - c) = some (pos, r, n)) :
    r = 34 ∧ n = c + m := by
  let L := honestL pay valid H s
  let st := Online.stops e₀ (replies L i)
  revert hm hm_lt c hc hl_eq
  induction m with
  | zero =>
    intro _ hm_lt c hc hl_eq
    have h8c : 8 - c = (7 - c) + 1 := by omega
    rw [h8c] at hl_eq
    have hop204 : operation st 204 = .absorb 34 := by unfold operation; simp
    have hact204 : slotActive st ⟨204, by decide⟩ = true := by unfold slotActive; rw [hop204]
    have hrn := locate_of_absorb_slot pay valid H s i hlive hverd hinj hord a ja hja_act hpos_a pos r n
      ⟨204, by decide⟩ 34 (by change 204 < ja.val; omega) hact204 hop204 (by decide) c (7 - c) hl_eq
    simpa using hrn
  | succ m ih =>
    intro hm hm_lt c hc hl_eq
    have hm_st : m + 1 ≤ st.scan.val := hm
    have h8c : 8 - c = (7 - c) + 1 := by omega
    rw [h8c] at hl_eq
    let pm : Fin 245 := ⟨204 + 2 * (m + 1), by have := st.scan.isLt; omega⟩
    have hop_pm : operation st pm.val = .readAt [2] := by
      have hsc := st.scan.isLt
      have hpmv : pm.val = 204 + 2 * (m + 1) := rfl
      unfold operation
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
          ite_eq_right (by omega)]
    have hact_pm : slotActive st pm = true := by unfold slotActive; rw [hop_pm]
    have hsh_pm := transcript_key_shape pay valid H s i hlive hverd pm hact_pm
    dsimp only at hsh_pm; rw [hop_pm] at hsh_pm
    obtain ⟨_, ek_pm, _, _⟩ := hsh_pm
    have hdrop_pm : (Wire.keyAt L (.inr (i, pm))).drop 32 = [2] := by
      rw [ek_pm, List.drop_left' (by simp [octets])]
    have hprod_pm : producer (beforeRead (honestTrace H L i) a) (replies L i pm) =
        some ((slotPos L i pm hact_pm).val, Wire.keyAt L (.inr (i, pm))) := by
      have hr_pm := (active_slot_key_and_reply pay valid H s i hlive hverd pm hact_pm).2.2
      have hfr_pos := honestTrace_fresh pay valid H s i hlive hverd hinj (slotPos L i pm hact_pm)
      rw [honestKeys_slotPos L i pm hact_pm, ← hr_pm] at hfr_pos
      have hlt_pos : slotPos L i pm hact_pm < a := by
        rw [← hpos_a]; exact slotPos_lt_of_lt L i hact_pm hja_act (by change pm.val < ja.val; omega)
      exact first_state hord hfr_pos (Or.inr (Or.inl hdrop_pm)) hlt_pos
    have hl_next := locate_step_advance hprod_pm hdrop_pm hl_eq
    have hpar_pm : parentAt st pm.val = 204 + 2 * m := by
      have hsc := st.scan.isLt
      have hpmv : pm.val = 206 + 2 * m := by change 204 + 2 * (m + 1) = 206 + 2 * m; omega
      unfold parentAt endAt
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    have hdig_pm : digest (Wire.keyAt L (.inr (i, pm))) 0 = replies L i ⟨204 + 2 * m, by have := st.scan.isLt; omega⟩ := by
      rw [ek_pm]
      exact (Forest.recover [] [2] _).trans (congrArg (replies L i) (Fin.ext hpar_pm))
    rw [hdig_pm] at hl_next
    have h7c : 7 - c = 8 - (c + 1) := by omega
    rw [h7c] at hl_next
    have hres := ih (by omega) (by omega) (c + 1) (by omega) hl_next
    exact ⟨hres.1, by omega⟩

private theorem slot_val_of_locate_pos
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H s) i})
    (hord : OrderedStates (honestTrace H (honestL pay valid H s) i)
      (honestKeys (honestL pay valid H s) i).length)
    (a : Fin (honestKeys (honestL pay valid H s) i).length)
    (ja : Fin 245) (hja_act : slotActive (Online.stops e₀ (replies (honestL pay valid H s) i)) ja = true)
    (hpos_a : slotPos (honestL pay valid H s) i ja hja_act = a)
    (pos r n si sj : ℕ)
    (hloc : Exchange.locate (beforeRead (honestTrace H (honestL pay valid H s) i) a)
      (digest (Wire.keyAt (honestL pay valid H s) (.inr (i, ja))) 0) 0 8 = some (pos, r, n))
    (hpos_s : Exchange.position r ((Wire.keyAt (honestL pay valid H s) (.inr (i, ja))).drop 32) n = some (si, sj)) :
    ja.val = slotTarget (stageOf r).1 si sj := by
  let L := honestL pay valid H s
  let st := Online.stops e₀ (replies L i)
  have hdrop_sq : ((Wire.keyAt L (.inr (i, ja))).drop 32).head? = some 1 ∧
      1 ≤ ((Wire.keyAt L (.inr (i, ja))).drop 32).length ∧
      ((Wire.keyAt L (.inr (i, ja))).drop 32).length ≤ 3 :=
    position_some_head_len hpos_s
  have hsh := transcript_key_shape pay valid H s i hlive hverd ja hja_act
  dsimp only at hsh
  cases hop : operation st ja.val with
  | skip => rw [hop] at hsh; exact hsh.elim
  | start =>
    rw [hop] at hsh
    have : ((Wire.keyAt L (.inr (i, ja))).drop 32).length = 2111 := by rw [List.length_drop, hsh.2]
    omega
  | reseedAt =>
    rw [hop] at hsh
    obtain ⟨_, _, hl66, _⟩ := hsh
    have : ((Wire.keyAt L (.inr (i, ja))).drop 32).length = 34 := by rw [List.length_drop, hl66]
    omega
  | absorb r0 =>
    rw [hop] at hsh
    obtain ⟨_, _, _, _, ek, _⟩ := hsh
    have h0 : ((Wire.keyAt L (.inr (i, ja))).drop 32).head? = some 0 := by
      rw [ek]; simp only [List.append_assoc]; rw [List.drop_left' (by simp [octets])]; rfl
    rw [h0] at hdrop_sq; exact absurd hdrop_sq.1 (by decide)
  | readAt tail =>
    rw [hop] at hsh
    obtain ⟨_, ek, _, _⟩ := hsh
    have hdrop_eq : (Wire.keyAt L (.inr (i, ja))).drop 32 = tail := by
      rw [ek, List.drop_left' (by simp [octets])]
    rw [hdrop_eq] at hdrop_sq hpos_s
    have hdig_eq : digest (Wire.keyAt L (.inr (i, ja))) 0 =
        replies L i ⟨parentAt st ja.val, (Forest.Derivation.Extended.Schedule.backwards st ja.val (by intro h0; rw [h0] at hop; simp [operation] at hop)).trans ja.isLt⟩ := by
      rw [ek]; exact Forest.recover [] _ _
    rw [hdig_eq] at hloc
    let hloc_absorb := locate_of_absorb_slot pay valid H s i hlive hverd hinj hord a ja hja_act hpos_a pos r n
    let hloc_scan := locate_of_scan_slot pay valid H s i hlive hverd hinj hord a ja hja_act hpos_a pos r n
    -- Now inspect which `.readAt` slot `ja` is (given `tail.head? = some 1`)
    have hja_lt := ja.isLt
    unfold operation at hop
    by_cases h0 : ja.val = 0
    · rw [ite_eq_left h0] at hop; cases hop
    rw [ite_eq_right h0] at hop
    by_cases h82 : ja.val < 82
    · rw [ite_eq_left h82] at hop; unfold tripleAt at hop
      by_cases hm0 : (ja.val - 1) % 3 = 0
      · rw [ite_eq_left hm0] at hop; cases hop
      · rw [ite_eq_right hm0] at hop
        by_cases hm1 : (ja.val - 1) % 3 = 1
        · rw [ite_eq_left hm1] at hop; cases hop
          have hr_lt : (ja.val - 1) / 3 < 27 := by omega
          let rp := (ja.val - 1) / 3
          have hp_val : parentAt st ja.val = 1 + 3 * rp := by
            unfold parentAt beginAt; rw [ite_eq_left (by omega), ite_eq_left h82]; split_ifs <;> omega
          have hop_p : operation st (1 + 3 * rp) = .absorb rp := by
            unfold operation; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            unfold tripleAt; rw [ite_eq_left (by omega)]; congr 1; omega
          have hact_p : slotActive st ⟨1 + 3 * rp, by omega⟩ = true := by unfold slotActive; rw [hop_p]
          have hfin_eq : (⟨parentAt st ja.val, (Forest.Derivation.Extended.Schedule.backwards st ja.val h0).trans ja.isLt⟩ : Fin 245) = ⟨1 + 3 * rp, by omega⟩ := Fin.ext hp_val
          rw [hfin_eq] at hloc
          obtain ⟨rfl, rfl⟩ := hloc_absorb ⟨1 + 3 * rp, by omega⟩ rp (by change 1 + 3 * rp < ja.val; omega) hact_p hop_p (by omega) 0 7 hloc
          have hja_eq : ja.val = 2 + 3 * rp := by omega
          rw [hja_eq]; exact slotTarget_of_lt27 hr_lt hpos_s
        · rw [ite_eq_right hm1] at hop; cases hop; simp at hdrop_sq
    rw [ite_eq_right h82] at hop
    by_cases h82e : ja.val = 82
    · rw [ite_eq_left h82e] at hop; cases hop
    rw [ite_eq_right h82e] at hop
    by_cases h131 : ja.val < 131
    · rw [dite_eq_left h131] at hop; dsimp only at hop
      by_cases hle : (ja.val - 83) % 16 ≤ (st.outside ⟨(ja.val - 83) / 16, by omega⟩).val
      · rw [ite_eq_left hle] at hop; cases hop
        have hp_val : parentAt st ja.val = 82 := by unfold parentAt beginAt; split_ifs <;> omega
        have hop_p : operation st 82 = .absorb 27 := by unfold operation; simp
        have hact_p : slotActive st ⟨82, by decide⟩ = true := by unfold slotActive; rw [hop_p]
        have hfin_eq : (⟨parentAt st ja.val, (Forest.Derivation.Extended.Schedule.backwards st ja.val h0).trans ja.isLt⟩ : Fin 245) = ⟨82, by decide⟩ := Fin.ext hp_val
        rw [hfin_eq] at hloc
        obtain ⟨rfl, rfl⟩ := hloc_absorb ⟨82, by decide⟩ 27 (by change 82 < ja.val; omega) hact_p hop_p (by decide) 0 7 hloc
        unfold Exchange.position at hpos_s
        simp at hpos_s
        obtain ⟨rfl, rfl⟩ := hpos_s
        change ja.val = 83 + 16 * ((ja.val - 83) / 16 % 256) + ((ja.val - 83) % 16 % 256)
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [ite_eq_right hle] at hop; cases hop
    rw [dite_eq_right h131] at hop
    by_cases h131e : ja.val = 131
    · rw [ite_eq_left h131e] at hop; cases hop; simp at hdrop_sq
    rw [ite_eq_right h131e] at hop
    by_cases h132 : ja.val = 132
    · rw [ite_eq_left h132] at hop; cases hop
    rw [ite_eq_right h132] at hop
    by_cases h133 : ja.val = 133
    · rw [ite_eq_left h133] at hop; cases hop
    rw [ite_eq_right h133] at hop
    by_cases h192 : ja.val < 192
    · rw [ite_eq_left h192] at hop; cases hop
      have hp_val : parentAt st ja.val = 133 := by unfold parentAt beginAt; split_ifs <;> omega
      have hop_p : operation st 133 = .absorb 30 := by unfold operation; simp
      have hact_p : slotActive st ⟨133, by decide⟩ = true := by unfold slotActive; rw [hop_p]
      have hfin_eq : (⟨parentAt st ja.val, (Forest.Derivation.Extended.Schedule.backwards st ja.val h0).trans ja.isLt⟩ : Fin 245) = ⟨133, by decide⟩ := Fin.ext hp_val
      rw [hfin_eq] at hloc
      obtain ⟨rfl, rfl⟩ := hloc_absorb ⟨133, by decide⟩ 30 (by change 133 < ja.val; omega) hact_p hop_p (by decide) 0 7 hloc
      unfold Exchange.position at hpos_s
      simp at hpos_s
      have hm1 : (ja.val - 134) / 2 + 1 < 256 := by omega
      have hm2 : (ja.val - 134) % 2 < 2 := by omega
      rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt (by omega)] at hpos_s
      simp [show 1 ≤ (ja.val - 134) / 2 + 1 by omega] at hpos_s
      obtain ⟨_, rfl, rfl⟩ := hpos_s
      change ja.val = 134 + (2 * ((ja.val - 134) / 2) + (ja.val - 134) % 2)
      omega
    rw [ite_eq_right h192] at hop
    by_cases h192e : ja.val = 192
    · rw [ite_eq_left h192e] at hop; cases hop; simp at hdrop_sq
    rw [ite_eq_right h192e] at hop
    by_cases h196 : ja.val < 196
    · rw [ite_eq_left h196] at hop; unfold tripleAt at hop
      have hc : ja.val = 193 ∨ ja.val = 194 ∨ ja.val = 195 := by omega
      rcases hc with h193 | h194 | h195
      · rw [h193] at hop; simp at hop
      · rw [h194] at hop; simp at hop; cases hop
        have hp_val : parentAt st ja.val = 193 := by rw [h194]; rfl
        have hop_p : operation st 193 = .absorb 31 := by unfold operation; simp [tripleAt]
        have hact_p : slotActive st ⟨193, by decide⟩ = true := by unfold slotActive; rw [hop_p]
        have hfin_eq : (⟨parentAt st ja.val, (Forest.Derivation.Extended.Schedule.backwards st ja.val h0).trans ja.isLt⟩ : Fin 245) = ⟨193, by decide⟩ := Fin.ext hp_val
        rw [hfin_eq] at hloc
        obtain ⟨rfl, rfl⟩ := hloc_absorb ⟨193, by decide⟩ 31 (by change 193 < ja.val; omega) hact_p hop_p (by decide) 0 7 hloc
        unfold Exchange.position at hpos_s; simp at hpos_s; obtain ⟨rfl, rfl⟩ := hpos_s; simp only [stageOf, slotTarget]; exact h194
      · rw [h195] at hop; simp at hop; cases hop; simp at hdrop_sq
    rw [ite_eq_right h196] at hop
    by_cases h200 : ja.val < 200
    · rw [ite_eq_left h200] at hop; unfold foldAt at hop
      have hc : ja.val = 196 ∨ ja.val = 197 ∨ ja.val = 198 ∨ ja.val = 199 := by omega
      rcases hc with h196e | h197 | h198 | h199
      · rw [h196e] at hop; simp at hop
      · rw [h197] at hop; simp at hop; cases hop
        have hp_val : parentAt st ja.val = 196 := by rw [h197]; rfl
        have hop_p : operation st 196 = .absorb 32 := by unfold operation; simp [foldAt]
        have hact_p : slotActive st ⟨196, by decide⟩ = true := by unfold slotActive; rw [hop_p]
        have hfin_eq : (⟨parentAt st ja.val, (Forest.Derivation.Extended.Schedule.backwards st ja.val h0).trans ja.isLt⟩ : Fin 245) = ⟨196, by decide⟩ := Fin.ext hp_val
        rw [hfin_eq] at hloc
        obtain ⟨rfl, rfl⟩ := hloc_absorb ⟨196, by decide⟩ 32 (by change 196 < ja.val; omega) hact_p hop_p (by decide) 0 7 hloc
        unfold Exchange.position at hpos_s; simp at hpos_s; obtain ⟨rfl, rfl⟩ := hpos_s; simp only [stageOf, slotTarget]; exact h197
      · rw [h198] at hop; simp at hop; cases hop
        have hp_val : parentAt st ja.val = 196 := by rw [h198]; rfl
        have hop_p : operation st 196 = .absorb 32 := by unfold operation; simp [foldAt]
        have hact_p : slotActive st ⟨196, by decide⟩ = true := by unfold slotActive; rw [hop_p]
        have hfin_eq : (⟨parentAt st ja.val, (Forest.Derivation.Extended.Schedule.backwards st ja.val h0).trans ja.isLt⟩ : Fin 245) = ⟨196, by decide⟩ := Fin.ext hp_val
        rw [hfin_eq] at hloc
        obtain ⟨rfl, rfl⟩ := hloc_absorb ⟨196, by decide⟩ 32 (by change 196 < ja.val; omega) hact_p hop_p (by decide) 0 7 hloc
        unfold Exchange.position at hpos_s; simp at hpos_s; obtain ⟨rfl, rfl⟩ := hpos_s; simp only [stageOf, slotTarget]; exact h198
      · rw [h199] at hop; simp at hop; cases hop; simp at hdrop_sq
    rw [ite_eq_right h200] at hop
    by_cases h204 : ja.val < 204
    · rw [ite_eq_left h204] at hop; unfold foldAt at hop
      have hc : ja.val = 200 ∨ ja.val = 201 ∨ ja.val = 202 ∨ ja.val = 203 := by omega
      rcases hc with h200e | h201 | h202 | h203
      · rw [h200e] at hop; simp at hop
      · rw [h201] at hop; simp at hop; cases hop
        have hp_val : parentAt st ja.val = 200 := by rw [h201]; rfl
        have hop_p : operation st 200 = .absorb 33 := by unfold operation; simp [foldAt]
        have hact_p : slotActive st ⟨200, by decide⟩ = true := by unfold slotActive; rw [hop_p]
        have hfin_eq : (⟨parentAt st ja.val, (Forest.Derivation.Extended.Schedule.backwards st ja.val h0).trans ja.isLt⟩ : Fin 245) = ⟨200, by decide⟩ := Fin.ext hp_val
        rw [hfin_eq] at hloc
        obtain ⟨rfl, rfl⟩ := hloc_absorb ⟨200, by decide⟩ 33 (by change 200 < ja.val; omega) hact_p hop_p (by decide) 0 7 hloc
        unfold Exchange.position at hpos_s; simp at hpos_s; obtain ⟨rfl, rfl⟩ := hpos_s; simp only [stageOf, slotTarget]; exact h201
      · rw [h202] at hop; simp at hop; cases hop
        have hp_val : parentAt st ja.val = 200 := by rw [h202]; rfl
        have hop_p : operation st 200 = .absorb 33 := by unfold operation; simp [foldAt]
        have hact_p : slotActive st ⟨200, by decide⟩ = true := by unfold slotActive; rw [hop_p]
        have hfin_eq : (⟨parentAt st ja.val, (Forest.Derivation.Extended.Schedule.backwards st ja.val h0).trans ja.isLt⟩ : Fin 245) = ⟨200, by decide⟩ := Fin.ext hp_val
        rw [hfin_eq] at hloc
        obtain ⟨rfl, rfl⟩ := hloc_absorb ⟨200, by decide⟩ 33 (by change 200 < ja.val; omega) hact_p hop_p (by decide) 0 7 hloc
        unfold Exchange.position at hpos_s; simp at hpos_s; obtain ⟨rfl, rfl⟩ := hpos_s; simp only [stageOf, slotTarget]; exact h202
      · rw [h203] at hop; simp at hop; cases hop; simp at hdrop_sq
    rw [ite_eq_right h204] at hop
    by_cases h204e : ja.val = 204
    · rw [ite_eq_left h204e] at hop; cases hop
    rw [ite_eq_right h204e] at hop
    by_cases h221 : ja.val < 221
    · rw [ite_eq_left h221] at hop
      by_cases hle : (ja.val - 205) / 2 ≤ st.scan.val
      · rw [ite_eq_left hle] at hop
        by_cases hmod : ja.val % 2 = 1
        · rw [ite_eq_left hmod] at hop; cases hop
          let m := (ja.val - 205) / 2
          have hp_val : parentAt st ja.val = 204 + 2 * m := by
            unfold parentAt endAt; split_ifs <;> omega
          have hfin_eq : (⟨parentAt st ja.val, (Forest.Derivation.Extended.Schedule.backwards st ja.val h0).trans ja.isLt⟩ : Fin 245) = ⟨204 + 2 * m, by have := st.scan.isLt; omega⟩ := Fin.ext hp_val
          rw [hfin_eq] at hloc
          have hm8 : m < 8 := Nat.lt_of_le_of_lt hle st.scan.isLt
          obtain ⟨rfl, rfl⟩ := hloc_scan m hle (by omega) 0 (by omega) hloc
          unfold Exchange.position at hpos_s; simp at hpos_s; obtain ⟨rfl, rfl⟩ := hpos_s
          change ja.val = 205 + 2 * m; omega
        · rw [ite_eq_right hmod] at hop; cases hop; simp at hdrop_sq
      · rw [ite_eq_right hle] at hop; cases hop
    rw [ite_eq_right h221] at hop
    by_cases h224 : ja.val < 224
    · rw [ite_eq_left h224] at hop; unfold tripleAt at hop
      have hc : ja.val = 221 ∨ ja.val = 222 ∨ ja.val = 223 := by omega
      rcases hc with h221e | h222 | h223
      · rw [h221e] at hop; simp at hop
      · rw [h222] at hop; simp at hop; cases hop
        have hp_val : parentAt st ja.val = 221 := by rw [h222]; rfl
        have hop_p : operation st 221 = .absorb 35 := by unfold operation; simp [tripleAt]
        have hact_p : slotActive st ⟨221, by decide⟩ = true := by unfold slotActive; rw [hop_p]
        have hfin_eq : (⟨parentAt st ja.val, (Forest.Derivation.Extended.Schedule.backwards st ja.val h0).trans ja.isLt⟩ : Fin 245) = ⟨221, by decide⟩ := Fin.ext hp_val
        rw [hfin_eq] at hloc
        obtain ⟨rfl, rfl⟩ := hloc_absorb ⟨221, by decide⟩ 35 (by change 221 < ja.val; omega) hact_p hop_p (by decide) 0 7 hloc
        unfold Exchange.position at hpos_s; simp at hpos_s; obtain ⟨rfl, rfl⟩ := hpos_s; simp only [stageOf, slotTarget]; exact h222
      · rw [h223] at hop; simp at hop; cases hop; simp at hdrop_sq
    rw [ite_eq_right h224] at hop; unfold tripleAt at hop
    by_cases hm0 : (ja.val - 224) % 3 = 0
    · rw [ite_eq_left hm0] at hop; cases hop
    · rw [ite_eq_right hm0] at hop
      by_cases hm1 : (ja.val - 224) % 3 = 1
      · rw [ite_eq_left hm1] at hop; cases hop
        let rp := 49 + (ja.val - 224) / 3
        have hrp56 : rp < 56 := by omega
        have hp_val : parentAt st ja.val = 224 + 3 * (rp - 49) := by
          unfold parentAt endAt; split_ifs <;> omega
        have hop_p : operation st (224 + 3 * (rp - 49)) = .absorb rp := by
          unfold operation
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          unfold tripleAt; rw [ite_eq_left (by omega)]; congr 1; omega
        have hact_p : slotActive st ⟨224 + 3 * (rp - 49), by omega⟩ = true := by unfold slotActive; rw [hop_p]
        have hfin_eq : (⟨parentAt st ja.val, (Forest.Derivation.Extended.Schedule.backwards st ja.val h0).trans ja.isLt⟩ : Fin 245) = ⟨224 + 3 * (rp - 49), by omega⟩ := Fin.ext hp_val
        rw [hfin_eq] at hloc
        obtain ⟨rfl, rfl⟩ := hloc_absorb ⟨224 + 3 * (rp - 49), by omega⟩ rp
          (by change 224 + 3 * (rp - 49) < ja.val; omega) hact_p hop_p hrp56 0 7 hloc
        have hja_eq : ja.val = 225 + 3 * (rp - 49) := by omega
        rw [hja_eq]; exact slotTarget_of_final (by omega) hrp56 hpos_s
      · rw [ite_eq_right hm1] at hop; cases hop; simp at hdrop_sq

private theorem honestTrace_slot_of_route
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H s) i})
    (hord : OrderedStates (honestTrace H (honestL pay valid H s) i)
      (honestKeys (honestL pay valid H s) i).length)
    (a : Fin (honestKeys (honestL pay valid H s) i).length)
    (res : Reservoir bF (honestKeys (honestL pay valid H s) i).length)
    (hra : route bF (honestTrace H (honestL pay valid H s) i) a = some res) :
    let L := honestL pay valid H s
    let st := Online.stops e₀ (replies L i)
    ∃ (j : Fin 245) (ha : slotActive st j = true),
      a = slotPos L i j ha ∧
      j.val = slotTarget res.2.1 res.2.2.1.val res.2.2.2.val := by
  intro L st
  obtain ⟨pos, r, n, hloc, hsl, _⟩ :=
    route_some_elim (honestTrace H L i) a _ _ res (honestTrace_entry H L i a) hra
  obtain ⟨si, sj, hpos_s, ht_s, hi_s, hj_s⟩ := slot_some_elim hsl
  have hdrop_sq := position_some_head_len hpos_s
  have ham : (honestMerkleKeys L i).length ≤ a.val := by
    by_contra hltm
    have hmem_m : (honestKeys L i)[a.val] ∈ honestMerkleKeys L i := by
      unfold honestKeys; rw [List.getElem_append_left (by omega)]; exact List.getElem_mem _
    obtain ⟨hmlen, _, _⟩ := merkleKey_shape pay valid H s i hlive hverd hmem_m
    have hdlen : ((honestKeys L i)[a.val].drop 32).length = (honestKeys L i)[a.val].length - 32 := List.length_drop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmlen
    rcases hmlen with h | h | h <;> omega
  obtain ⟨ja, hja_act, hka_eq, hpos_a⟩ := transcript_slot_of_index L i a ham
  rw [hka_eq] at hloc hpos_s
  refine ⟨ja, hja_act, hpos_a.symm, ?_⟩
  rw [slotTarget_eq ht_s hi_s hj_s]
  exact slot_val_of_locate_pos pay valid H s i hlive hverd hinj hord a ja hja_act hpos_a pos r n si sj hloc hpos_s

private theorem mk_cleanTrace {Q : ℕ} {t : Exchange.Trace}
    (hc : TraceConsistent t)
    (ho : OrderedStates t Q)
    (hu : Uncontested bF t Q)
    (hl : LeafInjective t) :
    CleanTrace Q t :=
  ⟨hc, ho, hu, hl⟩

/-- `honestTrace` satisfies `CleanTrace` whenever `H` is injective on `honestKeys L i`. -/
theorem honestTrace_cleanTrace
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    CleanTrace (honestKeys (honestL pay valid H s) i).length
      (honestTrace H (honestL pay valid H s) i) := by
  have hord := honestTrace_orderedStates pay valid H s i hlive hverd hinj
  refine mk_cleanTrace ?_ hord ?_ ?_
  · -- consistent
    intro k d₁ d₂ h₁ h₂
    rw [honestTrace_mem_iff] at h₁ h₂
    exact h₁.2.trans h₂.2.symm
  · -- uncontested
    intro a b res hra hrb
    obtain ⟨ja, haa, ha_eq, hja⟩ := honestTrace_slot_of_route pay valid H s i hlive hverd hinj hord a res hra
    obtain ⟨jb, hab, hb_eq, hjb⟩ := honestTrace_slot_of_route pay valid H s i hlive hverd hinj hord b res hrb
    have hj_eq : ja = jb := Fin.ext (hja.trans hjb.symm)
    have hab_eq : a = b := by
      rw [ha_eq, hb_eq]
      subst hj_eq
      rfl
    rw [hab_eq]
  · -- leafInjective
    intro x y d hx hy _ _
    rw [honestTrace_mem_iff] at hx hy
    exact hinj hx.1 hy.1 (hx.2.symm.trans hy.2)

/-- Every non-squeeze slot (including every producer slot) has `route = none`, hence
`assignment = none`. -/
theorem route_none_of_producer
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : Online.verdict e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (j : Fin 245) (hp : slotIsProducer (Online.stops e₀ (replies (honestL pay valid H s) i)) j = true) :
    let L := honestL pay valid H s
    let ha := producerSlots_sub_active _ j hp
    route bF (honestTrace H L i) (slotPos L i j ha) = none ∧
    assignment bF (honestTrace H L i) (slotPos L i j ha) = none := by
  intro L ha
  have hpos : ∀ r n, Exchange.position r ((Wire.keyAt L (.inr (i, j))).drop 32) n = none := by
    intro r n
    have hsh := transcript_key_shape pay valid H s i hlive hverd j ha
    dsimp only at hsh
    unfold slotIsProducer at hp
    cases hop : operation (Online.stops e₀ (replies L i)) j.val with
    | skip => rw [hop] at hp; cases hp
    | start =>
      rw [hop] at hsh
      exact pos_of_len_ge4 r n _ (by rw [List.length_drop, hsh.2]; omega)
    | reseedAt =>
      rw [hop] at hsh
      obtain ⟨_, _, hl66, _⟩ := hsh
      exact pos_of_len_ge4 r n _ (by rw [List.length_drop, hl66]; omega)
    | absorb r0 =>
      rw [hop] at hsh
      obtain ⟨_, _, _, _, ek, _⟩ := hsh
      rw [ek]; simp only [List.append_assoc]; rw [List.drop_left' (by simp [octets])]
      exact pos_of_head_ne_one r n 0 _ (by decide)
    | readAt tail =>
      rw [hop] at hsh hp
      obtain ⟨_, ek, _, _⟩ := hsh
      rw [ek, List.drop_left' (by simp [octets])]
      cases tail with
      | nil => simp at hp
      | cons b rest =>
        simp only [List.head?_cons, beq_iff_eq, Option.some.injEq] at hp
        subst hp
        exact pos_of_head_ne_one r n 2 rest (by decide)
  have he := honestTrace_entry H L i (slotPos L i j ha)
  rw [honestKeys_slotPos L i j ha] at he
  exact route_none_of_entry_pos_none (honestTrace H L i) (slotPos L i j ha) _ _ he hpos

/-- Generic fixed-width slice extraction from `(List.ofFn f).flatten`. -/
theorem cut_ofFn {α : Type*} {n : ℕ} (f : Fin n → List α) (w : ℕ)
    (hl : ∀ k : Fin n, (f k).length = w) (k : Fin n) :
    (((List.ofFn f).flatten).drop (k.val * w)).take w = f k := by
  have haux : ∀ (L : List (List α)) (i : ℕ), (∀ x ∈ L, x.length = w) → (hi : i < L.length) →
      (L.flatten.drop (i * w)).take w = L[i] := by
    intro L; induction L with
    | nil => intro i _ hi; simp at hi
    | cons x xs ih =>
      intro i hlen hi
      have hx : x.length = w := hlen x List.mem_cons_self
      cases i with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
        rw [List.take_append_of_le_length (le_of_eq hx.symm), List.take_of_length_le (le_of_eq hx)]
      | succ i' =>
        simp only [List.flatten_cons, List.getElem_cons_succ]
        have hle : x.length ≤ (i' + 1) * w := by rw [hx, Nat.add_mul, Nat.one_mul]; omega
        rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append]
        rw [show (i' + 1) * w - x.length = i' * w by rw [hx, Nat.add_mul, Nat.one_mul]; omega]
        exact ih i' (fun y hy => hlen y (List.mem_cons_of_mem _ hy)) (by simpa using hi)
  have hmem : ∀ x ∈ List.ofFn f, x.length = w := by
    intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact hl j
  have h := haux (List.ofFn f) k.val hmem (by simp [k.isLt])
  simpa using h

end V2.Complete
