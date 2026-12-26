import fgred.Slots
import unlink.Distance

/-!
# Multi-Account (Including Single-Key) D1 Campaign Model with UTXO Validity

Generalises `UNLINK.md`'s fresh-key campaign (`ownerAt : Fin n ↪ Fin n`) to any
number `a ≥ 1` of accounts with an arbitrary (non-injective) key assignment
`ownerAt : Fin n → Fin a`, covering:
* `a = 1`: the real V2 single-key browser wallet (`note_format_v2.rs`,
  `browser_flow_v2.rs`, `flow-worker.js`) where one static account `nk` and
  public `owner_key` own all deposits and positive-value change notes;
* `a = 2`: two-account single-key unlinkability (`SingleKeySwap.lean`);
* `a = n` with injective `ownerAt`: the fresh-key wallet (`Swap.lean`).

Key structural improvements over the original `Campaign.lean`:
1. **Internal `mid` state hidden from `Reader` and deduplicated.** Because the
   intermediate nullifier sponge state `mid` is never published on chain, it is
   excluded from `PubView n a` and evaluated once per distinct `(ownerAt i,
   inputHead i)` equivalence class (`midRep`). Two spends of the same account
   whose input salts share a 4-limb prefix reuse the same `mid` permutation
   call, so single-key D1 unlinkability incurs **zero** `1 / p^4` prefix-collision
   penalty.
2. **Full UTXO validity inside `Routing` and `Plan`.** Every `Routing n a`
   enforces integer value conservation (`inVal = outVal + chgVal + feeVal`,
   no wrap mod `p`), value propagation across change hops (`valueHop`),
   key-to-owner consistency across change hops (`ownerHop`), positive input
   values (`posInput`), no double-spending of change notes (`noDoubleChange`),
   and distinct public salts per account (`distinctPublicSalt`), yielding
   `Routing.valueConservation`. `SpendValidAt` additionally packages 24-level
   Merkle-forest anchor membership and `cm[9] ≠ 0` non-empty sentinel checks on
   concrete runs.

-/

noncomputable section
namespace V2Model.FG.Unlink
open V2.Sound Chain Capacity
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The four per-spend stages whose visible outputs enter `PubView`. The
internal nullifier mid-state (`mid`) is never revealed on chain and is kept
hidden from `Reader`. -/
inductive PubStage where
  | serial | change | recipient | commit
  deriving DecidableEq

instance : Fintype PubStage := ⟨{.serial, .change, .recipient, .commit}, by
  intro s; cases s <;> simp⟩

theorem pubStage_card : Fintype.card PubStage = 4 := by decide

/-- Public-stage indices: one `owner` call per account `u : Fin a`, plus four
non-`mid` calls per spend `i : Fin n`. -/
abbrev PubIdx (n a : ℕ) := Fin a ⊕ (Fin n × PubStage)
abbrev PubView (n a : ℕ) := PubIdx n a → Visible
abbrev AccountKey (a : ℕ) := Fin a → Tail

/-- The public observer and public part of the wallet. Receives the visible
outputs of all `a` account owner hashes and all `4n` public spend stages
(excluding internal `mid` states), plus adaptive oracle access. -/
structure Reader (n a : ℕ) (O : Type) where
  play : PubView n a → Oracle → O
  log : O → List (Row W)
  recorded : ∀ v π e, e ∈ log (play v π) → agrees π e
  stable : ∀ v π ρ, (∀ e ∈ log (play v π), agrees ρ e) → play v ρ = play v π

/-- Either a public salt (deposit or received note), or the private change note
of an earlier spend. -/
abbrev Source (n : ℕ) := (Head × Tail) ⊕ Fin n

/-- UTXO-valid spend routing across `n` spends and `a` accounts. Unlike the
original `Routing`, `ownerAt : Fin n → Fin a` is NOT required to be injective
(so `a = 1` models the real V2 single-key wallet), and every spend satisfies
UTXO value conservation, hop value/owner consistency, and no double-spends. -/
structure Routing (n a : ℕ) where
  ownerAt : Fin n → Fin a
  changeOwner : Fin n → Fin a
  source : Fin n → Source n
  past : ∀ i j, source i = .inr j → j.val < i.val
  inVal : Fin n → Fin (2 ^ 30)
  outVal : Fin n → Fin (2 ^ 30)
  chgVal : Fin n → Fin (2 ^ 30)
  feeVal : Fin n → Fin (2 ^ 30)
  posInput : ∀ i, 0 < (inVal i).val
  balanceEq : ∀ i, (inVal i).val = (outVal i).val + (chgVal i).val + (feeVal i).val
  valueHop : ∀ i j, source i = .inr j → inVal i = chgVal j
  ownerHop : ∀ i j, source i = .inr j → ownerAt i = changeOwner j
  noDoubleChange : ∀ i j k, source i = .inr k → source j = .inr k → i = j
  distinctPublicSalt : ∀ i j s₁ s₂,
    ownerAt i = ownerAt j → source i = .inl s₁ → source j = .inl s₂ → s₁ = s₂ → i = j

/-- Hidden change value as an `M31` field element. -/
def Routing.amount {n a : ℕ} (r : Routing n a) (i : Fin n) : M :=
  ((r.chgVal i).val : M)

/-- Exact integer UTXO conservation across all `n` spends of any `Routing n a`:
the sum of initial (public-source) input values equals total recipient/withdrawn
outputs plus total fees plus total unspent change notes. -/
theorem Routing.valueConservation {n a : ℕ} (r : Routing n a) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (r.source i).isLeft), (r.inVal i).val) =
    (∑ i : Fin n, (r.outVal i).val) +
    (∑ i : Fin n, (r.feeVal i).val) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => ∀ i : Fin n, r.source i ≠ .inr j),
      (r.chgVal j).val) := by
  let S_in := Finset.univ.filter (fun i : Fin n => (r.source i).isRight)
  let S_chg := Finset.univ.filter (fun j : Fin n => ∃ i : Fin n, r.source i = .inr j)
  have hbij : ∑ i ∈ S_in, (r.inVal i).val = ∑ j ∈ S_chg, (r.chgVal j).val := by
    apply Finset.sum_nbij'
      (fun i => match r.source i with | .inr j => j | .inl _ => i)
      (fun j => if h : ∃ i, r.source i = .inr j then Classical.choose h else j)
    · intro i hi
      have hr : (r.source i).isRight = true := (Finset.mem_filter.mp hi).2
      cases h : r.source i with
      | inl _ => simp [h] at hr
      | inr j => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, h⟩⟩
    · intro j hj
      have hex : ∃ i, r.source i = .inr j := (Finset.mem_filter.mp hj).2
      have hch := Classical.choose_spec hex
      simp only [hex, ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hch]⟩
    · intro i hi
      have hr : (r.source i).isRight = true := (Finset.mem_filter.mp hi).2
      cases h : r.source i with
      | inl _ => simp [h] at hr
      | inr j =>
        have hex : ∃ i', r.source i' = .inr j := ⟨i, h⟩
        simp only [hex, ↓reduceDIte]
        exact r.noDoubleChange _ _ _ (Classical.choose_spec hex) h
    · intro j hj
      have hex : ∃ i, r.source i = .inr j := (Finset.mem_filter.mp hj).2
      simp only [hex, ↓reduceDIte, Classical.choose_spec hex]
    · intro i hi
      have hr : (r.source i).isRight = true := (Finset.mem_filter.mp hi).2
      cases h : r.source i with
      | inl _ => simp [h] at hr
      | inr j => exact congrArg Fin.val (r.valueHop i j h)
  have hsum_bal :
      (∑ i : Fin n, (r.inVal i).val) =
      (∑ i : Fin n, (r.outVal i).val) +
      (∑ i : Fin n, (r.chgVal i).val) +
      (∑ i : Fin n, (r.feeVal i).val) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => r.balanceEq i)
  have hsplit_in :
      (∑ i : Fin n, (r.inVal i).val) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => (r.source i).isLeft), (r.inVal i).val) +
      (∑ i ∈ S_in, (r.inVal i).val) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => (r.source i).isLeft)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    cases r.source i <;> simp [S_in]
  have hsplit_chg :
      (∑ j : Fin n, (r.chgVal j).val) =
      (∑ j ∈ S_chg, (r.chgVal j).val) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => ∀ i : Fin n, r.source i ≠ .inr j),
        (r.chgVal j).val) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => ∃ i, r.source i = .inr j)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp [not_exists]
  omega

/-- Causal evaluation rank for public-stage calls. -/
def pubOrder {n a : ℕ} : PubIdx n a → ℕ
  | .inl _ => 0
  | .inr (i, .serial) => 5 * i.val + 2
  | .inr (i, .change) => 5 * i.val + 3
  | .inr (i, .recipient) => 5 * i.val + 4
  | .inr (i, .commit) => 5 * i.val + 5

/-- A causal, UTXO-valid spend plan for `n` spends across `a` accounts. -/
structure Plan {n a : ℕ} {O : Type} (c : Reader n a O) where
  suffix : Fin a → Head
  route : PubView n a → O → Routing n a
  base : PubView n a → O → Fin n → W
  asset : PubView n a → O → Fin n → M
  before : ∀ v w π i, (∀ p, pubOrder p < 5 * i.val + 1 → v p = w p) →
    let r₁ := route v (c.play v π)
    let r₂ := route w (c.play w π)
    r₁.ownerAt i = r₂.ownerAt i ∧ r₁.source i = r₂.source i
  output : ∀ v w π i, (∀ p, pubOrder p < 5 * i.val + 5 → v p = w p) →
    let o₁ := c.play v π
    let o₂ := c.play w π
    base v o₁ i = base w o₂ i ∧ asset v o₁ i = asset w o₂ i ∧
      (route v o₁).amount i = (route w o₂).amount i

/-! ## Canonical `mid` Deduplication for Key Reuse -/

/-- First four limbs of the input salt of a source (depends only on `PubView`,
independent of the hidden tape). -/
def inputHead {n a : ℕ} (v : PubView n a) : Source n → Head
  | .inl s => s.1
  | .inr j => (v (.inr (j, .change))).2.2.1

/-- Two spends share the same first nullifier permutation (`mid`) iff they use
the same account key and the same 4-limb input salt prefix. -/
def sameMid {n a : ℕ} (r : Routing n a) (v : PubView n a) (k i : Fin n) : Prop :=
  r.ownerAt k = r.ownerAt i ∧ inputHead v (r.source k) = inputHead v (r.source i)

/-- Earliest spend `k ≤ i` sharing `(ownerAt, inputHead)` with spend `i`. -/
def midClass {n a : ℕ} (r : Routing n a) (v : PubView n a) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n => sameMid r v k i

def midRep {n a : ℕ} (r : Routing n a) (v : PubView n a) (i : Fin n) : Fin n :=
  (midClass r v i).min' ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩

theorem midRep_mem {n a : ℕ} (r : Routing n a) (v : PubView n a) (i : Fin n) :
    sameMid r v (midRep r v i) i := by
  have hm := Finset.min'_mem (midClass r v i)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
  exact (Finset.mem_filter.mp hm).2

theorem midRep_le {n a : ℕ} (r : Routing n a) (v : PubView n a) (i : Fin n) :
    midRep r v i ≤ i :=
  Finset.min'_le (midClass r v i) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩)

theorem midRep_min {n a : ℕ} (r : Routing n a) (v : PubView n a) {k i : Fin n}
    (h : sameMid r v k i) : midRep r v i ≤ k :=
  Finset.min'_le (midClass r v i) k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem midRep_eq_of_same {n a : ℕ} (r : Routing n a) (v : PubView n a) {i j : Fin n}
    (h : sameMid r v i j) : midRep r v i = midRep r v j := by
  have hset : midClass r v i = midClass r v j := by
    apply Finset.filter_congr
    intro k _
    exact ⟨fun hk => ⟨hk.1.trans h.1, hk.2.trans h.2⟩,
           fun hk => ⟨hk.1.trans h.1.symm, hk.2.trans h.2.symm⟩⟩
  simp only [midRep, hset]

theorem midRep_eq_iff {n a : ℕ} (r : Routing n a) (v : PubView n a) (i j : Fin n) :
    midRep r v i = midRep r v j ↔ sameMid r v i j := by
  constructor
  · intro heq
    have hi := midRep_mem r v i
    have hj := midRep_mem r v j
    rw [heq] at hi
    exact ⟨hi.1.symm.trans hj.1, hi.2.symm.trans hj.2⟩
  · exact midRep_eq_of_same r v

/-- A spend `i` is canonical if its `(ownerAt i, inputHead i)` has not appeared
at any strictly earlier spend `k < i`. -/
def isCanon {n a : ℕ} (r : Routing n a) (v : PubView n a) (i : Fin n) : Prop :=
  midRep r v i = i

theorem midRep_isCanon {n a : ℕ} (r : Routing n a) (v : PubView n a) (i : Fin n) :
    isCanon r v (midRep r v i) := by
  unfold isCanon
  exact midRep_eq_of_same r v (midRep_mem r v i)

/-- Canonical `mid` calls for a given routing `r` and public view `v`. -/
abbrev Canon {n a : ℕ} (r : Routing n a) (v : PubView n a) :=
  { i : Fin n // isCanon r v i }

/-- Active private permutation calls for `(r, v)`: the `a + 4n` public-stage
calls plus one `mid` call per canonical representative `k : Canon r v`. -/
abbrev ActIdx {n a : ℕ} (r : Routing n a) (v : PubView n a) :=
  PubIdx n a ⊕ Canon r v

/-- Hidden `Tail` coordinates (`Fin 6 → M`): `a` account keys plus one 6-word
hidden part per active private call. -/
abbrev ActSlot {n a : ℕ} (r : Routing n a) (v : PubView n a) :=
  Fin a ⊕ ActIdx r v

abbrev ActTape {n a : ℕ} (r : Routing n a) (v : PubView n a) :=
  ActSlot r v → Tail

/-- Hidden 18-word `Visible` parts of the canonical internal `mid` states. -/
abbrev MidVis {n a : ℕ} (r : Routing n a) (v : PubView n a) :=
  Canon r v → Visible

def actKeys {n a : ℕ} {r : Routing n a} {v : PubView n a} (h : ActTape r v) : AccountKey a :=
  fun u => h (.inl u)

def actOrder {n a : ℕ} {r : Routing n a} {v : PubView n a} : ActIdx r v → ℕ
  | .inl p => pubOrder p
  | .inr k => 5 * k.val.val + 1

/-- Whether a public-stage call hides its rate (`change`) or capacity. -/
def isChangeIdx {n a : ℕ} : PubIdx n a → Bool
  | .inr (_, .change) => true
  | _ => false

def actAnswer {n a : ℕ} {r : Routing n a} (v : PubView n a) (mv : MidVis r v)
    (h : ActTape r v) : ActIdx r v → W
  | .inl p =>
    if isChangeIdx p then (h (.inr (.inl p)), v p)
    else ((v p).1, h (.inr (.inl p)), (v p).2)
  | .inr k => ((mv k).1, h (.inr (.inr k)), (mv k).2)

def actRecover {n a : ℕ} {r : Routing n a} {v : PubView n a} :
    ActIdx r v → W → Tail × Visible
  | .inl p, w => if isChangeIdx p then w else (w.2.1, w.1, w.2.2)
  | .inr _, w => (w.2.1, w.1, w.2.2)

theorem actRead {n a : ℕ} {r : Routing n a} (v : PubView n a) (mv : MidVis r v)
    (h : ActTape r v) (idx : ActIdx r v) :
    actRecover idx (actAnswer v mv h idx) =
      (h (.inr idx), match idx with | .inl p => v p | .inr k => mv k) := by
  cases idx with
  | inl p =>
    simp only [actRecover, actAnswer]
    split <;> rfl
  | inr k => rfl

/-- Hidden six-word tail of a spend's input salt. -/
def inputTail {n a : ℕ} {r : Routing n a} {v : PubView n a} (h : ActTape r v) :
    Source n → Tail
  | .inl s => s.2
  | .inr j => h (.inr (.inl (.inr (j, .change))))

/-- Exact input to every active private Poseidon2-24 permutation call. -/
def actCall {n a : ℕ} {O : Type} {c : Reader n a O} (P : Plan c)
    (v : PubView n a) (o : O) (mv : MidVis (P.route v o) v)
    (h : ActTape (P.route v o) v) : ActIdx (P.route v o) v → W
  | .inl (.inl u) => (actKeys h u, tag 0x41530001 10, P.suffix u, 0, 0)
  | .inr k =>
    let r := P.route v o
    (actKeys h (r.ownerAt k.val), tag 0x41530002 20, P.suffix (r.ownerAt k.val),
      inputHead v (r.source k.val), 0)
  | .inl (.inr (i, .serial)) =>
    let r := P.route v o
    let k : Canon r v := ⟨midRep r v i, midRep_isCanon r v i⟩
    ((mv k).1 + inputTail h (r.source i), h (.inr (.inr k)), (mv k).2)
  | .inl (.inr (i, .change)) =>
    (addTag (v (.inr (i, .serial))).1 (domain false),
      h (.inr (.inl (.inr (i, .serial)))), (v (.inr (i, .serial))).2)
  | .inl (.inr (i, .recipient)) =>
    (addTag (v (.inr (i, .serial))).1 (domain true),
      h (.inr (.inl (.inr (i, .serial)))), (v (.inr (i, .serial))).2)
  | .inl (.inr (i, .commit)) =>
    let b := P.base v o i
    (b.1 + h (.inr (.inl (.inr (i, .change)))), b.2.1,
      absorb b ((P.route v o).amount i) (P.asset v o i))

/-- Non-dependent view of the public-stage outputs on a run. -/
def pubVal {n a : ℕ} {r : Routing n a} (v : PubView n a) (mv : MidVis r v)
    (h : ActTape r v) (p : PubIdx n a) : W :=
  actAnswer v mv h (.inl p)

/-- Non-dependent view of the `mid` permutation output for every spend `i`
(resolved through its canonical representative `midRep`). -/
def midVal {n a : ℕ} {r : Routing n a} (v : PubView n a) (mv : MidVis r v)
    (h : ActTape r v) (i : Fin n) : W :=
  actAnswer v mv h (.inr ⟨midRep r v i, midRep_isCanon r v i⟩)

/-- Consistency of `(v, mv, h)` with a permutation `π` under plan `P`. -/
def realRun {n a : ℕ} {O : Type} {c : Reader n a O} (P : Plan c)
    (π : Oracle) (v : PubView n a)
    (mv : MidVis (P.route v (c.play v π)) v)
    (h : ActTape (P.route v (c.play v π)) v) : Prop :=
  ∀ idx, π (actCall P v (c.play v π) mv h idx) = actAnswer v mv h idx

/-- Every `(π, key)` determines at most one consistent `(v, mv, h)`. Proved
without `HEq` by first equating `v₁ = v₂` via non-dependent `pubVal`/`midVal`
induction, then rewriting to equal types via `subst`. -/
theorem deterministicRun {n a : ℕ} {O : Type} {c : Reader n a O} (P : Plan c)
    {π : Oracle} {v₁ v₂ : PubView n a}
    {mv₁ : MidVis (P.route v₁ (c.play v₁ π)) v₁}
    {mv₂ : MidVis (P.route v₂ (c.play v₂ π)) v₂}
    {h₁ : ActTape (P.route v₁ (c.play v₁ π)) v₁}
    {h₂ : ActTape (P.route v₂ (c.play v₂ π)) v₂}
    (r₁ : realRun P π v₁ mv₁ h₁) (r₂ : realRun P π v₂ mv₂ h₂)
    (hk : actKeys h₁ = actKeys h₂) :
    ∃ hv : v₁ = v₂,
      (hv ▸ mv₁ : MidVis (P.route v₂ (c.play v₂ π)) v₂) = mv₂ ∧
      (hv ▸ h₁ : ActTape (P.route v₂ (c.play v₂ π)) v₂) = h₂ := by
  let o₁ := c.play v₁ π
  let o₂ := c.play v₂ π
  let rt₁ := P.route v₁ o₁
  let rt₂ := P.route v₂ o₂
  have pubRec (p : PubIdx n a) (eq : pubVal v₁ mv₁ h₁ p = pubVal v₂ mv₂ h₂ p) :
      h₁ (.inr (.inl p)) = h₂ (.inr (.inl p)) ∧ v₁ p = v₂ p := by
    have := (actRead v₁ mv₁ h₁ (.inl p)).symm.trans
      ((congrArg (actRecover (.inl p)) eq).trans (actRead v₂ mv₂ h₂ (.inl p)))
    exact Prod.mk.inj this
  have step : ∀ m : ℕ,
      (∀ p : PubIdx n a, pubOrder p < m → pubVal v₁ mv₁ h₁ p = pubVal v₂ mv₂ h₂ p) ∧
      (∀ i : Fin n, 5 * i.val + 1 < m → midVal v₁ mv₁ h₁ i = midVal v₂ mv₂ h₂ i) := by
    intro m
    induction m with
    | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      have prevV (p : PubIdx n a) (hp : pubOrder p < m) : v₁ p = v₂ p :=
        (pubRec p (ih.1 p hp)).2
      have prevH (p : PubIdx n a) (hp : pubOrder p < m) :
          h₁ (.inr (.inl p)) = h₂ (.inr (.inl p)) :=
        (pubRec p (ih.1 p hp)).1
      have bef (i : Fin n) (hi : 5 * i.val + 1 ≤ m) :
          rt₁.ownerAt i = rt₂.ownerAt i ∧ rt₁.source i = rt₂.source i :=
        P.before v₁ v₂ π i (fun p hp => prevV p (Nat.lt_of_lt_of_le hp hi))
      have ihead (i : Fin n) (hi : 5 * i.val + 1 ≤ m) :
          inputHead v₁ (rt₁.source i) = inputHead v₂ (rt₂.source i) := by
        rw [← (bef i hi).2]
        cases hs : rt₁.source i with
        | inl s => rfl
        | inr j =>
          have hlt := rt₁.past i j hs
          exact congrArg (fun x : Visible => x.2.2.1)
            (prevV (.inr (j, .change)) (by simp only [pubOrder]; omega))
      have itail (i : Fin n) (hi : 5 * i.val + 1 ≤ m) :
          inputTail h₁ (rt₁.source i) = inputTail h₂ (rt₂.source i) := by
        rw [← (bef i hi).2]
        cases hs : rt₁.source i with
        | inl s => rfl
        | inr j =>
          have hlt := rt₁.past i j hs
          exact prevH (.inr (j, .change)) (by simp only [pubOrder]; omega)
      constructor
      · intro p hp
        rcases p with u | ⟨i, s⟩
        · change actAnswer v₁ mv₁ h₁ (.inl (.inl u)) = actAnswer v₂ mv₂ h₂ (.inl (.inl u))
          rw [← r₁ (.inl (.inl u)), ← r₂ (.inl (.inl u))]
          simp only [actCall, hk]
        · cases s with
          | serial =>
            have hi : 5 * i.val + 1 < m := by simp only [pubOrder] at hp; omega
            have hm := ih.2 i hi
            change actAnswer v₁ mv₁ h₁ (.inl (.inr (i, .serial))) =
                   actAnswer v₂ mv₂ h₂ (.inl (.inr (i, .serial)))
            rw [← r₁ (.inl (.inr (i, .serial))), ← r₂ (.inl (.inr (i, .serial)))]
            apply congrArg π
            have hmid :
                h₁ (.inr (.inr ⟨midRep rt₁ v₁ i, midRep_isCanon rt₁ v₁ i⟩)) =
                h₂ (.inr (.inr ⟨midRep rt₂ v₂ i, midRep_isCanon rt₂ v₂ i⟩)) ∧
                mv₁ ⟨midRep rt₁ v₁ i, midRep_isCanon rt₁ v₁ i⟩ =
                mv₂ ⟨midRep rt₂ v₂ i, midRep_isCanon rt₂ v₂ i⟩ := by
              have h1 := actRead v₁ mv₁ h₁ (.inr ⟨midRep rt₁ v₁ i, midRep_isCanon rt₁ v₁ i⟩)
              have h2 := actRead v₂ mv₂ h₂ (.inr ⟨midRep rt₂ v₂ i, midRep_isCanon rt₂ v₂ i⟩)
              exact Prod.mk.inj (h1.symm.trans ((congrArg (fun w => (w.2.1, w.1, w.2.2)) hm).trans h2))
            dsimp only [actCall]
            change ((mv₁ ⟨midRep rt₁ v₁ i, midRep_isCanon rt₁ v₁ i⟩).1 + inputTail h₁ (rt₁.source i),
              h₁ (.inr (.inr ⟨midRep rt₁ v₁ i, midRep_isCanon rt₁ v₁ i⟩)),
              (mv₁ ⟨midRep rt₁ v₁ i, midRep_isCanon rt₁ v₁ i⟩).2) =
              ((mv₂ ⟨midRep rt₂ v₂ i, midRep_isCanon rt₂ v₂ i⟩).1 + inputTail h₂ (rt₂.source i),
              h₂ (.inr (.inr ⟨midRep rt₂ v₂ i, midRep_isCanon rt₂ v₂ i⟩)),
              (mv₂ ⟨midRep rt₂ v₂ i, midRep_isCanon rt₂ v₂ i⟩).2)
            rw [hmid.1, hmid.2, itail i (by omega)]
          | change =>
            have hser : pubOrder (.inr (i, .serial) : PubIdx n a) < m := by
              simp only [pubOrder] at hp ⊢; omega
            change actAnswer v₁ mv₁ h₁ (.inl (.inr (i, .change))) =
                   actAnswer v₂ mv₂ h₂ (.inl (.inr (i, .change)))
            rw [← r₁ (.inl (.inr (i, .change))), ← r₂ (.inl (.inr (i, .change)))]
            simp only [actCall, prevV _ hser, prevH _ hser]
          | recipient =>
            have hser : pubOrder (.inr (i, .serial) : PubIdx n a) < m := by
              simp only [pubOrder] at hp ⊢; omega
            change actAnswer v₁ mv₁ h₁ (.inl (.inr (i, .recipient))) =
                   actAnswer v₂ mv₂ h₂ (.inl (.inr (i, .recipient)))
            rw [← r₁ (.inl (.inr (i, .recipient))), ← r₂ (.inl (.inr (i, .recipient)))]
            simp only [actCall, prevV _ hser, prevH _ hser]
          | commit =>
            have hchg : pubOrder (.inr (i, .change) : PubIdx n a) < m := by
              simp only [pubOrder] at hp ⊢; omega
            have hout := P.output v₁ v₂ π i (fun q hq =>
              prevV q (by simp only [pubOrder] at hp; omega))
            change actAnswer v₁ mv₁ h₁ (.inl (.inr (i, .commit))) =
                   actAnswer v₂ mv₂ h₂ (.inl (.inr (i, .commit)))
            rw [← r₁ (.inl (.inr (i, .commit))), ← r₂ (.inl (.inr (i, .commit)))]
            simp only [actCall, hout.1, hout.2.1, hout.2.2, prevH _ hchg]
      · intro i hi
        have hle : 5 * i.val + 1 ≤ m := by omega
        unfold midVal
        rw [← r₁ (.inr ⟨midRep rt₁ v₁ i, midRep_isCanon rt₁ v₁ i⟩),
            ← r₂ (.inr ⟨midRep rt₂ v₂ i, midRep_isCanon rt₂ v₂ i⟩)]
        apply congrArg π
        have hrep1 := midRep_mem rt₁ v₁ i
        have hrep2 := midRep_mem rt₂ v₂ i
        simp only [actCall]
        rw [hrep1.1, hrep1.2, hrep2.1, hrep2.2, (bef i hle).1, ihead i hle, hk]
  have hv : v₁ = v₂ := by
    funext p
    exact (pubRec p ((step (pubOrder p + 1)).1 p (Nat.lt_succ_self _))).2
  subst hv
  refine ⟨rfl, ?_, ?_⟩
  · funext k
    have hm := (step (5 * k.val.val + 2)).2 k.val (Nat.lt_succ_self _)
    unfold midVal at hm
    have hk_eq : (⟨midRep (P.route v₁ (c.play v₁ π)) v₁ k.val,
        midRep_isCanon (P.route v₁ (c.play v₁ π)) v₁ k.val⟩ :
        Canon (P.route v₁ (c.play v₁ π)) v₁) = k := Subtype.ext k.property
    rw [hk_eq] at hm
    have h1 := actRead v₁ mv₁ h₁ (.inr k)
    have h2 := actRead v₁ mv₂ h₂ (.inr k)
    exact (Prod.mk.inj (h1.symm.trans ((congrArg (actRecover (.inr k)) hm).trans h2))).2
  · funext s
    rcases s with u | (p | k)
    · exact congrFun hk u
    · exact (pubRec p ((step (pubOrder p + 1)).1 p (Nat.lt_succ_self _))).1
    · have hm := (step (5 * k.val.val + 2)).2 k.val (Nat.lt_succ_self _)
      unfold midVal at hm
      have hk_eq : (⟨midRep (P.route v₁ (c.play v₁ π)) v₁ k.val,
          midRep_isCanon (P.route v₁ (c.play v₁ π)) v₁ k.val⟩ :
          Canon (P.route v₁ (c.play v₁ π)) v₁) = k := Subtype.ext k.property
      rw [hk_eq] at hm
      have h1 := actRead v₁ mv₁ h₁ (.inr k)
      have h2 := actRead v₁ mv₂ h₂ (.inr k)
      exact (Prod.mk.inj (h1.symm.trans ((congrArg (actRecover (.inr k)) hm).trans h2))).1

/-- Received recipient salt of spend `i` from `PubView`. -/
def receivedSalt {n a : ℕ} (v : PubView n a) (i : Fin n) : Head × Tail :=
  ((v (.inr (i, .recipient))).2.2.1, (v (.inr (i, .recipient))).1)

/-- On any consistent run, both the consumed change salt and the recipient salt
match the exact D1 domain-separated sponge squeezes of the nullifier final state. -/
theorem changeInput {n a : ℕ} {O : Type} {c : Reader n a O} (P : Plan c)
    {π : Oracle} {v : PubView n a}
    {mv : MidVis (P.route v (c.play v π)) v}
    {h : ActTape (P.route v (c.play v π)) v}
    (run : realRun P π v mv h) (i j : Fin n)
    (e : (P.route v (c.play v π)).source i = .inr j) :
    (inputHead v ((P.route v (c.play v π)).source i),
     inputTail h ((P.route v (c.play v π)).source i)) =
      pair (squeeze (ideal π) false (lanes (actAnswer v mv h (.inl (.inr (j, .serial)))))) ∧
    receivedSalt v j =
      pair (squeeze (ideal π) true (lanes (actAnswer v mv h (.inl (.inr (j, .serial)))))) := by
  rw [e, squeezeSlots, squeezeSlots]
  constructor
  · change _ = pair (packed (lanes (π (actCall P v (c.play v π) mv h (.inl (.inr (j, .change)))))))
    rw [run (.inl (.inr (j, .change))), packedSlots]
    rfl
  · change _ = pair (packed (lanes (π (actCall P v (c.play v π) mv h (.inl (.inr (j, .recipient)))))))
    rw [run (.inl (.inr (j, .recipient))), packedSlots]
    rfl

/-! ## Merkle Membership and Non-Empty Sentinel Validity on Concrete Runs -/

/-- Full on-chain spend validity at spend `i` on a concrete run `(π, v, mv, h)`:
24-level Merkle path against `anchorRoot`, pair-leaf occupancy, and `cm[9] ≠ 0`
non-empty sentinel checks on input, change, and recipient commitments (matching
`V2.Funds.UtxoConservation24.SpendRelation24` and `V2-PIN-3.md` §1.2). -/
structure SpendValidAt (ops : HashOps24) (pub : PublicPayment24) (w : SpendWitness24) : Prop where
  spendRel : SpendRelation24 ops pub w
  inNonEmpty : NonEmptySentinel (inputCommitment24 ops pub w)
  chgNonEmpty : NonEmptySentinel (changeCommitment24 ops pub w)
  recNonEmpty : pub.kind = .privateTransfer →
    NonEmptySentinel (recipientCommitment24 ops pub w)

/-- Probability bound on hitting a zero limb `cm[9] = 0` on one uniform `M31`
word: exactly `1 / p` (so across `3n` commitments per `n` spends, at most
`3n / p` of draws abort on the sentinel filter). -/
theorem sentinelMissRate :
    ((Finset.univ.filter fun x : M => x = 0).card : ℝ) / (Fintype.card M : ℝ) =
      1 / (V2.Sound.p : ℝ) := by
  have h1 : (Finset.univ.filter fun x : M => x = 0) = {0} := by
    ext x; simp
  rw [h1, Finset.card_singleton, ZMod.card]
  norm_num

#print axioms Routing.valueConservation
#print axioms deterministicRun
#print axioms changeInput
#print axioms sentinelMissRate
end V2Model.FG.Unlink
