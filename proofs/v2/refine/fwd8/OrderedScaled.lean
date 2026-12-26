import GeomDec.Soundness

/-!
# Scan-Ordered Scaled Byte-Oracle Soundness Model (`fwd8.OrderedScaled`)

Replaces `Sound/Decision.lean`'s noncomputable `enumSet` ordering (`IOP.order (w .queries)`)
in the final three stages (`.residual`, `.finalBatch`, `.finalRounds`) with the exact scan-order
21-tuple `ord : Fin 21 → Line₁` drawn by the pinned Aspis V2 verifier (`f5w24_verify.rs`,
`AspisV2/Funs.lean`).

Because the scan-ordered 21-tuple is fixed deterministically by the `.queries` draw strictly before
`.residual`, `.finalBatch`, and `.finalRounds` are sampled, and every stage up through `.queries`
(including the query-set hitting event `Hit D m w p`) depends only on the unordered 21-element
subset `(w .queries).val = {ord i | i : Fin 21}`, we transport the refereed byte-oracle reduction
`Exchange.reduction` (`P5/Transport.lean`) directly to the scan-ordered scaled model without
modifying any file in `docs/v2-128/lean436/` and with the exact same bound
`Q * (RO.factor * readLimit) + J Q`.

This eliminates `QueryOrderAligned` completely.
-/

open Finset Polynomial
open scoped Classical V2.Sound.Concrete
noncomputable section

namespace V2.Refine.Fwd8

open V2.Sound
open V2.Sound.IOP
open V2.Sound.RO
open V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict
open V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom (v2Geometry v2Codes v2Scan v2_bound_at_2_96 v2_bound_at_2_127)
open V2.Sound.GeomDec

set_option autoImplicit false
set_option maxRecDepth 4096

local notation "m" => Record.excluded

/-! ### Part 1: Scan-order 21-tuple extraction from the 64-line draw and partial probes -/

/-- Collect up to 21 distinct elements from `x : Fin n → I` in exact first-seen scan order,
appending each fresh element to the end of `acc`. -/
def collectOrdered {I : Type} : (n : ℕ) → (Fin n → I) → List I → List I
  | 0, _, acc => acc
  | n + 1, x, acc =>
    if acc.length = 21 then acc
    else
      let u := x 0
      collectOrdered n (Fin.tail x) (if u ∈ acc then acc else acc ++ [u])

theorem collectOrdered_nodup {I : Type} (n : ℕ) (x : Fin n → I) (acc : List I)
    (hnd : acc.Nodup) : (collectOrdered n x acc).Nodup := by
  induction n generalizing acc with
  | zero => exact hnd
  | succ n ih =>
    unfold collectOrdered
    by_cases hlen : acc.length = 21
    · simp only [hlen, ↓reduceIte]; exact hnd
    · simp only [hlen, ↓reduceIte]
      by_cases hmem : x 0 ∈ acc
      · simp only [hmem, ↓reduceIte]; exact ih _ _ hnd
      · simp only [hmem, ↓reduceIte]
        apply ih
        rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb
        subst hb
        exact fun heq => hmem (heq ▸ ha)

theorem collectOrdered_toFinset {I : Type} (n : ℕ) (x : Fin n → I) (acc : List I)
    (hnd : acc.Nodup) :
    (collectOrdered n x acc).toFinset = V2.Sound.RO.collect n x acc.toFinset := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    unfold collectOrdered V2.Sound.RO.collect
    have hcard : acc.toFinset.card = acc.length := List.toFinset_card_of_nodup hnd
    rw [hcard]
    by_cases hlen : acc.length = 21
    · simp only [hlen, ↓reduceIte]
    · simp only [hlen, ↓reduceIte]
      by_cases hmem : x 0 ∈ acc
      · simp only [hmem, ↓reduceIte]
        rw [ih _ _ hnd]
        congr 1
        ext z
        simp only [Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun hz => Or.inr hz, fun hz => hz.elim (fun h => h ▸ hmem) id⟩
      · simp only [hmem, ↓reduceIte]
        have hnd' : (acc ++ [x 0]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton] at hb
          subst hb
          exact fun heq => hmem (heq ▸ ha)
        rw [ih _ _ hnd']
        congr 1
        ext z
        simp [Finset.mem_insert]

theorem collectOrdered_length_eq_21_of_chooseSet {I : Type} [Fintype I]
    {x : Fin 64 → I} {q : Picked I} (hq : chooseSet x = some q) :
    (collectOrdered 64 x []).length = 21 ∧
    (collectOrdered 64 x []).Nodup ∧
    ∀ z, z ∈ q.val ↔ z ∈ collectOrdered 64 x [] := by
  have hcol : V2.Sound.RO.collect 64 x ∅ = q.val := (scan_event x q).mp hq
  have hnd : (collectOrdered 64 x []).Nodup := collectOrdered_nodup 64 x [] List.nodup_nil
  have hset : (collectOrdered 64 x []).toFinset = q.val := by
    have h := collectOrdered_toFinset 64 x [] List.nodup_nil
    simpa [hcol] using h
  have hlen : (collectOrdered 64 x []).length = 21 := by
    rw [← List.toFinset_card_of_nodup hnd, hset]
    exact (Finset.mem_powersetCard.mp q.property).2
  refine ⟨hlen, hnd, fun z => ?_⟩
  rw [← hset, List.mem_toFinset]

/-- Partial-probe version of `collectOrdered`, stopping as soon as 21 distinct elements
have been collected without inspecting unread suffix slots. -/
def partialScanOrdered {I : Type} : (n : ℕ) → (Fin n → Option I) → List I → Option (List I)
  | 0, _, acc => some acc
  | n + 1, x, acc =>
    if acc.length = 21 then some acc
    else do
      let u ← x 0
      partialScanOrdered n (Fin.tail x) (if u ∈ acc then acc else acc ++ [u])

theorem partialScanOrdered_ok {I : Type} (n : ℕ) (x : Fin n → Option I) (y : Fin n → I)
    (same : ∀ i v, x i = some v → v = y i) (acc ls : List I)
    (ok : partialScanOrdered n x acc = some ls) :
    collectOrdered n y acc = ls := by
  induction n generalizing acc with
  | zero => exact Option.some.inj ok
  | succ n ih =>
    unfold partialScanOrdered at ok
    unfold collectOrdered
    by_cases hlen : acc.length = 21
    · simp only [hlen, ↓reduceIte] at ok ⊢
      exact Option.some.inj ok
    · simp only [hlen, ↓reduceIte] at ok ⊢
      cases e : x 0 with
      | none => simp [e] at ok
      | some u =>
        obtain rfl := same 0 u e
        simp only [e, Option.bind_eq_bind, Option.bind_some] at ok
        exact ih (Fin.tail x) (Fin.tail y) (fun i => same i.succ) _ ok

theorem partialScanOrdered_nodup {I : Type} (n : ℕ) (x : Fin n → Option I) (acc ls : List I)
    (hnd : acc.Nodup) (ok : partialScanOrdered n x acc = some ls) : ls.Nodup := by
  induction n generalizing acc with
  | zero =>
    obtain rfl := Option.some.inj ok
    exact hnd
  | succ n ih =>
    unfold partialScanOrdered at ok
    by_cases hlen : acc.length = 21
    · simp only [hlen, ↓reduceIte] at ok
      obtain rfl := Option.some.inj ok
      exact hnd
    · simp only [hlen, ↓reduceIte] at ok
      cases e : x 0 with
      | none => simp [e] at ok
      | some u =>
        simp only [e, Option.bind_eq_bind, Option.bind_some] at ok
        by_cases hm : u ∈ acc
        · simp only [hm, ↓reduceIte] at ok
          exact ih _ _ hnd ok
        · simp only [hm, ↓reduceIte] at ok
          apply ih _ _ _ ok
          rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton] at hb
          subst hb
          exact fun heq => hm (heq ▸ ha)

theorem partialScanOrdered_to_scan {I : Type} (n : ℕ) (x : Fin n → Option I)
    (acc ls : List I) (hnd : acc.Nodup) (ok : partialScanOrdered n x acc = some ls) :
    Partial.scan n x acc.toFinset = some ls.toFinset := by
  induction n generalizing acc with
  | zero =>
    obtain rfl := Option.some.inj ok
    rfl
  | succ n ih =>
    unfold partialScanOrdered at ok
    unfold Partial.scan
    have hcard : acc.toFinset.card = acc.length := List.toFinset_card_of_nodup hnd
    rw [hcard]
    by_cases hlen : acc.length = 21
    · simp only [hlen, ↓reduceIte] at ok ⊢
      obtain rfl := Option.some.inj ok
      rfl
    · simp only [hlen, ↓reduceIte] at ok ⊢
      cases e : x 0 with
      | none => simp [e] at ok
      | some u =>
        simp only [e, Option.bind_eq_bind, Option.bind_some] at ok ⊢
        by_cases hm : u ∈ acc
        · simp only [hm, ↓reduceIte] at ok
          have hset : insert u acc.toFinset = acc.toFinset := by
            ext z; simp only [Finset.mem_insert, List.mem_toFinset]
            exact ⟨fun hz => hz.elim (fun h => h ▸ hm) id, Or.inr⟩
          rw [hset]
          exact ih _ _ hnd ok
        · simp only [hm, ↓reduceIte] at ok
          have hnd' : (acc ++ [u]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
            rw [List.mem_singleton] at hb
            subst hb
            exact fun heq => hm (heq ▸ ha)
          have hset : insert u acc.toFinset = (acc ++ [u]).toFinset := by
            ext z; simp [Finset.mem_insert]
          rw [hset]
          exact ih _ _ hnd' ok

/-- Total helper returning the scan-ordered 21-tuple from a 64-line draw `y`, defaulting to
`(0, 0)` outside the 21-element success case. -/
def scanTupleOf (y : Fin 64 → Line₁) : Fin 21 → Line₁ :=
  fun i => (collectOrdered 64 y [])[i.val]?.getD (0, 0)

theorem scanTupleOf_spec {y : Fin 64 → Line₁} {q : Sample} (hq : chooseSet y = some q) :
    Function.Injective (scanTupleOf y) ∧
    (∀ i : Fin 21, scanTupleOf y i ∈ q.val) ∧
    (∀ u ∈ q.val, ∃ i : Fin 21, scanTupleOf y i = u) := by
  obtain ⟨hlen, hnd, hmem_iff⟩ := collectOrdered_length_eq_21_of_chooseSet hq
  have hget (i : Fin 21) :
      scanTupleOf y i = (collectOrdered 64 y [])[i.val]'(by omega) := by
    unfold scanTupleOf
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [hget i, hget j] at hij
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp hij
    exact Fin.ext hidx
  · intro i
    rw [hget i, hmem_iff]
    exact List.getElem_mem _
  · intro u hu
    rw [hmem_iff] at hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    refine ⟨⟨k, by omega⟩, ?_⟩
    rw [hget ⟨k, by omega⟩]

/-- Extract the scan-order 21-tuple directly from a trace's `.queries` probes when the
partial scan succeeds and produces 21 lines. -/
def traceScanTuple {Q : ℕ} (e : Fin orderF ≃ F) (t : Exchange.Trace) (pos : Fin Q) :
    Option (Fin 21 → Line₁) :=
  match partialScanOrdered 64 (Partial.unpack (probe e t pos .queries (0 : Fin 1))) [] with
  | some ls => if h : ls.length = 21 then some (fun i => ls[i.val]'(by omega)) else none
  | none => none

theorem traceScanTuple_eq_scanTupleOf {Q : ℕ} {e : Fin orderF ≃ F} {t : Exchange.Trace}
    {pos : Fin Q} {x : Raw (v2 e)} {d : Pad e}
    (ok : agrees e t pos .queries x d) {ord : Fin 21 → Line₁}
    (ht : traceScanTuple e t pos = some ord) :
    ord = scanTupleOf (x .queries (0 : Fin 1)) := by
  unfold traceScanTuple at ht
  cases hps : partialScanOrdered 64 (Partial.unpack (probe e t pos .queries (0 : Fin 1))) [] with
  | none => simp [hps] at ht
  | some ls =>
    rw [hps] at ht
    dsimp only at ht
    split at ht
    · rename_i hlen
      obtain rfl := Option.some.inj ht
      have hcol : collectOrdered 64 (x .queries (0 : Fin 1)) [] = ls :=
        partialScanOrdered_ok 64 _ _
          (Partial.unpack_ok _ _ _ (Run.get e t pos ok (0 : Fin 1))) [] ls hps
      funext i
      unfold scanTupleOf
      rw [hcol, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · contradiction

theorem traceScanTuple_spec {Q : ℕ} {e : Fin orderF ≃ F} {t : Exchange.Trace}
    {pos : Fin Q} {ord : Fin 21 → Line₁}
    (ht : traceScanTuple e t pos = some ord) :
    ∃ q : Sample,
      Partial.scan 64 (Partial.unpack (probe e t pos .queries (0 : Fin 1))) ∅ = some q.val ∧
      Function.Injective ord ∧
      (∀ i : Fin 21, ord i ∈ q.val) ∧
      (∀ u ∈ q.val, ∃ i : Fin 21, ord i = u) := by
  unfold traceScanTuple at ht
  cases hps : partialScanOrdered 64 (Partial.unpack (probe e t pos .queries (0 : Fin 1))) [] with
  | none => simp [hps] at ht
  | some ls =>
    rw [hps] at ht
    dsimp only at ht
    split at ht
    · rename_i hlen
      obtain rfl := Option.some.inj ht
      have hnd : ls.Nodup := partialScanOrdered_nodup 64 _ [] ls List.nodup_nil hps
      have hscan := partialScanOrdered_to_scan 64 (Partial.unpack (probe e t pos .queries (0 : Fin 1)))
        [] ls List.nodup_nil hps
      have hcard : (@List.toFinset Line₁ (Classical.decEq _) ls).card = 21 := by
        rw [@List.toFinset_card_of_nodup Line₁ (Classical.decEq _) ls hnd, hlen]
      let q : Sample := RO.asSet (@List.toFinset Line₁ (Classical.decEq _) ls) hcard
      refine ⟨q, hscan, ?_, ?_, ?_⟩
      · intro i j hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
      · intro i
        exact (@List.mem_toFinset Line₁ (Classical.decEq _) _ _).mpr (List.getElem_mem _)
      · intro u hu
        have hmem : u ∈ ls := (@List.mem_toFinset Line₁ (Classical.decEq _) _ _).mp hu
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
        exact ⟨⟨k, by omega⟩, rfl⟩
    · contradiction

/-! ### Part 2: Ordered-query residual, acceptance, and soundness for any covering 21-tuple -/

section OrderedIOP
variable {B E K : Type} [Field B] [Field E] [Field K]
variable (D : Geometry B E K) (A : Air E K) (m' : Finset E) [Nonempty (Outside m')]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m')

/-- Residual batching polynomial indexed by an explicit ordered 21-tuple `ord : Fin 21 → Line₁`. -/
def orderedResidual (ord : Fin 21 → Line₁) (v : Line₁ → K) : K[X] :=
  Polynomial.ofFn 21 (fun i => v (ord i))

def orderedQuery (ord : Fin 21 → Line₁) (i : Tail) : K :=
  (orderedResidual ord (fun u => A.queryWeight u.1 i)).eval (rho D m' w)

def orderedQueryClaim (ord : Fin 21 → Line₁) : K :=
  (orderedResidual ord (rightValue D m' T w)).eval (rho D m' w)

def orderedLastWeight (ord : Fin 21 → Line₁) : Tail → K :=
  folded D A m' w + D.e (w .finalBatch) • orderedQuery D A m' w ord

def orderedLastClaim (ord : Fin 21 → Line₁) : K :=
  secondOut D m' T w + D.e (w .finalBatch) * orderedQueryClaim D m' T w ord

def orderedLastError (ord : Fin 21 → Line₁) : K[X] :=
  C (secondOut D m' T w - dot T.final (folded D A m' w)) +
    C (orderedQueryClaim D m' T w ord - dot T.final (orderedQuery D A m' w ord)) * X

/-- Acceptance predicate using the explicit scan-order 21-tuple `ord` instead of `enumSet`. -/
structure OrderedAccept (ord : Fin 21 → Line₁) : Prop where
  semantic : Chain (fun i => (T.semantic i).val) (w .masked) T.total (terminal D A m' w T.answers)
  distinct : let o := points D m' w
             o.1 ≠ o.2.1 ∧ o.1 ≠ o.2.2 ∧ o.2.1 ≠ o.2.2
  first : foldIn T.first.val = claim D m' T w
  second : foldIn T.second.val = firstOut D m' T w
  check : (orderedResidual ord (left D m' T w)).eval (rho D m' w) = 0
  final : Chain (fun i => (T.certificate i).val) (lastPoint D m' w) (orderedLastClaim D m' T w ord)
    (A.finalEval T.final (lastPoint D m' w) *
      A.finalEval (orderedLastWeight D A m' w ord) (lastPoint D m' w))

/-- Final-stage registration obligations parameterized by an explicit ordered 21-tuple `ord`. -/
structure OrderedFinalTests (p : Strategy (Game D m')) (ord : Fin 21 → Line₁) : Prop where
  evaluation : ∀ v i, (D.last.poly v).eval (D.nodes.z i) = dot v (A.queryWeight i)
  residuals :
    Recorded (msg D m' w p .residual : Polys K 2 20) (orderedResidual ord (left D m' T w)) ∧
    Recorded (msg D m' w p .residual : Polys K 2 20) (orderedResidual ord (right D m' T w))
  pair : Recorded (msg D m' w p .finalBatch : Polys K 1 1) (orderedLastError D A m' T w ord)
  partialSums : ∃ t : Fin 6 → K[X],
    Chain t (lastPoint D m' w) (dot T.final (orderedLastWeight D A m' w ord))
      (A.finalEval T.final (lastPoint D m' w) *
        A.finalEval (orderedLastWeight D A m' w ord) (lastPoint D m' w)) ∧
    ∀ i, Recorded ((msg D m' w p .finalRounds : Sequence E K 6 1 2) i
      (prefixAt i (w .finalRounds : Fin 6 → E))) ((T.certificate i).val - t i)

theorem orderedLastPair {p : Strategy (Game D m')} {ord : Fin 21 → Line₁}
    (tests : OrderedFinalTests D A m' T w p ord) (safe : IOP.Safe D m' w p)
    (acc : OrderedAccept D A m' T w ord) :
    secondOut D m' T w = dot T.final (folded D A m' w) ∧
    orderedQueryClaim D m' T w ord = dot T.final (orderedQuery D A m' w ord) := by
  obtain ⟨t, ht, hreg⟩ := tests.partialSums
  have eq := chain_start acc.final ht (by
    intro i hi
    apply sub_eq_zero.mp
    apply keep (x := lastPoint D m' w i) (fun h => safe .finalRounds ⟨i, h⟩) (hreg i)
    exact (eval_sub _ _ _).trans (sub_eq_zero.mpr hi))
  have hz : (orderedLastError D A m' T w ord).eval (D.e (w .finalBatch)) = 0 := by
    unfold orderedLastError
    rw [eval_add, eval_mul, eval_C, eval_C, eval_X]
    unfold orderedLastWeight orderedLastClaim dot at eq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
      mul_left_comm _ (D.e (w .finalBatch)) _, ← mul_sum] at eq
    unfold dot
    linear_combination eq
  have hp := linear_pair _ _ (keep (safe .finalBatch) tests.pair hz)
  exact ⟨sub_eq_zero.mp hp.1, sub_eq_zero.mp hp.2⟩

theorem orderedWeighted {p : Strategy (Game D m')} {ord : Fin 21 → Line₁}
    (tests : OrderedFinalTests D A m' T w p ord) :
    (orderedResidual ord (right D m' T w)).eval (rho D m' w) =
      orderedQueryClaim D m' T w ord - dot T.final (orderedQuery D A m' w ord) := by
  let v := fun j => A.queryWeight (ord j).1
  have eq : orderedResidual ord (right D m' T w) =
      orderedResidual ord (rightValue D m' T w) - Polynomial.ofFn 21 (fun j => dot T.final (v j)) := by
    unfold orderedResidual
    rw [← map_sub]
    congr 1
    ext j
    exact congrArg (rightValue D m' T w (ord j) - ·) (tests.evaluation _ _)
  rw [eq, eval_sub, IOP.collect]
  rfl

attribute [local irreducible] IOP.support

theorem orderedSampled {p : Strategy (Game D m')} {ord : Fin 21 → Line₁}
    (cover : ∀ u ∈ (w .queries : Sample).val, ∃ j : Fin 21, ord j = u)
    (o : Oracles D m' T w p) (tests : OrderedFinalTests D A m' T w p ord)
    (safe : IOP.Safe D m' w p) (acc : OrderedAccept D A m' T w ord) : Hit D m' w p := by
  have l := keep (safe .residual) tests.residuals.1 acc.check
  have r := keep (safe .residual) tests.residuals.2 ((orderedWeighted D A m' T w tests).trans
    (sub_eq_zero.mpr (orderedLastPair D A m' T w tests safe acc).2))
  unfold Hit
  rw [o.set]
  intro i hi
  obtain ⟨j, rfl⟩ := cover i hi
  exact (in_support D m' T w (ord j)).mpr ⟨IOP.unpack l j, IOP.unpack r j⟩

theorem orderedBindClaims {p : Strategy (Game D m')} {ord : Fin 21 → Line₁}
    (C : Codes D) (tests : OpeningTests D A m' T w p)
    (fin : OrderedFinalTests D A m' T w p ord) (safe : IOP.Safe D m' w p)
    (acc : OrderedAccept D A m' T w ord)
    {v} (hv : listed D T v) (code : InCode D v)
    (b : Backwards D m' T w (IOP.support D m' T w) (primal D m' w v)) :
    ∀ i j, discrepancy D A m' T w v i j = 0 := by
  have last := (orderedLastPair D A m' T w fin safe acc).1
  rw [← b.final] at last
  have h₂ := fold_binding C.four (safe .fold₁) (tests.second v hv code) last
  rw [acc.second] at h₂
  have firstReg := tests.first v hv code
  unfold firstError at firstReg
  have h₁ := fold_binding (s := T.first.val) (a := α D m' w) (u := primal D m' w v)
    (w := weights D A m' w) C.four (safe .fold₀) firstReg h₂
  rw [acc.first, ← true_at] at h₁
  have h := sub_eq_zero.mp (keep (safe .kappa) (tests.kappa v hv code)
    (by rw [eval_sub]; exact sub_eq_zero.mpr h₁))
  have coeff := injective_ofFn 8 h
  apply separate (safe .affineBatch) (tests.values v hv code)
  intro i
  have eq := congrFun coeff i.succ
  simp only [Fin.cons_succ, primal, dot_batch] at eq
  unfold discrepancy IOP.batch
  simp only [smul_sub, sum_sub_distrib]
  unfold IOP.batch at eq
  rw [sub_add_sub_comm]
  exact sub_eq_zero.mpr eq

theorem orderedConstraints {p : Strategy (Game D m')} {ord : Fin 21 → Line₁}
    (safe : IOP.Safe D m' w p) (acc : OrderedAccept D A m' T w ord)
    {bits v} (tests : SemanticTests D A m' T w p bits v)
    (correct : ∀ i j, discrepancy D A m' T w v i j = 0) : ValidRows D A m' w v := by
  obtain ⟨j, hj⟩ := tests.partialSums
  rw [actual_answers D A m' T w correct] at hj
  have h := masked_total (safe .masked) (by simp only [tests.sent]; exact acc.semantic) hj
  have hz := keep (safe .eta) tests.total (by
    let η : E := w .eta
    change (totalError D A m' T w bits v).eval η = 0
    simp only [totalError, eval_add, eval_C, eval_mul, eval_X]
    unfold trueTotal at h
    rw [sub_add_eq_add_sub, h, sub_self])
  have he := IOP.unpack (keep (safe .mu) tests.sums (linear_pair _ _ hz).2)
  have zero := uncontract (safe .equality) tests.eq (by simpa only [Fin.cons_zero, interp] using he 0)
  refine ⟨allZero (safe .theta) tests.row ?_, fun i => ?_⟩
  · intro i
    obtain ⟨x, rfl⟩ := bits.surjective i
    exact zero x
  · simpa only [Fin.cons_succ] using he i.succ

/-- Ordered-query analogue of `IOP.Tables`: identical to `Tables` on every stage up through
`.queries`, and uses `OrderedFinalTests` for `.residual`, `.finalBatch`, `.finalRounds`. -/
structure OrderedTables (p : Strategy (Game D m')) (bits : Bits ≃ IOP.Row)
    (layout : (Fin 27 → IOP.Row → E) → Links E) (ord : Fin 21 → Line₁) : Prop where
  final : OrderedFinalTests D A m' T w p ord
  parity : ∀ v, listed D T v → DirectionTest (msg D m' w p .affineBatch) (γ D m' w) (parityVec D v)
  values : ∀ v, listed D T v → InCode D v →
    DirectionTest (msg D m' w p .affineBatch) (γ D m' w) (discrepancy D A m' T w v)
  kappa : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m' w p .kappa : Polys K 469 7) (claimPoly D m' T w - truePoly D A m' w v)
  first : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m' w p .fold₀ : Fold Line₁ K).discrepancy (firstError D A m' T w v)
  second : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m' w p .fold₁ : Fold Line₂ K).discrepancy (secondError D A m' T w v)
  endpoint : ∀ v, listed D T v → InCode D v → EndpointLaw D A m' w v
  semantic : ∀ v, listed D T v → InCode D v → SemanticTests D A m' T w p bits v
  copy : CopyTests D A m' T w p layout

attribute [local irreducible] modelFailure rowEvent
attribute [-instance] Fintype.decidablePiFintype in
theorem ordered_sound {p : Strategy (Game D m')} {bits : Bits ≃ IOP.Row}
    {layout : (Fin 27 → IOP.Row → E) → Links E} {ord : Fin 21 → Line₁}
    (cover : ∀ u ∈ (w .queries : Sample).val, ∃ j : Fin 21, ord j = u)
    (C : Codes D) (prover : Prover D m') (hT : T = IOP.run D m' prover w)
    (tables : OrderedTables D A m' T w p bits layout ord)
    (acc : OrderedAccept D A m' T w ord)
    (good : ∀ i, w ∉ rowEvent (Game D m') (register D m' C prover p) i) :
    ∃ v, Solution D A m' T w v := by
  subst hT
  have hout : w ∉ modelFailure D m' (register D m' C prover p) := by
    intro bad
    have hg := (covered D m' (register D m' C prover p)) (x := w) bad
    unfold groups at hg
    rw [mem_biUnion] at hg
    obtain ⟨i, _, hi⟩ := hg
    exact good i hi
  have safe := safe_of_outside D m' w (register D m' C prover p) hout
  have horac : Oracles D m' (IOP.run D m' prover w) w (register D m' C prover p) :=
    actual_oracles D m' w C prover p
  have hfin : OrderedFinalTests D A m' (IOP.run D m' prover w) w (register D m' C prover p) ord := by
    obtain ⟨a, b, c, d⟩ := tables.final
    exact ⟨a, b, c, d⟩
  have hopen : OpeningTests D A m' (IOP.run D m' prover w) w (register D m' C prover p) :=
    ⟨tables.parity, tables.values, tables.kappa, tables.first, tables.second,
     fun v hv => (full_candidates D m' w C prover p v).mpr hv⟩
  have hsem : ∀ v, listed D (IOP.run D m' prover w) v → InCode D v →
      SemanticTests D A m' (IOP.run D m' prover w) w (register D m' C prover p) bits v := by
    intro v hv hc
    obtain ⟨a, b, c, d, e, f⟩ := tables.semantic v hv hc
    exact ⟨a, b, c, d, e, f⟩
  have hcopy : CopyTests D A m' (IOP.run D m' prover w) w (register D m' C prover p) layout := by
    obtain ⟨a, b, c, d⟩ := tables.copy
    exact ⟨a, b, c, d⟩
  have hit := orderedSampled D A m' (IOP.run D m' prover w) w cover horac hfin safe acc
  have enough : Enough D m' w (register D m' C prover p) := by
    by_contra hn
    apply hout
    unfold modelFailure
    rw [mem_union]
    right
    rw [occurs]
    exact ⟨hit, hn⟩
  obtain ⟨c, b⟩ := recover D m' (IOP.run D m' prover w) w (register D m' C prover p) C horac enough
  obtain ⟨v, hv, ag, eq⟩ :=
    liftColumns D m' (IOP.run D m' prover w) w (register D m' C prover p) C horac enough b
  obtain ⟨hc, rfl⟩ :=
    circle_member D A m' (IOP.run D m' prover w) w (register D m' C prover p) C hopen safe hv eq
  have correct :=
    orderedBindClaims D A m' (IOP.run D m' prover w) w C hopen hfin safe acc hv hc b
  have pin : Pins D m' (IOP.run D m' prover w) w v := by
    have ep := tables.endpoint v hv hc
    unfold EndpointLaw at ep
    rw [actual_answers D A m' (IOP.run D m' prover w) w correct] at ep
    exact ep
  have rows := orderedConstraints D A m' (IOP.run D m' prover w) w safe acc (hsem v hv hc) correct
  exact ⟨v, hv, hc, ag, b, base_descent D (IOP.run D m' prover w) C hv, pin,
    fun u hu pu => uniquePin D A m' (IOP.run D m' prover w) w (register D m' C prover p)
      hopen safe hu hv pu pin,
    correct, rows,
    copy_links D A m' (IOP.run D m' prover w) w (register D m' C prover p) hcopy safe hv hc rows⟩

end OrderedIOP

/-! ### Part 3: Scaled ordered leaf replacement and byte-oracle registration -/

theorem orderedScaledReplace {B E K P X : Type} [Field B] [Field E] [Field K]
    [Fintype E] [Fintype K]
    (D : Geometry B E K) (A : Air E K) (m' : Finset E) [Nonempty (Outside m')]
    (w : Coins D m') (L : ScaledLayout B E K P) (T : Messages B E K)
    (roots : Roots P X) (leaves : Leaves P) (ord : Fin 21 → Line₁)
    (inSet : ∀ j : Fin 21, ord j ∈ (w .queries : Sample).val)
    {l : Log P X} {bad : Fault P X} (ok : Clean bad l)
    (auth : RO.Paths D m' w L.pathsLayout roots leaves l)
    (acc : OrderedAccept D A m' (scaledFill L T leaves) w ord) :
    OrderedAccept D A m' (scaledFill L T (RO.complete L.pathsLayout roots)) w ord := by
  let all := RO.complete L.pathsLayout roots
  have same (j : Fin 21) :
      let i := ord j
      all.first i = leaves.first i ∧ all.second i = leaves.second i ∧
      all.folded i.1 = leaves.folded i.1 := by
    obtain ⟨k, hk⟩ := (IOP.reads_sample D m' w (ord j)).mp (inSet j)
    obtain ⟨a, b, c⟩ := auth.paths k
    rw [hk] at a b c
    exact ⟨Root.correct ok _ auth.first a _, Root.correct ok _ auth.second b _,
      Root.correct ok _ auth.folded c _⟩
  have eq (j : Fin 21) :
      let i := ord j
      left D m' (scaledFill L T all) w i = left D m' (scaledFill L T leaves) w i ∧
      rightValue D m' (scaledFill L T all) w i = rightValue D m' (scaledFill L T leaves) w i := by
    obtain ⟨ha, hb, hc⟩ := same j
    dsimp only
    simp only [left, U, mix, channels, Bword, IOP.word, scaledFill, rightValue, Vchan,
      ha, hb, hc, and_self]
  have lEq : orderedResidual ord (left D m' (scaledFill L T all) w) =
      orderedResidual ord (left D m' (scaledFill L T leaves) w) :=
    congrArg (Polynomial.ofFn 21) (funext fun j => (eq j).1)
  have rEq : orderedQueryClaim D m' (scaledFill L T all) w ord =
      orderedQueryClaim D m' (scaledFill L T leaves) w ord := by
    unfold orderedQueryClaim orderedResidual
    rw [show (fun j => rightValue D m' (scaledFill L T all) w (ord j)) =
      (fun j => rightValue D m' (scaledFill L T leaves) w (ord j)) from
        funext fun j => (eq j).2]
  refine ⟨acc.semantic, acc.distinct, acc.first, acc.second, ?_, ?_⟩
  · rw [show RO.complete L.pathsLayout roots = all from rfl, lEq]
    exact acc.check
  · rw [show RO.complete L.pathsLayout roots = all from rfl, orderedLastClaim, rEq]
    exact acc.final

/-! ### Part 4: Ordered final-stage strategy and deterministic `orderedBook` -/

section OrderedBook
variable (D : Geometry M F G)
local notation "S" => Game D m

def orderedResidualTests (T : Messages M F G) (w : Coins D m) (ord : Fin 21 → Line₁) :
    Polys G 2 20 := fun i =>
  ⟨orderedResidual ord (if i = 0 then left D m T w else right D m T w),
   Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (n := 21) (by decide) _)⟩

def orderedPairTest (s : Payment.Statement) (T : Messages M F G) (w : Coins D m)
    (ord : Fin 21 → Line₁) : Polys G 1 1 :=
  fun _ => ⟨orderedLastError D (Payment.completeAir s D) m T w ord, Cube.linear _ _⟩

def orderedQuadratics (s : Payment.Statement) (T : Messages M F G) (w : Coins D m)
    (ord : Fin 21 → Line₁) : Sequence F G 6 1 2 := fun i r _ =>
  let u := Cube.steps 5 T.final (orderedLastWeight D (Payment.completeAir s D) m w ord)
    (D.e ∘ r) i
  ⟨(T.certificate i).val - u.val,
    natDegree_sub_le _ _ |>.trans (max_le (T.certificate i).property u.property)⟩

theorem orderedFinalTests_of_msgs (s : Payment.Statement) (T : Messages M F G) (w : Coins D m)
    (ord : Fin 21 → Line₁) (p : Strategy S)
    (h₁ : msg D m w p .residual = orderedResidualTests D T w ord)
    (h₂ : msg D m w p .finalBatch = orderedPairTest D s T w ord)
    (h₃ : msg D m w p .finalRounds = orderedQuadratics D s T w ord) :
    OrderedFinalTests D (Payment.completeAir s D) m T w p ord := by
  refine ⟨fun v i => (Payment.basisDot _ _ _).symm, ?_, ?_, ?_⟩
  · rw [h₁]; exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · rw [h₂]; exact ⟨0, rfl⟩
  · rw [h₃]
    refine ⟨_, Cube.chain 5 T.final
      (orderedLastWeight D (Payment.completeAir s D) m w ord) (lastPoint D m w),
      fun i => ⟨0, ?_⟩⟩
    apply congrArg (fun u : Short G 2 => (T.certificate i).val - u.val)
    apply Cube.causal
    intro j hj
    simp only [Function.comp_apply, prefixAt, Sound.earlier, dite_eq_left hj, lastPoint]
    rfl

/-- Extract the scan-ordered 21-tuple from the `.queries` ancestor cell in `path`. -/
def pathScanOrder {e : Fin orderF ≃ F} (path : List (Cell (Raw (v2 e)))) : Fin 21 → Line₁ :=
  match Sequential.history path .queries 0 with
  | some c => scanTupleOf (c.answer.2 .queries (0 : Fin 1))
  | none => fun _ => (0, 0)

/-- Ordered-query guide replacing `scaledGuide` only at `.residual`, `.finalBatch`, `.finalRounds`. -/
def orderedScaledGuide (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    (a : Packet D) (ord : Fin 21 → Line₁) : ∀ i, (S i).message
  | .residual => orderedResidualTests D (scaledMessages D L a) a.w ord
  | .finalBatch => orderedPairTest D s (scaledMessages D L a) a.w ord
  | .finalRounds => (fun j _ => orderedQuadratics D s (scaledMessages D L a) a.w ord j
      (prefixAt j (a.w .finalRounds)) : Sequence F G 6 1 2)
  | i => scaledGuide D L s C₀ a i

theorem orderedResidualTests_eq_of_agrees (L : ScaledLayout M F G Bytes) {a b : Packet D}
    (ord : Fin 21 → Line₁) (h : Agrees D a .residual 0 b) :
    orderedResidualTests D (scaledMessages D L a) a.w ord =
      orderedResidualTests D (scaledMessages D L b) b.w ord := by
  have hbase : (scaledMessages D L a).base = (scaledMessages D L b).base := by
    simp only [scaledMessages, h.first]
  have hmask : (scaledMessages D L a).mask = (scaledMessages D L b).mask := by
    simp only [scaledMessages, h.first]
  have hhelp : (scaledMessages D L a).helpers = (scaledMessages D L b).helpers := by
    simp only [scaledMessages, h.second (by decide)]
  have hV : (scaledMessages D L a).V = (scaledMessages D L b).V := by
    simp only [scaledMessages, h.folded (by decide)]
  have hfin : (scaledMessages D L a).final = (scaledMessages D L b).final := by
    simp only [scaledMessages, h.body .queries 0 (.inl (by decide))]
  have haff : a.w .affineBatch = b.w .affineBatch := h.past .affineBatch (by decide)
  have hf0 : a.w .fold₀ = b.w .fold₀ := h.past .fold₀ (by decide)
  have hf1 : a.w .fold₁ = b.w .fold₁ := h.past .fold₁ (by decide)
  funext idx
  apply Subtype.ext
  change orderedResidual ord (if idx = 0 then left D m (scaledMessages D L a) a.w
      else right D m (scaledMessages D L a) a.w) =
    orderedResidual ord (if idx = 0 then left D m (scaledMessages D L b) b.w
      else right D m (scaledMessages D L b) b.w)
  by_cases hi : idx = 0
  · simp only [hi, ↓reduceIte]
    congr 1; funext j
    unfold left U channels Bword IOP.word
    rw [hbase, hmask, hhelp, hV, haff, hf0]
  · simp only [hi, ↓reduceIte]
    congr 1; funext j
    unfold right rightValue Vchan
    rw [hV, hfin, hf1]

theorem orderedPairTest_eq_of_agrees (L : ScaledLayout M F G Bytes) (s : Payment.Statement)
    {a b : Packet D} (ord : Fin 21 → Line₁) (h : Agrees D a .finalBatch 0 b) :
    orderedPairTest D s (scaledMessages D L a) a.w ord =
      orderedPairTest D s (scaledMessages D L b) b.w ord := by
  have hT := scaledCutEq D L h
  have hV : (scaledMessages D L a).V = (scaledMessages D L b).V := by
    simp only [scaledMessages, h.folded (by decide)]
  have hsec : (scaledMessages D L a).second = (scaledMessages D L b).second := by
    have h0 := congrArg Messages.second hT
    simpa only [cut, show Test.fold₁.ctorIdx ≤ Test.finalBatch.ctorIdx by decide, ↓reduceIte] using h0
  have hfin : (scaledMessages D L a).final = (scaledMessages D L b).final := by
    simp only [scaledMessages, h.body .queries 0 (.inl (by decide))]
  have hmask : a.w .masked = b.w .masked := h.past .masked (by decide)
  have hood : a.w .ood = b.w .ood := h.past .ood (by decide)
  have hkap : a.w .kappa = b.w .kappa := h.past .kappa (by decide)
  have hf0 : a.w .fold₀ = b.w .fold₀ := h.past .fold₀ (by decide)
  have hf1 : a.w .fold₁ = b.w .fold₁ := h.past .fold₁ (by decide)
  have hres : a.w .residual = b.w .residual := h.past .residual (by decide)
  have hpts : points D m a.w = points D m b.w := by unfold points; rw [hood]
  have hwts : weights D (Payment.completeAir s D) m a.w =
      weights D (Payment.completeAir s D) m b.w := by
    funext r; unfold weights; rw [hmask, hpts, hkap]
  have hfold : IOP.folded D (Payment.completeAir s D) m a.w =
      IOP.folded D (Payment.completeAir s D) m b.w := by
    unfold IOP.folded; rw [hwts, hf0, hf1]
  have hrho : rho D m a.w = rho D m b.w := by unfold rho; rw [hres]
  have hq : orderedQuery D (Payment.completeAir s D) m a.w ord =
      orderedQuery D (Payment.completeAir s D) m b.w ord := by
    funext r; unfold orderedQuery; rw [hrho]
  have hqc : orderedQueryClaim D m (scaledMessages D L a) a.w ord =
      orderedQueryClaim D m (scaledMessages D L b) b.w ord := by
    unfold orderedQueryClaim orderedResidual
    rw [hrho]
    congr 2; funext j
    simp only [rightValue, Vchan, hV, hf1]
  have hso : secondOut D m (scaledMessages D L a) a.w =
      secondOut D m (scaledMessages D L b) b.w := by
    unfold secondOut; rw [hsec, hf1]
  funext idx
  apply Subtype.ext
  change orderedLastError D (Payment.completeAir s D) m (scaledMessages D L a) a.w ord =
    orderedLastError D (Payment.completeAir s D) m (scaledMessages D L b) b.w ord
  unfold orderedLastError
  rw [hso, hfin, hfold, hqc, hq]

theorem orderedEndGuide (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    {a b : Packet D} (ord : Fin 21 → Line₁) (i : Fin 6) (h : Agrees D a .finalRounds i.val b) :
    (orderedScaledGuide D L s C₀ a ord .finalRounds : Sequence F G 6 1 2) i 0 =
      orderedQuadratics D s (scaledMessages D L b) b.w ord i (prefixAt i (b.w .finalRounds)) := by
  have eq := prefixEq i _ _ (h.last rfl)
  have hmask : a.w .masked = b.w .masked := h.past .masked (by decide)
  have hood : a.w .ood = b.w .ood := h.past .ood (by decide)
  have hkap : a.w .kappa = b.w .kappa := h.past .kappa (by decide)
  have hf0 : a.w .fold₀ = b.w .fold₀ := h.past .fold₀ (by decide)
  have hf1 : a.w .fold₁ = b.w .fold₁ := h.past .fold₁ (by decide)
  have hres : a.w .residual = b.w .residual := h.past .residual (by decide)
  have hfb : a.w .finalBatch = b.w .finalBatch := h.past .finalBatch (by decide)
  have hpts : points D m a.w = points D m b.w := by unfold points; rw [hood]
  have hwts : weights D (Payment.completeAir s D) m a.w =
      weights D (Payment.completeAir s D) m b.w := by
    funext r; unfold weights; rw [hmask, hpts, hkap]
  have hfold : IOP.folded D (Payment.completeAir s D) m a.w =
      IOP.folded D (Payment.completeAir s D) m b.w := by
    unfold IOP.folded; rw [hwts, hf0, hf1]
  have hrho : rho D m a.w = rho D m b.w := by unfold rho; rw [hres]
  have hq : orderedQuery D (Payment.completeAir s D) m a.w ord =
      orderedQuery D (Payment.completeAir s D) m b.w ord := by
    funext r; unfold orderedQuery; rw [hrho]
  have hlw : orderedLastWeight D (Payment.completeAir s D) m a.w ord =
      orderedLastWeight D (Payment.completeAir s D) m b.w ord := by
    unfold orderedLastWeight; rw [hfold, hfb, hq]
  have fy : (scaledMessages D L a).final = (scaledMessages D L b).final :=
    congrArg Exchange.Payload.decode (h.body .queries 0 (.inl (by decide)))
  funext j
  apply Subtype.ext
  unfold orderedScaledGuide orderedQuadratics
  dsimp only
  simp only [eq, fy, scaledLastPrefix D i h, hlw]

/-- Auxiliary strategy function for the ordered-query scaled book: reads `ord` directly from the
earlier `.queries` cell in `path` via `pathScanOrder`. -/
def orderedScaledAux (e : Fin orderF ≃ F) (L : ScaledLayout M F G Bytes) (s : Payment.Statement)
    (C₀ : Codes D) (packing : Packing (v2 e) (Game D m)) :
    Exchange.Auxiliary D (Raw (v2 e)) :=
  fun pre path key =>
    orderedScaledGuide D L s C₀
      (Sequential.inspect L.pathsLayout D (grouped (v2 e) S packing) pre path key)
      (pathScanOrder path)

/-- Combined ordered-query strategy whose `.residual`, `.finalBatch`, `.finalRounds` entries use
the scan-ordered 21-tuple `ord` extracted from the `.queries` draw in `v`. -/
theorem orderedScaledRegistration {Q : ℕ} {u : Exchange.User} {e : Fin orderF ≃ F}
    {t : Exchange.Trace} (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    (packing : Packing (v2 e) (Game D m))
    (c : Claim D Q) {l : Log Bytes (Raw (v2 e))} (v : Exchange.Lift e u Q t l)
    (hr : Read e D packing t c) (ho : ordered t c.script) :
    let ord := scanTupleOf ((v.calls (c.script .queries 0).pos).2 .queries (0 : Fin 1))
    let p := Exchange.combine D
      (scaledReadPrefix D L (grouped (v2 e) S packing) Exchange.Payload.decode
        (orderedScaledAux D e L s C₀ packing))
      (calls D c v)
    OrderedTables D (Payment.completeAir s D) m (scaledMessages D L (whole L.pathsLayout D c v))
      c.w p Payment.booleanRows (Payment.links s) ord := by
  intro ord p
  have hord_at (i : Test) (k : ℕ) (hk : k < arity i) (hlt : Test.queries.ctorIdx < i.ctorIdx) :
      pathScanOrder (calls D c v i k).path = ord := by
    unfold pathScanOrder
    rw [Sequential.foundEarlier v ho hk .queries 0 (by decide) (.inl hlt)]
    rfl
  have hbase := Payment.tables D s C₀ (scaledMessages D L (whole L.pathsLayout D c v))
    Payment.booleanRows (scaledActualTruth D L s C₀ (whole L.pathsLayout D c v)) c.w
    (fun v' hv' _ => scaledTruthChain D L s C₀ (whole L.pathsLayout D c v) v' hv')
  have hblock (i : Test) (hm : i ≠ .masked) (hf : i ≠ .finalRounds)
      (hres : i ≠ .residual) (hfb : i ≠ .finalBatch) :
      msg D m c.w p i = play S (scaledFull D L s C₀ (whole L.pathsLayout D c v)) i c.w := by
    have ha := Sequential.agreement v hr ho (i := i) (k := 0) (by cases i <;> decide) L.pathsLayout
    have hbg := scaledBlockGuide D L s C₀ i hm hf ha
    cases i <;> first | contradiction | exact hbg
  have hmasked : msg D m c.w p .masked =
      play S (scaledFull D L s C₀ (whole L.pathsLayout D c v)) .masked c.w := by
    have h (i : Fin 10) := scaledMaskedGuide D L s C₀ i
      (Sequential.agreement v hr ho (i := .masked) (k := i.val) i.isLt L.pathsLayout)
    refine congrArg₂ Rounds.mk ?_ ?_
    · exact funext fun i => funext fun _ => (h i).1
    · exact funext fun i => funext fun j => funext fun _ => (h i).2 j
  have hfinal : OrderedFinalTests D (Payment.completeAir s D) m
      (scaledMessages D L (whole L.pathsLayout D c v)) c.w p ord := by
    have hres_eq : msg D m c.w p .residual =
        orderedResidualTests D (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord := by
      change orderedScaledGuide D L s C₀
        (Sequential.view L.pathsLayout D packing c v .residual 0)
        (pathScanOrder (calls D c v .residual 0).path) .residual = _
      rw [hord_at .residual 0 (by decide) (by decide)]
      exact orderedResidualTests_eq_of_agrees D L ord
        (Sequential.agreement v hr ho (i := .residual) (k := 0) (by decide) L.pathsLayout)
    have hfb_eq : msg D m c.w p .finalBatch =
        orderedPairTest D s (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord := by
      change orderedScaledGuide D L s C₀
        (Sequential.view L.pathsLayout D packing c v .finalBatch 0)
        (pathScanOrder (calls D c v .finalBatch 0).path) .finalBatch = _
      rw [hord_at .finalBatch 0 (by decide) (by decide)]
      exact orderedPairTest_eq_of_agrees D L s ord
        (Sequential.agreement v hr ho (i := .finalBatch) (k := 0) (by decide) L.pathsLayout)
    have hfr_eq : ∀ j : Fin 6,
        (msg D m c.w p .finalRounds : Sequence F G 6 1 2) j (prefixAt j (c.w .finalRounds)) =
          orderedQuadratics D s (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord j
            (prefixAt j (c.w .finalRounds)) := by
      intro j
      change (orderedScaledGuide D L s C₀
        (Sequential.view L.pathsLayout D packing c v .finalRounds j.val)
        (pathScanOrder (calls D c v .finalRounds j.val).path) .finalRounds : Sequence F G 6 1 2) j 0 = _
      rw [hord_at .finalRounds j.val j.isLt (by decide)]
      exact orderedEndGuide D L s C₀ ord j
        (Sequential.agreement v hr ho (i := .finalRounds) (k := j.val) j.isLt L.pathsLayout)
    let pAux : Strategy S := fun i _ =>
      match i with
      | .residual => orderedResidualTests D (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord
      | .finalBatch => orderedPairTest D s (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord
      | .finalRounds => orderedQuadratics D s (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord
      | j => play S (scaledFull D L s C₀ (whole L.pathsLayout D c v)) j c.w
    have hq_base := orderedFinalTests_of_msgs D s (scaledMessages D L (whole L.pathsLayout D c v))
      c.w ord pAux rfl rfl rfl
    obtain ⟨t, ht, hreg⟩ := hq_base.partialSums
    refine ⟨hq_base.evaluation, ?_, ?_, t, ht, ?_⟩
    · rw [hres_eq]; exact hq_base.residuals
    · rw [hfb_eq]; exact hq_base.pair
    · intro i; rw [hfr_eq i]; exact hreg i
  refine ⟨hfinal, ?_, ?_, ?_, ?_, ?_, hbase.endpoint, ?_, ?_⟩
  · rw [hblock .affineBatch (by decide) (by decide) (by decide) (by decide)]; exact hbase.parity
  · rw [hblock .affineBatch (by decide) (by decide) (by decide) (by decide)]; exact hbase.values
  · rw [hblock .kappa (by decide) (by decide) (by decide) (by decide)]; exact hbase.kappa
  · rw [hblock .fold₀ (by decide) (by decide) (by decide) (by decide)]; exact hbase.first
  · rw [hblock .fold₁ (by decide) (by decide) (by decide) (by decide)]; exact hbase.second
  · intro v' hv' code
    obtain ⟨r, e', u', q', b', c'⟩ := hbase.semantic v' hv' code
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hblock .theta (by decide) (by decide) (by decide) (by decide)]; exact r
    · rw [hblock .equality (by decide) (by decide) (by decide) (by decide)]; exact e'
    · rw [hblock .mu (by decide) (by decide) (by decide) (by decide)]; exact u'
    · rw [hblock .eta (by decide) (by decide) (by decide) (by decide)]; exact q'
    · rw [hmasked]; exact b'
    · rw [hmasked]; exact c'
  · obtain ⟨r, e', u', q'⟩ := hbase.copy
    refine ⟨r, e', ?_, q'⟩
    rw [hblock .copy (by decide) (by decide) (by decide) (by decide)]; exact u'

/-! ### Part 5: Scan-ordered online acceptance and byte-oracle soundness bound -/

/-- Scan-ordered online acceptance predicate: uses `ord : Fin 21 → Line₁` extracted from
`traceScanTuple e t (script log .queries 0).pos` (exact verifier scan order) and `v2ScaledLayout`. -/
def orderedScaledOnlineAccepted {Q : ℕ} (e : Fin orderF ≃ F)
    (packing : Packing (v2 e) (Game D m)) (L : ScaledLayout M F G Bytes)
    (t : Exchange.Trace) {l : List (Fin Q)} (log : Run.Recorded t e l)
    (success : ∀ i, (Run.Online.readCoins e D packing t log i).isSome)
    (leaves : Leaves Bytes) (p : Payment.Public) (env : Run.Envelope)
    (x claims : Bytes) (stops : Stops) (ord : Fin 21 → Line₁) : Prop :=
  let r := Run.Online.attempt e D packing t log success leaves
  let c := scaledClaim D L t r
  parseProof t (Run.script log) x claims stops (Run.publicBytes p env) ≠ none ∧
  traceScanTuple e t (Run.script log .queries 0).pos = some ord ∧
  (∃ perm c₁ c₂ v, Run.Nodes D t r x perm c₁ c₂ v) ∧
  readG claims 0 = secondOut D m c.messages r.w ∧
  readG claims 1 = orderedQueryClaim D m c.messages r.w ord ∧
  OrderedAccept D (Payment.completeAir p.toStatement D) m (scaledFill L c.messages leaves) r.w ord

def orderedScaledOnlineWireFailure (e : Fin orderF ≃ F)
    (packing : Packing (v2 e) (Game D m)) (L : ScaledLayout M F G Bytes)
    (p : Payment.Public) (env : Run.Envelope) (scan : Scan) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  Payment.validate p = some p.toStatement ∧
  ∃ (l : List (Fin Q)) (log : Run.Recorded z e l)
    (success : ∀ i, (Run.Online.readCoins e D packing z log i).isSome)
    (leaves : Leaves Bytes) (x claims : Bytes) (stops : Stops) (ord : Fin 21 → Line₁),
    orderedScaledOnlineAccepted D e packing L z log success leaves p env x claims stops ord ∧
    let a := Run.Online.attempt e D packing z log success leaves
    ¬ ∃ y, extract D m (scaledFill L (scaledClaim D L z a).messages
      (allLeaves D L.pathsLayout z (scaledClaim D L z a))) a.w scan
      Payment.perm (Payment.relation p.toStatement D) = some y ∧
      Valid (Payment.relation p.toStatement D) y

/-- Core deterministic soundness theorem for `orderedScaledOnlineAccepted` parameterized by an
abstract `Attempt D Q` (avoiding unfolding `Run.Online.attempt` during unification). -/
theorem orderedScaledRunExtractable {Q : ℕ} {e : Fin orderF ≃ F}
    {packing : Packing (v2 e) (Game D m)} {L : ScaledLayout M F G Bytes}
    {p : Payment.Public} {env : Run.Envelope} {scan : Scan} {u : Exchange.User}
    (hp : Run.Paths L.pathsLayout) (C₀ : Codes D)
    (hpack_q : ∀ f : Fin 1 → Sample, (packing .queries f : Sample) = f 0)
    {z : Exchange.Trace} {logL : Log Bytes (Raw (v2 e))}
    (v : Exchange.Lift e u Q z logL)
    (ok : Clean (fault S (grouped (v2 e) S (Run.inRounds e D packing))
      (Exchange.book D C₀ (scaledReadPrefix D L (grouped (v2 e) S (Run.inRounds e D packing))
        Exchange.Payload.decode (orderedScaledAux D e L p.toStatement C₀ (Run.inRounds e D packing))))) logL)
    (att : Attempt D Q) (x cl : Bytes) (st : Stops) (ord : Fin 21 → Line₁)
    (parsed : parseProof z att.script x cl st (Run.publicBytes p env) ≠ none)
    (exec : Run.Execution e D (Run.inRounds e D packing) z att)
    (hscan : traceScanTuple e z (att.script .queries 0).pos = some ord)
    (hnodes : ∃ perm c₁ c₂ wv, Run.Nodes D z att x perm c₁ c₂ wv)
    (acc : OrderedAccept D (Payment.completeAir p.toStatement D) m
      (scaledFill L (scaledClaim D L z att).messages att.leaves) att.w ord) :
    ∃ y, extract D m (scaledFill L (scaledClaim D L z att).messages
      (allLeaves D L.pathsLayout z (scaledClaim D L z att))) att.w scan
      Payment.perm (Payment.relation p.toStatement D) = some y ∧
      Valid (Payment.relation p.toStatement D) y := by
  obtain ⟨perm, c₁, c₂, wv, nodes⟩ := hnodes
  let pack' := Run.inRounds e D packing
  let sample := grouped (v2 e) S pack'
  let reader := scaledReadPrefix D L sample Exchange.Payload.decode
    (orderedScaledAux D e L p.toStatement C₀ pack')
  let book := Exchange.book D C₀ reader
  let c := scaledClaim D L z att
  obtain ⟨zd, hzd⟩ := Option.ne_none_iff_exists'.mp parsed
  have hread := Run.read e D pack' L.pathsLayout z att (Run.orderSpec e D packing) exec x cl _ st zd hzd
  have hr : Read e D pack' z c := (read_scaledClaim_iff D e L pack' z att).mpr hread.1
  have ho : ordered z att.script := hread.2
  have hop := Run.openings D L.pathsLayout z att hp nodes
  have hpaths := Strict.paths D pack' L.pathsLayout p c v hr hop
  have hok_un := RO.unmarked ok
  have hwire := Strict.wiring D pack' c v p.toStatement hr
  have hdec := scaledDecodeWire D L sample Exchange.Payload.decode
    (orderedScaledAux D e L p.toStatement C₀ pack') logL (Strict.submission D c v p.toStatement)
    (Strict.calls D c v) hwire
  have hrest := Exchange.reconstruct D sample reader (Strict.calls D c v) logL
    (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w C₀ hok_un hdec
  have hreg := orderedScaledRegistration D L p.toStatement C₀ pack' c v hr ho
  have hag : agrees e z (att.script .queries 0).pos .queries
      (v.calls (att.script .queries 0).pos).2 (v.noise (att.script .queries 0).pos) :=
    fun _ _ _ _ a => Exchange.noFallback v a
  have hord_eq : ord = scanTupleOf ((v.calls (att.script .queries 0).pos).2 .queries (0 : Fin 1)) :=
    traceScanTuple_eq_scanTupleOf hag hscan
  have hq_draw : chooseSet ((v.calls (att.script .queries 0).pos).2 .queries (0 : Fin 1)) =
      some (att.w .queries : Sample) := by
    have hq_read : readStream e z (att.script .queries 0).pos .queries
        ((pack' .queries).symm (att.w .queries)) :=
      exec.groups .queries (by decide) (by decide)
    have hcomp := Run.complete e z (att.script .queries 0).pos hag _ hq_read (0 : Fin 1)
    have hpack_eq : ((pack' .queries).symm (att.w .queries)) (0 : Fin 1) = (att.w .queries : Sample) := by
      have h1 : pack' .queries = packing .queries := rfl
      rw [h1]
      have h2 := hpack_q ((packing .queries).symm (att.w .queries))
      rw [Equiv.apply_symm_apply] at h2
      exact h2.symm
    rwa [hpack_eq] at hcomp
  obtain ⟨_, hinSet, hcover⟩ := scanTupleOf_spec hq_draw
  dsimp only at hreg
  have hord_eq_c : ord = scanTupleOf ((v.calls (c.script .queries 0).pos).2 .queries (0 : Fin 1)) :=
    hord_eq
  rw [← hord_eq] at hinSet hcover
  rw [← hord_eq_c] at hreg
  have hacc_full : OrderedAccept D (Payment.completeAir p.toStatement D) m
      (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w ord :=
    orderedScaledReplace D (Payment.completeAir p.toStatement D) m att.w L c.messages
      (Strict.submission D c v p.toStatement).roots att.leaves ord hinSet hok_un hpaths acc
  have hout := RO.outside D m sample book logL att.w _ ok hrest
  have hT_eq : scaledCompleted D L (Strict.submission D c v p.toStatement) =
      scaledMessages D L (whole L.pathsLayout D c v) := rfl
  have hsol : ∃ vv, Solution D (Payment.completeAir p.toStatement D) m
      (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w vv := by
    refine ordered_sound D (Payment.completeAir p.toStatement D) m
      (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w
      (bits := Payment.booleanRows) (layout := Payment.links p.toStatement)
      hcover C₀
      (Exchange.constant D (scaledCompleted D L (Strict.submission D c v p.toStatement)))
      (Exchange.playback D _ att.w).symm ?_ hacc_full hout
    rw [hT_eq]
    exact hreg
  obtain ⟨vv, hvv⟩ := hsol
  obtain ⟨a, ha, hva, _⟩ := extract_solution D (Payment.completeAir p.toStatement D) m
    (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w scan Payment.perm
    (Payment.relation p.toStatement D) C₀
    (Payment.layout p.toStatement D (Payment.completeAir p.toStatement D)) hvv
  rw [scaledCompleted, Strict.completeBytes D L.pathsLayout p c v hok_un hpaths] at ha
  exact ⟨a, ha, hva⟩

/-- Core deterministic soundness theorem for `orderedScaledOnlineAccepted`: on ANY clean
`Exchange.Lift` log with respect to the ordered book, scan-ordered scaled acceptance implies
successful witness extraction. -/
theorem orderedScaledOnlineExtractable {Q : ℕ} {e : Fin orderF ≃ F}
    {packing : Packing (v2 e) (Game D m)} {L : ScaledLayout M F G Bytes}
    {p : Payment.Public} {env : Run.Envelope} {scan : Scan} {u : Exchange.User}
    (hp : Run.Paths L.pathsLayout) (C₀ : Codes D)
    (hpack_q : ∀ f : Fin 1 → Sample, (packing .queries f : Sample) = f 0)
    {z : Exchange.Trace} {logL : Log Bytes (Raw (v2 e))}
    (v : Exchange.Lift e u Q z logL)
    (ok : Clean (fault S (grouped (v2 e) S (Run.inRounds e D packing))
      (Exchange.book D C₀ (scaledReadPrefix D L (grouped (v2 e) S (Run.inRounds e D packing))
        Exchange.Payload.decode (orderedScaledAux D e L p.toStatement C₀ (Run.inRounds e D packing))))) logL) :
    ¬ orderedScaledOnlineWireFailure D e packing L p env scan Q z := by
  rintro ⟨_, l, rec, succ, leaves, x, cl, st, ord, ⟨parsed, hscan, hnodes, _, _, acc⟩, miss⟩
  exact miss (orderedScaledRunExtractable D hp C₀ hpack_q v ok
    (Run.Online.attempt e D packing z rec succ leaves) x cl st ord
    parsed (Run.Online.execution e D packing z rec succ leaves) hscan hnodes acc)

/-- General scan-ordered scaled online byte-oracle soundness theorem, transported directly from
the refereed `Exchange.reduction` bound. -/
theorem orderedScaledOnlineByteOracle (e : Fin orderF ≃ F)
    (packing : Packing (v2 e) (Game D m)) (L : ScaledLayout M F G Bytes)
    (p : Payment.Public) (env : Run.Envelope) (scan : Scan) (u : Exchange.User)
    (hp : Run.Paths L.pathsLayout) (C₀ : Codes D)
    (hpack_q : ∀ f : Fin 1 → Sample, (packing .queries f : Sample) = f 0)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => orderedScaledOnlineWireFailure D e packing L p env scan Q
        (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧ factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R := by
  let pack' := Run.inRounds e D packing
  let sample := grouped (v2 e) S pack'
  let reader := scaledReadPrefix D L sample Exchange.Payload.decode
    (orderedScaledAux D e L p.toStatement C₀ pack')
  let book := Exchange.book D C₀ reader
  refine ⟨le_trans (prob_mono ?_) (Exchange.reduction e u D pack' book bch Q),
    RO.factor_small, RO.factor_read⟩
  intro y hy
  rw [occurs] at hy ⊢
  rintro ⟨logL, ⟨v⟩, ok⟩
  exact orderedScaledOnlineExtractable D hp C₀ hpack_q v ok hy

end OrderedBook

/-! ### Part 6: Concrete V2 instantiation at `v2Geometry`, `v2EquivFDec`, `v2PackingDec`, `v2ScaledLayout` -/

theorem v2PackingDec_queries (f : Fin 1 → Sample) :
    (v2PackingDec .queries f : Sample) = f 0 := rfl

/-- Headline scan-ordered scaled online byte-oracle soundness theorem for Aspis V2 (`v2Geometry`,
`v2EquivFDec`, `v2PackingDec`, `v2ScaledLayout`). Both `v2ScaledLayout_paths` and `v2Codes` are
discharged internally, and `QueryOrderAligned` is eliminated. -/
theorem v2_ordered_scaled_online_byteOracle (p : Payment.Public)
    (env : Run.Envelope) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => orderedScaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  orderedScaledOnlineByteOracle v2Geometry v2EquivFDec v2PackingDec v2ScaledLayout p env v2Scan u
    v2ScaledLayout_paths v2Codes v2PackingDec_queries bch Q

theorem v2_ordered_scaled_online_byteOracle_at_2_96 (p : Payment.Public)
    (env : Run.Envelope) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (event fun y => orderedScaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan (2 ^ 96) (Exchange.byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  (v2_ordered_scaled_online_byteOracle p env u bch (2 ^ 96)).1.trans_lt v2_bound_at_2_96

theorem v2_ordered_scaled_online_byteOracle_at_2_127 (p : Payment.Public)
    (env : Run.Envelope) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (event fun y => orderedScaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan (2 ^ 127) (Exchange.byteRun u (2 ^ 127) [] y)) < 2 / 5 :=
  (v2_ordered_scaled_online_byteOracle p env u bch (2 ^ 127)).1.trans_lt v2_bound_at_2_127

#print axioms collectOrdered_toFinset
#print axioms partialScanOrdered_ok
#print axioms traceScanTuple_eq_scanTupleOf
#print axioms ordered_sound
#print axioms orderedScaledReplace
#print axioms orderedScaledRegistration
#print axioms orderedScaledOnlineExtractable
#print axioms orderedScaledOnlineByteOracle
#print axioms v2_ordered_scaled_online_byteOracle
#print axioms v2_ordered_scaled_online_byteOracle_at_2_96
#print axioms v2_ordered_scaled_online_byteOracle_at_2_127

end V2.Refine.Fwd8
