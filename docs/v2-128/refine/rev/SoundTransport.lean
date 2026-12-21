import rev.QueryOrderModel
import model.Bridge.Tables
import model.Bridge.Extract
import Pin3Wire

/-!
# Soundness transport to computable scan order and wire-scaled `v2Geometry`

This module defines the concrete Aspis V2 online byte-oracle acceptance predicate `OnlineV2.accepted`
at `(basisF, v2Geometry, OnlineProof.v2Packing v2Geometry, v2Layout)` using:
- the computable transcript scan order `scanOrderOrDefault` derived from the `.queries` probe
  stream (replacing `Sound/Decision.lean`'s noncomputable `enumSet`), and
- wire-scaled leaf loading `fillScaled` (multiplying raw C1/C2 leaf bytes by
  `dsM c = (1 + tNode c ^ 2) ^ 512` to cancel `v2Geometry.inv₀`'s stereographic denominator).

It proves that the full adaptive byte-oracle soundness bound
`Q * (factor * readLimit) + J Q` (`< 2^(-37)` at `Q = 2^96`, `< 2/5` at `Q = 2^127`)
transports unchanged to `OnlineV2.wireFailure` with `BCH25_Theorem_4_6 G` as sole external
premise and standard Lean axioms only, and proves exact order agreement between `scanOrderProbe`
and the pinned verifier's `TranscriptF5.queries` loop (`seen u 21#usize`).
-/

namespace V2.Refine.Rev
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

local notation "m" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "D₀" => v2Geometry
local notation "S₀" => Game v2Geometry Record.excluded
local notation "X₀" => RO.Raw (v2 V2.Refine.OnlineProof.basisF)
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry
local notation "inPack₀" => Run.inRounds V2.Refine.OnlineProof.basisF v2Geometry (V2.Refine.OnlineProof.v2Packing v2Geometry)
local notation "sample₀" => grouped (v2 V2.Refine.OnlineProof.basisF) (Game v2Geometry Record.excluded) inPack₀

/-! ### 1. Order-parameterized interactive core (`coreOrd`, `soundOrd`) -/

section CoreOrd
variable {B E K : Type} [Field B] [Field E] [Field K]
variable (D : Geometry B E K) (A : Air E K) (m' : Finset E) [Nonempty (Outside m')]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m')
  (ord : Fin 21 ≃ ↥(w .queries : Sample).val) (p : Strategy (Game D m'))

def lastErrorOrd : K[X] :=
  C (secondOut D m' T w - IOP.dot T.final (IOP.folded D A m' w)) +
  C (queryClaimOrd D m' T w ord - IOP.dot T.final (queryOrd D A m' w ord)) * X

structure FinalTestsOrd : Prop where
  evaluation : ∀ v i, (D.last.poly v).eval (D.nodes.z i) = IOP.dot v (A.queryWeight i)
  residuals : IOP.Recorded (msg D m' w p .residual : Polys K 2 20) (residualOrd D m' w ord (left D m' T w)) ∧
    IOP.Recorded (msg D m' w p .residual : Polys K 2 20) (residualOrd D m' w ord (right D m' T w))
  pair : IOP.Recorded (msg D m' w p .finalBatch : Polys K 1 1) (lastErrorOrd D A m' T w ord)
  partialSums : ∃ t : Fin 6 → K[X],
    Chain t (lastPoint D m' w) (IOP.dot T.final (lastWeightOrd D A m' w ord))
      (A.finalEval T.final (lastPoint D m' w) *
        A.finalEval (lastWeightOrd D A m' w ord) (lastPoint D m' w)) ∧
    ∀ i, IOP.Recorded ((msg D m' w p .finalRounds : Sequence E K 6 1 2) i
      (prefixAt i (w .finalRounds : Fin 6 → E))) ((T.certificate i).val - t i)

theorem lastPairOrd (tests : FinalTestsOrd D A m' T w ord p) (safe : IOP.Safe D m' w p)
    (acc : AcceptOrd D A m' T w ord) :
    secondOut D m' T w = IOP.dot T.final (IOP.folded D A m' w) ∧
    queryClaimOrd D m' T w ord = IOP.dot T.final (queryOrd D A m' w ord) := by
  obtain ⟨t, ht, hreg⟩ := tests.partialSums
  have eq := chain_start acc.final ht (by
    intro i hi
    apply sub_eq_zero.mp
    apply keep (x := lastPoint D m' w i) (fun h => safe .finalRounds ⟨i, h⟩) (hreg i)
    exact (eval_sub _ _ _).trans (sub_eq_zero.mpr hi))
  have hz : (lastErrorOrd D A m' T w ord).eval (D.e (w .finalBatch)) = 0 := by
    unfold lastErrorOrd
    rw [eval_add, eval_mul, eval_C, eval_C, eval_X]
    unfold lastWeightOrd lastClaimOrd IOP.dot at eq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
      mul_left_comm _ (D.e (w .finalBatch)) _, ← mul_sum] at eq
    unfold IOP.dot
    linear_combination eq
  have hp := linear_pair _ _ (keep (safe .finalBatch) tests.pair hz)
  exact ⟨sub_eq_zero.mp hp.1, sub_eq_zero.mp hp.2⟩

theorem weightedOrd (tests : FinalTestsOrd D A m' T w ord p) :
    (residualOrd D m' w ord (right D m' T w)).eval (rho D m' w) =
    queryClaimOrd D m' T w ord - IOP.dot T.final (queryOrd D A m' w ord) := by
  let v := fun j => A.queryWeight (indexOrd D m' w ord j).1
  have eq : residualOrd D m' w ord (right D m' T w) =
      residualOrd D m' w ord (rightValue D m' T w) - ofFn 21 (fun j => IOP.dot T.final (v j)) := by
    unfold residualOrd
    rw [← map_sub]
    congr 1
    ext j
    exact congrArg (rightValue D m' T w (indexOrd D m' w ord j) - ·) (tests.evaluation _ _)
  rw [eq, eval_sub, IOP.collect]
  rfl

attribute [local irreducible] IOP.support in
theorem sampledOrd (o : Oracles D m' T w p) (tests : FinalTestsOrd D A m' T w ord p)
    (safe : IOP.Safe D m' w p) (acc : AcceptOrd D A m' T w ord) : Hit D m' w p := by
  have l := keep (safe .residual) tests.residuals.1 acc.check
  have r := keep (safe .residual) tests.residuals.2 ((weightedOrd D A m' T w ord p tests).trans
    (sub_eq_zero.mpr (lastPairOrd D A m' T w ord p tests safe acc).2))
  unfold Hit
  rw [o.set]
  intro i hi
  obtain ⟨j, rfl⟩ := (reads_sample_ord D m' w ord i).mp hi
  exact (in_support D m' T w (indexOrd D m' w ord j)).mpr ⟨IOP.unpack l j, IOP.unpack r j⟩

theorem bindClaimsOrd (C : Codes D) (tests : OpeningTests D A m' T w p)
    (fin : FinalTestsOrd D A m' T w ord p) (safe : IOP.Safe D m' w p) (acc : AcceptOrd D A m' T w ord)
    {v} (hv : listed D T v) (code : InCode D v)
    (b : Backwards D m' T w (IOP.support D m' T w) (primal D m' w v)) :
    ∀ i j, discrepancy D A m' T w v i j = 0 := by
  have last := (lastPairOrd D A m' T w ord p fin safe acc).1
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
  unfold discrepancy batch
  simp only [smul_sub, sum_sub_distrib]
  unfold batch at eq
  rw [sub_add_sub_comm]
  exact sub_eq_zero.mpr eq

theorem constraintsOrd (safe : IOP.Safe D m' w p) (acc : AcceptOrd D A m' T w ord)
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
  have hmu := IOP.unpack (keep (safe .mu) tests.sums (linear_pair _ _ hz).2)
  have zero := uncontract (safe .equality) tests.eq (by simpa only [Fin.cons_zero, interp] using hmu 0)
  refine ⟨allZero (safe .theta) tests.row ?_, fun i => ?_⟩
  · intro i
    obtain ⟨x, rfl⟩ := bits.surjective i
    exact zero x
  · simpa only [Fin.cons_succ] using hmu i.succ

structure TablesOrd (bits : Bits ≃ IOP.Row) (layout : (Fin 27 → IOP.Row → E) → Links3 E) : Prop where
  final : FinalTestsOrd D A m' T w ord p
  parity : ∀ v, listed D T v → DirectionTest (msg D m' w p .affineBatch) (γ D m' w) (parityVec D v)
  values : ∀ v, listed D T v → InCode D v →
    DirectionTest (msg D m' w p .affineBatch) (γ D m' w) (discrepancy D A m' T w v)
  kappa : ∀ v, listed D T v → InCode D v →
    IOP.Recorded (msg D m' w p .kappa : Polys K 469 7) (claimPoly D m' T w - truePoly D A m' w v)
  first : ∀ v, listed D T v → InCode D v →
    IOP.Recorded (msg D m' w p .fold₀ : Fold Line₁ K).discrepancy (firstError D A m' T w v)
  second : ∀ v, listed D T v → InCode D v →
    IOP.Recorded (msg D m' w p .fold₁ : Fold Line₂ K).discrepancy (secondError D A m' T w v)
  endpoint : ∀ v, listed D T v → InCode D v → EndpointLaw D A m' w v
  semantic : ∀ v, listed D T v → InCode D v → SemanticTests D A m' T w p bits v
  copy : CopyTests3 D A m' T w p layout

attribute [local irreducible] modelFailure rowEvent in
attribute [-instance] Fintype.decidablePiFintype in
theorem soundOrd {bits layout} (C : Codes D) (P : Prover D m')
    (hT : T = IOP.run D m' P w)
    (tables : TablesOrd D A m' T w ord p bits layout)
    (acc : AcceptOrd D A m' T w ord)
    (good : ∀ i, w ∉ rowEvent (Game D m') (register D m' C P p) i) :
    ∃ v, Solution D A m' T w v := by
  subst hT
  have outside : w ∉ modelFailure D m' (register D m' C P p) := by
    intro bad
    have hg := (covered D m' (register D m' C P p)) (x := w) bad
    unfold groups at hg
    rw [mem_biUnion] at hg
    obtain ⟨i, _, hi⟩ := hg
    exact good i hi
  have safe := safe_of_outside D m' w (register D m' C P p) outside
  have horacles := actual_oracles D m' w C P p
  have hfin : FinalTestsOrd D A m' (IOP.run D m' P w) w ord (register D m' C P p) := by
    obtain ⟨a, b, c, d⟩ := tables.final; exact ⟨a, b, c, d⟩
  have hopen : OpeningTests D A m' (IOP.run D m' P w) w (register D m' C P p) :=
    ⟨tables.parity, tables.values, tables.kappa, tables.first, tables.second,
      fun v h => (full_candidates D m' w C P p v).mpr h⟩
  have hit := sampledOrd D A m' (IOP.run D m' P w) w ord (register D m' C P p) horacles hfin safe acc
  have enough : Enough D m' w (register D m' C P p) := by
    by_contra hn
    apply outside
    unfold modelFailure
    rw [mem_union]; right; rw [occurs]
    exact ⟨hit, hn⟩
  obtain ⟨c, b⟩ := recover D m' (IOP.run D m' P w) w (register D m' C P p) C horacles enough
  obtain ⟨v, hv, ag, eq⟩ := liftColumns D m' (IOP.run D m' P w) w (register D m' C P p) C horacles enough b
  obtain ⟨hc, rfl⟩ := circle_member D A m' (IOP.run D m' P w) w (register D m' C P p) C hopen safe hv eq
  have correct := bindClaimsOrd D A m' (IOP.run D m' P w) w ord (register D m' C P p) C hopen hfin safe acc hv hc b
  have pin : Pins D m' (IOP.run D m' P w) w v := by
    have ep := tables.endpoint v hv hc
    unfold EndpointLaw at ep
    rw [actual_answers D A m' (IOP.run D m' P w) w correct] at ep
    exact ep
  have hsem : SemanticTests D A m' (IOP.run D m' P w) w (register D m' C P p) bits v := by
    obtain ⟨a, b, c, d, e, f⟩ := tables.semantic v hv hc; exact ⟨a, b, c, d, e, f⟩
  have hcopy : CopyTests3 D A m' (IOP.run D m' P w) w (register D m' C P p) layout := by
    obtain ⟨a, b, c, d⟩ := tables.copy; exact ⟨a, b, c, d⟩
  have rows := constraintsOrd D A m' (IOP.run D m' P w) w ord (register D m' C P p) safe acc hsem correct
  exact ⟨v, hv, hc, ag, b, base_descent D (IOP.run D m' P w) C hv, pin,
    fun u hu pu => uniquePin D A m' (IOP.run D m' P w) w (register D m' C P p) hopen safe hu hv pu pin,
    correct, rows, copy_links3 D A m' (IOP.run D m' P w) w (register D m' C P p) hcopy safe hv hc rows⟩

end CoreOrd

/-! ### 2. `replaceScaled`: transporting `AcceptOrd` across `fillScaled` -/

theorem replaceScaled {l : Log Bytes X₀} {bad : Fault Bytes X₀} (ok : Clean bad l)
    (A : Air F G) (w : Coins D₀ m) (ord : Fin 21 ≃ ↥(w .queries : Sample).val)
    (T : Messages M F G) (roots : Roots Bytes X₀) (leaves : Leaves Bytes)
    (auth : RO.Paths D₀ m w v2Layout roots leaves l)
    (acc : AcceptOrd D₀ A m (fillScaled v2Layout T leaves) w ord) :
    AcceptOrd D₀ A m (fillScaled v2Layout T (complete v2Layout roots)) w ord := by
  let all := complete v2Layout roots
  have same (j : Fin 21) :
      let i := indexOrd D₀ m w ord j
      all.first i = leaves.first i ∧ all.second i = leaves.second i ∧
      all.folded i.1 = leaves.folded i.1 := by
    have hmem : indexOrd D₀ m w ord j ∈ (w .queries : Sample).val := (ord j).property
    obtain ⟨k, hk⟩ := (reads_sample D₀ m w (indexOrd D₀ m w ord j)).mp hmem
    obtain ⟨a, b, c⟩ := auth.paths k
    rw [hk] at a b c
    exact ⟨Root.correct ok _ auth.first a _, Root.correct ok _ auth.second b _,
      Root.correct ok _ auth.folded c _⟩
  have eq (j : Fin 21) :
      let i := indexOrd D₀ m w ord j
      left D₀ m (fillScaled v2Layout T all) w i = left D₀ m (fillScaled v2Layout T leaves) w i ∧
      rightValue D₀ m (fillScaled v2Layout T all) w i = rightValue D₀ m (fillScaled v2Layout T leaves) w i := by
    obtain ⟨ha, hb, hc⟩ := same j
    dsimp only
    simp only [left, U, mix, channels, Bword, IOP.word, fillScaled, scaleMessages, fill,
      rightValue, Vchan, ha, hb, hc, and_self]
  have lEq : residualOrd D₀ m w ord (left D₀ m (fillScaled v2Layout T all) w) =
      residualOrd D₀ m w ord (left D₀ m (fillScaled v2Layout T leaves) w) :=
    congrArg (Polynomial.ofFn 21) (funext fun j => (eq j).1)
  have rEq : queryClaimOrd D₀ m (fillScaled v2Layout T all) w ord =
      queryClaimOrd D₀ m (fillScaled v2Layout T leaves) w ord := by
    unfold queryClaimOrd residualOrd
    rw [show (fun j => rightValue D₀ m (fillScaled v2Layout T all) w (indexOrd D₀ m w ord j)) =
      (fun j => rightValue D₀ m (fillScaled v2Layout T leaves) w (indexOrd D₀ m w ord j)) from
        funext fun j => (eq j).2]
  refine ⟨acc.semantic, acc.distinct, acc.first, acc.second, ?_, ?_⟩
  · change (residualOrd D₀ m w ord (left D₀ m (fillScaled v2Layout T all) w)).eval (rho D₀ m w) = 0
    rw [lEq]; exact acc.check
  · change Chain _ _ (lastClaimOrd D₀ m (fillScaled v2Layout T all) w ord) _
    unfold lastClaimOrd
    rw [rEq]
    exact acc.final

/-! ### 3. Concrete scan-ordered, wire-scaled online acceptance (`OnlineV2`) -/

namespace OnlineV2

/-- Computable scan order extracted from the `.queries` probe stream of `log`. -/
def ordOf {Q : ℕ} (t : Exchange.Trace) {l : List (Fin Q)}
    (log : Run.Recorded t bF l) (q : Sample) : Fin 21 ≃ ↥q.val :=
  scanOrderOrDefault (probe bF t (script log .queries 0).pos .queries (0 : Fin 1)) q

/-- Concrete Aspis V2 online byte-oracle acceptance predicate at `(basisF, v2Geometry,
OnlineProof.v2Packing v2Geometry, v2Layout)`, using the computable transcript scan order
`ordOf` and wire-scaled `fillScaled`. -/
def accepted {Q : ℕ} (t : Exchange.Trace) {l : List (Fin Q)}
    (log : Run.Recorded t bF l)
    (success : ∀ i, (Online.readCoins bF D₀ pack₀ t log i).isSome)
    (leaves : Leaves Bytes) (p : Payment.Public) (env : Envelope)
    (x claims : Bytes) (stops : Stops) : Prop :=
  let r := Online.attempt bF D₀ pack₀ t log success leaves
  let c := Sequential.claim D₀ v2Layout t r
  let ord := ordOf t log (r.w .queries)
  parseProof t (script log) x claims stops (publicBytes p env) ≠ none ∧
  (∃ perm c₁ c₂ v, Nodes D₀ t r x perm c₁ c₂ v) ∧
  readG claims 0 = secondOut D₀ m c.messages r.w ∧
  readG claims 1 = queryClaimOrd D₀ m (fillScaled v2Layout c.messages leaves) r.w ord ∧
  AcceptOrd D₀ (Payment.Pin3.completeAir p.toStatement D₀) m
    (fillScaled v2Layout c.messages leaves) r.w ord

/-- Concrete Aspis V2-PIN-3 online wire-failure event for `OnlineV2.accepted`, evaluated on
raw `V2-PIN-3` wire traces (`Pin3Wire.pin3Header`) and proofs (`ASPIS5FG`) via the involutive
bijections `Pin3Wire.mapTrace` and `Pin3Wire.swapMagic`. Extraction operates on the
wire-scaled committed table `fillScaled v2Layout c.messages (allLeaves ...)` with the
unchanged `v2Codes` extractor, producing `Payment.Pin3.relation` and `V2Model.Pin3AirRelation`. -/
def wireFailure (p : Payment.Public) (env : Envelope) (scan : Scan) (Q : ℕ)
    (z : Exchange.Trace) : Prop :=
  Payment.validate p = some p.toStatement ∧
  let z' := Pin3Wire.mapTrace z
  ∃ (l : List (Fin Q)) (log : Run.Recorded z' bF l)
    (success : ∀ i, (Online.readCoins bF D₀ pack₀ z' log i).isSome)
    (leaves : Leaves Bytes) (x claims : Bytes) (stops : Stops),
    accepted z' log success leaves p env (Pin3Wire.swapMagic x) claims stops ∧
    let a := Online.attempt bF D₀ pack₀ z' log success leaves
    let c := Sequential.claim D₀ v2Layout z' a
    ¬ ∃ y, extract D₀ m (fillScaled v2Layout c.messages (allLeaves D₀ v2Layout z' c))
        a.w scan Payment.perm (Payment.Pin3.relation p.toStatement D₀) = some y ∧
      Valid (Payment.Pin3.relation p.toStatement D₀) y ∧
      V2Model.Pin3AirRelation p.toStatement D₀ y

end OnlineV2

/-! ### 4. Order-aware, wire-scaled registration book (`readerV2`, `bookV2`) -/

private def residualTestsOrd (T : Messages M F G) (w : Coins D₀ m)
    (ord : Fin 21 ≃ ↥(w .queries : Sample).val) : Polys G 2 20 := fun i =>
  ⟨residualOrd D₀ m w ord (if i = 0 then left D₀ m T w else right D₀ m T w),
   Nat.le_of_lt_succ (ofFn_natDegree_lt (n := 21) (by decide) _)⟩

private def pairTestOrd (s : Statement) (T : Messages M F G) (w : Coins D₀ m)
    (ord : Fin 21 ≃ ↥(w .queries : Sample).val) : Polys G 1 1 :=
  fun _ => ⟨lastErrorOrd D₀ (Pin3.completeAir s D₀) m T w ord, Cube.linear _ _⟩

private def quadraticsOrd (s : Statement) (T : Messages M F G) (w : Coins D₀ m)
    (ord : Fin 21 ≃ ↥(w .queries : Sample).val) : Sequence F G 6 1 2 := fun i r _ =>
  let u := Cube.steps 5 T.final (lastWeightOrd D₀ (Pin3.completeAir s D₀) m w ord) (v2Geometry.e ∘ r) i
  ⟨(T.certificate i).val - u.val,
    natDegree_sub_le _ _ |>.trans (max_le (T.certificate i).property u.property)⟩

private theorem finalTestsOrd_of (s : Statement) (T : Messages M F G) (w : Coins D₀ m)
    (ord : Fin 21 ≃ ↥(w .queries : Sample).val) (p : Strategy S₀)
    (h₁ : msg D₀ m w p .residual = residualTestsOrd T w ord)
    (h₂ : msg D₀ m w p .finalBatch = pairTestOrd s T w ord)
    (h₃ : msg D₀ m w p .finalRounds = quadraticsOrd s T w ord) :
    FinalTestsOrd D₀ (Pin3.completeAir s D₀) m T w ord p := by
  refine ⟨fun v i => (basisDot _ _ _).symm, ?_, ?_, ?_⟩
  · rw [h₁]; exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · rw [h₂]; exact ⟨0, rfl⟩
  · rw [h₃]
    refine ⟨_, Cube.chain 5 T.final (lastWeightOrd D₀ (Pin3.completeAir s D₀) m w ord) (lastPoint D₀ m w),
      fun i => ⟨0, ?_⟩⟩
    apply congrArg (fun u : Short G 2 => (T.certificate i).val - u.val)
    apply Cube.causal
    intro j hj
    simp only [Function.comp_apply, prefixAt, V2.Sound.earlier, hj, ↓reduceDIte, lastPoint]
    rfl

private def messagesScaled (a : Packet D₀) : Messages M F G :=
  scaleMessages (Sequential.messages D₀ v2Layout a)

private def ordAt (path : List (Exchange.Cell X₀)) (q : Sample) : Fin 21 ≃ ↥q.val :=
  match Sequential.history path .queries 0 with
  | some c => scanOrderStreamOrDefault (c.answer.2 .queries (0 : Fin 1)) q
  | none => IOP.order q

private def actualTruthScaled (s : Statement) (a : Packet D₀) : Truth D₀ := fun _ i j _ =>
  let T := messagesScaled a
  let v := (candidates D₀ v2Codes T).choose j
  partialPoly (Pin3.individual s (data D₀ v) (a.w .copy) (a.w .theta) (a.w .equality)
    (a.w .mu) (a.w .eta)) i (prefixAt i (a.w .masked))

private def fullScaled (s : Statement) (a : Packet D₀) : Strategy S₀ :=
  Pin3.fixedStrategy D₀ s v2Codes (messagesScaled a) booleanRows (actualTruthScaled s a)

private def guideV2 (s : Statement) (a : Packet D₀)
    (ord : Fin 21 ≃ ↥(a.w .queries : Sample).val) : ∀ i, (S₀ i).message
  | .residual => residualTestsOrd (messagesScaled a) a.w ord
  | .finalBatch => pairTestOrd s (messagesScaled a) a.w ord
  | .finalRounds => (fun j _ => quadraticsOrd s (messagesScaled a) a.w ord j
      (prefixAt j (a.w .finalRounds)) : Sequence F G 6 1 2)
  | i => play S₀ (fullScaled s a) i a.w

private def partialMessagesScaled (pre : Log Bytes X₀) (key : Key Bytes)
    (path : List (Exchange.Cell X₀)) (final : Tail → G) : Messages M F G :=
  scaleMessages (partialMessages v2Layout pre key path final)

private def auxV2 (s : Statement) : Auxiliary D₀ X₀ := fun pre path key =>
  let pkt := inspect v2Layout D₀ sample₀ pre path key
  guideV2 s pkt (ordAt path (pkt.w .queries))

private def readerV2 (s : Statement) : Reader D₀ X₀ := fun pre path key => {
  T := partialMessagesScaled pre key path (Payload.decode ((serial key).drop 38))
  w := coin D₀ sample₀ path
  auxiliary := auxV2 s pre path key }

private def bookV2 (s : Statement) : Book S₀ Bytes X₀ :=
  Exchange.book D₀ v2Codes (readerV2 s)

/-! ### 5. Helper lemmas connecting `readerV2` / `guideV2` to `TablesOrd` and `Decoded` -/

private theorem cut_scaleMessages (i : Test) (z : Messages M F G) :
    Sequential.cut i (scaleMessages z) = scaleMessages (Sequential.cut i z) := by
  unfold Sequential.cut scaleMessages
  rw [Messages.mk.injEq]
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  by_cases h : Test.theta.ctorIdx ≤ i.ctorIdx
  · simp [h]
  · simp [h]; funext c k; simp

private theorem cutFixed3_rev (s : Statement) (C₀ : Codes D₀) (z : Messages M F G) (i : Test)
    (hm : i ≠ .masked) (hf : i ≠ .finalRounds) (f g : Truth D₀) (q : History S₀ i) :
    Pin3.fixedStrategy D₀ s C₀ z booleanRows f i q =
      Pin3.fixedStrategy D₀ s C₀ (Sequential.cut i z) booleanRows g i q := by
  cases i <;> first | contradiction | rfl

private theorem blockGuideScaled (s : Statement) {a b : Packet D₀} (i : Test)
    (hm : i ≠ .masked) (hf : i ≠ .finalRounds)
    (hres : i ≠ .residual) (hfb : i ≠ .finalBatch)
    (h : Agrees D₀ a i 0 b) (ord : Fin 21 ≃ ↥(a.w .queries : Sample).val) :
    guideV2 s a ord i = play S₀ (fullScaled s b) i b.w := by
  have hx : guideV2 s a ord i = play S₀ (fullScaled s a) i a.w := by
    cases i <;> first | contradiction | rfl
  rw [hx, play, play, sameHistory h]
  unfold fullScaled
  rw [cutFixed3_rev s v2Codes (messagesScaled a) i hm hf _ (actualTruthScaled s b)]
  have hcut : Sequential.cut i (messagesScaled a) = Sequential.cut i (messagesScaled b) := by
    unfold messagesScaled
    rw [cut_scaleMessages, cut_scaleMessages, cutEq v2Layout h]
  rw [hcut]
  exact (cutFixed3_rev s v2Codes (messagesScaled b) i hm hf _ _ _).symm

private theorem maskedGuideScaled (s : Statement) {a b : Packet D₀} (i : Fin 10)
    (h : Agrees D₀ a .masked i.val b) (ord : Fin 21 ≃ ↥(a.w .queries : Sample).val) :
    (guideV2 s a ord .masked : Rounds F).sent i 0 = (messagesScaled b).semantic i ∧
    ∀ j, (guideV2 s a ord .masked : Rounds F).truth i j 0 =
      actualTruthScaled s b (before S₀ .masked b.w) i j 0 := by
  have hsem : (messagesScaled a).semantic i = (messagesScaled b).semantic i :=
    semPrefix v2Layout i h
  have hlist : (candidates D₀ v2Codes (messagesScaled a)).choose =
      (candidates D₀ v2Codes (messagesScaled b)).choose := by
    have hcut : Sequential.cut .masked (messagesScaled a) = Sequential.cut .masked (messagesScaled b) := by
      unfold messagesScaled
      rw [cut_scaleMessages, cut_scaleMessages, cutEq v2Layout h]
    have eq := congrArg (fun z => (candidates D₀ v2Codes z).choose) hcut
    exact eq
  refine ⟨hsem, fun j => ?_⟩
  have eq := prefixEq i _ _ (h.masked rfl)
  change actualTruthScaled s a (before S₀ .masked a.w) i j 0 = _
  simp (disch := decide) only [actualTruthScaled, hlist, h.past, eq]

private theorem residual_agree_scaled {a b : Packet D₀}
    (h : Agrees D₀ a .residual 0 b)
    (ordA : Fin 21 ≃ ↥(a.w .queries : Sample).val)
    (ordB : Fin 21 ≃ ↥(b.w .queries : Sample).val)
    (hord : ∀ j : Fin 21, (ordA j).val = (ordB j).val) :
    residualTestsOrd (messagesScaled a) a.w ordA = residualTestsOrd (messagesScaled b) b.w ordB := by
  have hbase : (messagesScaled a).base = (messagesScaled b).base := by
    simp [messagesScaled, scaleMessages, Sequential.messages, h.first]
  have hmask : (messagesScaled a).mask = (messagesScaled b).mask := by
    simp [messagesScaled, scaleMessages, Sequential.messages, h.first]
  have hhelp : (messagesScaled a).helpers = (messagesScaled b).helpers := by
    simp [messagesScaled, scaleMessages, Sequential.messages, h.second (by decide)]
  have hV : (messagesScaled a).V = (messagesScaled b).V := by
    simp [messagesScaled, scaleMessages, Sequential.messages, h.folded (by decide)]
  have hfin : (messagesScaled a).final = (messagesScaled b).final := by
    simp [messagesScaled, scaleMessages, Sequential.messages, h.body .queries 0 (.inl (by decide))]
  have haff : a.w .affineBatch = b.w .affineBatch := h.past .affineBatch (by decide)
  have hf0 : a.w .fold₀ = b.w .fold₀ := h.past .fold₀ (by decide)
  have hf1 : a.w .fold₁ = b.w .fold₁ := h.past .fold₁ (by decide)
  have hleft : left D₀ m (messagesScaled a) a.w = left D₀ m (messagesScaled b) b.w := by
    funext u
    unfold left U mix channels Bword IOP.word
    rw [hbase, hmask, hhelp, hV, haff, hf0]
  have hright : right D₀ m (messagesScaled a) a.w = right D₀ m (messagesScaled b) b.w := by
    funext u
    unfold right rightValue Vchan mix channels
    rw [hV, hfin, hf1]
  funext k
  apply Subtype.ext
  unfold residualTestsOrd residualOrd indexOrd
  dsimp only
  exact congrArg (Polynomial.ofFn 21) (funext fun j => by rw [hord j, hleft, hright])

private theorem pairTest_agree_scaled (s : Statement) {a b : Packet D₀}
    (h : Agrees D₀ a .finalBatch 0 b)
    (ordA : Fin 21 ≃ ↥(a.w .queries : Sample).val)
    (ordB : Fin 21 ≃ ↥(b.w .queries : Sample).val)
    (hord : ∀ j : Fin 21, (ordA j).val = (ordB j).val) :
    pairTestOrd s (messagesScaled a) a.w ordA = pairTestOrd s (messagesScaled b) b.w ordB := by
  have hcut : Sequential.cut .finalBatch (messagesScaled a) = Sequential.cut .finalBatch (messagesScaled b) := by
    unfold messagesScaled
    rw [cut_scaleMessages, cut_scaleMessages, cutEq v2Layout h]
  have hV : (messagesScaled a).V = (messagesScaled b).V := by
    have := congrArg Messages.V hcut
    simpa [Sequential.cut, show Test.fold₁.ctorIdx ≤ Test.finalBatch.ctorIdx by decide] using this
  have hsec : (messagesScaled a).second = (messagesScaled b).second := by
    have := congrArg Messages.second hcut
    simpa [Sequential.cut, show Test.fold₁.ctorIdx ≤ Test.finalBatch.ctorIdx by decide] using this
  have hfin : (messagesScaled a).final = (messagesScaled b).final := by
    have := congrArg Messages.final hcut
    simpa [Sequential.cut, show Test.queries.ctorIdx ≤ Test.finalBatch.ctorIdx by decide] using this
  have hf0 : a.w .fold₀ = b.w .fold₀ := h.past .fold₀ (by decide)
  have hf1 : a.w .fold₁ = b.w .fold₁ := h.past .fold₁ (by decide)
  have hrho : a.w .residual = b.w .residual := h.past .residual (by decide)
  have hmask : a.w .masked = b.w .masked := h.past .masked (by decide)
  have hood : a.w .ood = b.w .ood := h.past .ood (by decide)
  have hkap : a.w .kappa = b.w .kappa := h.past .kappa (by decide)
  have hsecOut : secondOut D₀ m (messagesScaled a) a.w = secondOut D₀ m (messagesScaled b) b.w := by
    unfold secondOut; rw [hsec, hf1]
  have hfold : IOP.folded D₀ (Payment.Pin3.completeAir s D₀) m a.w =
      IOP.folded D₀ (Payment.Pin3.completeAir s D₀) m b.w := by
    unfold IOP.folded weights points; rw [hmask, hood, hkap, hf0, hf1]
  have hqc : queryClaimOrd D₀ m (messagesScaled a) a.w ordA =
      queryClaimOrd D₀ m (messagesScaled b) b.w ordB := by
    unfold queryClaimOrd residualOrd indexOrd rightValue Vchan mix channels
    have hrho' : rho D₀ m a.w = rho D₀ m b.w := by unfold rho; rw [hrho]
    rw [hV, hf1, hrho']
    exact congrArg (fun fn => (Polynomial.ofFn 21 fn).eval (rho D₀ m b.w))
      (funext fun j => by rw [hord j])
  have hq : queryOrd D₀ (Payment.Pin3.completeAir s D₀) m a.w ordA =
      queryOrd D₀ (Payment.Pin3.completeAir s D₀) m b.w ordB := by
    funext i
    unfold queryOrd residualOrd indexOrd
    have hrho' : rho D₀ m a.w = rho D₀ m b.w := by unfold rho; rw [hrho]
    rw [hrho']
    exact congrArg (fun fn => (Polynomial.ofFn 21 fn).eval (rho D₀ m b.w))
      (funext fun j => by rw [hord j])
  funext k
  apply Subtype.ext
  unfold pairTestOrd lastErrorOrd
  dsimp only
  rw [hsecOut, hfin, hfold, hqc, hq]

private theorem endGuideScaled (s : Statement) {a b : Packet D₀} (i : Fin 6)
    (h : Agrees D₀ a .finalRounds i.val b)
    (ordA : Fin 21 ≃ ↥(a.w .queries : Sample).val)
    (ordB : Fin 21 ≃ ↥(b.w .queries : Sample).val)
    (hord : ∀ j : Fin 21, (ordA j).val = (ordB j).val) :
    (guideV2 s a ordA .finalRounds : Sequence F G 6 1 2) i 0 =
    quadraticsOrd s (messagesScaled b) b.w ordB i (prefixAt i (b.w .finalRounds)) := by
  have eq := prefixEq i _ _ (h.last rfl)
  have hlw : lastWeightOrd D₀ (Payment.Pin3.completeAir s D₀) m a.w ordA =
      lastWeightOrd D₀ (Payment.Pin3.completeAir s D₀) m b.w ordB := by
    have h1 : a.w .masked = b.w .masked := h.past .masked (by decide)
    have h2 : a.w .ood = b.w .ood := h.past .ood (by decide)
    have h3 : a.w .kappa = b.w .kappa := h.past .kappa (by decide)
    have h4 : a.w .fold₀ = b.w .fold₀ := h.past .fold₀ (by decide)
    have h5 : a.w .fold₁ = b.w .fold₁ := h.past .fold₁ (by decide)
    have h7 : a.w .residual = b.w .residual := h.past .residual (by decide)
    have h8 : a.w .finalBatch = b.w .finalBatch := h.past .finalBatch (by decide)
    have hfold : IOP.folded D₀ (Payment.Pin3.completeAir s D₀) m a.w =
        IOP.folded D₀ (Payment.Pin3.completeAir s D₀) m b.w := by
      unfold IOP.folded weights points; rw [h1, h2, h3, h4, h5]
    have hq : queryOrd D₀ (Payment.Pin3.completeAir s D₀) m a.w ordA =
        queryOrd D₀ (Payment.Pin3.completeAir s D₀) m b.w ordB := by
      funext r
      unfold queryOrd residualOrd indexOrd
      have hrho' : rho D₀ m a.w = rho D₀ m b.w := by unfold rho; rw [h7]
      rw [hrho']
      exact congrArg (fun fn => (Polynomial.ofFn 21 fn).eval (rho D₀ m b.w))
        (funext fun j => by rw [hord j])
    unfold lastWeightOrd; rw [hfold, hq, h8]
  have fy : (messagesScaled a).final = (messagesScaled b).final :=
    congrArg Payload.decode (h.body .queries 0 (.inl (by decide)))
  have hcert : (messagesScaled a).certificate i = (messagesScaled b).certificate i :=
    lastPrefix v2Layout i h
  funext j
  apply Subtype.ext
  unfold guideV2 quadraticsOrd
  dsimp only
  simp only [eq, fy, hcert, hlw]

private theorem truthChainScaled (s : Statement) (a : Packet D₀) (v : Tuple F)
    (h : listed D₀ (messagesScaled a) v) :
    ∃ j, Chain (fun i => (actualTruthScaled s a (before S₀ .masked a.w) i j
      (prefixAt i (a.w .masked))).val) (a.w .masked)
      (trueTotal D₀ (Payment.Pin3.completeAir s D₀) m a.w booleanRows v)
      (terminal D₀ (Payment.Pin3.completeAir s D₀) m a.w
        (trueAnswers D₀ (Payment.Pin3.completeAir s D₀) m a.w v)) := by
  obtain ⟨j, rfl⟩ := (candidates D₀ v2Codes (messagesScaled a)).choose_spec v h
  refine ⟨j, ?_⟩
  rw [Payment.Pin3.answersAt, ← Payment.Pin3.booleanTotal]
  exact partialChain (Payment.Pin3.individual s (data D₀ ((candidates D₀ v2Codes (messagesScaled a)).choose j))
    (a.w .copy) (a.w .theta) (a.w .equality) (a.w .mu) (a.w .eta)) (a.w .masked)

private theorem alignedOrd (s : Statement) (a : Packet D₀)
    (ord : Fin 21 ≃ ↥(a.w .queries : Sample).val) (p : Strategy S₀)
    (blocks : ∀ i, i ≠ .masked → i ≠ .finalRounds → i ≠ .residual → i ≠ .finalBatch →
      msg D₀ m a.w p i = play S₀ (fullScaled s a) i a.w)
    (hres : msg D₀ m a.w p .residual = residualTestsOrd (messagesScaled a) a.w ord)
    (hfb : msg D₀ m a.w p .finalBatch = pairTestOrd s (messagesScaled a) a.w ord)
    (masked : msg D₀ m a.w p .masked = play S₀ (fullScaled s a) .masked a.w)
    (last : ∀ j, (msg D₀ m a.w p .finalRounds : Sequence F G 6 1 2) j
      (prefixAt j (a.w .finalRounds)) =
      quadraticsOrd s (messagesScaled a) a.w ord j (prefixAt j (a.w .finalRounds))) :
    TablesOrd D₀ (Payment.Pin3.completeAir s D₀) m (messagesScaled a) a.w ord p booleanRows (Payment.Pin3.links s) := by
  have t := Payment.Pin3.tables D₀ s v2Codes (messagesScaled a) booleanRows
    (actualTruthScaled s a) a.w (fun v h _ => truthChainScaled s a v h)
  have hfin : FinalTestsOrd D₀ (Payment.Pin3.completeAir s D₀) m (messagesScaled a) a.w ord p := by
    refine ⟨fun v i => (basisDot _ _ _).symm, ?_, ?_, ?_⟩
    · rw [hres]; exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
    · rw [hfb]; exact ⟨0, rfl⟩
    · refine ⟨_, Cube.chain 5 (messagesScaled a).final
        (lastWeightOrd D₀ (Payment.Pin3.completeAir s D₀) m a.w ord) (lastPoint D₀ m a.w), fun i => ⟨0, ?_⟩⟩
      rw [last i]
      apply congrArg (fun u : Short G 2 => ((messagesScaled a).certificate i).val - u.val)
      apply Cube.causal
      intro j hj
      simp only [Function.comp_apply, prefixAt, V2.Sound.earlier, hj, ↓reduceDIte, lastPoint]
      rfl
  refine ⟨hfin, ?_, ?_, ?_, ?_, ?_, t.endpoint, ?_, ?_⟩
  · rw [blocks .affineBatch (by decide) (by decide) (by decide) (by decide)]; exact t.parity
  · rw [blocks .affineBatch (by decide) (by decide) (by decide) (by decide)]; exact t.values
  · rw [blocks .kappa (by decide) (by decide) (by decide) (by decide)]; exact t.kappa
  · rw [blocks .fold₀ (by decide) (by decide) (by decide) (by decide)]; exact t.first
  · rw [blocks .fold₁ (by decide) (by decide) (by decide) (by decide)]; exact t.second
  · intro v h code
    obtain ⟨r, e, u, q, b, c⟩ := t.semantic v h code
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [blocks .theta (by decide) (by decide) (by decide) (by decide)]; exact r
    · rw [blocks .equality (by decide) (by decide) (by decide) (by decide)]; exact e
    · rw [blocks .mu (by decide) (by decide) (by decide) (by decide)]; exact u
    · rw [blocks .eta (by decide) (by decide) (by decide) (by decide)]; exact q
    · rw [masked]; exact b
    · rw [masked]; exact c
  · obtain ⟨r, e, u, q⟩ := t.copy
    refine ⟨r, e, ?_, q⟩
    rw [blocks .copy (by decide) (by decide) (by decide) (by decide)]; exact u

private theorem decodeWireScaled (s : Statement) {l : Log Bytes X₀}
    {u : Submission D₀ Bytes X₀} {b : PathData X₀}
    (h : Wire D₀ sample₀ Payload.decode l u b) :
    Exchange.Decoded D₀ sample₀ (readerV2 s) b l (fillScaled v2Layout u.messages (RO.complete v2Layout u.roots)) u.w := by
  let z := fun i => snap D₀ (readerV2 s) b i 0
  let T := fillScaled v2Layout u.messages (RO.complete v2Layout u.roots)
  have trees (i) (hi : i = .ood ∨ i = .affineBatch ∨ i = .fold₀ ∨ i = .queries) :
      (z i).T.base = T.base ∧ (z i).T.mask = T.mask ∧ (z i).T.helpers = T.helpers := by
    obtain ⟨a, c⟩ := h.trees i hi
    simp only [z, T, snap, readerV2, partialMessagesScaled, partialMessages, fromRoot, a, c,
      rootCell, fillScaled, scaleMessages, fill, RO.complete, Root.value]
    exact ⟨trivial, trivial, trivial⟩
  have prev (i j : Test) (hj : j ≠ .masked) (hf : j ≠ .finalRounds)
      (e : previousDraw b i j) : (z i).w j = u.w j := by
    unfold previousDraw at e
    simp only [z, snap, readerV2, coin, e, Option.bind_some, (h.single j hj hf).2, Option.getD_some]
  refine ⟨?_, h.semantic, h.last⟩
  intro i hi hf
  refine ⟨(h.single i hi hf).1, (h.single i hi hf).2, ?_⟩
  cases i <;> try exact True.intro
  · exact trees _ (.inl rfl)
  · exact trees _ (.inr (.inl rfl))
  · exact ⟨trees _ (.inr (.inr (.inl rfl))), prev _ _ (by decide) (by decide) h.batch⟩
  · change (z .fold₁).T.V = T.V
    simp only [z, T, snap, readerV2, partialMessagesScaled, partialMessages, scaleMessages,
      Exchange.folded, Absorption.key, h.current.1, h.current.2, fillScaled, fill, RO.complete, Root.value]
  · refine ⟨trees _ (.inr (.inr (.inr rfl))), ?_, h.coeffs,
      prev _ _ (by decide) (by decide) h.draws.1,
      prev _ _ (by decide) (by decide) h.draws.2.1,
      prev _ _ (by decide) (by decide) h.draws.2.2⟩
    change (z .queries).T.V = T.V
    simp only [z, T, snap, readerV2, partialMessagesScaled, partialMessages, scaleMessages,
      Exchange.folded, Absorption.key, fromRoot, h.fold, rootCell, fillScaled, fill, RO.complete, Root.value]

/-! ### 6. Headline Soundness Transport Theorem (`v2_online_byteOracle_scanOrder`) -/

private theorem inPack₀_queries_symm (q : Sample) :
    (inPack₀ .queries).symm q (0 : Fin 1) = q := rfl

private theorem wireFailure_contradiction {Q : ℕ} (p : Payment.Public) (s : Statement) (hs : s = p.toStatement)
    (u : Exchange.User) (y : Exchange.Words Q)
    (l : Log Bytes X₀) (v : Lift bF u Q (byteRun u Q [] y) l)
    (ok : Clean (fault S₀ sample₀ (bookV2 s)) l)
    (r : Attempt D₀ Q)
    (ord : Fin 21 ≃ ↥(r.w .queries : Sample).val)
    (hord_def : ord = scanOrderOrDefault (probe bF (byteRun u Q [] y) (r.script .queries 0).pos .queries (0 : Fin 1)) (r.w .queries))
    (hq_probe : Partial.scan 64 (Partial.unpack (probe bF (byteRun u Q [] y)
        (r.script .queries 0).pos .queries (0 : Fin 1))) ∅ = some (r.w .queries : Sample).val)
    (hread : Read bF D₀ inPack₀ (byteRun u Q [] y) (Sequential.claim D₀ v2Layout (byteRun u Q [] y) r))
    (hord : Sequential.ordered (byteRun u Q [] y) r.script)
    (hop : opened D₀ v2Layout (byteRun u Q [] y) (Sequential.claim D₀ v2Layout (byteRun u Q [] y) r))
    (hacc : AcceptOrd D₀ (Payment.Pin3.completeAir s D₀) m
      (fillScaled v2Layout (Sequential.claim D₀ v2Layout (byteRun u Q [] y) r).messages r.leaves) r.w ord)
    (hmiss : ¬ ∃ sol, extract D₀ m
        (fillScaled v2Layout (Sequential.claim D₀ v2Layout (byteRun u Q [] y) r).messages
          (allLeaves D₀ v2Layout (byteRun u Q [] y) (Sequential.claim D₀ v2Layout (byteRun u Q [] y) r)))
        r.w v2Scan Payment.perm (Payment.Pin3.relation s D₀) = some sol ∧
      Valid (Payment.Pin3.relation s D₀) sol ∧
      V2Model.Pin3AirRelation s D₀ sol) : False := by
  subst hs
  let c := Sequential.claim D₀ v2Layout (byteRun u Q [] y) r
  have hw := wiring D₀ inPack₀ c v p.toStatement hread
  have hp := Strict.paths D₀ inPack₀ v2Layout p c v hread hop
  have hcomp : RO.complete v2Layout (submission D₀ c v p.toStatement).roots =
      allLeaves D₀ v2Layout (byteRun u Q [] y) c :=
    completeBytes D₀ v2Layout p c v (unmarked ok) hp
  have haccAll : AcceptOrd D₀ (Payment.Pin3.completeAir p.toStatement D₀) m
      (fillScaled v2Layout c.messages (RO.complete v2Layout (submission D₀ c v p.toStatement).roots)) r.w ord :=
    replaceScaled ok (Payment.Pin3.completeAir p.toStatement D₀) r.w ord c.messages
      (submission D₀ c v p.toStatement).roots r.leaves hp hacc
  have hT_eq : messagesScaled (whole v2Layout D₀ c v) =
      fillScaled v2Layout c.messages (RO.complete v2Layout (submission D₀ c v p.toStatement).roots) :=
    rfl
  obtain ⟨Lq, hLq_scan, _, hLq_set⟩ :=
    partial_scan_implies_scanList 64 _ [] (r.w .queries : Sample).val List.nodup_nil hq_probe
  have hag_q : agrees bF (byteRun u Q [] y) (r.script .queries 0).pos .queries
      (v.calls (r.script .queries 0).pos).2 (v.noise (r.script .queries 0).pos) :=
    fun _ _ _ _ a => noFallback v a
  have hstream_eq : scanOrderStreamOrDefault
      ((v.calls (r.script .queries 0).pos).2 .queries (0 : Fin 1)) (r.w .queries) = ord := by
    rw [hord_def]
    exact scanOrderStream_eq_probe _ _ (r.w .queries) Lq
      (Partial.unpack_ok _ _ _ (Run.get bF (byteRun u Q [] y) _ hag_q (0 : Fin 1)))
      hLq_scan hLq_set
  have hord_at (i : Test) (k : ℕ) (hk : k < arity i) (hlt : Test.queries.ctorIdx < i.ctorIdx) :
      ∀ j : Fin 21,
        (ordAt (Strict.calls D₀ c v i k).path
          ((view v2Layout D₀ inPack₀ c v i k).w .queries) j).val = (ord j).val := by
    have hfound := foundEarlier (c := c) v hord hk .queries 0 (by decide) (.inl hlt)
    have hag_i := agreement v hread hord hk v2Layout
    have hq_eq : (view v2Layout D₀ inPack₀ c v i k).w .queries = r.w .queries :=
      hag_i.past .queries hlt
    intro j
    unfold ordAt
    rw [hfound]
    dsimp only [cellAt]
    have hconv : ∀ (q₁ q₂ : Sample) (hq : q₁ = q₂),
        (scanOrderStreamOrDefault ((v.calls (r.script .queries 0).pos).2 .queries (0 : Fin 1)) q₁ j).val =
        (scanOrderStreamOrDefault ((v.calls (r.script .queries 0).pos).2 .queries (0 : Fin 1)) q₂ j).val := by
      rintro q₁ _ rfl; rfl
    exact (hconv _ (r.w .queries) hq_eq).trans (congrArg (fun e : Fin 21 ≃ _ => (e j).val) hstream_eq)
  let joined := combine D₀ (readerV2 p.toStatement) (Strict.calls D₀ c v)
  have htables : TablesOrd D₀ (Payment.Pin3.completeAir p.toStatement D₀) m
      (messagesScaled (whole v2Layout D₀ c v)) r.w ord joined booleanRows
      (Payment.Pin3.links p.toStatement) := by
    apply alignedOrd p.toStatement (whole v2Layout D₀ c v) ord joined
    · intro i hm hf hres hfb
      have h := blockGuideScaled p.toStatement i hm hf hres hfb
        (agreement v hread hord (i := i) (k := 0) (by cases i <;> decide) v2Layout)
        (ordAt (Strict.calls D₀ c v i 0).path _)
      cases i <;> first | contradiction | exact h
    · exact residual_agree_scaled (agreement v hread hord (i := .residual) (k := 0) (by decide) v2Layout)
        (ordAt (Strict.calls D₀ c v .residual 0).path _) ord (hord_at .residual 0 (by decide) (by decide))
    · exact pairTest_agree_scaled p.toStatement (agreement v hread hord (i := .finalBatch) (k := 0) (by decide) v2Layout)
        (ordAt (Strict.calls D₀ c v .finalBatch 0).path _) ord (hord_at .finalBatch 0 (by decide) (by decide))
    · have h (i : Fin 10) := maskedGuideScaled p.toStatement i
        (agreement v hread hord (i := .masked) (k := i.val) i.isLt v2Layout)
        (ordAt (Strict.calls D₀ c v .masked i.val).path _)
      refine congrArg₂ Rounds.mk ?_ ?_
      · exact funext fun i => funext fun _ => (h i).1
      · exact funext fun i => funext fun j => funext fun _ => (h i).2 j
    · intro j
      exact endGuideScaled p.toStatement j
        (agreement v hread hord (i := .finalRounds) (k := j.val) j.isLt v2Layout)
        (ordAt (Strict.calls D₀ c v .finalRounds j.val).path _) ord (hord_at .finalRounds j.val j.isLt (by decide))
  have hdec := decodeWireScaled p.toStatement hw
  have hrest := Exchange.reconstruct D₀ sample₀ (readerV2 p.toStatement) (Strict.calls D₀ c v) l
    (fillScaled v2Layout c.messages (RO.complete v2Layout (submission D₀ c v p.toStatement).roots))
    r.w v2Codes (unmarked ok) hdec
  have hgood := RO.outside D₀ m sample₀ (bookV2 p.toStatement) l r.w
    (register D₀ m v2Codes (constant D₀ (fillScaled v2Layout c.messages
      (RO.complete v2Layout (submission D₀ c v p.toStatement).roots))) joined) ok hrest
  rw [hT_eq] at htables
  obtain ⟨vsol, hvsol⟩ := soundOrd D₀ (Payment.Pin3.completeAir p.toStatement D₀) m
    (fillScaled v2Layout c.messages (RO.complete v2Layout (submission D₀ c v p.toStatement).roots))
    r.w ord joined v2Codes (constant D₀ _) (playback D₀ _ _).symm htables haccAll hgood
  obtain ⟨sol, hsol_ex, hsol_val, _⟩ := extract_solution D₀ (Payment.Pin3.completeAir p.toStatement D₀) m _ r.w
    v2Scan Payment.perm (Payment.Pin3.relation p.toStatement D₀) v2Codes
    (Payment.Pin3.layout p.toStatement D₀ (Payment.Pin3.completeAir p.toStatement D₀)) hvsol
  rw [hcomp] at hsol_ex
  exact hmiss ⟨sol, hsol_ex, hsol_val, Payment.Pin3.extractTrace hsol_val⟩

/-- Full adaptive byte-oracle soundness bound transported to the concrete V2 scan-ordered,
wire-scaled online model `OnlineV2.wireFailure` at `(basisF, v2Geometry, OnlineProof.v2Packing
v2Geometry, v2Layout)`, with `v2Codes` and `v2Paths` completely discharged and `BCH25_Theorem_4_6 G`
as the sole external premise. -/
theorem v2_online_byteOracle_scanOrder
    (p : Payment.Public) (env : Envelope) (u : Exchange.User)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (V2.Sound.event fun y : Exchange.Words Q =>
        OnlineV2.wireFailure p env v2Scan Q (byteRun u Q [] y)) ≤
      Q * (RO.factor * readLimit) + J Q ∧
    RO.factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ RO.factor * readLimit < R := by
  let s := p.toStatement
  refine ⟨?_, factor_small, factor_read⟩
  apply le_trans _ (Exchange.reduction bF (Pin3Wire.swapUser u) D₀ inPack₀ (bookV2 s) bch Q)
  apply prob_mono
  intro y hy
  rw [occurs] at hy ⊢
  rintro ⟨l, ⟨v⟩, ok⟩
  have htr : Pin3Wire.mapTrace (byteRun u Q [] y) = byteRun (Pin3Wire.swapUser u) Q [] y := by
    rw [Pin3Wire.mapTrace_byteRun]; rfl
  unfold OnlineV2.wireFailure at hy
  rw [htr] at hy
  obtain ⟨_, lst, log, success, leaves, x, claims, stops, ⟨hparse, hnodes, _, _, hacc⟩, hmiss⟩ := hy
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hparse
  let r := Online.attempt bF D₀ pack₀ (byteRun (Pin3Wire.swapUser u) Q [] y) log success leaves
  obtain ⟨hread, hord⟩ := Online.checked bF D₀ pack₀ v2Layout (byteRun (Pin3Wire.swapUser u) Q [] y) log success leaves
    (Pin3Wire.swapMagic x) claims (publicBytes p env) stops z hz
  obtain ⟨perm, c₁, c₂, fv, nodes⟩ := hnodes
  have hop : opened D₀ v2Layout (byteRun (Pin3Wire.swapUser u) Q [] y)
      (Sequential.claim D₀ v2Layout (byteRun (Pin3Wire.swapUser u) Q [] y) r) :=
    Run.openings D₀ v2Layout (byteRun (Pin3Wire.swapUser u) Q [] y) r v2Paths nodes
  have hq_probe : Partial.scan 64 (Partial.unpack (probe bF (byteRun (Pin3Wire.swapUser u) Q [] y)
      (r.script .queries 0).pos .queries (0 : Fin 1))) ∅ = some (r.w .queries : Sample).val := by
    have hq := (Online.execution bF D₀ pack₀ (byteRun (Pin3Wire.swapUser u) Q [] y) log success leaves).groups
      .queries (by decide) (by decide)
    exact hq.trans (congrArg (fun q : Sample => some q.val) (inPack₀_queries_symm (r.w .queries)))
  exact wireFailure_contradiction p s rfl (Pin3Wire.swapUser u) y l v ok r
    (OnlineV2.ordOf (byteRun (Pin3Wire.swapUser u) Q [] y) log (r.w .queries))
    rfl hq_probe hread hord hop hacc hmiss

/-- Concrete numeric instantiation of `v2_online_byteOracle_scanOrder` at `Q = 2^96` (`< 2^(-37)`). -/
theorem v2_online_byteOracle_scanOrder_at_2_96
    (p : Payment.Public) (env : Envelope) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y : Exchange.Words (2 ^ 96) =>
        OnlineV2.wireFailure p env v2Scan (2 ^ 96) (byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  (v2_online_byteOracle_scanOrder p env u bch (2 ^ 96)).1.trans_lt v2_bound_at_2_96

/-- Concrete numeric instantiation of `v2_online_byteOracle_scanOrder` at `Q = 2^127` (`< 2/5`). -/
theorem v2_online_byteOracle_scanOrder_at_2_127
    (p : Payment.Public) (env : Envelope) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y : Exchange.Words (2 ^ 127) =>
        OnlineV2.wireFailure p env v2Scan (2 ^ 127) (byteRun u (2 ^ 127) [] y)) <
      2 / 5 :=
  (v2_online_byteOracle_scanOrder p env u bch (2 ^ 127)).1.trans_lt v2_bound_at_2_127

/-! ### 7. Ordered agreement between `TranscriptF5.queries` and `scanOrderProbe` -/

section OrderedScan
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

private def readWordsList (k : ℕ) (xs : List U32) (acc : List U32) : Option (List U32) :=
  scanList k (fun j => xs[j.val]?) acc

private theorem readWordsList_full (k : ℕ) (xs acc : List U32) (h : acc.length = 21) :
    readWordsList k xs acc = some acc := by
  cases k <;> simp [readWordsList, scanList, h]

private theorem readWordsList_next (k : ℕ) (c : U32) (xs acc : List U32) (hlt : acc.length < 21) :
    readWordsList (k + 1) (c :: xs) acc = readWordsList k xs (pushWord acc c) := by
  have htail : Fin.tail (fun j : Fin (k + 1) => (c :: xs)[j.val]?) = (fun j : Fin k => xs[j.val]?) := by
    funext j; rfl
  conv_lhs => unfold readWordsList scanList
  rw [ite_eq_right (Nat.ne_of_lt hlt)]
  simp only [Fin.val_zero, List.getElem?_cons_zero, htail]
  unfold readWordsList pushWord
  by_cases hc : c ∈ acc <;> simp only [hc, ↓reduceIte]

private theorem seen_length_of_good {a : Keys} {n : Usize} (h : Good a n) :
    (seen a n).length = n.val := by
  rw [seen, List.length_take, a.property, UScalar.ofNatCore_val_eq, Nat.min_eq_left h.1]

/-- Ordered twin of `Words.words_loop`: tracks exact first-seen list `seen u v` instead of
unordered `.toFinset`. -/
theorem words_loop_ordered (b : Block) (a : Keys) (n draws i : Usize) (k : ℕ)
    (ok : Good a n) (hd : draws.val + k ≤ 64) (hi : i.val + k = 8) :
    ∃ u v w stop, TranscriptF5.queries_loop0_loop0 a n draws b i = Result.ok (u, v, w, stop) ∧
      Good u v ∧ (if stop then v.val = 21 else w.val = draws.val + k) ∧
      ∀ (m' : ℕ) tail, readWordsList (k + m') (words b i k ++ tail) (seen a n) =
        readWordsList m' tail (seen u v) := by
  induction k generalizing a n draws i with
  | zero =>
    have e : i = 8#usize := UScalar.val_eq_imp _ _ (by simpa using hi)
    subst i
    refine ⟨a, n, draws, false, ?_, ok, rfl, by simp [words]⟩
    unfold TranscriptF5.queries_loop0_loop0
    rw [loop]
    simp only [word_boundary, bind_ok]
  | succ k ih =>
    have lt : i.val < 8 := by omega
    by_cases full : n.val = 21
    · have e : n = 21#usize := UScalar.val_eq_imp _ _ full
      subst n
      refine ⟨a, 21#usize, draws, true, ?_, ok, rfl, fun m' tail => ?_⟩
      · unfold TranscriptF5.queries_loop0_loop0
        rw [loop]
        simp only [full_before_word b a draws i lt, bind_ok]
      rw [readWordsList_full _ _ _ (seen_length_of_good ok),
        readWordsList_full _ _ _ (seen_length_of_good ok)]
    have hn := lt_of_le_of_ne ok.1 full
    have dl : draws.val < 64 := by omega
    obtain ⟨a', n', e, o, r⟩ := good_step b a n draws i ok hn dl lt
    have dd : (inc draws).val = draws.val + 1 := next_val draws 64#usize dl
    have ii : (inc i).val = i.val + 1 := next_val i 8#usize lt
    obtain ⟨u, v, w, stop, run, g, post, rest⟩ := ih a' n' (inc draws) (inc i) o (by omega) (by omega)
    refine ⟨u, v, w, stop, ?_, g, ?_, fun m' tail => ?_⟩
    · unfold TranscriptF5.queries_loop0_loop0 at run ⊢
      rw [loop]
      simp only [e, bind_ok]
      exact run
    · rwa [dd, show draws.val + 1 + k = draws.val + (k + 1) by omega] at post
    rw [words, List.cons_append, show k + 1 + m' = k + m' + 1 by omega,
      readWordsList_next _ _ _ _ (by rw [seen_length_of_good ok]; exact hn)]
    have t := rest m' tail
    rw [r] at t
    exact t

/-- Ordered twin of `Blocks.blocks_loop`: yields `readWordsList (8 * k) (outputs H p d) (seen a n) =
some (seen u v)` in exact first-seen list order. -/
theorem blocks_loop_ordered (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (n draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (k : ℕ) (hi : iter.val + k = 8) (hd : draws.val + 8 * k = 64) (ok : Good a n) :
    ∃ u v p, TranscriptF5.queries_loop0 sha s a n draws buf old d iter =
      Result.ok (u, v, afterBlocks H p d) ∧ Good u v ∧ p ≤ k ∧ (0 < k → 0 < p) ∧
      (p < k → v.val = 21) ∧
      readWordsList (8 * k) (outputs H p d) (seen a n) = some (seen u v) := by
  induction k generalizing a n draws iter buf old d with
  | zero =>
    have e : iter = 8#usize := UScalar.val_eq_imp _ _ (by simpa using hi)
    subst iter
    refine ⟨a, n, 0, ?_, ok, le_rfl, by simp, by simp, ?_⟩
    · unfold TranscriptF5.queries_loop0
      rw [loop]
      simp only [exhausted, bind_ok, afterBlocks]
    · simp [readWordsList, scanList]
  | succ k ih =>
    have live : iter.val < 8 := by omega
    obtain ⟨u, v, w, stop, run, g, post, scan⟩ :=
      words_loop_ordered (H (suffix d 1)) a n draws 0#usize 8 ok (by omega) (by simp)
    obtain ⟨buf', step⟩ := block_body H h s a n draws iter buf old d live u v w stop run
    unfold TranscriptF5.queries_loop0
    rw [loop]
    cases stop with
    | true =>
      have eq : v.val = 21 := post
      refine ⟨u, v, 1, ?_, g, by omega, by omega, fun _ => eq, ?_⟩
      · simp only [step, ↓reduceIte, bind_ok, afterBlocks]
      rw [show 8 * (k + 1) = 8 + 8 * k by omega, outputs, outputs, scan,
        readWordsList_full _ _ _ ((seen_length_of_good g).trans eq)]
    | false =>
      have eq : w.val = draws.val + 8 := post
      have next : (inc iter).val = iter.val + 1 := next_val iter 8#usize live
      obtain ⟨a', n', p, e, g', le, _, full, res⟩ := ih u v w (inc iter) buf' (H (suffix d 1))
        (H (suffix d 2)) (by omega) (by omega) g
      refine ⟨a', n', p + 1, ?_, g', by omega, by omega, fun lt => full (by omega), ?_⟩
      · simp only [step, Bool.false_eq_true, ↓reduceIte, bind_ok, afterBlocks]
        exact e
      rw [show 8 * (k + 1) = 8 + 8 * k by omega, outputs, scan, res]

/-- Ordered twin of `LineScan.line_scan`: any probe agreeing on the issued `p` blocks produces
`scanOrderProbe probe = some L` with `L.map lineIndex = out` in exact first-seen order! -/
theorem line_scan_ordered (H : Bytes → Block) (p : ℕ) (d : Block) (out : List U32)
    (scan : readWordsList 64 (outputs H p d) [] = some out)
    (probe : Fin 8 → Option RO.Digest)
    (record : ∀ j : Fin 8, j.val < p → probe j = some (value (H (suffix (afterBlocks H j.val d) 1)))) :
    ∃ L : List Line₁, scanOrderProbe probe = some L ∧ L.map lineIndex = out := by
  let x := fun j : Fin 8 => probeBlock H p d j.val
  have ok := scanList_map_inj lineIndex 64 (Partial.unpack x) []
  rw [List.map_nil, show (fun i => (Partial.unpack x i).map lineIndex) =
      (fun i : Fin 64 => (outputs H p d)[i.val]?) from
        funext (fun i => (unpack_position H p d i).symm)] at ok
  rw [readWordsList] at scan
  obtain ⟨L, r, e⟩ := Option.map_eq_some_iff.mp (ok.symm.trans scan)
  refine ⟨L, scanList_extend 64 _ _ [] L ?_ r, e⟩
  intro i v h
  let j := (@finProdFinEquiv 8 8).symm i
  have view (z : Fin 8 → Option RO.Digest) : Partial.unpack z i =
      (z j.1).map (fun a => (Exchange.word.symm (digits32 a j.2)).1) := rfl
  rw [view] at h ⊢
  by_cases lt : j.1.val < p
  · rw [record _ lt]
    simpa only [x, probeBlock, lt, ↓reduceIte] using h
  · simp [x, probeBlock, lt] at h

/-- Exact ordered agreement for `TranscriptF5.queries`: whenever `TranscriptF5.queries` succeeds
with `q : Keys`, `scanOrderProbe probe = some L` holds for every probe recording the issued
blocks, and `L[i] = lines i` for every `i : Fin 21` (eliminating `QueryOrderAligned` completely). -/
theorem queries_ordered_exact (H : Bytes → Block) (h : SHA H) (st : State) (data : Slice U8)
    (len : data.val.length < 2 ^ 32) {q : Keys} {st' : State}
    (run : TranscriptF5.queries sha st 34#u8 data = Result.ok (.Ok q, st'))
    (lines : Fin 21 → Line₁) (ids : ∀ j : Fin 21, (at21 q j).val = (Exchange.line (lines j)).val) :
    let d := H (absorbKey st 34#u8 data)
    ∃ last : Fin 8, st' = { st with state := afterBlocks H (last.val + 1) d } ∧
      ∀ probe : Fin 8 → Option RO.Digest,
        (∀ j : Fin 8, j.val < last.val + 1 →
          probe j = some (value (H (suffix (afterBlocks H j.val d) 1)))) →
        ∃ (L : List Line₁) (hlen : L.length = 21), scanOrderProbe probe = some L ∧
          ∀ i : Fin 21, L[i.val]'(by omega) = lines i := by
  intro d
  let a := Array.repeat 21#usize 0#u32
  have ok0 : Good a 0#usize := by simp [Good, seen]
  obtain ⟨u, v, p, eb, g, le, pos, _, rord⟩ :=
    blocks_loop_ordered H h st.hash a 0#usize 0#usize 0#usize
      (Array.repeat 33#usize 0#u8) (Array.repeat 32#usize 0#u8) d 8 (by simp) (by simp) ok0
  cases p with
  | zero => exact (Nat.lt_irrefl 0 (pos (by decide))).elim
  | succ p =>
    have hq_run : TranscriptF5.queries sha st 34#u8 data =
        Result.ok (queryResult u v, { st with state := afterBlocks H (p + 1) d }) := by
      unfold a d at eb
      simp only [TranscriptF5.queries, absorb H h st 34#u8 data len, bind_ok, eb,
        Aeneas.Std.uncurry, QUERIES, queryResult, d]
      split <;> rfl
    rw [hq_run, Result.ok.injEq, Prod.mk.injEq] at run
    have hv : v = 21#usize := by
      by_contra hne
      simp [queryResult, hne] at run
    subst v
    have hu : u = q := by simpa [queryResult] using run.1
    subst u
    refine ⟨⟨p, le⟩, run.2.symm, fun probe hrec => ?_⟩
    have rord' : readWordsList 64 (outputs H (p + 1) d) [] = some (seen q 21#usize) := by
      simpa only [seen, UScalar.ofNatCore_val_eq, List.take_zero] using rord
    obtain ⟨L, hscan, hmap⟩ := line_scan_ordered H (p + 1) d (seen q 21#usize) rord' probe hrec
    have hlen : L.length = 21 := by
      have hm := congrArg List.length hmap
      rw [List.length_map, seen_length_of_good g] at hm
      exact hm
    refine ⟨L, hlen, hscan, fun i => ?_⟩
    have hi : i.val < L.length := by omega
    have hget : (L.map lineIndex)[i.val]'(by rw [List.length_map]; exact hi) =
        (seen q 21#usize)[i.val]'(by rw [seen_length_of_good g]; exact i.isLt) := by
      simp [hmap]
    rw [List.getElem_map] at hget
    have hseen : (seen q 21#usize)[i.val]'(by rw [seen_length_of_good g]; exact i.isLt) = at21 q i := by
      simp [seen, at21]
    rw [hseen] at hget
    apply Exchange.line.injective
    apply Fin.ext
    have hval := congrArg UScalar.val hget
    exact hval.trans (ids i)

end OrderedScan

#print axioms lastPairOrd
#print axioms sampledOrd
#print axioms bindClaimsOrd
#print axioms soundOrd
#print axioms replaceScaled
#print axioms v2_online_byteOracle_scanOrder
#print axioms v2_online_byteOracle_scanOrder_at_2_96
#print axioms v2_online_byteOracle_scanOrder_at_2_127
#print axioms words_loop_ordered
#print axioms blocks_loop_ordered
#print axioms line_scan_ordered
#print axioms queries_ordered_exact
end
end V2.Refine.Rev
