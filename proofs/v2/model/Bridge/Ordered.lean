import model.Bridge.Tables
import fwd8.OrderedScaled

open Finset Polynomial
open scoped Classical V2.Sound.Concrete
noncomputable section

namespace V2.Refine.Fwd8.Pin3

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
section OrderedIOP
variable {B E K : Type} [Field B] [Field E] [Field K]
variable (D : Geometry B E K) (A : Air E K) (m' : Finset E) [Nonempty (Outside m')]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m')
structure OrderedTables (p : Strategy (Game D m')) (bits : Bits ≃ IOP.Row)
    (layout : (Fin 27 → IOP.Row → E) → Links3 E) (ord : Fin 21 → Line₁) : Prop where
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
  copy : CopyTests3 D A m' T w p layout

attribute [local irreducible] modelFailure rowEvent
attribute [-instance] Fintype.decidablePiFintype in
theorem ordered_sound {p : Strategy (Game D m')} {bits : Bits ≃ IOP.Row}
    {layout : (Fin 27 → IOP.Row → E) → Links3 E} {ord : Fin 21 → Line₁}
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
  have hcopy : CopyTests3 D A m' (IOP.run D m' prover w) w (register D m' C prover p) layout := by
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
    copy_links3 D A m' (IOP.run D m' prover w) w (register D m' C prover p) hcopy safe hv hc rows⟩

end OrderedIOP

section OrderedBook
variable (D : Geometry M F G)
local notation "S" => Game D m

section
variable {D}
theorem cutFixed3 (s : Payment.Statement) (C₀ : Codes D) (z : Messages M F G) (i : Test) (hm : i ≠ .masked) (hf : i ≠ .finalRounds)
    (f g : Payment.Truth D) (q : History S i) :
    Payment.Pin3.fixedStrategy D s C₀ z Payment.booleanRows f i q =
      Payment.Pin3.fixedStrategy D s C₀ (cut i z) Payment.booleanRows g i q := by
  cases i <;> first | contradiction | rfl

end
def scaledActualTruth (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    (a : Packet D) : Payment.Truth D := fun _ i j _ =>
  let T := scaledMessages D L a
  let v := (Payment.candidates D C₀ T).choose j
  Payment.partialPoly (Payment.Pin3.individual s (data D v) (a.w .copy) (a.w .theta) (a.w .equality)
    (a.w .mu) (a.w .eta)) i (prefixAt i (a.w .masked))

def scaledFull (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    (a : Packet D) : Strategy S :=
  Payment.Pin3.fixedStrategy D s C₀ (scaledMessages D L a) Payment.booleanRows
    (scaledActualTruth D L s C₀ a)

def scaledGuide (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    (a : Packet D) : ∀ i, (S i).message
  | .finalRounds => (fun j _ => Payment.Pin3.quadratics D s (scaledMessages D L a) a.w j
      (prefixAt j (a.w .finalRounds)) : Sequence F G 6 1 2)
  | i => play S (scaledFull D L s C₀ a) i a.w

theorem scaledTruthChain (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    (a : Packet D) (v : Tuple F) (h : listed D (scaledMessages D L a) v) :
    ∃ j, Chain (fun i => (scaledActualTruth D L s C₀ a (before S .masked a.w) i j
      (prefixAt i (a.w .masked))).val) (a.w .masked)
      (trueTotal D (Payment.Pin3.completeAir s D) m a.w Payment.booleanRows v)
      (terminal D (Payment.Pin3.completeAir s D) m a.w
        (trueAnswers D (Payment.Pin3.completeAir s D) m a.w v)) := by
  let T := scaledMessages D L a
  obtain ⟨j, rfl⟩ := (Payment.candidates D C₀ T).choose_spec v h
  refine ⟨j, ?_⟩
  rw [Payment.Pin3.answersAt, ← Payment.Pin3.booleanTotal]
  exact Payment.partialChain (Payment.Pin3.individual s (data D ((Payment.candidates D C₀ T).choose j))
    (a.w .copy) (a.w .theta) (a.w .equality) (a.w .mu) (a.w .eta)) (a.w .masked)

theorem scaledBlockGuide (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    {a b : Packet D} (i : Test) (hm : i ≠ .masked) (hf : i ≠ .finalRounds)
    (h : Agrees D a i 0 b) :
    scaledGuide D L s C₀ a i = play S (scaledFull D L s C₀ b) i b.w := by
  have hx : scaledGuide D L s C₀ a i = play S (scaledFull D L s C₀ a) i a.w := by
    cases i <;> first | contradiction | rfl
  rw [hx, play, play, Exchange.Strict.Sequential.sameHistory h]
  unfold scaledFull
  rw [cutFixed3 s C₀ _ i hm hf _ (scaledActualTruth D L s C₀ b), scaledCutEq D L h]
  exact (cutFixed3 s C₀ _ i hm hf _ _ _).symm

theorem scaledMaskedGuide (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    {a b : Packet D} (i : Fin 10) (h : Agrees D a .masked i.val b) :
    (scaledGuide D L s C₀ a .masked : Rounds F).sent i 0 = (scaledMessages D L b).semantic i ∧
    ∀ j, (scaledGuide D L s C₀ a .masked : Rounds F).truth i j 0 =
      scaledActualTruth D L s C₀ b (before S .masked b.w) i j 0 := by
  refine ⟨scaledSemPrefix D i h, ?_⟩
  intro j
  have eq := prefixEq i _ _ (h.masked rfl)
  change scaledActualTruth D L s C₀ a (before S .masked a.w) i j 0 = _
  simp (disch := decide) only [scaledActualTruth, scaledSameListAt D L C₀ i h, h.past, eq]

def orderedPairTest (s : Payment.Statement) (T : Messages M F G) (w : Coins D m)
    (ord : Fin 21 → Line₁) : Polys G 1 1 :=
  fun _ => ⟨orderedLastError D (Payment.Pin3.completeAir s D) m T w ord, Cube.linear _ _⟩

def orderedQuadratics (s : Payment.Statement) (T : Messages M F G) (w : Coins D m)
    (ord : Fin 21 → Line₁) : Sequence F G 6 1 2 := fun i r _ =>
  let u := Cube.steps 5 T.final (orderedLastWeight D (Payment.Pin3.completeAir s D) m w ord)
    (D.e ∘ r) i
  ⟨(T.certificate i).val - u.val,
    natDegree_sub_le _ _ |>.trans (max_le (T.certificate i).property u.property)⟩

theorem orderedFinalTests_of_msgs (s : Payment.Statement) (T : Messages M F G) (w : Coins D m)
    (ord : Fin 21 → Line₁) (p : Strategy S)
    (h₁ : msg D m w p .residual = orderedResidualTests D T w ord)
    (h₂ : msg D m w p .finalBatch = orderedPairTest D s T w ord)
    (h₃ : msg D m w p .finalRounds = orderedQuadratics D s T w ord) :
    OrderedFinalTests D (Payment.Pin3.completeAir s D) m T w p ord := by
  refine ⟨fun v i => (Payment.basisDot _ _ _).symm, ?_, ?_, ?_⟩
  · rw [h₁]; exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · rw [h₂]; exact ⟨0, rfl⟩
  · rw [h₃]
    refine ⟨_, Cube.chain 5 T.final
      (orderedLastWeight D (Payment.Pin3.completeAir s D) m w ord) (lastPoint D m w),
      fun i => ⟨0, ?_⟩⟩
    apply congrArg (fun u : Short G 2 => (T.certificate i).val - u.val)
    apply Cube.causal
    intro j hj
    simp only [Function.comp_apply, prefixAt, Sound.earlier, dite_eq_left hj, lastPoint]
    rfl

/-- Ordered-query guide replacing `scaledGuide` only at `.residual`, `.finalBatch`, `.finalRounds`. -/
def orderedScaledGuide3 (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    (a : Packet D) (ord : Fin 21 → Line₁) : ∀ i, (S i).message
  | .residual => orderedResidualTests D (scaledMessages D L a) a.w ord
  | .finalBatch => orderedPairTest D s (scaledMessages D L a) a.w ord
  | .finalRounds => (fun j _ => orderedQuadratics D s (scaledMessages D L a) a.w ord j
      (prefixAt j (a.w .finalRounds)) : Sequence F G 6 1 2)
  | i => scaledGuide D L s C₀ a i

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
  have hwts : weights D (Payment.Pin3.completeAir s D) m a.w =
      weights D (Payment.Pin3.completeAir s D) m b.w := by
    funext r; unfold weights; rw [hmask, hpts, hkap]
  have hfold : IOP.folded D (Payment.Pin3.completeAir s D) m a.w =
      IOP.folded D (Payment.Pin3.completeAir s D) m b.w := by
    unfold IOP.folded; rw [hwts, hf0, hf1]
  have hrho : rho D m a.w = rho D m b.w := by unfold rho; rw [hres]
  have hq : orderedQuery D (Payment.Pin3.completeAir s D) m a.w ord =
      orderedQuery D (Payment.Pin3.completeAir s D) m b.w ord := by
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
  change orderedLastError D (Payment.Pin3.completeAir s D) m (scaledMessages D L a) a.w ord =
    orderedLastError D (Payment.Pin3.completeAir s D) m (scaledMessages D L b) b.w ord
  unfold orderedLastError
  rw [hso, hfin, hfold, hqc, hq]

theorem orderedEndGuide (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    {a b : Packet D} (ord : Fin 21 → Line₁) (i : Fin 6) (h : Agrees D a .finalRounds i.val b) :
    (orderedScaledGuide3 D L s C₀ a ord .finalRounds : Sequence F G 6 1 2) i 0 =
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
  have hwts : weights D (Payment.Pin3.completeAir s D) m a.w =
      weights D (Payment.Pin3.completeAir s D) m b.w := by
    funext r; unfold weights; rw [hmask, hpts, hkap]
  have hfold : IOP.folded D (Payment.Pin3.completeAir s D) m a.w =
      IOP.folded D (Payment.Pin3.completeAir s D) m b.w := by
    unfold IOP.folded; rw [hwts, hf0, hf1]
  have hrho : rho D m a.w = rho D m b.w := by unfold rho; rw [hres]
  have hq : orderedQuery D (Payment.Pin3.completeAir s D) m a.w ord =
      orderedQuery D (Payment.Pin3.completeAir s D) m b.w ord := by
    funext r; unfold orderedQuery; rw [hrho]
  have hlw : orderedLastWeight D (Payment.Pin3.completeAir s D) m a.w ord =
      orderedLastWeight D (Payment.Pin3.completeAir s D) m b.w ord := by
    unfold orderedLastWeight; rw [hfold, hfb, hq]
  have fy : (scaledMessages D L a).final = (scaledMessages D L b).final :=
    congrArg Exchange.Payload.decode (h.body .queries 0 (.inl (by decide)))
  funext j
  apply Subtype.ext
  unfold orderedScaledGuide3 orderedQuadratics
  dsimp only
  simp only [eq, fy, scaledLastPrefix D i h, hlw]

/-- Auxiliary strategy function for the ordered-query scaled book: reads `ord` directly from the
earlier `.queries` cell in `path` via `pathScanOrder`. -/
def orderedScaledAux (e : Fin orderF ≃ F) (L : ScaledLayout M F G Bytes) (s : Payment.Statement)
    (C₀ : Codes D) (packing : Packing (v2 e) (Game D m)) :
    Exchange.Auxiliary D (RO.Raw (v2 e)) :=
  fun pre path key =>
    orderedScaledGuide3 D L s C₀
      (Sequential.inspect L.pathsLayout D (grouped (v2 e) S packing) pre path key)
      (pathScanOrder path)

/-- Combined ordered-query strategy whose `.residual`, `.finalBatch`, `.finalRounds` entries use
the scan-ordered 21-tuple `ord` extracted from the `.queries` draw in `v`. -/
theorem orderedScaledRegistration {Q : ℕ} {u : Exchange.User} {e : Fin orderF ≃ F}
    {t : Exchange.Trace} (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    (packing : Packing (v2 e) (Game D m))
    (c : Claim D Q) {l : Log Bytes (RO.Raw (v2 e))} (v : Exchange.Lift e u Q t l)
    (hr : Read e D packing t c) (ho : ordered t c.script) :
    let ord := scanTupleOf ((v.calls (c.script .queries 0).pos).2 .queries (0 : Fin 1))
    let p := Exchange.combine D
      (scaledReadPrefix D L (grouped (v2 e) S packing) Exchange.Payload.decode
        (orderedScaledAux D e L s C₀ packing))
      (Strict.calls D c v)
    OrderedTables D (Payment.Pin3.completeAir s D) m (scaledMessages D L (whole L.pathsLayout D c v))
      c.w p Payment.booleanRows (Payment.Pin3.links s) ord := by
  intro ord p
  have hord_at (i : Test) (k : ℕ) (hk : k < arity i) (hlt : Test.queries.ctorIdx < i.ctorIdx) :
      pathScanOrder (Strict.calls D c v i k).path = ord := by
    unfold pathScanOrder
    rw [Sequential.foundEarlier v ho hk .queries 0 (by decide) (.inl hlt)]
    rfl
  have hbase := Payment.Pin3.tables D s C₀ (scaledMessages D L (whole L.pathsLayout D c v))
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
  have hfinal : OrderedFinalTests D (Payment.Pin3.completeAir s D) m
      (scaledMessages D L (whole L.pathsLayout D c v)) c.w p ord := by
    have hres_eq : msg D m c.w p .residual =
        orderedResidualTests D (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord := by
      change orderedScaledGuide3 D L s C₀
        (Sequential.view L.pathsLayout D packing c v .residual 0)
        (pathScanOrder (Strict.calls D c v .residual 0).path) .residual = _
      rw [hord_at .residual 0 (by decide) (by decide)]
      exact orderedResidualTests_eq_of_agrees D L ord
        (Sequential.agreement v hr ho (i := .residual) (k := 0) (by decide) L.pathsLayout)
    have hfb_eq : msg D m c.w p .finalBatch =
        orderedPairTest D s (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord := by
      change orderedScaledGuide3 D L s C₀
        (Sequential.view L.pathsLayout D packing c v .finalBatch 0)
        (pathScanOrder (Strict.calls D c v .finalBatch 0).path) .finalBatch = _
      rw [hord_at .finalBatch 0 (by decide) (by decide)]
      exact orderedPairTest_eq_of_agrees D L s ord
        (Sequential.agreement v hr ho (i := .finalBatch) (k := 0) (by decide) L.pathsLayout)
    have hfr_eq : ∀ j : Fin 6,
        (msg D m c.w p .finalRounds : Sequence F G 6 1 2) j (prefixAt j (c.w .finalRounds)) =
          orderedQuadratics D s (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord j
            (prefixAt j (c.w .finalRounds)) := by
      intro j
      change (orderedScaledGuide3 D L s C₀
        (Sequential.view L.pathsLayout D packing c v .finalRounds j.val)
        (pathScanOrder (Strict.calls D c v .finalRounds j.val).path) .finalRounds : Sequence F G 6 1 2) j 0 = _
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
  OrderedAccept D (Payment.Pin3.completeAir p.toStatement D) m (scaledFill L c.messages leaves) r.w ord

#print axioms ordered_sound
#print axioms orderedScaledRegistration
end OrderedBook
end V2.Refine.Fwd8.Pin3
