import nkmodel.TablesNK
import nkmodel.Extract
import model.Bridge.Book

/-!
# Split-Key Ordered-Query Book, Byte-Oracle Acceptance, and Witness Extraction (`V2-PIN-8`)

Instantiates the byte-oracle book (`fromHeaderNK`, `readerNK`, `markedBadNK`,
`coveredNK`) and the sound witness extractor (`acceptsNK`, `runExtractNK`,
`ExtractsNK`, `recoverNK`) for the 139-link split-key circuit (`completeAirNK`,
`linksNK`, `copiesNK`, `baseNK`, `SpendNK`).
-/

noncomputable section
namespace V2Model.NK.Book

open Polynomial Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine.Fwd8 V2.Refine.Fwd8.Pin3 V2.SimSound V2.Campaign V2.Cost2
open V2.Funds.UtxoConservation24
open V2Model.B3 V2Model.NK
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

local notation "m" => Record.excluded
local notation "E" => v2EquivF_comp
local notation "D₀" => v2Geometry
local notation "L₀" => v2ScaledLayout
local notation "X₀" => Raw (v2 E)

/-! ## 1. Split-key ordered-query scaled guide and book -/

section OrderedBookNK
variable (D : Geometry M F G)
local notation "S" => Game D m

def scaledActualTruthNK (L : ScaledLayout M F G Bytes) (s : Statement) (C₀ : Codes D)
    (a : Packet D) : Payment.Truth D := fun _ i j _ =>
  let T := scaledMessages D L a
  let v := (Payment.candidates D C₀ T).choose j
  Payment.partialPoly (individualNK s (data D v) (a.w .copy) (a.w .theta) (a.w .equality)
    (a.w .mu) (a.w .eta)) i (prefixAt i (a.w .masked))

def scaledFullNK (L : ScaledLayout M F G Bytes) (s : Statement) (C₀ : Codes D)
    (a : Packet D) : Strategy S :=
  fixedStrategyNK D s C₀ (scaledMessages D L a) Payment.booleanRows
    (scaledActualTruthNK D L s C₀ a)

def scaledGuideNK (L : ScaledLayout M F G Bytes) (s : Statement) (C₀ : Codes D)
    (a : Packet D) : ∀ i, (S i).message
  | .finalRounds => (fun j _ => quadraticsNK D s (scaledMessages D L a) a.w j
      (prefixAt j (a.w .finalRounds)) : Sequence F G 6 1 2)
  | i => play S (scaledFullNK D L s C₀ a) i a.w

theorem scaledTruthChainNK (L : ScaledLayout M F G Bytes) (s : Statement) (C₀ : Codes D)
    (a : Packet D) (v : Tuple F) (h : listed D (scaledMessages D L a) v) :
    ∃ j, Chain (fun i => (scaledActualTruthNK D L s C₀ a (before S .masked a.w) i j
      (prefixAt i (a.w .masked))).val) (a.w .masked)
      (trueTotal D (completeAirNK s D) m a.w Payment.booleanRows v)
      (terminal D (completeAirNK s D) m a.w
        (trueAnswers D (completeAirNK s D) m a.w v)) := by
  let T := scaledMessages D L a
  obtain ⟨j, rfl⟩ := (Payment.candidates D C₀ T).choose_spec v h
  refine ⟨j, ?_⟩
  rw [answersAtNK, ← booleanTotalNK]
  exact Payment.partialChain (individualNK s (data D ((Payment.candidates D C₀ T).choose j))
    (a.w .copy) (a.w .theta) (a.w .equality) (a.w .mu) (a.w .eta)) (a.w .masked)

theorem scaledBlockGuideNK (L : ScaledLayout M F G Bytes) (s : Statement) (C₀ : Codes D)
    {a b : Packet D} (i : Test) (hm : i ≠ .masked) (hf : i ≠ .finalRounds)
    (h : Agrees D a i 0 b) :
    scaledGuideNK D L s C₀ a i = play S (scaledFullNK D L s C₀ b) i b.w := by
  have hx : scaledGuideNK D L s C₀ a i = play S (scaledFullNK D L s C₀ a) i a.w := by
    cases i <;> first | contradiction | rfl
  rw [hx, play, play, Exchange.Strict.Sequential.sameHistory h]
  unfold scaledFullNK
  rw [cutFixedNK D s C₀ _ Payment.booleanRows i hm hf _ (scaledActualTruthNK D L s C₀ b), scaledCutEq D L h]
  exact (cutFixedNK D s C₀ _ Payment.booleanRows i hm hf _ _ _).symm

theorem scaledMaskedGuideNK (L : ScaledLayout M F G Bytes) (s : Statement) (C₀ : Codes D)
    {a b : Packet D} (i : Fin 10) (h : Agrees D a .masked i.val b) :
    (scaledGuideNK D L s C₀ a .masked : Rounds F).sent i 0 = (scaledMessages D L b).semantic i ∧
    ∀ j, (scaledGuideNK D L s C₀ a .masked : Rounds F).truth i j 0 =
      scaledActualTruthNK D L s C₀ b (before S .masked b.w) i j 0 := by
  refine ⟨scaledSemPrefix D i h, ?_⟩
  intro j
  have eq := prefixEq i _ _ (h.masked rfl)
  change scaledActualTruthNK D L s C₀ a (before S .masked a.w) i j 0 = _
  simp (disch := decide) only [scaledActualTruthNK, scaledSameListAt D L C₀ i h, h.past, eq]

def orderedPairTestNK (s : Statement) (T : Messages M F G) (w : Coins D m)
    (ord : Fin 21 → Line₁) : Polys G 1 1 :=
  fun _ => ⟨orderedLastError D (completeAirNK s D) m T w ord, Cube.linear _ _⟩

def orderedQuadraticsNK (s : Statement) (T : Messages M F G) (w : Coins D m)
    (ord : Fin 21 → Line₁) : Sequence F G 6 1 2 := fun i r _ =>
  let u := Cube.steps 5 T.final (orderedLastWeight D (completeAirNK s D) m w ord)
    (D.e ∘ r) i
  ⟨(T.certificate i).val - u.val,
    natDegree_sub_le _ _ |>.trans (max_le (T.certificate i).property u.property)⟩

theorem orderedFinalTestsNK_of_msgs (s : Statement) (T : Messages M F G) (w : Coins D m)
    (ord : Fin 21 → Line₁) (p : Strategy S)
    (h₁ : msg D m w p .residual = orderedResidualTests D T w ord)
    (h₂ : msg D m w p .finalBatch = orderedPairTestNK D s T w ord)
    (h₃ : msg D m w p .finalRounds = orderedQuadraticsNK D s T w ord) :
    OrderedFinalTests D (completeAirNK s D) m T w p ord := by
  refine ⟨fun v i => (Payment.basisDot _ _ _).symm, ?_, ?_, ?_⟩
  · rw [h₁]; exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · rw [h₂]; exact ⟨0, rfl⟩
  · rw [h₃]
    refine ⟨_, Cube.chain 5 T.final
      (orderedLastWeight D (completeAirNK s D) m w ord) (lastPoint D m w),
      fun i => ⟨0, ?_⟩⟩
    apply congrArg (fun u : Short G 2 => (T.certificate i).val - u.val)
    apply Cube.causal
    intro j hj
    simp only [Function.comp_apply, prefixAt, V2.Sound.earlier, dite_eq_left hj, lastPoint]
    rfl

def orderedScaledGuideNK (L : ScaledLayout M F G Bytes) (s : Statement) (C₀ : Codes D)
    (a : Packet D) (ord : Fin 21 → Line₁) : ∀ i, (S i).message
  | .residual => orderedResidualTests D (scaledMessages D L a) a.w ord
  | .finalBatch => orderedPairTestNK D s (scaledMessages D L a) a.w ord
  | .finalRounds => (fun j _ => orderedQuadraticsNK D s (scaledMessages D L a) a.w ord j
      (prefixAt j (a.w .finalRounds)) : Sequence F G 6 1 2)
  | i => scaledGuideNK D L s C₀ a i

theorem orderedPairTestNK_eq_of_agrees (L : ScaledLayout M F G Bytes) (s : Statement)
    {a b : Packet D} (ord : Fin 21 → Line₁) (h : Agrees D a .finalBatch 0 b) :
    orderedPairTestNK D s (scaledMessages D L a) a.w ord =
      orderedPairTestNK D s (scaledMessages D L b) b.w ord := by
  have hT := scaledCutEq D L h
  have hV : (scaledMessages D L a).V = (scaledMessages D L b).V := by
    simp only [scaledMessages, h.folded (by decide)]
  have hsec : (scaledMessages D L a).second = (scaledMessages D L b).second := by
    have h0 := congrArg Messages.second hT
    simpa only [Sequential.cut, show Test.fold₁.ctorIdx ≤ Test.finalBatch.ctorIdx by decide,
      ↓reduceIte] using h0
  have hfin : (scaledMessages D L a).final = (scaledMessages D L b).final := by
    simp only [scaledMessages, h.body .queries 0 (.inl (by decide))]
  have hmask : a.w .masked = b.w .masked := h.past .masked (by decide)
  have hood : a.w .ood = b.w .ood := h.past .ood (by decide)
  have hkap : a.w .kappa = b.w .kappa := h.past .kappa (by decide)
  have hf0 : a.w .fold₀ = b.w .fold₀ := h.past .fold₀ (by decide)
  have hf1 : a.w .fold₁ = b.w .fold₁ := h.past .fold₁ (by decide)
  have hres : a.w .residual = b.w .residual := h.past .residual (by decide)
  have hpts : points D m a.w = points D m b.w := by unfold points; rw [hood]
  have hwts : weights D (completeAirNK s D) m a.w =
      weights D (completeAirNK s D) m b.w := by
    funext r; unfold weights; rw [hmask, hpts, hkap]
  have hfold : IOP.folded D (completeAirNK s D) m a.w =
      IOP.folded D (completeAirNK s D) m b.w := by
    unfold IOP.folded; rw [hwts, hf0, hf1]
  have hrho : rho D m a.w = rho D m b.w := by unfold rho; rw [hres]
  have hq : orderedQuery D (completeAirNK s D) m a.w ord =
      orderedQuery D (completeAirNK s D) m b.w ord := by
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
  change orderedLastError D (completeAirNK s D) m (scaledMessages D L a) a.w ord =
    orderedLastError D (completeAirNK s D) m (scaledMessages D L b) b.w ord
  unfold orderedLastError
  rw [hso, hfin, hfold, hqc, hq]

theorem orderedEndGuideNK (L : ScaledLayout M F G Bytes) (s : Statement) (C₀ : Codes D)
    {a b : Packet D} (ord : Fin 21 → Line₁) (i : Fin 6) (h : Agrees D a .finalRounds i.val b) :
    (orderedScaledGuideNK D L s C₀ a ord .finalRounds : Sequence F G 6 1 2) i 0 =
      orderedQuadraticsNK D s (scaledMessages D L b) b.w ord i (prefixAt i (b.w .finalRounds)) := by
  have eq := prefixEq i _ _ (h.last rfl)
  have hmask : a.w .masked = b.w .masked := h.past .masked (by decide)
  have hood : a.w .ood = b.w .ood := h.past .ood (by decide)
  have hkap : a.w .kappa = b.w .kappa := h.past .kappa (by decide)
  have hf0 : a.w .fold₀ = b.w .fold₀ := h.past .fold₀ (by decide)
  have hf1 : a.w .fold₁ = b.w .fold₁ := h.past .fold₁ (by decide)
  have hres : a.w .residual = b.w .residual := h.past .residual (by decide)
  have hfb : a.w .finalBatch = b.w .finalBatch := h.past .finalBatch (by decide)
  have hpts : points D m a.w = points D m b.w := by unfold points; rw [hood]
  have hwts : weights D (completeAirNK s D) m a.w =
      weights D (completeAirNK s D) m b.w := by
    funext r; unfold weights; rw [hmask, hpts, hkap]
  have hfold : IOP.folded D (completeAirNK s D) m a.w =
      IOP.folded D (completeAirNK s D) m b.w := by
    unfold IOP.folded; rw [hwts, hf0, hf1]
  have hrho : rho D m a.w = rho D m b.w := by unfold rho; rw [hres]
  have hq : orderedQuery D (completeAirNK s D) m a.w ord =
      orderedQuery D (completeAirNK s D) m b.w ord := by
    funext r; unfold orderedQuery; rw [hrho]
  have hlw : orderedLastWeight D (completeAirNK s D) m a.w ord =
      orderedLastWeight D (completeAirNK s D) m b.w ord := by
    unfold orderedLastWeight; rw [hfold, hfb, hq]
  have fy : (scaledMessages D L a).final = (scaledMessages D L b).final :=
    congrArg Exchange.Payload.decode (h.body .queries 0 (.inl (by decide)))
  funext j
  apply Subtype.ext
  unfold orderedScaledGuideNK orderedQuadraticsNK
  dsimp only
  simp only [eq, fy, scaledLastPrefix D i h, hlw]

def orderedScaledAuxNK (e : Fin orderF ≃ F) (L : ScaledLayout M F G Bytes) (s : Statement)
    (C₀ : Codes D) (packing : Packing (v2 e) (Game D m)) :
    Exchange.Auxiliary D (RO.Raw (v2 e)) :=
  fun pre path key =>
    orderedScaledGuideNK D L s C₀
      (Sequential.inspect L.pathsLayout D (grouped (v2 e) S packing) pre path key)
      (pathScanOrder path)

set_option maxHeartbeats 600000 in
theorem orderedScaledRegistrationNK {Q : ℕ} {u : Exchange.User} {e : Fin orderF ≃ F}
    {t : Exchange.Trace} (L : ScaledLayout M F G Bytes) (s : Statement) (C₀ : Codes D)
    (packing : Packing (v2 e) (Game D m))
    (c : Claim D Q) {l : Log Bytes (RO.Raw (v2 e))} (v : Exchange.Lift e u Q t l)
    (hr : Read e D packing t c) (ho : ordered t c.script) :
    let ord := scanTupleOf ((v.calls (c.script .queries 0).pos).2 .queries (0 : Fin 1))
    let p := Exchange.combine D
      (scaledReadPrefix D L (grouped (v2 e) S packing) Exchange.Payload.decode
        (orderedScaledAuxNK D e L s C₀ packing))
      (Strict.calls D c v)
    OrderedTablesNK D s (scaledMessages D L (whole L.pathsLayout D c v))
      c.w p Payment.booleanRows ord := by
  intro ord p
  have hord_at (i : Test) (k : ℕ) (hk : k < arity i) (hlt : Test.queries.ctorIdx < i.ctorIdx) :
      pathScanOrder (Strict.calls D c v i k).path = ord := by
    unfold pathScanOrder
    rw [Sequential.foundEarlier v ho hk .queries 0 (by decide) (.inl hlt)]
    rfl
  have hbase := tablesNK D s C₀ (scaledMessages D L (whole L.pathsLayout D c v))
    Payment.booleanRows (scaledActualTruthNK D L s C₀ (whole L.pathsLayout D c v)) c.w
    (fun v' hv' _ => scaledTruthChainNK D L s C₀ (whole L.pathsLayout D c v) v' hv')
  have hblock (i : Test) (hm : i ≠ .masked) (hf : i ≠ .finalRounds)
      (hres : i ≠ .residual) (hfb : i ≠ .finalBatch) :
      msg D m c.w p i = play S (scaledFullNK D L s C₀ (whole L.pathsLayout D c v)) i c.w := by
    have ha := Sequential.agreement v hr ho (i := i) (k := 0) (by cases i <;> decide) L.pathsLayout
    have hbg := scaledBlockGuideNK D L s C₀ i hm hf ha
    cases i <;> first | contradiction | exact hbg
  have hmasked : msg D m c.w p .masked =
      play S (scaledFullNK D L s C₀ (whole L.pathsLayout D c v)) .masked c.w := by
    have h (i : Fin 10) := scaledMaskedGuideNK D L s C₀ i
      (Sequential.agreement v hr ho (i := .masked) (k := i.val) i.isLt L.pathsLayout)
    refine congrArg₂ Rounds.mk ?_ ?_
    · exact funext fun i => funext fun _ => (h i).1
    · exact funext fun i => funext fun j => funext fun _ => (h i).2 j
  have hfinal : OrderedFinalTests D (completeAirNK s D) m
      (scaledMessages D L (whole L.pathsLayout D c v)) c.w p ord := by
    have hres_eq : msg D m c.w p .residual =
        orderedResidualTests D (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord := by
      change orderedScaledGuideNK D L s C₀
        (Sequential.view L.pathsLayout D packing c v .residual 0)
        (pathScanOrder (Strict.calls D c v .residual 0).path) .residual = _
      rw [hord_at .residual 0 (by decide) (by decide)]
      exact orderedResidualTests_eq_of_agrees D L ord
        (Sequential.agreement v hr ho (i := .residual) (k := 0) (by decide) L.pathsLayout)
    have hfb_eq : msg D m c.w p .finalBatch =
        orderedPairTestNK D s (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord := by
      change orderedScaledGuideNK D L s C₀
        (Sequential.view L.pathsLayout D packing c v .finalBatch 0)
        (pathScanOrder (Strict.calls D c v .finalBatch 0).path) .finalBatch = _
      rw [hord_at .finalBatch 0 (by decide) (by decide)]
      exact orderedPairTestNK_eq_of_agrees D L s ord
        (Sequential.agreement v hr ho (i := .finalBatch) (k := 0) (by decide) L.pathsLayout)
    have hfr_eq : ∀ j : Fin 6,
        (msg D m c.w p .finalRounds : Sequence F G 6 1 2) j (prefixAt j (c.w .finalRounds)) =
          orderedQuadraticsNK D s (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord j
            (prefixAt j (c.w .finalRounds)) := by
      intro j
      change (orderedScaledGuideNK D L s C₀
        (Sequential.view L.pathsLayout D packing c v .finalRounds j.val)
        (pathScanOrder (Strict.calls D c v .finalRounds j.val).path) .finalRounds : Sequence F G 6 1 2) j 0 = _
      rw [hord_at .finalRounds j.val j.isLt (by decide)]
      exact orderedEndGuideNK D L s C₀ ord j
        (Sequential.agreement v hr ho (i := .finalRounds) (k := j.val) j.isLt L.pathsLayout)
    let pAux : Strategy S := fun i _ =>
      match i with
      | .residual => orderedResidualTests D (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord
      | .finalBatch => orderedPairTestNK D s (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord
      | .finalRounds => orderedQuadraticsNK D s (scaledMessages D L (whole L.pathsLayout D c v)) c.w ord
      | j => play S (scaledFullNK D L s C₀ (whole L.pathsLayout D c v)) j c.w
    have hq_base := orderedFinalTestsNK_of_msgs D s (scaledMessages D L (whole L.pathsLayout D c v))
      c.w ord pAux rfl rfl rfl
    obtain ⟨t', ht', hreg'⟩ := hq_base.partialSums
    refine ⟨hq_base.evaluation, ?_, ?_, t', ht', ?_⟩
    · rw [hres_eq]; exact hq_base.residuals
    · rw [hfb_eq]; exact hq_base.pair
    · intro i; rw [hfr_eq i]; exact hreg' i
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

end OrderedBookNK

/-! ## 2. Statement-indexed NK book (`fromHeaderNK`, `readerNK`, `markedBadNK`, `coveredNK`) -/

section HeaderBookNK
variable {Q : ℕ} (u : User) (e : Fin orderF ≃ F) (D : Geometry M F G)
  (packing : Packing (v2 e) (Game D m)) (layout : ScaledLayout M F G Bytes)
local notation "S" => Game D m
local notation "X" => Raw (v2 e)
local notation "sample" => grouped (v2 e) S (inRounds e D packing)

def fromHeaderNK (C₀ : Codes D) : Auxiliary D X :=
  fun pre path key =>
    orderedScaledAuxNK D e layout (statementAt pre path key) C₀ (inRounds e D packing)
      pre path key

local notation "adReaderNK" => fun C₀ =>
  scaledReadPrefix D layout sample Payload.decode (fromHeaderNK e D packing layout C₀)

theorem fromHeaderNK_eq_fixed {t : Exchange.Trace} {l : Log Bytes X}
    {c : Claim D Q} (v : Lift e u Q t l) (C₀ : Codes D)
    {p : Payment.Public} {env : Envelope} {x claims : Bytes} {stops : Stops} {d : RO.Digest}
    (hvalid : Payment.validPublic p)
    (hr : Read e D (inRounds e D packing) t c) (ho : ordered t c.script)
    (hparse : parseProof t c.script x claims stops (publicBytes p env) = some d)
    (i : Test) (k : ℕ) (hk : k < arity i) :
    let a := Strict.calls D c v
    fromHeaderNK e D packing layout C₀ (a i k).pre (a i k).path ((a i k).key i k) =
      orderedScaledAuxNK D e layout (normStmt p.toStatement) C₀ (inRounds e D packing)
        (a i k).pre (a i k).path ((a i k).key i k) := by
  dsimp only [fromHeaderNK]
  have hst : statementAt (Strict.calls D c v i k).pre (Strict.calls D c v i k).path
      ((Strict.calls D c v i k).key i k) = normStmt p.toStatement := by
    unfold statementAt
    rw [located v hr ho hk .copy 0 (by decide) (upto_copy0 i k)]
    dsimp only [Absorption.key, Strict.calls, Strict.call]
    rw [parseProof_copy0_input hparse]
    exact statementOfKey_initial hvalid _ _
  rw [hst]

theorem combine_header_nk {t : Exchange.Trace} {l : Log Bytes X}
    {c : Claim D Q} (v : Lift e u Q t l) (C₀ : Codes D)
    {p : Payment.Public} {env : Envelope} {x claims : Bytes} {stops : Stops} {d : RO.Digest}
    (hvalid : Payment.validPublic p)
    (hr : Read e D (inRounds e D packing) t c) (ho : ordered t c.script)
    (hparse : parseProof t c.script x claims stops (publicBytes p env) = some d) :
    combine D (adReaderNK C₀) (Strict.calls D c v) =
      combine D (scaledReadPrefix D layout sample Payload.decode
        (orderedScaledAuxNK D e layout (normStmt p.toStatement) C₀ (inRounds e D packing)))
        (Strict.calls D c v) := by
  have hsnap (i : Test) (k : ℕ) (hk : k < arity i) :
      (snap D (adReaderNK C₀) (Strict.calls D c v) i k).auxiliary =
      (snap D (scaledReadPrefix D layout sample Payload.decode
        (orderedScaledAuxNK D e layout (normStmt p.toStatement) C₀ (inRounds e D packing)))
        (Strict.calls D c v) i k).auxiliary := by
    simp only [snap, scaledReadPrefix]
    exact fromHeaderNK_eq_fixed u e D packing layout v C₀ hvalid hr ho hparse i k hk
  have ha : ∀ j : Test, 0 < arity j := by intro j; cases j <;> decide
  funext i
  by_cases hm : i = .masked
  · subst hm
    exact funext fun _ => congrArg₂ Rounds.mk
      (funext fun j => funext fun _ =>
        congrArg (fun a => (a .masked : Rounds F).sent j 0) (hsnap .masked j.val j.isLt))
      (funext fun j => funext fun w => funext fun _ =>
        congrArg (fun a => (a .masked : Rounds F).truth j w 0) (hsnap .masked j.val j.isLt))
  · by_cases hf : i = .finalRounds
    · subst hf
      exact funext fun _ => funext fun j => funext fun _ =>
        congrArg (fun a => (a .finalRounds : Sequence F G 6 1 2) j 0)
          (hsnap .finalRounds j.val j.isLt)
    · have hcomb (r : Reader D X) :
          combine D r (Strict.calls D c v) i = fun _ => (snap D r (Strict.calls D c v) i 0).auxiliary i := by
        cases i <;> first | exact (hm rfl).elim | exact (hf rfl).elim | rfl
      rw [hcomb, hcomb]
      exact funext fun _ => congrFun (hsnap i 0 (ha i)) i

end HeaderBookNK

/-! ## 3. Concrete V2-PIN-8 book, acceptance, and witness extraction (`runExtractNK`, `recoverNK`) -/

abbrev packNK := inRounds E D₀ v2Packing_comp
abbrev readerNK := scaledReadPrefix D₀ L₀ (grouped (v2 E) (Game D₀ m) packNK)
  Exchange.Payload.decode (fromHeaderNK E D₀ v2Packing_comp L₀ v2Codes)
abbrev markedBadNK := fault (Game D₀ m) (grouped (v2 E) (Game D₀ m) packNK)
  (Exchange.book D₀ v2Codes readerNK)

/-- Clean byte-oracle trace for the V2-PIN-8 split-key book (`readerNK` / `copiesNK`). -/
def coveredNK (u : User) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  ∃ l, Nonempty (Lift E u Q z l) ∧ Clean markedBadNK l

/-- Ordered-query scaled online acceptance predicate for the 139-link split-key AIR `completeAirNK`. -/
def orderedScaledOnlineAcceptedNK {Q : ℕ} (z : Exchange.Trace) {l : List (Fin Q)}
    (log : Run.Recorded z E l)
    (ok : ∀ i, (Run.Online.readCoins E D₀ v2Packing_comp z log i).isSome)
    (leaves : Leaves Bytes) (p : Payment.Public) (env : Envelope)
    (x claims : Bytes) (stops : Stops) (ord : Fin 21 → Line₁) : Prop :=
  let att := Run.Online.attempt E D₀ v2Packing_comp z log ok leaves
  parseProof z att.script x claims stops (publicBytes p env) ≠ none ∧
  traceScanTuple E z (att.script .queries 0).pos = some ord ∧
  (∃ perm c₁ c₂ wv, Run.Nodes D₀ z att x perm c₁ c₂ wv) ∧
  OrderedAccept D₀ (completeAirNK p.toStatement D₀) m
    (scaledFill L₀ (scaledClaim D₀ L₀ z att).messages att.leaves) att.w ord

/-- Offer acceptance under the split-key 139-link circuit (`completeAirNK`) on trace `z`. -/
def acceptsNK (Q : ℕ) (z : Exchange.Trace) (a : Offer) : Prop :=
  Payment.validate a.pay = some a.pay.toStatement ∧
  ∃ (l : List (Fin Q)) (log : Run.Recorded z E l)
    (ok : ∀ i, (Run.Online.readCoins E D₀ v2Packing_comp z log i).isSome)
    (leaves : Leaves Bytes),
    orderedScaledOnlineAcceptedNK z log ok leaves a.pay a.env a.proof a.claims a.counters a.order

attribute [local irreducible] completeAirNK linksNK in
theorem orderedTablesNK_normStmt (D : Geometry M F G) (s : Statement) (T : Messages M F G)
    (w : Coins D m) (p : Strategy (Game D m)) (bits : Bits ≃ IOP.Row) (ord : Fin 21 → Line₁)
    (h : OrderedTablesNK D (normStmt s) T w p bits ord) :
    OrderedTablesNK D s T w p bits ord := by
  have h1 := h.final; rw [completeAirNK_normStmt] at h1
  have h3 := h.values; rw [completeAirNK_normStmt] at h3
  have h4 := h.kappa; rw [completeAirNK_normStmt] at h4
  have h5 := h.first; rw [completeAirNK_normStmt] at h5
  have h6 := h.second; rw [completeAirNK_normStmt] at h6
  have h7 := h.endpoint; rw [completeAirNK_normStmt] at h7
  have h8 := h.semantic; rw [completeAirNK_normStmt] at h8
  have h9 := h.copy; rw [completeAirNK_normStmt, linksNK_normStmt] at h9
  exact ⟨h1, h.parity, h3, h4, h5, h6, h7, h8, h9⟩

set_option maxHeartbeats 600000 in
/-- Polymorphic version of `runExtractNK` (avoids unfolding `v2Geometry`/`v2ScaledLayout`
and `Online.attempt` during unification). -/
theorem runExtractNK_poly {Q : ℕ} {u : User} (e : Fin orderF ≃ F) (D : Geometry M F G)
    (packing : Packing (v2 e) (Game D m)) (L : ScaledLayout M F G Bytes) (C₀ : Codes D)
    (hpack_q : ∀ g : Fin 1 → Sample, (packing .queries g : Sample) = g 0)
    (hp : Run.Paths L.pathsLayout) (scan : Scan)
    {z : Exchange.Trace} {p : Payment.Public}
    {env : Envelope} {x cl : Bytes} {st : Stops} {ord : Fin 21 → Line₁}
    (clean : ∃ logL, Nonempty (Lift e u Q z logL) ∧
      Clean (fault (Game D m) (grouped (v2 e) (Game D m) (inRounds e D packing))
        (Exchange.book D C₀ (scaledReadPrefix D L (grouped (v2 e) (Game D m) (inRounds e D packing))
          Exchange.Payload.decode (fromHeaderNK e D packing L C₀)))) logL)
    (hv : Payment.validPublic p)
    (att : Attempt D Q)
    (exec : Run.Execution e D (inRounds e D packing) z att)
    (parsed : parseProof z att.script x cl st (publicBytes p env) ≠ none)
    (hscan : traceScanTuple e z (att.script .queries 0).pos = some ord)
    (hnodes : ∃ perm' c₁ c₂ wv, Run.Nodes D z att x perm' c₁ c₂ wv)
    (hacc : OrderedAccept D (completeAirNK p.toStatement D) m
      (scaledFill L (scaledClaim D L z att).messages att.leaves) att.w ord) :
    let c := scaledClaim D L z att
    ∃ a : Witness M,
      IOP.extract D m (scaledFill L c.messages (allLeaves D L.pathsLayout z c))
        att.w scan Payment.perm (baseNK p.toStatement D) = some a ∧
      Valid (baseNK p.toStatement D) a := by
  obtain ⟨logL, ⟨v⟩, ok⟩ := clean
  obtain ⟨perm', c₁, c₂, wv, nodes⟩ := hnodes
  let pack' := inRounds e D packing
  let sample := grouped (v2 e) (Game D m) pack'
  let reader := scaledReadPrefix D L sample Exchange.Payload.decode (fromHeaderNK e D packing L C₀)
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
    (fromHeaderNK e D packing L C₀) logL (Strict.submission D c v p.toStatement)
    (Strict.calls D c v) hwire
  have hrest := Exchange.reconstruct D sample reader (Strict.calls D c v) logL
    (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w C₀ hok_un hdec
  have hreg := orderedTablesNK_normStmt D p.toStatement _ _ _ _ _
    (orderedScaledRegistrationNK D L (normStmt p.toStatement) C₀ pack' c v hr ho)
  have heq := combine_header_nk u e D packing L (c := c) v C₀ hv hr ho hzd
  rw [← heq] at hreg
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
  have hord_eq_c : ord = scanTupleOf ((v.calls (c.script .queries 0).pos).2 .queries (0 : Fin 1)) :=
    hord_eq
  rw [← hord_eq] at hinSet hcover
  rw [← hord_eq_c] at hreg
  have hacc_full : OrderedAccept D (completeAirNK p.toStatement D) m
      (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w ord :=
    orderedScaledReplace D (completeAirNK p.toStatement D) m att.w L c.messages
      (Strict.submission D c v p.toStatement).roots att.leaves ord hinSet hok_un hpaths hacc
  have hout := RO.outside D m sample book logL att.w _ ok hrest
  have hT_eq : scaledCompleted D L (Strict.submission D c v p.toStatement) =
      scaledMessages D L (Strict.Sequential.whole L.pathsLayout D c v) := rfl
  have hsol : ∃ vv, Solution D (completeAirNK p.toStatement D) m
      (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w vv := by
    refine ordered_sound_nk D p.toStatement C₀
      (scaledCompleted D L (Strict.submission D c v p.toStatement))
      Payment.booleanRows hcover
      (Exchange.constant D (scaledCompleted D L (Strict.submission D c v p.toStatement)))
      (Exchange.playback D _ att.w).symm ?_ hacc_full hout
    rw [hT_eq]
    exact hreg
  obtain ⟨vv, hvv⟩ := hsol
  obtain ⟨a, ha, hva, _⟩ := extract_solution D (completeAirNK p.toStatement D) m
    (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w scan
    Payment.perm (baseNK p.toStatement D) C₀ (layoutNK p.toStatement D (completeAirNK p.toStatement D)) hvv
  rw [scaledCompleted, Strict.completeBytes D L.pathsLayout p c v hok_un hpaths] at ha
  exact ⟨a, ha, hva⟩

/-- **Sound extraction for `completeAirNK` on any clean byte trace (`runExtractNK`)**:
from `coveredNK u Q z` and `orderedScaledOnlineAcceptedNK`, applies
`orderedScaledRegistrationNK`, `ordered_sound_nk` (using `copy_linksNK`), and
`extract_solution` (using `layoutNK`) to extract a valid `baseNK` witness `a : Witness M`. -/
theorem runExtractNK {Q : ℕ} {u : User} {z : Exchange.Trace} {p : Payment.Public}
    {env : Envelope} {x cl : Bytes} {st : Stops} {ord : Fin 21 → Line₁}
    (clean : coveredNK u Q z) (hv : Payment.validPublic p)
    {l : List (Fin Q)} (log : Run.Recorded z E l)
    (okS : ∀ i, (Run.Online.readCoins E D₀ v2Packing_comp z log i).isSome) (leaves : Leaves Bytes)
    (acc : orderedScaledOnlineAcceptedNK z log okS leaves p env x cl st ord) :
    let att := Run.Online.attempt E D₀ v2Packing_comp z log okS leaves
    let c := scaledClaim D₀ L₀ z att
    ∃ a : Witness M,
      IOP.extract D₀ m (scaledFill L₀ c.messages (allLeaves D₀ v2ScaledLayout.pathsLayout z c))
        att.w v2Scan Payment.perm (baseNK p.toStatement D₀) = some a ∧
      Valid (baseNK p.toStatement D₀) a :=
  runExtractNK_poly E D₀ v2Packing_comp L₀ v2Codes
    (fun _ => rfl) v2ScaledLayout_paths v2Scan
    clean hv
    (Run.Online.attempt E D₀ v2Packing_comp z log okS leaves)
    (Run.Online.execution E D₀ v2Packing_comp z log okS leaves)
    acc.1 acc.2.1 acc.2.2.1 acc.2.2.2

/-- **NK extraction predicate (`ExtractsNK`)**: on an accepted split-key offer `a` over
trace `z`, there exists a valid 139-link witness `w : Witness M` satisfying
`Valid (baseNK a.pay.toStatement v2Geometry) w` and an explicit split-key spend witness
`sw : SpendWitnessNK` (extracted via `spendOfAirNK` / `readRowsNK`) satisfying
`SpendNK (publicPaymentOfValidated a.pay _ hVal) sw`. -/
def ExtractsNK (pay : Payment.Public) (env : Envelope) (Q : ℕ)
    (z : Exchange.Trace) (x : Bytes) (w : Witness M) : Prop :=
  ∃ claims order stops,
    let a : Offer := ⟨pay, env, x, claims, order, stops⟩
    acceptsNK Q z a ∧
    ∃ hVal : Payment.validate pay = some pay.toStatement,
      Valid (baseNK pay.toStatement D₀) w ∧
      SpendNK (publicPaymentOfValidated pay pay.toStatement hVal) (readRowsNK pay.toStatement w)

/-- **End-to-end NK witness recovery (`recoverNK`)**: on any clean byte trace
`coveredNK u Q z`, every accepted split-key proof yields an extracted `Witness M`
and valid `SpendWitnessNK` satisfying `SpendNK` via `runExtractNK` and `spendOfAirNK`. -/
theorem recoverNK {Q : ℕ} {u : User} {z : Exchange.Trace}
    {pay : Payment.Public} {env : Envelope} {x claims : Bytes}
    {order : Fin 21 → Line₁} {stops : Stops}
    (clean : coveredNK u Q z)
    (acc : acceptsNK Q z ⟨pay, env, x, claims, order, stops⟩) :
    ∃ w : Witness M, ExtractsNK pay env Q z x w := by
  obtain ⟨hVal, l, log, okS, leaves, hAcc⟩ := acc
  have hv : Payment.validPublic pay := ((Payment.validated _ _).mp hVal).1
  obtain ⟨a, _, hva⟩ := runExtractNK clean hv log okS leaves hAcc
  have hSpend := (readRowsNK_valid D₀ pay pay.toStatement a hVal hva).1
  exact ⟨a, claims, order, stops, ⟨hVal, l, log, okS, leaves, hAcc⟩, hVal, hva, hSpend⟩

#print axioms orderedScaledRegistrationNK
#print axioms combine_header_nk
#print axioms runExtractNK
#print axioms recoverNK
end V2Model.NK.Book
