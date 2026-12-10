import ComposeArithmetic22P
import CausalTreeAttach11
/- Pass 36 pivot port of lean/ComposeArithmetic23.lean (sha256 6c59bb99ec09c964): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Per-proof two-chart decoder and arithmetic instance for the salt-free
21 program. Physical sampling order is public and distinct from the S2
coefficient chart. Part1 and the early/claims arithmetic receipt equations are
closed in this model. The complete publication decoder equation (especially
rows27--31 and all22 joined openings) remains open. Parameter/source/field
attachments below are not a whole-client refinement or a privacy conclusion.
No client source or emitted Lean is edited. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeArithmetic23P
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot CausalWitness20P PrivacyGame T1AssemblyPivot
open LinkModel LinkModelPivot SpecAttemptPivot ComposeArithmetic18P ComposeArithmetic22P
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option linter.unusedSectionVars false
local infix:25 " ≃ₑ " => _root_.Equiv

section Layout
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22)
  (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)

/-- Public placement data. Neither order field identifies the physical chart
with c.order. The dependent draw remains in its lane's physical scan. -/
structure TraceLayoutObligation23 where
  phys : Fin 1024 ≃ₑ TraceRows
  dependent : TraceDependentCells pivot c elig dep
  position : TraceDraw18 elig dep ≃ₑ Fin 3773
  columnMajor : ∀ x y : TraceDraw18 elig dep,
    x.1.val < y.1.val → (position x).val < (position y).val
  withinLane : ∀ x y : TraceDraw18 elig dep, x.1 = y.1 →
    (phys.symm x.2.val).val < (phys.symm y.2.val).val →
    (position x).val < (position y).val
  paddingOrder : Fin 809 ≃ₑ PaddingRows18 pivot c
  paddingIncreasing : ∀ i j : Fin 809, i.val < j.val →
    (phys.symm (paddingOrder i).val).val < (phys.symm (paddingOrder j).val).val


variable (base : Subfield F) (layout : TraceLayoutObligation23 pivot c elig dep)

def tracePartition23 : TraceFree18 elig ⊕ Fin 16 ≃ₑ TraceDraw18 elig dep where
  toFun x := match x with
    | .inl ⟨l,r⟩ => ⟨l, ⟨r.val, Or.inl r.property⟩⟩
    | .inr l => ⟨l, ⟨dep l, Or.inr rfl⟩⟩
  invFun x := if h : x.2.val ∈ elig x.1 then .inl ⟨x.1, ⟨x.2.val,h⟩⟩ else .inr x.1
  left_inv x := by
    rcases x with ⟨l,r⟩ | l
    · simp [r.property]
    · simp [(layout.dependent l).2]
  right_inv x := by
    rcases x with ⟨l,r,hr⟩
    dsimp
    split_ifs with h
    · rfl
    · have he : r = dep l := hr.resolve_left h
      subst r
      rfl

include layout in
/-- The supplied public layout entails the audited free-cell counts;
these are not computed by enumerating the Boolean cube. -/
theorem layout_counts23 : (∑ l, (elig l).card) = 3757 ∧
    (PaddingRows18 pivot c).card = 809 := by
  have ht := Fintype.card_congr
    ((tracePartition23 pivot c elig dep layout).trans layout.position)
  have hp := Fintype.card_congr layout.paddingOrder
  simp only [Fintype.card_sum, TraceFree18, Fintype.card_sigma,
    Fintype.card_coe, Fintype.card_fin] at ht
  simp only [Fintype.card_fin, Fintype.card_coe] at hp
  exact ⟨by omega, hp.symm⟩

/-- Re-index trace draws, then separate exactly one discarded draw per lane. -/
def traceEquiv23 {X : Type} : (Fin 3773 → X) ≃ₑ
    (∀ l, elig l → X) × (Fin 16 → X) :=
  (SerialSampler.splitCoordinates ((tracePartition23 pivot c elig dep layout).trans layout.position)).trans
    (Equiv.prodCongr
      { toFun := fun f l r => f ⟨l,r⟩
        invFun := fun f x => f x.1 x.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (Equiv.refl _))

/-- Ten column-major full base columns, including all dependent source rows. -/
def mEquiv23 : (Fin 10240 → base) ≃ₑ (Fin 10 → TraceRows → base) :=
  (SerialSampler.groupTape 10 1024).trans
    (Equiv.piCongrRight (fun _ => SerialSampler.reindex layout.phys))

/-- Audited decoder as a BIJECTION before the sixteen dependent trace draws
are discarded. G uses mask[14013,18109); D uses its own stream, never mask.
Padding is lane 26 on the 809 non-dependent inactive rows. -/
def sourceEquiv23 (words : CanonicalWords18 base) (tower : TowerBasis base) :
    RawWords18 ≃ₑ ConcreteSources.A base 10 ×
      (BIndependent pivot c base elig × (Fin 16 → base)) :=
  (Equiv.prodCongr
    (Equiv.piCongrRight (fun _ => words.decode))
    (Equiv.piCongrRight (fun _ => words.decode))).trans
  ((Equiv.prodCongr
    ((blocks18).trans
      (Equiv.prodCongr (traceEquiv23 pivot c elig dep layout)
        (Equiv.prodCongr (mEquiv23 pivot c elig dep base layout)
          (Equiv.prodCongr (quarticEquiv18 base 1024 layout.phys tower)
            (quarticEquiv18 base 809 layout.paddingOrder tower)))))
    (quarticEquiv18 base 1024 layout.phys tower)).trans arrange18)

/-- M is written in physical row order. Coefficients use c.order separately. -/
theorem a_m23 (words : CanonicalWords18 base) (tower : TowerBasis base)
    (raw : RawWords18) (j : Fin 10) (r : TraceRows) :
    (sourceEquiv23 pivot c elig dep base layout words tower raw).1.1 j r =
      (maskBlocks18 base words raw).2.1 (finProdFinEquiv (j,layout.phys.symm r)) := rfl

theorem a_g23 (words : CanonicalWords18 base) (tower : TowerBasis base)
    (raw : RawWords18) (r : TraceRows) (k : Fin 4) :
    tower.coords ((sourceEquiv23 pivot c elig dep base layout words tower raw).1.2.1 r) k =
      (maskBlocks18 base words raw).2.2.1 (finProdFinEquiv (layout.phys.symm r,k)) := by
  exact congrFun (tower.coords.apply_symm_apply _) k

theorem a_d23 (words : CanonicalWords18 base) (tower : TowerBasis base)
    (raw : RawWords18) (r : TraceRows) (k : Fin 4) :
    tower.coords ((sourceEquiv23 pivot c elig dep base layout words tower raw).1.2.2 r) k =
      words.decode (raw.2 (finProdFinEquiv (layout.phys.symm r,k))) := by
  exact congrFun (tower.coords.apply_symm_apply _) k

/-- The kept trace cell reads its stipulated draw, not its lane dependent. -/
theorem b_trace23 (words : CanonicalWords18 base) (tower : TowerBasis base)
    (raw : RawWords18) (l : Fin 16) (r : elig l) :
    (sourceEquiv23 pivot c elig dep base layout words tower raw).2.1.1 l r =
      (maskBlocks18 base words raw).1
        (layout.position ⟨l,⟨r.val,Or.inl r.property⟩⟩) := rfl

theorem b_padding23 (words : CanonicalWords18 base) (tower : TowerBasis base)
    (raw : RawWords18) (r : PaddingRows18 pivot c) (k : Fin 4) :
    tower.coords ((sourceEquiv23 pivot c elig dep base layout words tower raw).2.1.2 r) k =
      (maskBlocks18 base words raw).2.2.2
        (finProdFinEquiv (layout.paddingOrder.symm r,k)) := by
  exact congrFun (tower.coords.apply_symm_apply _) k

/-- These are the sixteen accepted draws later forgotten, one for each lane. -/
theorem discarded_trace23 (words : CanonicalWords18 base) (tower : TowerBasis base)
    (raw : RawWords18) (l : Fin 16) :
    (sourceEquiv23 pivot c elig dep base layout words tower raw).2.2 l =
      (maskBlocks18 base words raw).1 (layout.position ⟨l,⟨dep l,Or.inr rfl⟩⟩) := rfl

/-- The sixteen-draw projection is performed after full two-stream success. -/
def jointEquiv23 (words : CanonicalWords18 base) (tower : TowerBasis base) :
    RawWords18 ≃ₑ (ConcreteSources.A base 10 × BIndependent pivot c base elig) ×
      (Fin 16 → base) :=
  (sourceEquiv23 pivot c elig dep base layout words tower).trans (Equiv.prodAssoc _ _ _).symm

/-- Reorder source factors only, for the b marginal. -/
def bEquiv23 (words : CanonicalWords18 base) (tower : TowerBasis base) :
    RawWords18 ≃ₑ BIndependent pivot c base elig × (ConcreteSources.A base 10 × (Fin 16 → base)) :=
  (sourceEquiv23 pivot c elig dep base layout words tower).trans
    { toFun := fun x => (x.2.1,(x.1,x.2.2))
      invFun := fun x => (x.2.1,(x.1,x.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
end Layout

section Received
open ComposeArithmetic17P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22) (base : Subfield F)
  (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)
  (layout : TraceLayoutObligation23 pivot c elig dep)
  (words : CanonicalWords18 base) (tower : TowerBasis base)
  (maskSeed dSeed : State) (nMask nD : Nat)

/-- Received streams to A itself: no M/G/D coordinate is overwritten here. -/
def aOf23 : ReceivedTape18 nMask nD → Option (ConcreteSources.A base 10) :=
  SerialSampler.forget (receivedPair18 maskSeed dSeed nMask nD)
    (sourceEquiv23 pivot c elig dep base layout words tower)

def bOf23 : ReceivedTape18 nMask nD → Option (BIndependent pivot c base elig) :=
  SerialSampler.forget (receivedPair18 maskSeed dSeed nMask nD)
    (bEquiv23 pivot c elig dep base layout words tower)

/-- Joint decode forgets EXACTLY the sixteen successful dependent trace draws. -/
def jointOf23 : ReceivedTape18 nMask nD →
    Option (ConcreteSources.A base 10 × BIndependent pivot c base elig) :=
  SerialSampler.forget (receivedPair18 maskSeed dSeed nMask nD)
    (jointEquiv23 pivot c elig dep base layout words tower)

variable [Fintype F]
  (hm : 21345*16 ≤ 8*nMask) (hd : 4096*16 ≤ 8*nD)
  (bm : nMask ≤ 2^64) (bd : nD ≤ 2^64)

include hm hd bm bd in
/-- Before discarding, the complete source-coordinate decoder preserves
all fibres, including both tower-coordinate and row re-indexing transports. -/
theorem sourceBalanced23
    (x y : ConcreteSources.A base 10 × (BIndependent pivot c base elig × (Fin 16 → base))) :
    Nat.card {t // (receivedPair18 maskSeed dSeed nMask nD t).map
      (sourceEquiv23 pivot c elig dep base layout words tower) = some x} =
    Nat.card {t // (receivedPair18 maskSeed dSeed nMask nD t).map
      (sourceEquiv23 pivot c elig dep base layout words tower) = some y} :=
  map_balanced18 _ _ (receivedPair_balanced18 maskSeed dSeed nMask nD hm hd bm bd) x y

/-- Explicit discarded-fibre sum: all sixteen draws must already have succeeded. -/
theorem joint_fibre23 (z : ConcreteSources.A base 10 × BIndependent pivot c base elig) :
    Nat.card {t // jointOf23 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = some z} =
      ∑ d : Fin 16 → base, Nat.card {t // receivedPair18 maskSeed dSeed nMask nD t =
        some ((jointEquiv23 pivot c elig dep base layout words tower).symm (z,d))} :=
  SerialSampler.forget_fibre_card _ _ z

include hm hd bm bd in
theorem jointBalanced23 (x y : ConcreteSources.A base 10 × BIndependent pivot c base elig) :
    Nat.card {t // jointOf23 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = some x} =
      Nat.card {t // jointOf23 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = some y} :=
  SerialSampler.forget_balanced _ _
    (receivedPair_balanced18 maskSeed dSeed nMask nD hm hd bm bd) x y

include hm hd bm bd in
theorem aBalanced23 (x y : ConcreteSources.A base 10) :
    Nat.card {t // aOf23 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = some x} =
      Nat.card {t // aOf23 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = some y} :=
  SerialSampler.forget_balanced _ _
    (receivedPair_balanced18 maskSeed dSeed nMask nD hm hd bm bd) x y

include hm hd bm bd in
theorem bBalanced23 (x y : BIndependent pivot c base elig) :
    Nat.card {t // bOf23 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = some x} =
      Nat.card {t // bOf23 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = some y} :=
  SerialSampler.forget_balanced _ _
    (receivedPair_balanced18 maskSeed dSeed nMask nD hm hd bm bd) x y
include hm hd bm bd in
/-- No projection can rescue an exhausted stream or introduce a new failure.
This concerns the combined material success event, not an execution of D on
mask failure. material_rejections17 retains that short-circuit distinction. -/
theorem joint_none23 (t : ReceivedTape18 nMask nD) :
    jointOf23 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = none ↔
      receivedOut17 false maskSeed 21345 nMask t.1 = none ∨
      receivedOut17 true dSeed 4096 nD t.2 = none := by
  unfold jointOf23 SerialSampler.forget
  rw [Option.map_eq_none_iff, receivedPair_eq18 maskSeed dSeed nMask nD hm hd bm bd]
  exact (protocol_received_exhaustion17 maskSeed dSeed nMask nD t.1 t.2 hm hd bm bd).symm

/-- These are marginals of ONE decoded pair on the received tape; this is
not a factorisation into independent a/b input tapes. -/
theorem joint_marginals23 (t : ReceivedTape18 nMask nD) :
    (jointOf23 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t).map Prod.fst =
      aOf23 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t ∧
    (jointOf23 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t).map Prod.snd =
      bOf23 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t := by
  cases h : receivedPair18 maskSeed dSeed nMask nD t <;>
    simp [jointOf23, aOf23, bOf23, SerialSampler.forget, h,
      jointEquiv23, bEquiv23]
end Received

section ReceivedLaw
open ComposeArithmetic18P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
variable {F E Ch C TC TR O : Type} [Field F] [Field E]
  [Fintype F] [Fintype E] [Fintype C] [Fintype TC] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty TR]
  (g : Public F E Ch 10 64 22) (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base)
  (maskSeed dSeed : State) (nMask nD : Nat)
  (hm : 21345*16 ≤ 8*nMask) (hd : 4096*16 ≤ 8*nD)
  (bm : nMask ≤ 2^64) (bd : nD ≤ 2^64)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (issued : C → Public F E Ch 10 64 22) (cOf : TC → C)
  (publishOut : C × (URecord F 22 × V F E 10 64 22) → TR → O) (failed refused : O)

include hm hd bm bd in
/-- Exact consumer instantiation: TC × ReceivedTape18 × TR, one jointOf23,
ConcreteSources.aSource and ConcreteSources2Pivot.bSource2. The balance argument
is precisely jointBalanced23, with no assumption about two input mask tapes. -/
theorem received_attempt_public_law23
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) (issued c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued c))
    (W : C → Columns F 10) (hW : ∀ c, W c ∈ typedColumns base)
    (valid : valid20 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) issued W) :
    push uniform (jointAttempt22 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) issued cOf
      (jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower maskSeed dSeed nMask nD)
      publishOut failed refused W hW) =
    jointAttemptLaw22 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) issued cOf
      (jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower maskSeed dSeed nMask nD)
      publishOut failed refused :=
  attempt_public_law22 pivot base _ _ terminal _ issued cOf _ publishOut failed refused
    (ConcreteSources.aTyped_concrete base 10) degree
    (jointBalanced23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
      maskSeed dSeed nMask nD hm hd bm bd) W hW valid
end ReceivedLaw


section Charts
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22) (base : Subfield F)

/-- Physical bits MSB first: bit i is bit 9-i of the sampled row index.
Source transcription to attach: this is not the S2 coefficient chart. -/
def physicalChart23 : Fin 1024 ≃ₑ TraceRows where
  toFun := TraceModelP.physicalRow
  invFun := R0P.rowOf
  left_inv := TraceReadGeometryP.row_physical
  right_inv := R0P.rowBits_rowOf

/-- No PhysicalOrder premise is used. This constructor may be consumed by
the linking lane together with its independent S2 dictionary. -/
def layoutR23 (h : TraceModelP.PublicShape pivot c) (hz : pivot ∉ c.inactive)
    (hc : TraceReadsP.CountShape c) :
    TraceLayoutObligation23 pivot c (TraceModelP.elig pivot c) (TraceModelP.depR pivot c) where
  phys := physicalChart23
  dependent l := ⟨TraceModelP.dep_in_inactive pivot c l,TraceModelP.dep_not_eligible pivot c l⟩
  position := TraceLayoutP.positionR pivot c h
  columnMajor := TraceLayoutP.column_major pivot c h
  withinLane x y hl hr := (TraceLayoutP.within_lane pivot c h x y hl).mpr hr
  paddingOrder := TraceLayoutP.paddingOrderR pivot c hz hc
  paddingIncreasing := TraceLayoutP.padding_physical_increasing pivot c hz hc

variable (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)
  (layout : TraceLayoutObligation23 pivot c elig dep)

/-- Composition of the two PUBLIC charts is a bijection; never identity. -/
def coefficientIndex23 : Fin 1024 ≃ₑ Fin 1024 := c.order.trans layout.phys.symm

/-- The pinned conversion, stated via the public dictionary's physical rows.
OwnDictionary.order identifies its index with TAU=[3,4,2,0,1]. -/
def s2Conversion23 {X : Type} (d : TraceLinkP.RawOwn F base)
    (rows : Fin 1024 → X) (j : Fin 1024) : X := rows (d.rows.symm (c.order j))

theorem s2_index23 (d : TraceLinkP.RawOwn F base)
    (hd : TraceLinkP.OwnDictionary base c d) (j : Fin 1024) :
    (d.rows.symm (c.order j)).val = TraceLinkP.s2Row j.val := hd.order j

/-- Exact positive replacement for coefficient_value_obstruction22, for
EVERY accepted word vector and every M lane/coefficient. Both sides use the
SAME balanced physically written column; its raw dependent draw is overwritten
by the specification, just as in the client. No sampled-value premise. -/
theorem coefficient_ok23 (words : CanonicalWords18 base) (tower : TowerBasis base)
    (raw : RawWords18) (d : TraceLinkP.RawOwn F base)
    (_hd : TraceLinkP.OwnDictionary base c d) (hphys : layout.phys = d.rows)
    (l : Fin 10) (j : Fin 1024) :
    coefficient c.order
      (balancedAt pivot c.inactive (ConcreteSources.aSource base 10
        (sourceEquiv23 pivot c elig dep base layout words tower raw).1 (TypedSpecPivot.mLane l))) j =
    s2Conversion23 c base d (fun k =>
      balancedAt pivot c.inactive (ConcreteSources.aSource base 10
        (sourceEquiv23 pivot c elig dep base layout words tower raw).1 (TypedSpecPivot.mLane l))
          (layout.phys k)) j := by
  simp only [s2Conversion23,hphys, _root_.Equiv.apply_symm_apply]
  rfl

/-- The unbalanced source coefficient reads the draw at phys⁻¹(c.order j).
This is the permutation that the old decoder incorrectly cancelled. -/
theorem coefficient_draw23 (words : CanonicalWords18 base) (tower : TowerBasis base)
    (raw : RawWords18) (l : Fin 10) (j : Fin 1024) :
    coefficient c.order (ConcreteSources.aSource base 10
      (sourceEquiv23 pivot c elig dep base layout words tower raw).1 (TypedSpecPivot.mLane l)) j =
    ((maskBlocks18 base words raw).2.1
      (finProdFinEquiv (l,coefficientIndex23 pivot c elig dep layout j)) : F) := by
  have hl : 16 ≤ (TypedSpecPivot.mLane l).val ∧ (TypedSpecPivot.mLane l).val < 26 := by
    dsimp [TypedSpecPivot.mLane]; have := l.isLt; omega
  simp only [coefficient, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    ConcreteSources.aSource, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hl.1, hl.2,
    and_self, dite_true]
  convert congrArg (fun z : base => (z : F)) (a_m23 pivot c elig dep base layout words tower raw l (c.order j)) using 1 <;>
    simp [TypedSpecPivot.mLane,coefficientIndex23]

/-- The formerly contradictory rows increase in the physical padding chart,
while the S2 coefficient indices decrease. Both facts now coexist. -/
theorem padding_ok23 (d : TraceLinkP.RawOwn F base)
    (hd : TraceLinkP.OwnDictionary base c d)
    (hz : pivot ∉ c.inactive) (hc : TraceReadsP.CountShape c)
    (h13 : TraceModelP.physicalRow 13 ∈ PaddingRows18 pivot c)
    (h16 : TraceModelP.physicalRow 16 ∈ PaddingRows18 pivot c) :
    let p := TraceLayoutP.paddingOrderR pivot c hz hc
    (p.symm ⟨TraceModelP.physicalRow 13,h13⟩).val <
      (p.symm ⟨TraceModelP.physicalRow 16,h16⟩).val ∧
    (c.order.symm (TraceModelP.physicalRow 13)).val = 832 ∧
    (c.order.symm (TraceModelP.physicalRow 16)).val = 16 := by
  dsimp only
  have hm : StrictMono (fun k : Fin 809 =>
      (R0P.rowOf ((TraceLayoutP.paddingOrderR pivot c hz hc) k).val).val) :=
    fun _ _ h => TraceLayoutP.padding_physical_increasing pivot c hz hc _ _ h
  have hp : (R0P.rowOf ((TraceLayoutP.paddingOrderR pivot c hz hc)
      ((TraceLayoutP.paddingOrderR pivot c hz hc).symm ⟨TraceModelP.physicalRow 13,h13⟩)).val).val <
    (R0P.rowOf ((TraceLayoutP.paddingOrderR pivot c hz hc)
      ((TraceLayoutP.paddingOrderR pivot c hz hc).symm ⟨TraceModelP.physicalRow 16,h16⟩)).val).val := by
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,
      TraceReadGeometryP.row_physical,TraceReadGeometryP.row_physical]
    decide
  refine ⟨hm.lt_iff_lt.mp hp,?_,?_⟩
  · have hr := dictionary_chart22 c base d hd (832 : Fin 1024) 13
      (by norm_num [TraceLinkP.s2Row,Fin.sum_univ_succ])
    rw [← hr,c.order.symm_apply_apply]
    rfl
  · have hr := dictionary_chart22 c base d hd (16 : Fin 1024) 16
      (by norm_num [TraceLinkP.s2Row,Fin.sum_univ_succ])
    rw [← hr,c.order.symm_apply_apply]
    rfl
end Charts


section Arithmetic
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- The two word widths differ: QM31 commitments use 16 bytes; semantic
WideExact records use 32. Both encode the same four canonical limbs. -/
def rawQ23 (q : Q4) : Bytes := (List.finRange 4).flatMap (fun i => le (q i).val 4)

def encodeQ23 {n : Nat} (v : Values4 n) : FixedBytes4 (32*n) :=
  ⟨(List.finRange n).flatMap (fun i => Semantic.wide (v i)),by
    simp [Semantic.wide,le,List.length_flatMap,mul_comm]⟩

def encodeE23 {n : Nat} (v : Vector5 n) : FixedBytes4 (32*n) :=
  ⟨(List.finRange n).flatMap (fun i =>
      (List.finRange 8).flatMap (fun k => le (v i k).val 4)),by
    simp [le,List.length_flatMap,mul_comm]⟩


/-- Uniform chunks are decoded symbolically, without enumerating a field. -/
theorem chunks_injective23 {X : Type} (enc : X → Bytes) (width : Nat)
    (hlen : ∀ x, (enc x).length = width) (hinj : Function.Injective enc) (n : Nat) :
    Function.Injective (fun v : Fin n → X => (List.ofFn v).flatMap enc) := by
  induction n with
  | zero => intro v w h; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro v w h
    have he : enc (v 0) ++ (List.ofFn (fun i : Fin n => v i.succ)).flatMap enc =
        enc (w 0) ++ (List.ofFn (fun i : Fin n => w i.succ)).flatMap enc := by
      simpa only [List.ofFn_succ,List.flatMap_cons] using h
    have hh := congrArg (List.take width) he
    have ht := congrArg (List.drop width) he
    have htke (x : X) : List.take width (enc x) = enc x := by rw [← hlen x,List.take_length]
    have hdrp (x : X) : List.drop width (enc x) = [] := by rw [← hlen x,List.drop_length]
    simp only [List.take_append,hlen,Nat.sub_self,List.take_zero,List.append_nil,htke] at hh
    have hw : enc (v 0) = enc (w 0) := hh
    have hb : (List.ofFn (fun i : Fin n => v i.succ)).flatMap enc =
        (List.ofFn (fun i : Fin n => w i.succ)).flatMap enc := by
      simpa only [List.drop_append,hlen,Nat.sub_self,List.drop_zero,hdrp,
        List.nil_append] using ht
    funext i
    exact Fin.cases (hinj hw) (fun j => congrFun (ih hb) j) i

/-- Four little-endian bytes determine every canonical base limb. -/
theorem le4_injective23 (a b : Fin 2147483647) (he : le a.val 4 = le b.val 4) : a = b := by
  have h0 := congrArg (fun xs : Bytes => (xs.getD 0 0).val) he
  have h1 := congrArg (fun xs : Bytes => (xs.getD 1 0).val) he
  have h2 := congrArg (fun xs : Bytes => (xs.getD 2 0).val) he
  have h3 := congrArg (fun xs : Bytes => (xs.getD 3 0).val) he
  norm_num [le,List.range_succ] at h0 h1 h2 h3
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  omega

theorem rawQ_injective23 : Function.Injective rawQ23 := by
  intro v w h
  apply chunks_injective23 (fun a : Fin 2147483647 => le a.val 4) 4
    (fun _ => by simp [le]) le4_injective23 4
  simpa only [rawQ23,List.ofFn_eq_map,List.flatMap_map,Function.comp_def] using h

theorem wide_injective23 : Function.Injective Semantic.wide := by
  intro v w h
  apply rawQ_injective23
  have hl (q : Q4) : (rawQ23 q).length = 16 := by simp [rawQ23,le]
  have ht (q : Q4) : List.take 16 (rawQ23 q) = rawQ23 q := by rw [← hl q,List.take_length]
  have he := congrArg (List.take 16) (show rawQ23 v ++ List.replicate 16 0 =
    rawQ23 w ++ List.replicate 16 0 from h)
  simpa only [List.take_append,hl,Nat.sub_self,List.take_zero,List.append_nil,ht] using he

theorem encodeQ_injective23 (n : Nat) : Function.Injective
    (fun v : Values4 n => (encodeQ23 v).val) := by
  intro v w h
  apply chunks_injective23 Semantic.wide 32 (fun _ => by simp [Semantic.wide,le]) wide_injective23 n
  simpa only [encodeQ23,List.ofFn_eq_map,List.flatMap_map,Function.comp_def] using h

def decodeQ23 (n : Nat) : Bytes → Values4 n :=
  Function.invFun (fun v : Values4 n => (encodeQ23 v).val)

theorem decode_encodeQ23 {n : Nat} (v : Values4 n) :
    decodeQ23 n (encodeQ23 v).val = v :=
  Function.leftInverse_invFun (encodeQ_injective23 n) v


def rawE23 (v : E5) : Bytes := (List.finRange 8).flatMap (fun k => le (v k).val 4)

theorem rawE_injective23 : Function.Injective rawE23 := by
  intro v w h
  apply chunks_injective23 (fun a : Fin 2147483647 => le a.val 4) 4
    (fun _ => by simp [le]) le4_injective23 8
  simpa only [rawE23,List.ofFn_eq_map,List.flatMap_map,Function.comp_def] using h

theorem encodeE_injective23 (n : Nat) : Function.Injective
    (fun v : Vector5 n => (encodeE23 v).val) := by
  intro v w h
  apply chunks_injective23 rawE23 32 (fun _ => by simp [rawE23,le]) rawE_injective23 n
  simpa only [encodeE23,rawE23,List.ofFn_eq_map,List.flatMap_map,Function.comp_def] using h

def decodeE23 (n : Nat) : Bytes → Vector5 n :=
  Function.invFun (fun v : Vector5 n => (encodeE23 v).val)

theorem decode_encodeE23 {n : Nat} (v : Vector5 n) :
    decodeE23 n (encodeE23 v).val = v :=
  Function.leftInverse_invFun (encodeE_injective23 n) v

def decodeRawQ23 : Bytes → Q4 := Function.invFun rawQ23

def decodeLimb23 : Bytes → Fin 2147483647 := Function.invFun (fun v : Fin 2147483647 => le v.val 4)

def wireValues23 {F : Type} (p : Wire F) : Fin 28 → F := fun i =>
  if i.val = 0 then p.1 else if i.val = 1 then p.2.1 else p.2.2 ⟨i.val-2,by omega⟩

def valuesWire23 {F : Type} (p : Fin 28 → F) : Wire F :=
  (p 0,p 1,fun i => p ⟨i.val+2,by omega⟩)

variable {F E : Type} [Field F] [Field E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base)
  (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)

def parseRaw23 (r : Ready21) : Option RawWords18 := do
  let m ← parseWords18 21345 r.maskWords
  let d ← parseWords18 4096 r.dWords
  pure (m,d)

theorem parseRaw_words23 (raw : RawWords18) (payload : Nat → Bytes) :
    parseRaw23 ⟨payload,List.ofFn (fun i => (raw.1 i).val),List.ofFn (fun i => (raw.2 i).val)⟩ = some raw := by
  simp only [parseRaw23,parse_ofFn18]
  rfl

/-- The real retained lists are checked, before any source is selected. -/
def readySources23 (r : Ready21) : Option
    (ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g)) :=
  (parseRaw23 r).map (fun raw =>
    ((jointEquiv23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) base layout words tower) raw).1)

/-- Totality off the reached, successfully sampled domain uses zero; it
introduces no additional accepted source. records claims require parsing. -/
def readyPair23 (r : Ready21) := (readySources23 pivot g base layout words tower r).getD 0

def witnessAt23 (lambda chi : F) : Columns F 10 := fun l r =>
  if l = 26 then TraceValidityP.helperR pre index variant lambda chi r
  else TraceValidityP.adjustedTrace pivot g pre l r

def columnsAt23 (r : Ready21) (lambda chi : F) : Columns F 10 :=
  let p := readyPair23 pivot g base layout words tower r
  sourceColumns pivot g.inactive (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (witnessAt23 pivot g pre index variant lambda chi) p.1 p.2

/-- The retired pole-refusing helper's clearness predicate (HVZK pin, step 3, kept verbatim as a
fact about the OLD model only): on every copy-active row, `chi` differs from every slot value
that carries a nonzero weight.  Nothing in the current model depends on it. -/
def helperClearLegacy23 (lambda chi : F) : Prop :=
  ∀ r : TraceRows, R0P.CopyActiveRow (R0P.rowOf r) →
    let row := TraceReadDecomposeP.accumulated (fun l => pre ⟨l.val,by omega⟩ r)
      (R0P.copySelectors (R0P.rowSel (R0P.rowOf r))) lambda index variant
    (∀ k, row.producerWeights k ≠ 0 → chi ≠ row.producerValues k) ∧
    (∀ k, row.consumerWeights k ≠ 0 → chi ≠ row.consumerValues k)

/-- HVZK pin, step 3: the helper no longer refuses at poles, so there is no clearness condition.
`helperClear23` is retained as a NAME whose value is the tautology `Legacy ∨ ¬Legacy`
(`helperClear23_true`), so that every statement that carried a `helperClear23 … →` premise now
states its conclusion at every `(lambda, chi)`. -/
def helperClear23 (lambda chi : F) : Prop :=
  helperClearLegacy23 pre index variant lambda chi ∨ ¬ helperClearLegacy23 pre index variant lambda chi

theorem helperClear23_true (lambda chi : F) : helperClear23 pre index variant lambda chi :=
  Classical.em _

/-- Total helper callback: the successful helper column `helperR` (`0⁻¹ = 0`, equal to
`R0P.HvzkModel.totalHelper` by `R2LRepairHelperTotalModel`) at EVERY `(lambda, chi)`.  It never
returns `.error`; in particular never `.error .activePole`. -/
def helper23 : Semantic.Helper := fun lambda chi =>
  .ok (List.ofFn (fun k => rep.symm
    (TraceValidityP.helperR pre index variant (rep lambda) (rep chi) (layout.phys k))))

def padding23 : Padding21 := fun r =>
  { active := fun k => decide (layout.phys k ∉ allInactive pivot g)
    values := fun k => rep.symm (balanceColumnsAt pivot g.inactive
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)
        (readyPair23 pivot g base layout words tower r).2) 26 (layout.phys k)) }

/-- Row14 is helper-blind for the selected mask (w26=0). All sampled cells
are placed physically; extraCoefficients uses the separate coefficient chart. -/
def maskSum23 : MaskSum21 := fun r _ => rep.symm
  (row14 g.w (extraCoefficients g.order g.first)
    (columnsAt23 pivot g base layout words tower pre index variant r 0 0))

/-- C2 encodes the supplied SAME padded helper cells and decoded G at the
public domain points. The helper list uses phys, the polynomial uses c.order. -/
def encodeC223 (domain : Nat → F × F) : EncodeC221 := fun r hs i =>
  let C := columnsAt23 pivot g base layout words tower pre index variant r 0 0
  let H : Column F 10 := fun row => rep (hs.getD (layout.phys.symm row).val Semantic.zero)
  (List.finRange 4).flatMap fun s =>
    let point := domain (4*i+s.val)
    rawQ23 (rep.symm (circleL point.1 point.2 (coefficient g.order H))) ++
    rawQ23 (rep.symm (circleL point.1 point.2 (coefficient g.order (C 27))))

abbrev ArithmeticColumns23 (F : Type) := Columns F 10 × Semantic21

def arithmeticColumns23 (m : Material21) : ArithmeticColumns23 F :=
  (columnsAt23 pivot g base layout words tower pre index variant m.ready (rep m.semantic.lambda)
    (rep m.semantic.chi),m.semantic)

variable (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)

def oracle23 (z : ArithmeticColumns23 F) : List F → F :=
  oracle g.w (extraCoefficients g.order g.first) g.shift terminal
    (semanticChallenges22 rep z.2) (rep (z.2.later.getD 12 Semantic.zero)) z.1

def interpolate23 (v : Values4 28) : Values4 28 := fun i => rep.symm
  (wireValues23 (coeffWire (Lagrange.interpolate Finset.univ g.nodes (fun k => rep (v k)))) i)

def arithmetic423 (earlyGuard : List Q4 → Bool) : Arith421 (ArithmeticColumns23 F) where
  columns := arithmeticColumns23 pivot g base layout words tower rep pre index variant
  initial z _ := rep.symm (row14 g.w (extraCoefficients g.order g.first) z.1)
  roundValues z alpha r := fun k => rep.symm
    (cube (9-r) (fun s => oracle23 g rep terminal z (alpha.map rep ++ g.nodes k::s)))
  interpolate := interpolate23 g rep
  boundaryOk v running := decide
    (wireEval (valuesWire23 (fun i => rep (v i))) 0 +
      wireEval (valuesWire23 (fun i => rep (v i))) 1 = rep running)
  evalPolynomial v x := rep.symm (wireEval (valuesWire23 (fun i => rep (v i))) (rep x))
  terminalOk z _ alpha running := decide (oracle23 g rep terminal z (alpha.map rep) = rep running)
  extraMaskOk := earlyGuard
  claimsRecord z alpha := fun i =>
    let claims := row25 (extraCoefficients g.order g.first) g.shift (alpha.map rep) z.1
    rep.symm (if h : i.val < 87 then claims.1 ⟨i.val/29,by omega⟩ ⟨i.val%29,by omega⟩
      else claims.2 ⟨i.val-87,by omega⟩)
  endpointRecord z point := fun l => rep.symm
    (circleL (rep point.1) (rep point.2) (coefficient g.order (z.1 l)))
  encodeRound := encodeQ23
  encodeClaims := encodeQ23
  encodeEndpoint := encodeQ23

/-- Lift into coefficient order for batching; points and alpha are the
already received public operands. No salt or chaining state is available. -/
def openingPublic23 (m : OpeningMaterial21) (kappa : E) :=
  {g with alpha := fun i => rep (m.alpha.getD i.val Semantic.zero)
          zx := fun i => rep (if i = 0 then m.z0.1 else m.z1.1)
          zy := fun i => rep (if i = 0 then m.z0.2 else m.z1.2)
          kappa := kappa}

def roundE23 {n : Nat} (q w : Vector5 n) : Vector5 7 :=
  if h : n = 4*(n/4) then fun k => ext.symm (ProtocolRecords.round
    (fun i => ext (w (Fin.cast h.symm i))) (fun i => ext (q (Fin.cast h.symm i))) k)
  else fun _ => ext.symm 0

def arithmetic523 (domainNode : Nat → E)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool) : Arith521 (Columns F 10) where
  columns m := (arithmeticColumns23 pivot g base layout words tower rep pre index variant m.material).1
  y1 C z := fun l => ext.symm (g.embedding
    (circleL (rep z.1) (rep z.2) (coefficient g.order (C l))))
  batch C gamma := fun j => ext.symm (batchedLift g.order g.embedding (ext gamma) C j)
  inactive q _ := ext.symm (∑ j : Fin 1024, ext (q j) *
    g.embedding (rawVector g.order (inactiveLAt pivot g.inactive) j))
  weights m kappa := if allocateWeights m kappa then
      some (fun j => ext.symm (weights pivot (openingPublic23 g rep m (ext kappa)) j)) else none
  round := roundE23 ext
  fold q alpha dual := fun d => ext.symm
    ((if dual then ProtocolRecords.dual (ext alpha) else ProtocolRecords.fold (ext alpha))
      (fun i => ext (q i)) d)
  evaluate q := if allocateEvaluation q then
    some (fun i => ext.symm (lineEval (fun j => ext (q j)) (domainNode i.val))) else none
  encode := encodeE23

/-- The seventh callback is an actual salt-free program publicCheck choice. -/
def pass23 (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (c : PublicChallenges7) : Bool := decide
  (specPassT pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (challengeOf22 g rep ext queryPoint foldPoint c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)))


/-- The wire chart is exactly the transmitted coefficient array. -/
theorem wire_roundtrip23 (v : Wire F) : valuesWire23 (wireValues23 v) = v := by
  rcases v with ⟨a,b,v⟩
  simp [valuesWire23,wireValues23]

theorem interpolate_value23 (v : Values4 28) :
    (fun i => rep (interpolate23 g rep v i)) =
      wireValues23 (coeffWire (Lagrange.interpolate Finset.univ g.nodes (fun i => rep (v i)))) := by
  funext i
  exact rep.apply_symm_apply _

theorem round_polynomial23 (earlyGuard : List Q4 → Bool)
    (z : ArithmeticColumns23 F) (cursor : Cursor4) (r : Nat) :
    (fun k => rep (roundPolynomial4 (liftArith421
      (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)) z cursor r k)) =
    wireValues23 (canonicalEncode g.nodes
      (fun X => cube (9-r) (fun s => oracle23 g rep terminal z (cursor.alpha.map rep ++ X::s)))) := by
  unfold roundPolynomial4
  change (fun k => rep (interpolate23 g rep (fun i => rep.symm _) k)) = _
  rw [interpolate_value23]
  simp only [rep.apply_symm_apply]
  rfl

theorem initial_value23 (earlyGuard : List Q4 → Bool) (z : ArithmeticColumns23 F)
    (sem : Semantic.Success) :
    rep ((liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)).initial z sem) =
      row14 g.w (extraCoefficients g.order g.first) z.1 := rep.apply_symm_apply _


/-- Answer-indexed suffix record: alpha consists of the actual row squeeze
answers. The tail oracle receives only the already issued prefix. -/
def roundRecords23 (n : Nat) (O : List F → F) (answers : List Q4) : List Bytes :=
  List.ofFn (fun i : Fin n => (encodeQ23 (fun k => rep.symm (wireValues23
    (honestRounds (canonicalEncode g.nodes) n
      (fun j => rep (answers.getD j.val Semantic.zero)) O i) k))).1)

theorem round_records_zero23 (O : List F → F) (answers : List Q4) :
    roundRecords23 g rep 0 O answers = [] := by simp [roundRecords23]

theorem round_records_cons23 (n : Nat) (O : List F → F) (a : Q4) (answers : List Q4) :
    roundRecords23 g rep (n+1) O (a::answers) =
      (encodeQ23 (fun k => rep.symm (wireValues23
        (canonicalEncode g.nodes (fun X => cube n (fun s => O (X::s)))) k))).1 ::
      roundRecords23 g rep n (fun s => O (rep a::s)) answers := by
  simp only [roundRecords23,List.ofFn_succ,honestRounds,Fin.cases_zero,Fin.cases_succ,
    Fin.val_zero,List.getD_cons_zero,Fin.val_succ,List.getD_cons_succ]

/-- This is about the PROGRAM's row payloads, not a parallel oracle function.
It retains every refusal/terminal branch through the success premise. -/
theorem sumcheck_records23 (earlyGuard : List Q4 → Bool)
    (z : ArithmeticColumns23 F) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (n r : Nat) (cursor : Cursor4) (o : SumResult4)
    (path : SumPath4 (liftArith421
      (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)) z sem x H n r cursor o)
    (success : o.cut = none) (remaining : r+n=10) :
    o.rows.map Row4.payload = roundRecords23 g rep n
      (fun s => oracle23 g rep terminal z (cursor.alpha.map rep ++ s))
      (o.rows.map Row4.challenge) := by
  induction path with
  | terminal r cursor => simp [roundRecords23]
  | boundary => cases success
  | extra => cases success
  | next n r cursor o hb he tail ih =>
    have hs : o.cut = none := success
    have hr : r+1+n=10 := by omega
    have htail := ih hs hr
    simp only [prepend4,List.map_cons,Row4.challenge]
    rw [round_records_cons23]
    apply congrArg₂ List.cons
    · have hp := round_polynomial23 pivot g base layout words tower rep pre index variant terminal
        earlyGuard z cursor r
      have hn : 9-r=n := by omega
      have heq : roundPolynomial4 (liftArith421
          (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)) z cursor r =
          (fun k => rep.symm (wireValues23 (canonicalEncode g.nodes
            (fun X => cube n (fun s => oracle23 g rep terminal z
              (cursor.alpha.map rep ++ X::s)))) k)) := by
        funext k
        apply rep.injective
        simpa only [rep.apply_symm_apply,hn] using congrFun hp k
      change (encodeQ23 _).1 = _
      rw [heq]
    · simpa only [acceptedRound4,challenged4,List.map_append,List.map_cons,List.map_nil,
        List.append_assoc,List.singleton_append,Row4.challenge] using htail

/-- Evaluation identity for all ten published round payloads, using the
existing total path theorem. No desired record equality is a premise. -/
theorem sumcheck_evaluation23 (earlyGuard : List Q4 → Bool)
    (z : ArithmeticColumns23 F) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) :
    let a := liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)
    let o := (eval H (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem))).2
    o.cut = none → o.rows.map Row4.payload = roundRecords23 g rep 10
      (oracle23 g rep terminal z) (o.rows.map Row4.challenge) := by
  dsimp only
  obtain ⟨o,hp,he⟩ := sumcheckCode_eval
    (liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard))
      z sem x H 10 0 (initialCursor4 _ z sem)
  rw [he]
  intro hs
  simpa only [initialCursor4,List.map_nil,List.nil_append] using
    sumcheck_records23 pivot g base layout words tower rep pre index variant terminal earlyGuard
      z sem x H 10 0 (initialCursor4 _ z sem) o hp hs rfl


/-- Changing the early helper leaves all other physical columns fixed. -/
theorem columns_off_helper23 (r : Ready21) (lambda chi : F) (l : Fin 29) (hl : l ≠ 26) :
    columnsAt23 pivot g base layout words tower pre index variant r lambda chi l =
      columnsAt23 pivot g base layout words tower pre index variant r 0 0 l := by
  have hw : witnessAt23 pivot g pre index variant lambda chi l = witnessAt23 pivot g pre index variant 0 0 l := by
    funext row; simp only [witnessAt23,ite_eq_right hl]
  simp only [columnsAt23,sourceColumns,Pi.add_apply,aColumns,bColumns,
    balanceColumnsAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  split_ifs <;> simp only [hw]

/-- Symbolic helper-blindness, proved before applying the large decoder. -/
theorem row14_congr23 (w : Fin 29 → List F → F)
    (dc : Column F 10 →ₗ[F] Vec F 56) (C D : Columns F 10)
    (w26 : ∀ x, w 26 x = 0) (off : ∀ l : Fin 29, l ≠ 26 → C l = D l) :
    row14 w dc C = row14 w dc D := by
  unfold row14
  apply congrArg (cube 10)
  funext x
  apply congrArg₂ (fun a b : F => a+b)
  · unfold mask
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l = 26
    · subst l; rw [w26,zero_mul,zero_mul]
    · rw [off l hl]
  · rw [off 28 (by decide)]

/-- The actual selected-mask weight of H1 is zero. This public source
transcription is necessary for the pre-eta row14 callback, and is explicit. -/
theorem row14_helper_blind23 (w26 : ∀ x, g.w 26 x = 0)
    (r : Ready21) (lambda chi : F) :
    row14 g.w (extraCoefficients g.order g.first)
      (columnsAt23 pivot g base layout words tower pre index variant r lambda chi) =
    row14 g.w (extraCoefficients g.order g.first)
      (columnsAt23 pivot g base layout words tower pre index variant r 0 0) := by
  exact row14_congr23 g.w (extraCoefficients g.order g.first) _ _ w26
    (columns_off_helper23 pivot g base layout words tower pre index variant r lambda chi)

/-- Program row14 operand, at any actual successful padding result. Its value
does not depend on which helper cells were passed to the C2 continuation. -/
theorem row14_payload23 (w26 : ∀ x, g.w 26 x = 0)
    (r : Ready21) (hs : List Q4) (lambda chi : F) (root : State) :
    (Semantic.payloads root (maskSum23 pivot g base layout words tower rep pre index variant r hs) 14).2 =
      Semantic.wide (rep.symm (row14 g.w (extraCoefficients g.order g.first)
        (columnsAt23 pivot g base layout words tower pre index variant r lambda chi))) := by
  rw [row14_helper_blind23 pivot g base layout words tower pre index variant w26 r lambda chi]
  rfl

/-- On an actual received accepted-word pair, no default source is read. -/
theorem ready_words23 (raw : RawWords18) (payload : Nat → Bytes) :
    readySources23 pivot g base layout words tower
      ⟨payload,List.ofFn (fun i => (raw.1 i).val),List.ofFn (fun i => (raw.2 i).val)⟩ =
      some ((jointEquiv23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) base layout words tower raw).1) := by
  rw [readySources23,parseRaw_words23]
  rfl

/-- W22 is used without selecting any mask after its early challenges. -/
theorem witness_attachment23 (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (c : PublicChallenges7) :
    witnessAt23 pivot g pre index variant (rep c.lambda) (rep c.chi) =
      instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint c := by
  rfl

/-- Source placement for the arithmetic callbacks, at the same successfully
decoded pair as jointOf23, and exactly the challenge-indexed W22. -/
theorem columns_attachment23 (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (r : Ready21) (c : PublicChallenges7)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (sampled : readySources23 pivot g base layout words tower r = some p) :
    columnsAt23 pivot g base layout words tower pre index variant r (rep c.lambda) (rep c.chi) =
    sourceColumns pivot (challengeOf22 g rep ext queryPoint foldPoint c).inactive
      (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint c) p.1 p.2 := by
  simp only [columnsAt23,readyPair23,sampled,Option.getD_some]
  rw [witness_attachment23 pivot g rep ext pre index variant queryPoint foldPoint c]
  rfl


/-- Recombine the trace observation and its residual full record. -/
def recordCoordinates23 (full : Full F E 10 64 22) : URecord F 22 × V F E 10 64 22 :=
  (extractU full,(chartP full,full-injectU (extractU full)))

def fullOf23 (c : Public F E (SemanticChallenges22 F) 10 64 22)
    (T : Columns F 10)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g)) : Full F E 10 64 22 :=
  fullRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1
    c.node c.queries c.cx c.cy c.nodes c.w terminal c.challenge c.eta
    (sourceColumns pivot c.inactive (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) T p.1 p.2)

/-- Mathematical source-coordinate join, with UT proof data erased only.
It does not assume any program/record equality. -/
theorem value_coordinates23 (c : Public F E (SemanticChallenges22 F) 10 64 22)
    (T : Columns F 10) (hT : T ∈ typedColumns base)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g)) :
    recordCoordinates23 (fullOf23 pivot g base terminal c T p) =
      let y := valueT pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal c
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) T hT p
      (y.1.val,y.2) := by
  have hu := source_u c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa
    c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w terminal c.challenge c.eta (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) T p.1 p.2
  have hv := source_value c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa
    c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w terminal c.challenge c.eta
    (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) T p.1 p.2
  have hu' : extractU (fullOf23 pivot g base terminal c T p) =
      (valueT pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal c
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) T hT p).1.val := by
    simpa [fullOf23,valueT,sMT,offsetT,sU,fullM,fullOffset] using hu
  apply Prod.ext
  · exact hu'
  · apply Prod.ext
    · exact (congrArg Prod.fst hv).symm
    · change fullOf23 pivot g base terminal c T p - injectU (extractU (fullOf23 pivot g base terminal c T p)) = _
      rw [hu']
      simpa [fullOf23,valueT,sMT,offsetT,sU,sL,sN,fullM,fullOffset] using (congrArg Prod.snd hv).symm

/-- The actual first matching published payload, with malformed data totalized.
Successful records equations never invoke this default. -/
def recordPayload23 (p : Publication) (row : Nat) : Bytes :=
  ((p.records.find? (fun r => r.row == row)).map PublishedRecord8.payload).getD []

def openingPayload23 (p : Publication) (i : Fin 22) (which : Fin 3) : Bytes :=
  ((p.openings[i.val]?).map (fun q =>
    if which = 0 then q.c1.leaf.payload else if which = 1 then q.c2.leaf.payload else q.folded.leaf.payload)).getD []

def unembed23 : E → F := Function.invFun g.embedding

/-- Decode every field group from the publication. Row27 was lifted into E,
row30 carries its root prefix, and raw leaves use narrower canonical limbs.
The decoder uses no witness or tape. -/
def decodedFull23 (p : Publication) : Full F E 10 64 22 :=
  let claims := fun i => rep (decodeQ23 116 (recordPayload23 p 25) i)
  let originals : Originals F 22 := fun i s l =>
    let c1 := openingPayload23 p i 0
    let c2 := openingPayload23 p i 1
    if l.val < 26 then
      (words.decode (decodeLimb23 ((c1.drop (120*s.val+4*l.val)).take 4)) : F)
    else if l = 28 then rep (decodeRawQ23 ((c1.drop (120*s.val+104)).take 16))
    else rep (decodeRawQ23 ((c2.drop (32*s.val+16*(l.val-26))).take 16))
  ((rep (decodeQ23 1 (recordPayload23 p 14) 0),
    (fun i => valuesWire23 (fun k => rep (decodeQ23 28 (recordPayload23 p (15+i.val)) k)),
      (fun point lane => claims ⟨29*point.val+lane.val,by omega⟩,
       fun lane => claims ⟨87+lane.val,by omega⟩))),
   ((fun point lane => if point = 0 then rep (decodeQ23 29 (recordPayload23 p 26) lane)
      else unembed23 g (ext (decodeE23 29 (recordPayload23 p 27) lane))),
    (ext (decodeE23 1 (recordPayload23 p 28) 0),
     (originals,
      (fun k => ext (decodeE23 7 (recordPayload23 p 29) k),
       (fun k => ext (decodeE23 7 ((recordPayload23 p 30).drop 32) k),
        (fun k => ext (decodeE23 64 (recordPayload23 p 31) k),
         fun i s => ext (decodeE23 4 (openingPayload23 p i 2) s))))))))

def decodeRecords23 (p : Publication) : URecord F 22 × V F E 10 64 22 :=
  recordCoordinates23 (decodedFull23 g base words rep ext p)



/-- C1's physical leaf format: four points, each 26 base limbs then D's
four limbs (120 bytes per point). Sampling uses phys; polynomial evaluation
uses c.order. Native base/field/domain attachment remains a transcription. -/
def c1Leaf23 (domain : Nat → F × F) (r : Ready21) (i : Nat) : Payload480 :=
  let C := columnsAt23 pivot g base layout words tower pre index variant r 0 0
  ⟨(List.finRange 4).flatMap (fun s =>
      let point := domain (4*i+s.val)
      (List.finRange 26).flatMap (fun l =>
        le ((rep.symm (circleL point.1 point.2
          (coefficient g.order (C ⟨l.val,by omega⟩)))) 0).val 4) ++
      rawQ23 (rep.symm (circleL point.1 point.2 (coefficient g.order (C 28))))),by
    simp [le,rawQ23,List.length_flatMap]⟩

/-- The encoder is selected on this family's compiled pre-helper trace;
attachment of the native Witness bytes to pre is still explicit source work. -/
def encoderC123 (domain : Nat → F × F) : Encoder480 := fun _ mask ds i =>
  c1Leaf23 pivot g base layout words tower rep pre index variant domain ⟨fun _ => [],mask.raw,ds⟩ i

theorem encoderC1_value23 (domain : Nat → F × F) (w : Witness) (mask : MaskWords)
    (ds : List Nat) (i : Nat) :
    eraseEncoder (encoderC123 pivot g base layout words tower rep pre index variant domain) w mask ds i =
    (c1Leaf23 pivot g base layout words tower rep pre index variant domain
      ⟨fun _ => [],mask.raw,ds⟩ i).val := rfl

/-- All seven arithmetic choices are installed on ComposeInterface21P.
The remaining callback operands are public guards and environment allocation
data, kept explicit until their pinned source transcriptions are attached. -/
def instance23 (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain : Nat → F × F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool) :
    CallInputs21 (ArithmeticColumns23 F) (Columns F 10) where
  data k := {data k with encoder := encoderC123 pivot g base layout words tower rep pre index variant domain}
  publicInput := publicInput
  history := history
  variant := 2
  helper := helper23 pivot g layout rep pre index variant
  padding := padding23 pivot g base layout words tower rep
  fallbackPadding := ⟨fun _ => false,fun _ => Semantic.zero⟩
  encodeC2 := encodeC223 pivot g base layout words tower rep pre index variant domain
  maskSum := maskSum23 pivot g base layout words tower rep pre index variant
  arith4 := arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard
  arith5 := arithmetic523 pivot g base layout words tower rep ext pre index variant g.node
    allocateWeights allocateEvaluation
  traceGuard := traceGuard
  guard4 := guard4
  publicCheck := pass23 pivot g base rep ext queryPoint foldPoint

/-- The program's actual publicCheck is decide(specPassT), at challengeOf22. -/
theorem pass_instance23 (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain : Nat → F × F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool) (c : PublicChallenges7) :
    (instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation).publicCheck c =
    decide (specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (challengeOf22 g rep ext queryPoint foldPoint c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))) := rfl

/-- SemanticCode evaluates the chosen helper at its actual two received
answers, then passes the SAME padded list to the chosen C2 encoder and mask.
Success of the existing length/sum checks is pointwise, never all-oracle. -/
theorem semantic_helper_received23 (x : AspisRR.Public) (H : Hash) (attempt : Nat)
    (coins : Coins) (store : Store) (ready : Ready) (st : State)
    (prior : List PVSim.PreludeJoin.EEvent) (domain : Nat → F × F)
    (hs : List Q4)
    (padded : Semantic.applyPadding (padding23 pivot g base layout words tower rep (restrictReady21 ready))
      (List.ofFn (fun k => rep.symm (TraceValidityP.helperR pre index variant
        (rep (Semantic.step x H st 0 0 []).value)
        (rep (Semantic.step x H (Semantic.step x H st 0 0 []).state 1 0 []).value) (layout.phys k)))) = .ok hs)
    (hlength : hs.length = 1024) (hsum : Semantic.sum hs = Semantic.zero) :
    (eval H (semanticCode x attempt coins store ready st prior (helper23 pivot g layout rep pre index variant)
      (Semantic.applyPadding (padding23 pivot g base layout words tower rep (restrictReady21 ready)))
      (fun r => encodeC223 pivot g base layout words tower rep pre index variant domain (restrictReady21 r))
      (fun r => maskSum23 pivot g base layout words tower rep pre index variant (restrictReady21 r)))).2.outcome =
    let z0 := Semantic.step x H st 0 0 []
    let z1 := Semantic.step x H z0.state 1 0 []
    let rr := restrictReady ready
    let enc := fun r : Ready => encodeC223 pivot g base layout words tower rep pre index variant domain (restrictReady21 r)
    let mask := fun r : Ready => maskSum23 pivot g base layout words tower rep pre index variant (restrictReady21 r)
    let d := Semantic.c2Input attempt ready hs (fun _ => enc rr)
    let root := Semantic.root x H d 18
    let rows := Semantic.rows x H (Semantic.payloads root (mask rr hs)) 2 13 z1.state
    .success ⟨z0.value,z1.value,rows.values,hs,root,rows.state,rows.nextRow⟩ := by
  rw [semanticCode_eval]
  unfold semanticFrom3
  simp only [helper23]
  rw [padded]
  simp only [hlength,ne_eq,not_true_eq_false,ite_false,hsum]


/-- Fill the early coordinates from received program data; later coordinates
remain the separately received circle/fold/query data. -/
def receivedPublic23 (s : Semantic21) (sc : SumResult4) (later : PublicChallenges7) : PublicChallenges7 :=
  {later with lambda := s.lambda,chi := s.chi,later := s.later,alpha := sc.cursor.alpha}

/-- C(a): row14 and ALL ten actual sumcheck payloads equal the corresponding
full specification record at W22 and the SAME decoded pair. No equality of
operands or published values is assumed. This is the reached arithmetic
program fragment used by ComposeInterface21P, with its actual row receipts. -/
theorem records_value_a23 (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (m : Material21) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (later : PublicChallenges7)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (sampled : readySources23 pivot g base layout words tower m.ready = some p)
    (w26 : ∀ x, g.w 26 x = 0) :
    let a := liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)
    let z := arithmeticColumns23 pivot g base layout words tower rep pre index variant m
    let sc := (eval H (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem))).2
    let received := receivedPublic23 m.semantic sc later
    let c := challengeOf22 g rep ext queryPoint foldPoint received
    let full := fullOf23 pivot g base terminal c
      (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint received) p
    sc.cut = none →
    (rep (maskSum23 pivot g base layout words tower rep pre index variant m.ready m.semantic.helper),
      sc.rows.map Row4.payload) =
    (full.1.1,List.ofFn (fun i : Fin 10 =>
      (encodeQ23 (fun k => rep.symm (wireValues23 (full.1.2.1 i) k))).1)) := by
  dsimp only
  let a := liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)
  let z := arithmeticColumns23 pivot g base layout words tower rep pre index variant m
  obtain ⟨sc,hpath,he⟩ := sumcheckCode_eval a z sem x H 10 0 (initialCursor4 a z sem)
  rw [he]
  intro hs
  have hC := columns_attachment23 pivot g base layout words tower rep ext pre index variant
    queryPoint foldPoint m.ready (receivedPublic23 m.semantic sc later) p sampled
  have hα := sumcheck_readback4 a z sem x H 10 0 (initialCursor4 a z sem) sc hpath
  simp only [initialCursor4,List.nil_append] at hα
  change sc.cursor.alpha = sc.rows.map Row4.challenge at hα
  have hr := sumcheck_records23 pivot g base layout words tower rep pre index variant terminal earlyGuard
    z sem x H 10 0 (initialCursor4 a z sem) sc hpath hs rfl
  simp only [initialCursor4,List.map_nil,List.nil_append] at hr
  rw [← hα] at hr
  unfold fullOf23
  rw [← hC]
  dsimp only [challengeOf22,receivedPublic23]
  unfold LateRowsPivot.fullRecord EarlyRows.honest
  apply Prod.ext
  · change rep (rep.symm _) = row14 g.w (extraCoefficients g.order g.first) z.1
    rw [rep.apply_symm_apply]
    exact (row14_helper_blind23 pivot g base layout words tower pre index variant w26 m.ready
      (rep m.semantic.lambda) (rep m.semantic.chi)).symm
  · exact hr


def flattenClaims23 (claims : Claims F) : Fin 116 → F := fun i =>
  if h : i.val < 87 then claims.1 ⟨i.val/29,by omega⟩ ⟨i.val%29,by omega⟩
  else claims.2 ⟨i.val-87,by omega⟩

/-- C(b) local evaluation: row25 claims use the physical multilinear chart;
extras and the row26 endpoint use c.order. The circle points are the actual
source sampler results from the two received squeeze answers. -/
theorem circle_records23 (earlyGuard : List Q4 → Bool) (z : ArithmeticColumns23 F)
    (x : AspisRR.Public) (H : Hash) (cursor : Cursor4) :
    let a := liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)
    let circ := (eval H (circleCode a z x cursor)).2
    circ.rows.map Row4.payload =
      [(encodeQ23 (fun i => rep.symm (flattenClaims23
          (row25 (extraCoefficients g.order g.first) g.shift (cursor.alpha.map rep) z.1) i))).1,
       (encodeQ23 (fun l => rep.symm (circleL (rep circ.z0.1) (rep circ.z0.2)
          (coefficient g.order (z.1 l))))).1] ∧
    circ.z0 = circleSample4 false (((circ.rows[0]?).map Row4.squeezed).getD
      (PVSim.Causal.zero)) ∧
    circ.z1 = circleSample4 true (((circ.rows[1]?).map Row4.squeezed).getD
      (PVSim.Causal.zero)) := by
  dsimp only
  rw [circleCode_eval]
  exact ⟨rfl,rfl,rfl⟩

/-- The second endpoint is published by row27 after embedding into E. -/
theorem endpoint1_value23 (domainNode : Nat → E)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool) (C : Columns F 10) (point : Circle4) (l : Fin 29) :
    ext ((arithmetic523 pivot g base layout words tower rep ext pre index variant domainNode
      allocateWeights allocateEvaluation).y1 C point l) =
    g.embedding (circleL (rep point.1) (rep point.2) (coefficient g.order (C l))) :=
  ext.apply_symm_apply _


/-- C(c), row28: batching is in coefficient order, but the inactive
functional refers to physical rows. The public raw vector joins the charts. -/
theorem inactive_value23 (domainNode : Nat → E)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (C : Columns F 10) (gamma : E5) (m : OpeningMaterial21) :
    let a := arithmetic523 pivot g base layout words tower rep ext pre index variant domainNode
      allocateWeights allocateEvaluation
    ext (a.inactive (a.batch C gamma) m) = columnDotLift g.embedding (ext gamma) (inactiveLAt pivot g.inactive) C := by
  dsimp only
  change ext (ext.symm _) = _
  rw [ext.apply_symm_apply]
  change (∑ j : Fin 1024, ext (ext.symm (batchedLift g.order g.embedding (ext gamma) C j)) *
    g.embedding (rawVector g.order (inactiveLAt pivot g.inactive) j)) = _
  simp only [ext.apply_symm_apply]
  exact batch_functional_lift g.order g.embedding (ext gamma) (inactiveLAt pivot g.inactive) C

/-- The actual polymorphic round callback at the two reached dimensions. -/
theorem round1024_value23 (q w : Vec E 1024) :
    (fun k => ext (roundE23 ext (fun i => ext.symm (q i)) (fun i => ext.symm (w i)) k)) =
      ProtocolRecords.round (n:=256) w q := by
  funext k
  unfold roundE23
  rw [dite_eq_left (show (1024:Nat)=4*(1024/4) from rfl)]
  simp only [ext.apply_symm_apply]
  apply congrArg₂ (fun w q : Vec E 1024 => ProtocolRecords.round (n:=256) w q k)
  · funext i; rfl
  · funext i; rfl

theorem round256_value23 (q w : Vec E 256) :
    (fun k => ext (roundE23 ext (fun i => ext.symm (q i)) (fun i => ext.symm (w i)) k)) =
      ProtocolRecords.round (n:=64) w q := by
  funext k
  unfold roundE23
  rw [dite_eq_left (show (256:Nat)=4*(256/4) from rfl)]
  simp only [ext.apply_symm_apply]
  apply congrArg₂ (fun w q : Vec E 256 => ProtocolRecords.round (n:=64) w q k)
  · funext i; rfl
  · funext i; rfl

/-- The actual fold callback keeps the primal and quarter-scaled dual cases
separate, exactly as the program's false/true arguments require. -/
theorem fold_value23 (domainNode : Nat → E)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool) {n : Nat} (q : Vec E (4*n)) (alpha : E5) (dual : Bool) :
    (fun d => ext ((arithmetic523 pivot g base layout words tower rep ext pre index variant domainNode
      allocateWeights allocateEvaluation).fold (fun i => ext.symm (q i)) alpha dual d)) =
      (if dual then ProtocolRecords.dual (ext alpha) else ProtocolRecords.fold (ext alpha)) q := by
  funext d
  change ext (ext.symm _) = _
  rw [ext.apply_symm_apply]
  simp only [ext.apply_symm_apply]

/-- A program evaluation identity for the entire chosen opening arithmetic,
retaining both allocation failures, the folded-root prefix and query cuts. -/
theorem opening_evaluation23 (domainNode : Nat → E)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool) (m : Material5)
    (x : AspisRR.Public) (H : Hash) (semanticState : State) (attempt : Nat)
    (ctx : Context) (seed : State) :
    let a := liftArith521 (arithmetic523 pivot g base layout words tower rep ext pre index variant domainNode
      allocateWeights allocateEvaluation)
    eval H (openingCode a m x 2 semanticState attempt ctx seed) =
    let o := closedOpening6 a m x H 2 semanticState attempt ctx seed
    (o.reads x,o) := openingCode_eval _ m x H 2 semanticState attempt ctx seed


/-- The received sampler, the arithmetic Ready and the joint law use the
SAME accepted word pair. This is not an independent a/b tape assumption. -/
theorem joint_ready23 (maskSeed dSeed : State) (nMask nD : Nat)
    (t : ReceivedTape18 nMask nD) (raw : RawWords18) (payload : Nat → Bytes)
    (accepted : receivedPair18 maskSeed dSeed nMask nD t = some raw) :
    jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
      maskSeed dSeed nMask nD t =
    readySources23 pivot g base layout words tower
      ⟨payload,List.ofFn (fun i => (raw.1 i).val),List.ofFn (fun i => (raw.2 i).val)⟩ := by
  rw [ready_words23]
  unfold jointOf23 SerialSampler.forget
  rw [accepted]
  rfl

/-- Literal aOf23 success form of the positive coefficient identity. -/
theorem coefficient_received23 (maskSeed dSeed : State) (nMask nD : Nat)
    (t : ReceivedTape18 nMask nD) (a : ConcreteSources.A base 10)
    (_accepted : aOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
      maskSeed dSeed nMask nD t = some a)
    (d : TraceLinkP.RawOwn F base) (_hd : TraceLinkP.OwnDictionary base g d)
    (hphys : layout.phys = d.rows) (l : Fin 10) (j : Fin 1024) :
    coefficient g.order (balancedAt pivot g.inactive (ConcreteSources.aSource base 10 a (mLane l))) j =
      s2Conversion23 g base d (fun k =>
        balancedAt pivot g.inactive (ConcreteSources.aSource base 10 a (mLane l)) (layout.phys k)) j := by
  simp only [s2Conversion23,hphys,Equiv.apply_symm_apply]
  rfl


/-- Witness typing needs only typing of the compiled pre-helper trace.
The helper lane is unrestricted; dependent trace overwrites stay in base. -/
theorem witness_typed23 (hpre : pre ∈ typedColumns base) (lambda chi : F) :
    witnessAt23 pivot g pre index variant lambda chi ∈ typedColumns base := by
  intro l hl r
  have hn : l ≠ 26 := by intro h; subst l; change (26:Nat)<26 at hl; omega
  simp only [witnessAt23,ite_eq_right hn,TraceValidityP.adjustedTrace]
  split_ifs with ht
  · simp only [balanceAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    split_ifs
    · exact base.neg_mem (base.sum_mem (fun s _ => hpre l hl s))
    · exact hpre l hl r
  · exact hpre l hl r

def earlyPair23 (v : URecord F 22 × V F E 10 64 22) : F × Rounds F 10 :=
  (v.2.2.1.1,v.2.2.1.2.1)

theorem coordinates_early23 (full : Full F E 10 64 22) :
    earlyPair23 (recordCoordinates23 full) = (full.1.1,full.1.2.1) := by
  simp [earlyPair23,recordCoordinates23,injectU,uRecord]

theorem value_early23 (c : Public F E (SemanticChallenges22 F) 10 64 22)
    (T : Columns F 10) (hT : T ∈ typedColumns base)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g)) :
    let y := valueT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal c
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) T hT p
    earlyPair23 (y.1.val,y.2) =
      ((fullOf23 pivot g base terminal c T p).1.1,(fullOf23 pivot g base terminal c T p).1.2.1) := by
  dsimp only
  have hc := value_coordinates23 pivot g base terminal c T hT p
  dsimp only at hc
  rw [← hc,coordinates_early23]

/-- C(a) in valueT's coordinates, erasing ONLY UT's proof. The ten row
payloads are the program's actual received-answer-indexed output, with all
boundary, terminal and public refusals retained in the success premise. -/
theorem records_value_a_typed23 (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (m : Material21) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (later : PublicChallenges7)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (sampled : readySources23 pivot g base layout words tower m.ready = some p)
    (w26 : ∀ x, g.w 26 x = 0) :
    let a := liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)
    let z := arithmeticColumns23 pivot g base layout words tower rep pre index variant m
    let sc := (eval H (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem))).2
    let received := receivedPublic23 m.semantic sc later
    let c := challengeOf22 g rep ext queryPoint foldPoint received
    let T := instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint received
    ∀ hT : T ∈ typedColumns base,
    let y := valueT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal c
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) T hT p
    sc.cut = none →
    (rep (maskSum23 pivot g base layout words tower rep pre index variant m.ready m.semantic.helper),
      sc.rows.map Row4.payload) =
    (y.2.2.1.1,List.ofFn (fun i : Fin 10 =>
      (encodeQ23 (fun k => rep.symm (wireValues23 (y.2.2.1.2.1 i) k))).1)) := by
  dsimp only
  intro hT hs
  let a := liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)
  let z := arithmeticColumns23 pivot g base layout words tower rep pre index variant m
  let sc := (eval H (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem))).2
  let received := receivedPublic23 m.semantic sc later
  have hv := value_early23 pivot g base terminal
    (challengeOf22 g rep ext queryPoint foldPoint received)
    (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint received) hT p
  have h0 := congrArg Prod.fst hv
  have h1 := congrArg Prod.snd hv
  simp only [earlyPair23] at h0 h1
  rw [h0,h1]
  exact records_value_a23 pivot g base layout words tower rep ext pre index variant terminal
    queryPoint foldPoint earlyGuard m sem x H later p sampled w26 hs


/-- Byte parsing correctness for the early chart; source receipt attachment
is supplied separately by the program evaluation, not assumed here. -/
theorem decode_early23 (pub : Publication) (running : F) (rounds : Rounds F 10)
    (h14 : recordPayload23 pub 14 = (encodeQ23 (fun _ : Fin 1 => rep.symm running)).val)
    (hrounds : ∀ i : Fin 10, recordPayload23 pub (15+i.val) =
      (encodeQ23 (fun k => rep.symm (wireValues23 (rounds i) k))).val) :
    earlyPair23 (decodeRecords23 g base words rep ext pub) = (running,rounds) := by
  rw [decodeRecords23,coordinates_early23]
  change (rep (decodeQ23 1 (recordPayload23 pub 14) 0),
    (fun i : Fin 10 => valuesWire23 (fun k : Fin 28 => rep (decodeQ23 28 (recordPayload23 pub (15+i.val)) k)))) = _
  apply Prod.ext
  · rw [h14,decode_encodeQ23,rep.apply_symm_apply]
  · funext i
    change valuesWire23 (fun k => rep (decodeQ23 28 (recordPayload23 pub (15+i.val)) k)) = rounds i
    rw [hrounds i,decode_encodeQ23]
    simp only [rep.apply_symm_apply]
    exact wire_roundtrip23 (rounds i)

/-- The 21 publication assembly appends precisely the sumcheck row receipts;
opening records cannot change the earlier sublist. -/
theorem assemble_sumcheck_rows23 (o : Result6) (op : OpeningResult6) (qs : List Nat)
    (sc : SumResult4) (circ : CircleResult4)
    (hsc : o.priorResult.sumcheck = some sc) (hcirc : o.priorResult.circle = some circ) :
    ∃ beforeRows afterRows : List PublishedRecord8,
      (assemble8 o op qs).records = beforeRows ++
        sc.rows.map (fun z => PublishedRecord8.mk z.row z.payload) ++ afterRows ∧
      (∀ r ∈ beforeRows, r.row = 14) := by
  unfold assemble8
  simp only [Result4.rows,hsc,hcirc,Option.map_some,Option.getD_some,List.map_append]
  let beforeRows := o.priorResult.priorCall.privateRun.events.filterMap fun e => match e with
    | .ordinary (.query (.semantic _ r _ p) _ _ _ _) =>
        if r = 14 then some (PublishedRecord8.mk r p) else none
    | _ => none
  let afterRows := circ.rows.map (fun z => PublishedRecord8.mk z.row z.payload) ++
    (op.first.map (fun b => PublishedRecord8.mk b.row b.payload) ++
    op.second.toList.map (fun b => PublishedRecord8.mk b.row b.payload) ++
    op.queries.toList.map (fun q => PublishedRecord8.mk 31 q.payload))
  refine ⟨beforeRows,afterRows,?_,?_⟩
  · dsimp only [beforeRows,afterRows]
    simp only [List.append_assoc]
    rfl
  intro r hr
  dsimp only [beforeRows] at hr
  obtain ⟨e,he,hr⟩ := List.mem_filterMap.mp hr
  split at hr <;> try contradiction
  split at hr <;> try contradiction
  rename_i h
  cases hr
  exact h


theorem list_alpha23 (alpha : List Q4) (hlen : alpha.length = 10) :
    List.ofFn (fun i : Fin 10 => rep (alpha.getD i.val Semantic.zero)) = alpha.map rep := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_map,hlen]
  · intro i hi hj
    simp only [List.getElem_ofFn,List.getElem_map]
    have ha : i < alpha.length := by simpa only [List.length_map] using hj
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha,Option.getD_some]

/-- C(b) at W22 and the same received pair: actual row25/26 payloads and the
two actual circle points, with the coefficient chart only on extras/endpoints. -/
theorem records_value_b23 (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (m : Material21)
    (x : AspisRR.Public) (H : Hash) (later : PublicChallenges7) (cursor : Cursor4)
    (hlen : cursor.alpha.length = 10)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (sampled : readySources23 pivot g base layout words tower m.ready = some p) :
    let a := liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)
    let z := arithmeticColumns23 pivot g base layout words tower rep pre index variant m
    let circ := (eval H (circleCode a z x cursor)).2
    let received : PublicChallenges7 := {later with lambda := m.semantic.lambda,chi := m.semantic.chi,later := m.semantic.later,alpha := cursor.alpha,z0 := circ.z0,z1 := circ.z1}
    let c := challengeOf22 g rep ext queryPoint foldPoint received
    let full := fullOf23 pivot g base terminal c
      (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint received) p
    circ.rows.map Row4.payload =
      [(encodeQ23 (fun i => rep.symm (flattenClaims23 full.1.2.2 i))).1,
       (encodeQ23 (fun l => rep.symm (full.2.1 0 l))).1] ∧
    circ.z0 = circleSample4 false (((circ.rows[0]?).map Row4.squeezed).getD PVSim.Causal.zero) ∧
    circ.z1 = circleSample4 true (((circ.rows[1]?).map Row4.squeezed).getD PVSim.Causal.zero) := by
  dsimp only
  let a := liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)
  let z := arithmeticColumns23 pivot g base layout words tower rep pre index variant m
  let circ := (eval H (circleCode a z x cursor)).2
  let received : PublicChallenges7 := {later with lambda := m.semantic.lambda,chi := m.semantic.chi,later := m.semantic.later,alpha := cursor.alpha,z0 := circ.z0,z1 := circ.z1}
  have hC := columns_attachment23 pivot g base layout words tower rep ext pre index variant
    queryPoint foldPoint m.ready received p sampled
  unfold fullOf23
  rw [← hC]
  dsimp only [challengeOf22]
  unfold LateRowsPivot.fullRecord EarlyRows.honest LateRowsPivot.lateMap
  dsimp only [received]
  rw [list_alpha23 rep cursor.alpha hlen]
  exact circle_records23 pivot g base layout words tower rep pre index variant terminal earlyGuard z x H cursor


/-- Encoded vector version of the fold callback identity. -/
theorem fold_encoded23 (domainNode : Nat → E)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool) {n : Nat} (q : Vec E (4*n)) (alpha : E5) (dual : Bool) :
    (arithmetic523 pivot g base layout words tower rep ext pre index variant domainNode
      allocateWeights allocateEvaluation).fold (fun i => ext.symm (q i)) alpha dual =
      (fun d => ext.symm ((if dual then ProtocolRecords.dual (ext alpha)
        else ProtocolRecords.fold (ext alpha)) q d)) := by
  funext d
  apply ext.injective
  rw [ext.apply_symm_apply]
  exact congrFun (fold_value23 pivot g base layout words tower rep ext pre index variant domainNode
    allocateWeights allocateEvaluation q alpha dual) d

/-- C(c) fold pipeline, at the actual callback expressions used by rows29--31.
All vectors in this equation have COEFFICIENT indices. Root bytes and
allocation/query cuts are retained separately by opening_evaluation23. -/
theorem fold_pipeline23 (domainNode : Nat → E)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool) (q w : Vec E 1024) (alpha0 alpha1 : E5) :
    let a := arithmetic523 pivot g base layout words tower rep ext pre index variant domainNode
      allocateWeights allocateEvaluation
    let q0 : Vector5 1024 := fun i => ext.symm (q i)
    let w0 : Vector5 1024 := fun i => ext.symm (w i)
    let q1 := a.fold q0 alpha0 false
    let w1 := a.fold w0 alpha0 true
    ((fun k => ext (a.round q0 w0 k)),
      ((fun k => ext (a.round q1 w1 k)),(fun k => ext (a.fold q1 alpha1 false k)))) =
    (row29 (n:=64) w q,(row30 (n:=64) w q (ext alpha0),row31 (n:=64) q (ext alpha0) (ext alpha1))) := by
  dsimp only
  rw [fold_encoded23,fold_encoded23]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [fold_encoded23]
  simp only [Bool.false_eq_true,ite_false,ext.apply_symm_apply]
  apply Prod.ext
  · exact round1024_value23 ext q w
  · apply Prod.ext
    · exact round256_value23 ext (ProtocolRecords.fold (ext alpha0) q) (ProtocolRecords.dual (ext alpha0) w)
    · rfl


/-- Row labels are fixed by the existing program, including every successful
prefix. This metadata theorem does not assume any arithmetic values. -/
theorem sumcheck_labels23 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (n r : Nat) (cursor : Cursor4) (sc : SumResult4)
    (path : SumPath4 a columns sem x H n r cursor sc) (success : sc.cut = none) :
    sc.rows.map Row4.row = List.ofFn (fun i : Fin n => 15+r+i.val) := by
  induction path with
  | terminal => simp
  | boundary => cases success
  | extra => cases success
  | next n r cursor sc hb he hp ih =>
    have ht := ih success
    simpa only [prepend4,List.map_cons,rowAnswers4,List.ofFn_succ,Fin.val_zero,
      Fin.val_succ,Nat.add_zero,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      congrArg (List.cons (15+r)) ht

/-- An ordered public row table has an exact lookup at each of its indices. -/
theorem find_table23 (n start : Nat) (values : Fin n → Bytes) (i : Fin n) :
    (List.ofFn (fun j : Fin n => PublishedRecord8.mk (start+j.val) (values j))).find?
      (fun z => z.row == start+i.val) = some (PublishedRecord8.mk (start+i.val) (values i)) := by
  induction n generalizing start with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [List.ofFn_succ]
    · have hn : start ≠ start+j.succ.val := by simp only [Fin.val_succ]; omega
      simp only [List.ofFn_succ,List.find?_cons,Fin.val_zero,Nat.add_zero,
        show (start == start+j.succ.val) = false from beq_eq_false_iff_ne.mpr hn,ite_false]
      have hr : (fun k : Fin n => PublishedRecord8.mk (start+k.succ.val) (values k.succ)) =
          (fun k : Fin n => PublishedRecord8.mk ((start+1)+k.val) (values k.succ)) := by
        funext k; simp only [Fin.val_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      rw [hr]
      simpa only [Fin.val_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        ih (start+1) (fun k => values k.succ) j

/-- The two receipt projections jointly determine the record table. -/
theorem row_table23 (n start : Nat) (rs : List Row4) (values : Fin n → Bytes)
    (labels : rs.map Row4.row = List.ofFn (fun i : Fin n => start+i.val))
    (payloads : rs.map Row4.payload = List.ofFn values) :
    rs.map (fun z => PublishedRecord8.mk z.row z.payload) =
      List.ofFn (fun i : Fin n => PublishedRecord8.mk (start+i.val) (values i)) := by
  have hlen := congrArg List.length payloads
  simp only [List.length_map,List.length_ofFn] at hlen
  apply List.ext_getElem
  · simp only [List.length_map,List.length_ofFn,hlen]
  · intro i hi hj
    have hir : i < rs.length := by simpa only [List.length_map] using hi
    have hin : i < n := by omega
    have hn := congrArg (fun xs : List Nat => xs[i]?) labels
    have hp := congrArg (fun xs : List Bytes => xs[i]?) payloads
    simp only [List.getElem?_map,List.getElem?_eq_getElem hir,Option.map_some,
      List.getElem?_ofFn,dite_eq_left hin,Option.some.injEq] at hn hp
    simp only [List.getElem_map,List.getElem_ofFn,hn,hp]


/-- Publication lookup of the actual successful sumcheck payload table.
Only row LABELS are used to skip the prefix; no value equation is assumed
about other publication groups or opening/tree data. -/
theorem assemble_round_lookup23 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (cursor : Cursor4) (sc : SumResult4)
    (path : SumPath4 a columns sem x H 10 0 cursor sc) (success : sc.cut = none)
    (values : Fin 10 → Bytes) (payloads : sc.rows.map Row4.payload = List.ofFn values)
    (o : Result6) (op : OpeningResult6) (qs : List Nat) (circ : CircleResult4)
    (hsc : o.priorResult.sumcheck = some sc) (hcirc : o.priorResult.circle = some circ) (i : Fin 10) :
    recordPayload23 (assemble8 o op qs) (15+i.val) = values i := by
  obtain ⟨beforeRows,afterRows,hrecords,hbefore⟩ := assemble_sumcheck_rows23 o op qs sc circ hsc hcirc
  have ht := row_table23 10 15 sc.rows values
    (by simpa only [Nat.add_zero] using sumcheck_labels23 a columns sem x H 10 0 cursor sc path success) payloads
  have hnone : beforeRows.find? (fun r => r.row == 15+i.val) = none := by
    apply List.find?_eq_none.mpr
    intro r hr
    rw [hbefore r hr]
    simp [show (14:Nat) ≠ 15+i.val from by omega]
  unfold recordPayload23
  rw [hrecords,ht]
  simp only [List.find?_append,hnone,find_table23]
  rfl


/-- Rows27/28 are actual program receipts before either allocation can fail.
This all-branch metadata/operand identity supplies the first part of C(c);
endpoint1_value23 pivot and inactive_value23 pivot identify its two chosen field values. -/
theorem opening_first_records23 {D : Type} (a : Arith5 D) (m : Material5)
    (x : AspisRR.Public) (H : Hash) (semanticState : State) (attempt : Nat)
    (ctx : Context) (seed : State) :
    let material := restrictMaterial5 m
    let columns := a.columns material
    let op := (eval H (openingCode a m x 2 semanticState attempt ctx seed)).2
    ((op.first[0]?).map Block5.payload = some (a.encode (a.y1 columns material.z1)).val) ∧
    ((op.first[1]?).map Block5.payload = some (a.encode
      (fun _ : Fin 1 => a.inactive (a.batch columns
        (gammaSample5 (((op.first[0]?).map Block5.squeezed).getD PVSim.Causal.zero))) material)).val) := by
  dsimp only
  rw [openingCode_eval]
  unfold closedOpening6
  dsimp only
  simp only [ne_eq,not_true_eq_false,ite_false]
  split
  · exact ⟨rfl,rfl⟩
  · split
    · exact ⟨rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl⟩


/-- Symbolic retained C1 leaf readback for the selected encoder. No Merkle
recurrence is reduced, and no salt/digest or authentication path is erased. -/
theorem c1_leaf_value23 (domain : Nat → F × F) (x : AspisRR.Public) (H : Hash)
    (attempt : Nat) (w : Witness) (mask : MaskWords) (ds : List Nat)
    (salt1 salt2 : Nat → State) (i : Nat) (hi : i < 2^18) :
    let ready : Ready := ⟨eraseEncoder (encoderC123 pivot g base layout words tower rep pre index variant domain) w mask ds,
      salt1,salt2,mask.raw,ds⟩
    (openingData8 (bodyEvents3 x H (PVSim.PreludeJoin.input attempt ready) 18) .C1 i).leaf.payload =
      (c1Leaf23 pivot g base layout words tower rep pre index variant domain
        ⟨fun _ => [],mask.raw,ds⟩ i).val := by
  dsimp only
  rw [openingData8_leaf _ _ _ _ (body_leaf_readback8 x H _ 18 i (by simpa [PModel.width] using hi))]
  rfl

/-- Retained C2 leaf readback at the actual supplied padded helper, with the
same mask words used by arithmetic423 pivot/523. -/
theorem c2_leaf_value23 (domain : Nat → F × F) (x : AspisRR.Public) (H : Hash)
    (attempt : Nat) (ready : Ready) (hs : List Q4) (i : Nat) (hi : i < 2^18) :
    let enc : Semantic.EncodeC2 := fun r =>
      encodeC223 pivot g base layout words tower rep pre index variant domain (restrictReady21 r)
    let d := Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))
    (openingData8 (Semantic.tree x H d 18) .C2 i).leaf.payload =
      encodeC223 pivot g base layout words tower rep pre index variant domain (restrictReady21 ready) hs i := by
  dsimp only
  rw [openingData8_leaf _ _ _ _ (c2_retained_leaf11 x H _ 18 i (by simpa [PModel.width] using hi))]
  rfl

/-- Folded leaf payloads at every meaningful index, from the ACTUAL retained
folded tree. The coefficient vector q1 is never interpreted as physical rows. -/
theorem folded_leaf_value23 (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool) (q1 : Vector5 256)
    (x : AspisRR.Public) (H : Hash) (attempt : Nat) (salts : Nat → State)
    (i : Nat) (hi : i < 2^16) :
    let a := liftArith521 (arithmetic523 pivot g base layout words tower rep ext pre index variant g.node
      allocateWeights allocateEvaluation)
    let word : Vector5 (2^18) := fun j => ext.symm (lineEval (fun k => ext (q1 k)) (g.node j.val))
    let d : PModel.Input := ⟨attempt,fun j => (foldedPayload5 a word j).val,salts⟩
    (openingData8 (foldedEvents6 x H d 18) .folded i).leaf.payload =
      (encodeE23 (fun s : Fin 4 => ext.symm
        (lineEval (fun k => ext (q1 k)) (g.node (4*i+s.val))))).val := by
  dsimp only
  rw [openingData8_leaf _ _ _ _ (folded_retained_leaf11 x H _ 18 i
    (by simp only [PModel.width,Nat.sub_zero]; omega))]
  simp only [foldedPayload5,dite_eq_left hi]
  rfl


/-- The source's fallible evaluation callback produces exactly this word
on its successful allocation branch; no all-run allocation premise. -/
theorem evaluation_value23 (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool) (q1 : Vector5 256)
    (allocated : allocateEvaluation q1 = true) :
    (arithmetic523 pivot g base layout words tower rep ext pre index variant g.node
      allocateWeights allocateEvaluation).evaluate q1 =
      some (fun i => ext.symm (lineEval (fun k => ext (q1 k)) (g.node i.val))) := by
  simp only [arithmetic523,allocated,ite_true]

/-- The row30 program receipt includes the actual retained folded root,
followed by the seven coefficients; the decoder drops exactly its32 bytes. -/
theorem row30_root_payload23 {D : Type} (a : Arith5 D) (q1 w1 : Vector5 256)
    (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (before : State) :
    (eval H (blockCode5 before 30 (bytes (foldedRoot6 x H d 18) ++
      (a.encode (a.round q1 w1)).val))).2.payload =
    bytes (rootData8 (foldedEvents6 x H d 18) .folded) ++ (a.encode (a.round q1 w1)).val := by
  rw [blockCode5_eval,folded_retained_root11]
  rfl

/-- Every scanner-range folded query decodes to the coefficient-side line
value at node(4*floor(query/4)+s), at the actual retained tree payload. -/
theorem queried_folded_value23 (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool) (q1 : Vector5 256)
    (x : AspisRR.Public) (H : Hash) (attempt : Nat) (salts : Nat → State) (query : Fin (2^18)) :
    let a := liftArith521 (arithmetic523 pivot g base layout words tower rep ext pre index variant g.node
      allocateWeights allocateEvaluation)
    let word : Vector5 (2^18) := fun j => ext.symm (lineEval (fun k => ext (q1 k)) (g.node j.val))
    let d : PModel.Input := ⟨attempt,fun j => (foldedPayload5 a word j).val,salts⟩
    (fun s => ext (decodeE23 4
      (openingData8 (foldedEvents6 x H d 18) .folded (query.val/4)).leaf.payload s)) =
    (fun s : Fin 4 => lineEval (fun k => ext (q1 k)) (g.node (4*(query.val/4)+s.val))) := by
  dsimp only
  rw [folded_leaf_value23 pivot g base layout words tower rep ext pre index variant allocateWeights
    allocateEvaluation q1 x H attempt salts (query.val/4) (by have := query.isLt; omega)]
  rw [decode_encodeE23]
  funext s
  exact ext.apply_symm_apply _


/-- Fixed-width chunk extraction, symbolic in the number of chunks. This
prevents an opening parser proof from reducing an entire commitment word. -/
theorem chunk_at23 {X : Type} (enc : X → Bytes) (width : Nat)
    (hlen : ∀ x, (enc x).length = width) (n : Nat) (v : Fin n → X) (i : Fin n) :
    (((List.ofFn v).flatMap enc).drop (width*i.val)).take width = enc (v i) := by
  have ht (x : X) : (enc x).take width = enc x := by rw [← hlen x,List.take_length]
  have hd (x : X) (k : Nat) : (enc x).drop (width+k) = [] := by
    rw [← List.drop_drop]
    have he : (enc x).drop width = [] := by rw [← hlen x,List.drop_length]
    rw [he,List.drop_nil]
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [List.ofFn_succ,List.flatMap_cons,Fin.val_zero,Nat.mul_zero,List.drop_zero,
        List.take_append,hlen,Nat.sub_self,List.take_zero,List.append_nil,ht]
    · have hn : width*j.succ.val = width+width*j.val := by
        simp only [Fin.val_succ,Nat.mul_add,Nat.mul_one,Nat.add_comm]
      rw [List.ofFn_succ,List.flatMap_cons,hn,List.drop_append,hd]
      simp only [hlen,List.nil_append]
      have hsub : width+width*j.val-width=width*j.val := by omega
      rw [hsub]
      exact ih (fun k => v k.succ) j

theorem decode_rawQ23 (q : Q4) : decodeRawQ23 (rawQ23 q) = q :=
  Function.leftInverse_invFun rawQ_injective23 q

/-- Both sixteen-byte values of each C2 point-major pair are parsed exactly.
The parameter n is symbolic, and no field arithmetic is evaluated. -/
theorem decode_pairs23 (n : Nat) (v : Fin n → Q4 × Q4) (i : Fin n) :
    let bs := (List.ofFn v).flatMap (fun pair => rawQ23 pair.1 ++ rawQ23 pair.2)
    decodeRawQ23 ((bs.drop (32*i.val)).take 16) = (v i).1 ∧
    decodeRawQ23 ((bs.drop (32*i.val+16)).take 16) = (v i).2 := by
  dsimp only
  have hl (q : Q4) : (rawQ23 q).length = 16 := by simp [rawQ23,le]
  have ht (q : Q4) : (rawQ23 q).take 16 = rawQ23 q := by rw [← hl q,List.take_length]
  have hd (q : Q4) : (rawQ23 q).drop 16 = [] := by rw [← hl q,List.drop_length]
  have hm : min (16:Nat) 32 = 16 := by decide
  have hm2 : min (16:Nat) (32-16) = 16 := by decide
  have h := chunk_at23 (fun pair : Q4 × Q4 => rawQ23 pair.1 ++ rawQ23 pair.2) 32
    (fun pair => by simp [hl]) n v i
  constructor
  · have he := congrArg (List.take 16) h
    simp only [List.take_take,List.take_append,hl,Nat.sub_self,List.take_zero,List.append_nil,ht,hm] at he
    rw [he,decode_rawQ23]
  · have he := congrArg (fun bs : Bytes => (bs.drop 16).take 16) h
    simp only [List.drop_take,List.take_take,List.drop_append,hl,List.drop_length,
      Nat.sub_self,List.drop_zero,List.nil_append,ht,hd,hm2] at he
    rw [← List.drop_drop,he,decode_rawQ23]


/-- Concrete C2 parsing: both four-limb values at each stored point. The
helper's input cells use phys.symm; each evaluated polynomial uses c.order. -/
theorem c2_decoded_values23 (domain : Nat → F × F) (r : Ready21) (hs : List Q4)
    (i : Nat) (s : Fin 4) :
    let C := columnsAt23 pivot g base layout words tower pre index variant r 0 0
    let helper : Column F 10 := fun row => rep (hs.getD (layout.phys.symm row).val Semantic.zero)
    let point := domain (4*i+s.val)
    let bs := encodeC223 pivot g base layout words tower rep pre index variant domain r hs i
    rep (decodeRawQ23 ((bs.drop (32*s.val)).take 16)) =
      circleL point.1 point.2 (coefficient g.order helper) ∧
    rep (decodeRawQ23 ((bs.drop (32*s.val+16)).take 16)) =
      circleL point.1 point.2 (coefficient g.order (C 27)) := by
  dsimp only
  let C := columnsAt23 pivot g base layout words tower pre index variant r 0 0
  let helper : Column F 10 := fun row => rep (hs.getD (layout.phys.symm row).val Semantic.zero)
  let v : Fin 4 → Q4 × Q4 := fun k =>
    let point := domain (4*i+k.val)
    (rep.symm (circleL point.1 point.2 (coefficient g.order helper)),
     rep.symm (circleL point.1 point.2 (coefficient g.order (C 27))))
  have hb : encodeC223 pivot g base layout words tower rep pre index variant domain r hs i =
      (List.ofFn v).flatMap (fun pair => rawQ23 pair.1 ++ rawQ23 pair.2) := by
    simp only [encodeC223,List.ofFn_eq_map,List.flatMap_map,Function.comp_def]
    rfl
  rw [hb]
  have hv := decode_pairs23 4 v s
  exact ⟨(congrArg rep hv.1).trans (rep.apply_symm_apply _),
    (congrArg rep hv.2).trans (rep.apply_symm_apply _)⟩


/-- Positive realization of the tenth-pass diagnostic. The same legitimate
A value now has S2 coefficient1=1, at physical row64. This is a raw accepted
word realization, not an assertion of a complete passing oracle execution.
ADDED premises `hp1 : pivot ≠ physicalRow 1` and `hp64 : pivot ≠ physicalRow 64` (mask-only A-column
family; old statement used physicalRow 1, 64 ≠ zeroRow by computation). -/
theorem diagnostic_positive23 (d : TraceLinkP.RawOwn F base)
    (hd : TraceLinkP.OwnDictionary base g d)
    (hp1 : pivot ≠ TraceModelP.physicalRow 1) (hp64 : pivot ≠ TraceModelP.physicalRow 64) :
    ∃ raw : RawWords18,
      (sourceEquiv23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) base layout words tower raw).1 = diagnosticA22 base ∧
      (sourceEquiv23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) base layout words tower raw).2.1 = 0 ∧
      coefficient g.order (balancedAt pivot g.inactive (ConcreteSources.aSource base 10
        (sourceEquiv23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) base layout words tower raw).1 16)) 1 = 1 := by
  let e := sourceEquiv23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) base layout words tower
  let raw := e.symm (diagnosticA22 base,(0,0))
  have ha : (e raw).1 = diagnosticA22 base := congrArg Prod.fst (e.apply_symm_apply _)
  refine ⟨raw,ha,congrArg (fun x => x.2.1) (e.apply_symm_apply _),?_⟩
  change coefficient g.order (balancedAt pivot g.inactive (ConcreteSources.aSource base 10 (e raw).1 16)) 1 = 1
  rw [ha]
  change balancedAt pivot g.inactive (ConcreteSources.aSource base 10 (diagnosticA22 base) 16) (g.order 1) = 1
  rw [dictionary_chart22 g base d hd (1 : Fin 1024) 64 source_s2_one22]
  exact (diagnostic_m_cells22 pivot g base hp1 hp64).2

/-- Join the concrete C2 parser to the ACTUAL retained C2 tree payload,
for every leaf index and both published secure lanes. -/
theorem opened_c2_values23 (domain : Nat → F × F) (x : AspisRR.Public) (H : Hash)
    (attempt : Nat) (ready : Ready) (hs : List Q4) (i : Nat) (hi : i < 2^18) (s : Fin 4) :
    let enc : Semantic.EncodeC2 := fun r =>
      encodeC223 pivot g base layout words tower rep pre index variant domain (restrictReady21 r)
    let d := Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))
    let C := columnsAt23 pivot g base layout words tower pre index variant (restrictReady21 ready) 0 0
    let helper : Column F 10 := fun row => rep (hs.getD (layout.phys.symm row).val Semantic.zero)
    let point := domain (4*i+s.val)
    let bs := (openingData8 (Semantic.tree x H d 18) .C2 i).leaf.payload
    rep (decodeRawQ23 ((bs.drop (32*s.val)).take 16)) =
      circleL point.1 point.2 (coefficient g.order helper) ∧
    rep (decodeRawQ23 ((bs.drop (32*s.val+16)).take 16)) =
      circleL point.1 point.2 (coefficient g.order (C 27)) := by
  dsimp only
  rw [c2_leaf_value23 pivot g base layout words tower rep pre index variant domain x H attempt ready hs i hi]
  exact c2_decoded_values23 pivot g base layout words tower rep pre index variant domain (restrictReady21 ready) hs i s


/-- C(a) with the 23 decoder LITERALLY in its premises: one received tape,
its accepted raw words and its joint output. Ready receives those same words;
the conclusion is the actual sumcheck program at W22 and challengeOf22. -/
theorem records_value_a_received23 (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (material : Material21) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (later : PublicChallenges7)
    (maskSeed dSeed : State) (nMask nD : Nat) (t : ReceivedTape18 nMask nD) (raw : RawWords18)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (accepted : receivedPair18 maskSeed dSeed nMask nD t = some raw)
    (joint : jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
      maskSeed dSeed nMask nD t = some p) (w26 : ∀ x, g.w 26 x = 0) :
    let m : Material21 := {material with ready := ⟨material.ready.payload,
      List.ofFn (fun i => (raw.1 i).val),List.ofFn (fun i => (raw.2 i).val)⟩}
    let a := liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)
    let z := arithmeticColumns23 pivot g base layout words tower rep pre index variant m
    let sc := (eval H (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem))).2
    let received := receivedPublic23 m.semantic sc later
    let c := challengeOf22 g rep ext queryPoint foldPoint received
    let T := instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint received
    ∀ hT : T ∈ typedColumns base,
    let y := valueT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal c
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) T hT p
    sc.cut = none →
    (rep (maskSum23 pivot g base layout words tower rep pre index variant m.ready m.semantic.helper),
      sc.rows.map Row4.payload) =
    (y.2.2.1.1,List.ofFn (fun i : Fin 10 =>
      (encodeQ23 (fun k => rep.symm (wireValues23 (y.2.2.1.2.1 i) k))).1)) := by
  have hs := joint_ready23 pivot g base layout words tower maskSeed dSeed nMask nD t raw
    material.ready.payload accepted
  rw [joint] at hs
  exact records_value_a_typed23 pivot g base layout words tower rep ext pre index variant terminal
    queryPoint foldPoint earlyGuard _ sem x H later p hs.symm w26


/-- Canonical base limbs of original C1 openings have an exact byte inverse. -/
theorem decode_limb23 (limb : Fin 2147483647) :
    decodeLimb23 (le limb.val 4) = limb :=
  Function.leftInverse_invFun le4_injective23 limb

/- Remaining, per proof:
C(c): join all actual assembled row27--31 decoded values to fullOf23/valueT;
row30_root_payload23 already retains the real folded-root prefix. C(d): join
the per-tree leaf readbacks through concatenated event histories and all22
published openings, with native base/domain/field and helper-padding transport.
No complete records_value or ComposeObligations instance is asserted.

Satisfiability: public shapes, CountShape809, zero-row exclusion, physical and
S2 dictionaries are public source attachments. No PhysicalOrder remains.
CanonicalWords18/TowerBasis, field representations, native pre-helper typing,
selected weights pivot/shift/domain identifications, validity/degree and the diagonal
stop bound remain named representation/source/law work. witness_typed23 pivot
supplies W typing from typed pre. No all-oracle/run success predicate is added.
Sampler exhaustion and helper poles remain possible; helper/padding/check
success, allocation decisions and public/query guards are pointwise. The full
real-shaped joint fixture remains with the linking lane.

Terminal inventory is unchanged: entropyOS, entropyZero, reservation;
helperPublic; padding, helperLength, helperSum; boundary0--9; terminal;
weightsAllocation, evaluationAllocation (20 tags total). Mathematical validity
and degree are not silently promoted to native/program exclusion theorems.
The9 public refusal tags remain distinct; no terminal tag is silently retried.
-/
end Arithmetic
end PTOP.ComposeArithmetic23P

#print axioms PTOP.ComposeArithmetic23P.TraceLayoutObligation23
#print axioms PTOP.ComposeArithmetic23P.tracePartition23
#print axioms PTOP.ComposeArithmetic23P.layout_counts23
#print axioms PTOP.ComposeArithmetic23P.traceEquiv23
#print axioms PTOP.ComposeArithmetic23P.mEquiv23
#print axioms PTOP.ComposeArithmetic23P.sourceEquiv23
#print axioms PTOP.ComposeArithmetic23P.a_m23
#print axioms PTOP.ComposeArithmetic23P.a_g23
#print axioms PTOP.ComposeArithmetic23P.a_d23
#print axioms PTOP.ComposeArithmetic23P.b_trace23
#print axioms PTOP.ComposeArithmetic23P.b_padding23
#print axioms PTOP.ComposeArithmetic23P.discarded_trace23
#print axioms PTOP.ComposeArithmetic23P.jointEquiv23
#print axioms PTOP.ComposeArithmetic23P.bEquiv23
#print axioms PTOP.ComposeArithmetic23P.aOf23
#print axioms PTOP.ComposeArithmetic23P.bOf23
#print axioms PTOP.ComposeArithmetic23P.jointOf23
#print axioms PTOP.ComposeArithmetic23P.sourceBalanced23
#print axioms PTOP.ComposeArithmetic23P.joint_fibre23
#print axioms PTOP.ComposeArithmetic23P.jointBalanced23
#print axioms PTOP.ComposeArithmetic23P.aBalanced23
#print axioms PTOP.ComposeArithmetic23P.bBalanced23
#print axioms PTOP.ComposeArithmetic23P.joint_none23
#print axioms PTOP.ComposeArithmetic23P.joint_marginals23
#print axioms PTOP.ComposeArithmetic23P.received_attempt_public_law23
#print axioms PTOP.ComposeArithmetic23P.physicalChart23
#print axioms PTOP.ComposeArithmetic23P.layoutR23
#print axioms PTOP.ComposeArithmetic23P.coefficientIndex23
#print axioms PTOP.ComposeArithmetic23P.s2Conversion23
#print axioms PTOP.ComposeArithmetic23P.s2_index23
#print axioms PTOP.ComposeArithmetic23P.coefficient_ok23
#print axioms PTOP.ComposeArithmetic23P.coefficient_draw23
#print axioms PTOP.ComposeArithmetic23P.padding_ok23
#print axioms PTOP.ComposeArithmetic23P.rawQ23
#print axioms PTOP.ComposeArithmetic23P.encodeQ23
#print axioms PTOP.ComposeArithmetic23P.encodeE23
#print axioms PTOP.ComposeArithmetic23P.chunks_injective23
#print axioms PTOP.ComposeArithmetic23P.le4_injective23
#print axioms PTOP.ComposeArithmetic23P.rawQ_injective23
#print axioms PTOP.ComposeArithmetic23P.wide_injective23
#print axioms PTOP.ComposeArithmetic23P.encodeQ_injective23
#print axioms PTOP.ComposeArithmetic23P.decodeQ23
#print axioms PTOP.ComposeArithmetic23P.decode_encodeQ23
#print axioms PTOP.ComposeArithmetic23P.rawE23
#print axioms PTOP.ComposeArithmetic23P.rawE_injective23
#print axioms PTOP.ComposeArithmetic23P.encodeE_injective23
#print axioms PTOP.ComposeArithmetic23P.decodeE23
#print axioms PTOP.ComposeArithmetic23P.decode_encodeE23
#print axioms PTOP.ComposeArithmetic23P.decodeRawQ23
#print axioms PTOP.ComposeArithmetic23P.decodeLimb23
#print axioms PTOP.ComposeArithmetic23P.wireValues23
#print axioms PTOP.ComposeArithmetic23P.valuesWire23
#print axioms PTOP.ComposeArithmetic23P.parseRaw23
#print axioms PTOP.ComposeArithmetic23P.parseRaw_words23
#print axioms PTOP.ComposeArithmetic23P.readySources23
#print axioms PTOP.ComposeArithmetic23P.readyPair23
#print axioms PTOP.ComposeArithmetic23P.witnessAt23
#print axioms PTOP.ComposeArithmetic23P.columnsAt23
#print axioms PTOP.ComposeArithmetic23P.helperClear23
#print axioms PTOP.ComposeArithmetic23P.helper23
#print axioms PTOP.ComposeArithmetic23P.padding23
#print axioms PTOP.ComposeArithmetic23P.maskSum23
#print axioms PTOP.ComposeArithmetic23P.encodeC223
#print axioms PTOP.ComposeArithmetic23P.ArithmeticColumns23
#print axioms PTOP.ComposeArithmetic23P.arithmeticColumns23
#print axioms PTOP.ComposeArithmetic23P.oracle23
#print axioms PTOP.ComposeArithmetic23P.interpolate23
#print axioms PTOP.ComposeArithmetic23P.arithmetic423
#print axioms PTOP.ComposeArithmetic23P.openingPublic23
#print axioms PTOP.ComposeArithmetic23P.roundE23
#print axioms PTOP.ComposeArithmetic23P.arithmetic523
#print axioms PTOP.ComposeArithmetic23P.pass23
#print axioms PTOP.ComposeArithmetic23P.wire_roundtrip23
#print axioms PTOP.ComposeArithmetic23P.interpolate_value23
#print axioms PTOP.ComposeArithmetic23P.round_polynomial23
#print axioms PTOP.ComposeArithmetic23P.initial_value23
#print axioms PTOP.ComposeArithmetic23P.roundRecords23
#print axioms PTOP.ComposeArithmetic23P.round_records_zero23
#print axioms PTOP.ComposeArithmetic23P.round_records_cons23
#print axioms PTOP.ComposeArithmetic23P.sumcheck_records23
#print axioms PTOP.ComposeArithmetic23P.sumcheck_evaluation23
#print axioms PTOP.ComposeArithmetic23P.columns_off_helper23
#print axioms PTOP.ComposeArithmetic23P.row14_congr23
#print axioms PTOP.ComposeArithmetic23P.row14_helper_blind23
#print axioms PTOP.ComposeArithmetic23P.row14_payload23
#print axioms PTOP.ComposeArithmetic23P.ready_words23
#print axioms PTOP.ComposeArithmetic23P.witness_attachment23
#print axioms PTOP.ComposeArithmetic23P.columns_attachment23
#print axioms PTOP.ComposeArithmetic23P.recordCoordinates23
#print axioms PTOP.ComposeArithmetic23P.fullOf23
#print axioms PTOP.ComposeArithmetic23P.value_coordinates23
#print axioms PTOP.ComposeArithmetic23P.recordPayload23
#print axioms PTOP.ComposeArithmetic23P.openingPayload23
#print axioms PTOP.ComposeArithmetic23P.unembed23
#print axioms PTOP.ComposeArithmetic23P.decodedFull23
#print axioms PTOP.ComposeArithmetic23P.decodeRecords23
#print axioms PTOP.ComposeArithmetic23P.c1Leaf23
#print axioms PTOP.ComposeArithmetic23P.encoderC123
#print axioms PTOP.ComposeArithmetic23P.encoderC1_value23
#print axioms PTOP.ComposeArithmetic23P.instance23
#print axioms PTOP.ComposeArithmetic23P.pass_instance23
#print axioms PTOP.ComposeArithmetic23P.semantic_helper_received23
#print axioms PTOP.ComposeArithmetic23P.receivedPublic23
#print axioms PTOP.ComposeArithmetic23P.records_value_a23
#print axioms PTOP.ComposeArithmetic23P.flattenClaims23
#print axioms PTOP.ComposeArithmetic23P.circle_records23
#print axioms PTOP.ComposeArithmetic23P.endpoint1_value23
#print axioms PTOP.ComposeArithmetic23P.inactive_value23
#print axioms PTOP.ComposeArithmetic23P.round1024_value23
#print axioms PTOP.ComposeArithmetic23P.round256_value23
#print axioms PTOP.ComposeArithmetic23P.fold_value23
#print axioms PTOP.ComposeArithmetic23P.opening_evaluation23
#print axioms PTOP.ComposeArithmetic23P.joint_ready23
#print axioms PTOP.ComposeArithmetic23P.coefficient_received23
#print axioms PTOP.ComposeArithmetic23P.witness_typed23
#print axioms PTOP.ComposeArithmetic23P.earlyPair23
#print axioms PTOP.ComposeArithmetic23P.coordinates_early23
#print axioms PTOP.ComposeArithmetic23P.value_early23
#print axioms PTOP.ComposeArithmetic23P.records_value_a_typed23
#print axioms PTOP.ComposeArithmetic23P.decode_early23
#print axioms PTOP.ComposeArithmetic23P.assemble_sumcheck_rows23
#print axioms PTOP.ComposeArithmetic23P.list_alpha23
#print axioms PTOP.ComposeArithmetic23P.records_value_b23
#print axioms PTOP.ComposeArithmetic23P.fold_encoded23
#print axioms PTOP.ComposeArithmetic23P.fold_pipeline23
#print axioms PTOP.ComposeArithmetic23P.sumcheck_labels23
#print axioms PTOP.ComposeArithmetic23P.find_table23
#print axioms PTOP.ComposeArithmetic23P.row_table23
#print axioms PTOP.ComposeArithmetic23P.assemble_round_lookup23
#print axioms PTOP.ComposeArithmetic23P.opening_first_records23
#print axioms PTOP.ComposeArithmetic23P.c1_leaf_value23
#print axioms PTOP.ComposeArithmetic23P.c2_leaf_value23
#print axioms PTOP.ComposeArithmetic23P.folded_leaf_value23
#print axioms PTOP.ComposeArithmetic23P.evaluation_value23
#print axioms PTOP.ComposeArithmetic23P.row30_root_payload23
#print axioms PTOP.ComposeArithmetic23P.queried_folded_value23
#print axioms PTOP.ComposeArithmetic23P.chunk_at23
#print axioms PTOP.ComposeArithmetic23P.decode_rawQ23
#print axioms PTOP.ComposeArithmetic23P.decode_pairs23
#print axioms PTOP.ComposeArithmetic23P.c2_decoded_values23
#print axioms PTOP.ComposeArithmetic23P.diagnostic_positive23
#print axioms PTOP.ComposeArithmetic23P.opened_c2_values23
#print axioms PTOP.ComposeArithmetic23P.records_value_a_received23
#print axioms PTOP.ComposeArithmetic23P.decode_limb23
