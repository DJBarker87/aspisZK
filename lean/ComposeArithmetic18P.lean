import ComposeArithmetic17P
import ConcreteSources2
import ConcreteSources2Pivot
/- Pass 36 pivot port of lean/ComposeArithmetic18.lean (sha256 78c4f255cf56ac10): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Seventh pass, item 2: the audited concrete-source decoder.
The public trace-position and padding-order obligations below are parameters,
not a refinement of the client's eligibility code. No independent tape split
is asserted: both projections use the same pair of full received-answer tapes.
M/G/D retain EVERY row, including the source's dependent row; only the later
specification balances/overwrites that row. Exactly sixteen accepted TRACE
draws are forgotten. All draws must succeed before any projection occurs.
Item 3 (arithmetic callbacks and records) remains open. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeArithmetic18P
variable (pivot : Fin 10 → Bool)
local infix:25 " ≃ₑ " => _root_.Equiv
set_option autoImplicit false
open LinkModel LinkModelPivot SpecAttemptPivot
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

section Transport
variable {T V Y D : Type} [Fintype T] [Fintype D]

/-- Bijective output transport preserves each fibre, without enumerating it. -/
theorem map_fibre18 (o : T → Option V) (e : V ≃ₑ Y) (y : Y) :
    Nat.card {t // (o t).map e = some y} =
      Nat.card {t // o t = some (e.symm y)} := by
  have h (t : T) : (o t).map e = some y ↔ o t = some (e.symm y) := by
    cases o t <;> simp [← e.eq_symm_apply]
  exact Nat.card_congr
    { toFun := fun t => ⟨t.val, (h _).mp t.property⟩
      invFun := fun t => ⟨t.val, (h _).mpr t.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem map_balanced18 (o : T → Option V) (e : V ≃ₑ Y)
    (h : ∀ v w, Nat.card {t // o t = some v} = Nat.card {t // o t = some w})
    (y z : Y) :
    Nat.card {t // (o t).map e = some y} =
      Nat.card {t // (o t).map e = some z} := by
  rw [map_fibre18, map_fibre18]; exact h _ _
end Transport

/-- Consecutive slices; unlike a cardinality-chosen bijection this fixes order. -/
def split18 (a b : Nat) {X : Type} :
    (Fin (a+b) → X) ≃ₑ (Fin a → X) × (Fin b → X) :=
  SerialSampler.splitCoordinates finSumFinEquiv

/-- Offsets 0, 3803, 14043, 18139, 21375 in this exact order. -/
def blocks18 {X : Type} : (Fin 21375 → X) ≃ₑ
    (Fin 3803 → X) × (Fin 10240 → X) × (Fin 4096 → X) × (Fin 3236 → X) :=
  (split18 3803 17572).trans (Equiv.prodCongr (Equiv.refl _)
    ((split18 10240 7332).trans (Equiv.prodCongr (Equiv.refl _) (split18 4096 3236))))

/-- Exact slice arithmetic, symbolic in the index (no array enumeration). -/
theorem blocks_values18 {X : Type} (w : Fin 21375 → X) :
    (∀ i : Fin 3803, (blocks18 w).1 i = w ⟨i.val,by omega⟩) ∧
    (∀ i : Fin 10240, (blocks18 w).2.1 i = w ⟨3803+i.val,by omega⟩) ∧
    (∀ i : Fin 4096, (blocks18 w).2.2.1 i = w ⟨14043+i.val,by omega⟩) ∧
    (∀ i : Fin 3236, (blocks18 w).2.2.2 i = w ⟨18139+i.val,by omega⟩) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro i
    apply congrArg w
    apply Fin.ext
    change 3803 + (10240 + i.val) = 14043 + i.val
    omega
  · intro i
    apply congrArg w
    apply Fin.ext
    change 3803 + (10240 + (4096 + i.val)) = 18139 + i.val
    omega

section Layout
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22) (base : Subfield F)
  (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)

abbrev TraceDraw18 := Σ l : Fin 16, {r : TraceRows // r ∈ elig l ∨ r = dep l}
abbrev TraceFree18 := Σ l : Fin 16, elig l
abbrev PaddingRows18 := (allInactive pivot c).erase pivot

/-- Linking-lane obligation: establish these maps from the client's public
eligibility/row enumeration. Each lane's dependent cell occurs exactly once,
is excluded from elig, and its draw is still sampled. The map is fixed by
public elig/dep and row order, never by masks, witness or received answers.
The only within-lane order supplied here is the parameter position itself;
its agreement with the client's scan is explicitly NOT proved here. -/
structure TraceLayoutObligation18 where
  dependent : TraceDependentCells pivot c elig dep
  position : TraceDraw18 elig dep ≃ₑ Fin 3803
  columnMajor : ∀ x y : TraceDraw18 elig dep,
    x.1.val < y.1.val → (position x).val < (position y).val
  paddingOrder : Fin 809 ≃ₑ PaddingRows18 pivot c
  paddingIncreasing : ∀ i j : Fin 809, i.val < j.val →
    (c.order.symm (paddingOrder i).val).val < (c.order.symm (paddingOrder j).val).val

/-- The actual base representation, rather than an arbitrary permutation of
field values. Existence for the chosen prime subfield is a representation
obligation; balance uses only the bijection. -/
structure CanonicalWords18 where
  decode : SerialSampler.FieldValue ≃ₑ base
  value : ∀ w, (decode w : F) = (w.val : F)

variable (layout : TraceLayoutObligation18 pivot c elig dep)

def tracePartition18 : TraceFree18 elig ⊕ Fin 16 ≃ₑ TraceDraw18 elig dep where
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
theorem layout_counts18 : (∑ l, (elig l).card) = 3787 ∧
    (PaddingRows18 pivot c).card = 809 := by
  have ht := Fintype.card_congr
    ((tracePartition18 pivot c elig dep layout).trans layout.position)
  have hp := Fintype.card_congr layout.paddingOrder
  simp only [Fintype.card_sum, TraceFree18, Fintype.card_sigma,
    Fintype.card_coe, Fintype.card_fin] at ht
  simp only [Fintype.card_fin, Fintype.card_coe] at hp
  exact ⟨by omega, hp.symm⟩

/-- Re-index trace draws, then separate exactly one discarded draw per lane. -/
def traceEquiv18 {X : Type} : (Fin 3803 → X) ≃ₑ
    (∀ l, elig l → X) × (Fin 16 → X) :=
  (SerialSampler.splitCoordinates ((tracePartition18 pivot c elig dep layout).trans layout.position)).trans
    (Equiv.prodCongr
      { toFun := fun f l r => f ⟨l,r⟩
        invFun := fun f x => f x.1 x.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (Equiv.refl _))

/-- Ten column-major full base columns, including all dependent source rows. -/
def mEquiv18 : (Fin 10240 → base) ≃ₑ (Fin 10 → TraceRows → base) :=
  (SerialSampler.groupTape 10 1024).trans
    (Equiv.piCongrRight (fun _ => SerialSampler.reindex c.order))

/-- Consecutive quartic coordinates, low tower coordinate first. -/
def quarticEquiv18 {R : Type} (n : Nat) (rows : Fin n ≃ₑ R)
    (tower : TowerBasis base) : (Fin (n*4) → base) ≃ₑ (R → F) :=
  (SerialSampler.groupTape n 4).trans
    ((SerialSampler.reindex rows).trans
      (Equiv.piCongrRight (fun _ => tower.coords.toEquiv.symm)))

/-- Pure reassociation, with no arithmetic or coordinate permutation hidden. -/
def arrange18 {T M G P D Z : Type} :
    (((T × Z) × M × G × P) × D) ≃ₑ ((M × G × D) × ((T × P) × Z)) where
  toFun x := ((x.1.2.1,x.1.2.2.1,x.2),((x.1.1.1,x.1.2.2.2),x.1.1.2))
  invFun x := (((x.2.1.1,x.2.2),x.1.1,x.1.2.1,x.2.1.2),x.1.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

abbrev RawWords18 := (Fin 21375 → SerialSampler.FieldValue) ×
  (Fin 4096 → SerialSampler.FieldValue)

/-- Audited decoder as a BIJECTION before the sixteen dependent trace draws
are discarded. G uses mask[14043,18139); D uses its own stream, never mask.
Padding is lane 26 on the 809 non-dependent inactive rows. -/
def sourceEquiv18 (words : CanonicalWords18 base) (tower : TowerBasis base) :
    RawWords18 ≃ₑ ConcreteSources.A base 10 ×
      (BIndependent pivot c base elig × (Fin 16 → base)) :=
  (Equiv.prodCongr
    (Equiv.piCongrRight (fun _ => words.decode))
    (Equiv.piCongrRight (fun _ => words.decode))).trans
  ((Equiv.prodCongr
    ((blocks18).trans
      (Equiv.prodCongr (traceEquiv18 pivot c elig dep layout)
        (Equiv.prodCongr (mEquiv18 c base)
          (Equiv.prodCongr (quarticEquiv18 base 1024 c.order tower)
            (quarticEquiv18 base 809 layout.paddingOrder tower)))))
    (quarticEquiv18 base 1024 c.order tower)).trans arrange18)

/-- Typed mask slices, still in the exact received order. -/
def maskBlocks18 (words : CanonicalWords18 base) (raw : RawWords18) :=
  blocks18 (fun i => words.decode (raw.1 i))

/-- M is column-major over ALL 1024 rows. The chosen public c.order is
also the row re-indexing used below for G/D; its client attachment is not
inferred by a cardinality argument. -/
theorem a_m18 (words : CanonicalWords18 base) (tower : TowerBasis base)
    (raw : RawWords18) (j : Fin 10) (r : TraceRows) :
    (sourceEquiv18 pivot c base elig dep layout words tower raw).1.1 j r =
      (maskBlocks18 base words raw).2.1 (finProdFinEquiv (j,c.order.symm r)) := rfl

theorem a_g18 (words : CanonicalWords18 base) (tower : TowerBasis base)
    (raw : RawWords18) (r : TraceRows) (k : Fin 4) :
    tower.coords ((sourceEquiv18 pivot c base elig dep layout words tower raw).1.2.1 r) k =
      (maskBlocks18 base words raw).2.2.1 (finProdFinEquiv (c.order.symm r,k)) := by
  exact congrFun (tower.coords.apply_symm_apply _) k

theorem a_d18 (words : CanonicalWords18 base) (tower : TowerBasis base)
    (raw : RawWords18) (r : TraceRows) (k : Fin 4) :
    tower.coords ((sourceEquiv18 pivot c base elig dep layout words tower raw).1.2.2 r) k =
      words.decode (raw.2 (finProdFinEquiv (c.order.symm r,k))) := by
  exact congrFun (tower.coords.apply_symm_apply _) k

/-- The kept trace cell reads its stipulated draw, not its lane dependent. -/
theorem b_trace18 (words : CanonicalWords18 base) (tower : TowerBasis base)
    (raw : RawWords18) (l : Fin 16) (r : elig l) :
    (sourceEquiv18 pivot c base elig dep layout words tower raw).2.1.1 l r =
      (maskBlocks18 base words raw).1
        (layout.position ⟨l,⟨r.val,Or.inl r.property⟩⟩) := rfl

theorem b_padding18 (words : CanonicalWords18 base) (tower : TowerBasis base)
    (raw : RawWords18) (r : PaddingRows18 pivot c) (k : Fin 4) :
    tower.coords ((sourceEquiv18 pivot c base elig dep layout words tower raw).2.1.2 r) k =
      (maskBlocks18 base words raw).2.2.2
        (finProdFinEquiv (layout.paddingOrder.symm r,k)) := by
  exact congrFun (tower.coords.apply_symm_apply _) k

/-- These are the sixteen accepted draws later forgotten, one for each lane. -/
theorem discarded_trace18 (words : CanonicalWords18 base) (tower : TowerBasis base)
    (raw : RawWords18) (l : Fin 16) :
    (sourceEquiv18 pivot c base elig dep layout words tower raw).2.2 l =
      (maskBlocks18 base words raw).1 (layout.position ⟨l,⟨dep l,Or.inr rfl⟩⟩) := rfl

/-- The sixteen-draw projection is performed after full two-stream success. -/
def jointEquiv18 (words : CanonicalWords18 base) (tower : TowerBasis base) :
    RawWords18 ≃ₑ (ConcreteSources.A base 10 × BIndependent pivot c base elig) ×
      (Fin 16 → base) :=
  (sourceEquiv18 pivot c base elig dep layout words tower).trans (Equiv.prodAssoc _ _ _).symm

/-- Reorder source factors only, for the b marginal. -/
def bEquiv18 (words : CanonicalWords18 base) (tower : TowerBasis base) :
    RawWords18 ≃ₑ BIndependent pivot c base elig × (ConcreteSources.A base 10 × (Fin 16 → base)) :=
  (sourceEquiv18 pivot c base elig dep layout words tower).trans
    { toFun := fun x => (x.2.1,(x.1,x.2.2))
      invFun := fun x => (x.2.1,(x.1,x.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
end Layout

section Received
open ComposeArithmetic17P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Prelude

/-- Parse the program's retained lists with length and canonical-range checks.
No malformed list can be silently zero-filled. -/
def parseWords18 (m : Nat) (xs : List Nat) : Option (Fin m → SerialSampler.FieldValue) :=
  if h : xs.length = m ∧ ∀ x ∈ xs, x < SerialSampler.p then
    some (fun i => ⟨xs[i.val]'(by omega), h.2 _ (List.getElem_mem _)⟩)
  else none

theorem parse_ofFn18 (m : Nat) (w : Fin m → SerialSampler.FieldValue) :
    parseWords18 m (List.ofFn (fun i => (w i).val)) = some w := by
  have h : (List.ofFn (fun i => (w i).val)).length = m ∧
      ∀ x ∈ List.ofFn (fun i => (w i).val), x < SerialSampler.p := by
    constructor
    · exact List.length_ofFn
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact (w i).isLt
  simp only [parseWords18, dite_eq_left h]
  congr 1
  funext i
  apply Fin.ext
  simp

/-- Evaluate the received sampler and parse its exact retained output. -/
def receivedWords18 (source : Bool) (seed : State) (m n : Nat)
    (t : Fin n → SerialSampler.Answer) : Option (Fin m → SerialSampler.FieldValue) :=
  (receivedOut17 source seed m n t).bind (parseWords18 m)

theorem receivedWords_eq18 (source : Bool) (seed : State) (m n : Nat)
    (enough : m*16 ≤ 8*n) (bound : n ≤ 2^64) (t : Fin n → SerialSampler.Answer) :
    receivedWords18 source seed m n t = SerialSampler.answerOut 16 m n t := by
  rw [receivedWords18, received_out17 source seed m n t enough bound]
  cases SerialSampler.answerOut 16 m n t <;> simp [parse_ofFn18]

abbrev ReceivedTape18 (nMask nD : Nat) :=
  (Fin nMask → SerialSampler.Answer) × (Fin nD → SerialSampler.Answer)

def receivedPair18 (maskSeed dSeed : State) (nMask nD : Nat) :
    ReceivedTape18 nMask nD → Option RawWords18 :=
  SerialSampler.pairSampler (receivedWords18 false maskSeed 21375 nMask)
    (receivedWords18 true dSeed 4096 nD)

theorem receivedPair_eq18 (maskSeed dSeed : State) (nMask nD : Nat)
    (hm : 21375*16 ≤ 8*nMask) (hd : 4096*16 ≤ 8*nD)
    (bm : nMask ≤ 2^64) (bd : nD ≤ 2^64) :
    receivedPair18 maskSeed dSeed nMask nD =
      SerialSampler.pairSampler (SerialSampler.answerOut 16 21375 nMask)
        (SerialSampler.answerOut 16 4096 nD) := by
  have h₁ := funext (receivedWords_eq18 false maskSeed 21375 nMask hm bm)
  have h₂ := funext (receivedWords_eq18 true dSeed 4096 nD hd bd)
  rw [receivedPair18, h₁, h₂]

variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22) (base : Subfield F)
  (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)
  (layout : TraceLayoutObligation18 pivot c elig dep)
  (words : CanonicalWords18 base) (tower : TowerBasis base)
  (maskSeed dSeed : State) (nMask nD : Nat)

/-- Received streams to A itself: no M/G/D coordinate is overwritten here. -/
def aOf18 : ReceivedTape18 nMask nD → Option (ConcreteSources.A base 10) :=
  SerialSampler.forget (receivedPair18 maskSeed dSeed nMask nD)
    (sourceEquiv18 pivot c base elig dep layout words tower)

def bOf18 : ReceivedTape18 nMask nD → Option (BIndependent pivot c base elig) :=
  SerialSampler.forget (receivedPair18 maskSeed dSeed nMask nD)
    (bEquiv18 pivot c base elig dep layout words tower)

/-- Joint decode forgets EXACTLY the sixteen successful dependent trace draws. -/
def jointOf18 : ReceivedTape18 nMask nD →
    Option (ConcreteSources.A base 10 × BIndependent pivot c base elig) :=
  SerialSampler.forget (receivedPair18 maskSeed dSeed nMask nD)
    (jointEquiv18 pivot c base elig dep layout words tower)

variable [Fintype F]
  (hm : 21375*16 ≤ 8*nMask) (hd : 4096*16 ≤ 8*nD)
  (bm : nMask ≤ 2^64) (bd : nD ≤ 2^64)

include hm hd bm bd in
theorem receivedPair_balanced18 (x y : RawWords18) :
    Nat.card {t // receivedPair18 maskSeed dSeed nMask nD t = some x} =
      Nat.card {t // receivedPair18 maskSeed dSeed nMask nD t = some y} := by
  rw [receivedPair_eq18 maskSeed dSeed nMask nD hm hd bm bd]
  exact SerialSampler.protocol_two_streams_balanced nMask nD hm hd x y

include hm hd bm bd in
/-- Before discarding, the complete source-coordinate decoder preserves
all fibres, including both tower-coordinate and row re-indexing transports. -/
theorem sourceBalanced18
    (x y : ConcreteSources.A base 10 × (BIndependent pivot c base elig × (Fin 16 → base))) :
    Nat.card {t // (receivedPair18 maskSeed dSeed nMask nD t).map
      (sourceEquiv18 pivot c base elig dep layout words tower) = some x} =
    Nat.card {t // (receivedPair18 maskSeed dSeed nMask nD t).map
      (sourceEquiv18 pivot c base elig dep layout words tower) = some y} :=
  map_balanced18 _ _ (receivedPair_balanced18 maskSeed dSeed nMask nD hm hd bm bd) x y

/-- Explicit discarded-fibre sum: all sixteen draws must already have succeeded. -/
theorem joint_fibre18 (z : ConcreteSources.A base 10 × BIndependent pivot c base elig) :
    Nat.card {t // jointOf18 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = some z} =
      ∑ d : Fin 16 → base, Nat.card {t // receivedPair18 maskSeed dSeed nMask nD t =
        some ((jointEquiv18 pivot c base elig dep layout words tower).symm (z,d))} :=
  SerialSampler.forget_fibre_card _ _ z

include hm hd bm bd in
theorem jointBalanced18 (x y : ConcreteSources.A base 10 × BIndependent pivot c base elig) :
    Nat.card {t // jointOf18 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = some x} =
      Nat.card {t // jointOf18 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = some y} :=
  SerialSampler.forget_balanced _ _
    (receivedPair_balanced18 maskSeed dSeed nMask nD hm hd bm bd) x y

include hm hd bm bd in
theorem aBalanced18 (x y : ConcreteSources.A base 10) :
    Nat.card {t // aOf18 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = some x} =
      Nat.card {t // aOf18 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = some y} :=
  SerialSampler.forget_balanced _ _
    (receivedPair_balanced18 maskSeed dSeed nMask nD hm hd bm bd) x y

include hm hd bm bd in
theorem bBalanced18 (x y : BIndependent pivot c base elig) :
    Nat.card {t // bOf18 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = some x} =
      Nat.card {t // bOf18 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = some y} :=
  SerialSampler.forget_balanced _ _
    (receivedPair_balanced18 maskSeed dSeed nMask nD hm hd bm bd) x y
include hm hd bm bd in
/-- No projection can rescue an exhausted stream or introduce a new failure.
This concerns the combined material success event, not an execution of D on
mask failure. material_rejections17 retains that short-circuit distinction. -/
theorem joint_none18 (t : ReceivedTape18 nMask nD) :
    jointOf18 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t = none ↔
      receivedOut17 false maskSeed 21375 nMask t.1 = none ∨
      receivedOut17 true dSeed 4096 nD t.2 = none := by
  unfold jointOf18 SerialSampler.forget
  rw [Option.map_eq_none_iff, receivedPair_eq18 maskSeed dSeed nMask nD hm hd bm bd]
  exact (protocol_received_exhaustion17 maskSeed dSeed nMask nD t.1 t.2 hm hd bm bd).symm

/-- These are marginals of ONE decoded pair on the received tape; this is
not a factorisation into independent a/b input tapes. -/
theorem joint_marginals18 (t : ReceivedTape18 nMask nD) :
    (jointOf18 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t).map Prod.fst =
      aOf18 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t ∧
    (jointOf18 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t).map Prod.snd =
      bOf18 pivot c base elig dep layout words tower maskSeed dSeed nMask nD t := by
  cases h : receivedPair18 maskSeed dSeed nMask nD t <;>
    simp [jointOf18, aOf18, bOf18, SerialSampler.forget, h,
      jointEquiv18, bEquiv18]
end Received

#print axioms map_fibre18
#print axioms map_balanced18
#print axioms blocks_values18
#print axioms tracePartition18
#print axioms layout_counts18
#print axioms sourceEquiv18
#print axioms a_m18
#print axioms a_g18
#print axioms a_d18
#print axioms b_trace18
#print axioms b_padding18
#print axioms discarded_trace18
#print axioms parse_ofFn18
#print axioms receivedWords_eq18
#print axioms receivedPair_eq18
#print axioms sourceBalanced18
#print axioms joint_fibre18
#print axioms jointBalanced18
#print axioms aBalanced18
#print axioms bBalanced18
#print axioms joint_none18
#print axioms joint_marginals18
end PTOP.ComposeArithmetic18P
