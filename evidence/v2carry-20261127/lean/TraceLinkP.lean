import TypedGuardBridgePivot
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
/- Pass 36 pivot port of lean/TraceLink.lean (sha256 b09d3edbadcdb95f): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Per-proof statement only. `RawOwn` denotes decoded outputs of the pinned
successful constructors; no emitted definition is imported or asserted correct.
The single open algebraic step is `BalancedChartRealization pivot`, stated as coordinate
identities, with its faithfulness clauses visible. No implementation result follows.
The actual dimensions are 10/64/22, 112 base coordinates and 94 K coordinates. -/
noncomputable section
open scoped BigOperators
namespace PTOP.TraceLinkP
variable (pivot : Fin 10 → Bool)
open ProtocolRecords FoldCoset EndRecord EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot TypedGuardBridgePivot
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

section Balancing
variable {R X : Type*} [AddCommGroup R] [Fintype X] [DecidableEq X]

/-- Overwrite d, retaining all other cells, to make the sum on I zero.
P:1717-1729 uses d=1023; C4:119-120 uses d=0. Active cells remain free. -/
def balanceAt (I : Finset X) (d : X) (v : X → R) : X → R :=
  fun r => if r = d then -(∑ s ∈ I.erase d, v s) else v r

theorem balanceAt_sum (I : Finset X) (d : X) (hd : d ∈ I) (v : X → R) :
    ∑ r ∈ I, balanceAt I d v r = 0 := by
  rw [← Finset.sum_erase_add _ _ hd]
  have h : ∑ r ∈ I.erase d, balanceAt I d v r = ∑ r ∈ I.erase d, v r := by
    apply Finset.sum_congr rfl
    intro r hr
    exact ite_eq_right (Finset.ne_of_mem_erase hr)
  rw [h]
  simp [balanceAt]

theorem balanceAt_fixed (I : Finset X) (d : X) (hd : d ∈ I) (v : X → R)
    (hv : ∑ r ∈ I, v r = 0) : balanceAt I d v = v := by
  funext r
  by_cases hr : r = d
  · subst r
    have hs := Finset.sum_erase_add (s:=I) (f:=v) hd
    have he : v d = -(∑ s ∈ I.erase d, v s) := by
      simpa [← add_assoc] using
        congrArg (fun t : R => -(∑ s ∈ I.erase d, v s) + t) (hs.trans hv)
    simpa [balanceAt] using he.symm
  · simp [balanceAt, hr]

/-- The image is exactly the sum-zero carrier on I (including Boolean zero
when I=insert zero inactive), regardless of which inactive cell is overwritten. -/
theorem balanceAt_range (I : Finset X) (d : X) (hd : d ∈ I) :
    Set.range (balanceAt (R:=R) I d) = {v | ∑ r ∈ I, v r = 0} := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩; exact balanceAt_sum I d hd w
  · intro hv; exact ⟨v, balanceAt_fixed I d hd v hv⟩

theorem balanceAt_range_independent (I : Finset X) (d e : X)
    (hd : d ∈ I) (he : e ∈ I) :
    Set.range (balanceAt (R:=R) I d) = Set.range (balanceAt (R:=R) I e) := by
  rw [balanceAt_range I d hd, balanceAt_range I e he]
end Balancing

abbrev Row := Fin 10 → Bool
abbrev KOwn (K : Type*) := LaneRecord K 22
abbrev TraceVec (K : Type*) [Field K] (base : Subfield K) := Fin 1023 → base
abbrev Draws (K : Type*) [Field K] (base : Subfield K) :=
  (Fin 16 → TraceVec K base) × (Row → K)

/-- Exact P:1706-1715 mask, before excluding the overwritten row. -/
def eligible (r l : ℕ) : Prop :=
  r < 1024 ∧ l < 16 ∧
  ¬ ((r = 1014 ∧ 3 ≤ l ∧ l < 13) ∨ (r = 1015 ∧ 2 ≤ l ∧ l < 16) ∨
     (r = 1018 ∧ 10 ≤ l ∧ l < 16)) ∧
  (if r < 912 then 13 ≤ r % 16
  else if r < 1008 then r % 4 = 0 ∨ r % 4 = 3 ∨ (r % 4 = 1 ∧ 8 < l)
  else let t := r-1008
       ¬ (((t<6 ∨ t=8 ∨ t=12 ∨ t=14) ∧ l≤10) ∨
          (t=6 ∧ l<3) ∨ (t=7 ∧ l<2) ∨ (t=9 ∧ l≤10) ∨ (t=10 ∧ l<10)))

/-- Transport:4,10-14, TAU=[3,4,2,0,1], on the five two-bit digits. -/
def s2Row (j : ℕ) : ℕ :=
  ∑ d : Fin 5, ((j / 4^d.val) % 4) * 4^(![3,4,2,0,1] d)

/-- C4:107-116, selected physical inactive rows, in source order. -/
def paddingRows : Fin 94 → Fin 1024 := ![
  1,2,3,4,5,6,7,8,9,10,13,14,15,16,17,18,19,20,21,22,23,24,25,26,
  29,30,31,33,65,66,67,68,69,70,71,72,73,74,77,78,79,81,82,83,84,85,86,87,
  88,89,129,130,131,132,133,134,135,136,137,138,141,142,143,145,146,147,148,149,150,151,152,153,
  193,194,195,196,197,198,199,200,201,202,205,206,207,209,210,211,212,213,214,215,216,217]

variable {K E Ch : Type*} [Field K] [Field E]

/-- Concrete decoded constructor results. Raw entries are native Weights::raw
kinds 1..6; queryRaw are the c0.a values at stored_point(4*q+s), not a fresh
specification choice. The dictionary, still unproved, identifies these objects. -/
structure RawOwn (K : Type*) [Field K] (base : Subfield K) where
  NativeK : Type
  NativeF : Type
  decodeK : NativeK → K
  decodeF : NativeF → base
  firstLimb : NativeK → NativeF
  nativeRaw : Fin 6 → Fin 1024 → NativeK
  nativeQueryRaw : Fin 22 → Fin 4 → Fin 1024 → NativeK
  /-- Decoded COPY_ACTIVE_ROW_MASKS and the guard4 schedule-mask result. -/
  copyActiveMasks : Fin 64 → ℕ
  paddingActiveMasks : Fin 64 → ℕ
  rows : Fin 1024 ≃ Row
  alpha : Fin 10 → K
  points : Fin 3 → List K
  zx : Fin 2 → K
  zy : Fin 2 → K
  queries : Fin 22 → ℕ
  qx : Fin 22 → K
  qy : Fin 22 → K
  raw : Fin 6 → Fin 1024 → K
  queryRaw : Fin 22 → Fin 4 → Fin 1024 → base

/-- Named contraction of the decoded raw arrays, in S2 coefficient order. -/
def rawOwn (base : Subfield K) (c : Public K E Ch 10 64 22)
    (d : RawOwn K base) (v : Column K 10) : KOwn K :=
  (fun p => ∑ j, v (c.order j) * d.raw ⟨p.val, by omega⟩ j,
   (∑ j, v (c.order j) * d.raw 3 j),
   (fun p => ∑ j, v (c.order j) * d.raw ⟨4+p.val, by omega⟩ j),
   fun q s => ∑ j, v (c.order j) * (d.queryRaw q s j : K))

/-- Identification statements only. None asserts rank, image equality or onto. -/
structure OwnDictionary (base : Subfield K) (c : Public K E Ch 10 64 22)
    (d : RawOwn K base) : Prop where
  /-- Same decoded Weights::raw outputs for kinds1..6, not merely matching encodings;
  WT:223-235; P:1668,1673-1675. Native objects await emitted instantiation. -/
  rawEncoding : d.raw = fun k j => d.decodeK (d.nativeRaw k j)
  /-- The original query weights are the decoded c0.a limb of the SAME native raw
  outputs; P:1693-1697. -/
  queryLimbEncoding : d.queryRaw = fun q s j =>
    d.decodeF (d.firstLimb (d.nativeQueryRaw q s j))
  /-- Full native query raw value is that base limb embedded in K; P:1697;
  D:68-98. This retains the field/node identification, not an arithmetic axiom. -/
  queryBaseEncoding : ∀ q s j,
    d.decodeK (d.nativeQueryRaw q s j) = (d.queryRaw q s j : K)
  /-- Physical bits MSB first; P:1665,1696; Transport:10-14. -/
  rowBits : ∀ r i, d.rows r i = r.val.testBit (9-i.val)
  /-- Concrete S2 permutation, not an arbitrary coordinate bijection. Transport:4,10-14. -/
  order : ∀ j, (d.rows.symm (c.order j)).val = s2Row j.val
  /-- First 56 coefficients, in order; WT:226; HS column_extras. -/
  first : ∀ j, (c.first j).val = j.val
  /-- Same issued alpha; WT:206-208; P:1641-1644. -/
  alpha : c.alpha = d.alpha
  /-- Original point then the two public shifts; WT:207; EarlyRows:40-58. -/
  points : ∀ p, claimPoints c.shift (List.ofFn c.alpha) p = d.points p
  /-- Two sampled circle endpoints, in order; WT:214-218. -/
  endpoints : c.zx = d.zx ∧ c.zy = d.zy
  /-- Same ordered 22 query indices and ordered four-point fibres; P:1677-1701; D:68-98. -/
  fibres : c.queries = d.queries ∧ c.cx = d.qx ∧ c.cy = d.qy
  /-- Three MLEs equal contractions of native raw kinds 1..3, with identical K encoding;
  P:1662-1675; WT:206-235; LateRowsPivot:104-117. -/
  claims : ∀ v p, mle v (claimPoints c.shift (List.ofFn c.alpha) p) =
    ∑ j, v (c.order j) * d.raw ⟨p.val, by omega⟩ j
  /-- R=sum(j<28)c_j*alpha8^j+c_(28+j)*alpha9^j, native kind4;
  WT:208,226; EarlyRows:47-58; P:1668. -/
  extra : ∀ v, extraL (extraCoefficients c.order c.first) (c.alpha 8) (c.alpha 9) v =
    ∑ j, v (c.order j) * d.raw 3 j
  /-- Endpoint contractions of native kinds5/6; WT:215-218,231-234; P:1668. -/
  circle : ∀ v p, circleL (c.zx p) (c.zy p) (coefficient c.order v) =
    ∑ j, v (c.order j) * d.raw ⟨4+p.val, by omega⟩ j
  /-- Encoded original words equal base-valued query weights, in four-point order;
  P:1689-1701; D:68-98. This is the reverse_bits/value and encode join boundary. -/
  originals : ∀ v q s, fibreL (c.cx q) (c.cy q) (coefficient c.order v) s =
    ∑ j, v (c.order j) * (d.queryRaw q s j : K)

/-- Physical source family, before spec's rebalance-at-Boolean-zero. All base
draws are independent coordinates of Draws; unused coordinates are discarded. -/
def sourceColumn (base : Subfield K) (c : Public K E Ch 10 64 22)
    (d : RawOwn K base) (b : Draws K base) (l : Fin 29) : Column K 10 :=
  let I := insert pivot c.inactive
  if h : l.val < 16 then
    balanceAt I (d.rows 1023) (fun r =>
      if hr : (d.rows.symm r).val < 1023 then
        if eligible (d.rows.symm r).val l.val then
          (b.1 ⟨l.val,h⟩ ⟨(d.rows.symm r).val,hr⟩ : K) else 0
      else 0)
  else if l = 26 then
    balanceAt I pivot (fun r => if r ∈ I then b.2 r else 0)
  else 0

/-- Literal physical inactive classification from the decoded64 mask words;
P:1719-1724 and C4:118. No mask word is evaluated in this statement file. -/
def inactiveFromMasks (rows : Fin 1024 ≃ Row) (masks : Fin 64 → ℕ) : Finset Row :=
  Finset.univ.filter (fun r =>
    (masks ⟨(rows.symm r).val / 16, by have h := (rows.symm r).isLt; omega⟩).testBit
      ((rows.symm r).val % 16) = false)

structure DrawDictionary (base : Subfield K) (c : Public K E Ch 10 64 22)
    (d : RawOwn K base) (bSource : Draws K base →+ Columns K 10) : Prop where
  /-- The spec inactive set is exactly the physical COPY_ACTIVE_ROW_MASKS zero
  bits, including Boolean zero; P:1719-1724; SH:1194-1204. -/
  inactiveSet : insert pivot c.inactive = inactiveFromMasks d.rows d.copyActiveMasks
  /-- Guard4's active schedule words are the SAME physical masks;
  C4:118,check_inner; P:1719. Both decoded objects await native instantiation. -/
  paddingMasks : d.paddingActiveMasks = d.copyActiveMasks
  /-- Source family identification: trace0..15 are independent eligible f draws,
  balancing at1023;26 is independent inactive K padding balancing at0; other lanes
  zero, hence no M/G/D input. P:1706-1742; ZC:347-375,435-461. -/
  source : ∀ b l, bSource b l = sourceColumn pivot base c d b l
  /-- Source mask has exactly Boolean zero plus spec.inactive; dependent1023 inactive.
  P:1719-1727; LateRowsPivot:25-48; C4:118-120. -/
  dependent : d.rows 1023 ∈ insert pivot c.inactive
  /-- Spec omits its balancing cell from the independently listed inactive rows;
  LateRowsPivot:25-48, SpecAttemptPivot Public.inactive. -/
  zero_not_inactive : pivot ∉ c.inactive

/-- Abstract matrices as finite linear maps; no numerical Rust matrix is modeled.
M uses 1023 columns with zero columns at ineligible rows (same image as compact M). -/
structure LateTraceGuard {f : Type*} [Field f]
    (T : (Fin 1023 → f) →ₗ[f] (Fin 112 → f))
    (M : Fin 16 → (Fin 1023 → f) →ₗ[f] (Fin 112 → f)) : Prop where
  /-- P:1751-1791, late n=112 rank comparison for lane0. -/
  rank : Module.finrank f (M 0).range = Module.finrank f T.range
  /-- Structural inclusion, P:1706-1742; not an additional run-time test. -/
  inclusion : ∀ i, (M 0).range ≤ (M i).range ∧ (M i).range ≤ T.range

/-- C4:107-129: invertible 94 by94 K own chart. -/
structure PaddingChartPass (I : Finset Row) (rows : Fin 1024 ≃ Row)
    (P : (Fin 94 → K) →ₗ[K] (Fin 94 → K)) : Prop where
  /-- C4:127 checks every selected row is nonzero and inactive. -/
  selectedInactive : ∀ j, rows (paddingRows j) ≠ pivot ∧ rows (paddingRows j) ∈ I
  /-- C4:125-129 inserts all94 independent K columns. -/
  invertible : ∃ e : (Fin 94 → K) ≃ₗ[K] (Fin 94 → K), e.toLinearMap = P

theorem lateTrace_ranges {f : Type*} [Field f]
    (T : (Fin 1023 → f) →ₗ[f] (Fin 112 → f))
    (M : Fin 16 → (Fin 1023 → f) →ₗ[f] (Fin 112 → f))
    (h : LateTraceGuard T M) (i : Fin 16) : (M i).range = T.range := by
  have h0 : (M 0).range = T.range := Submodule.eq_of_le_of_finrank_eq
    ((h.inclusion 0).2) h.rank
  exact le_antisymm (h.inclusion i).2 (by rw [← h0]; exact (h.inclusion i).1)

/-- A selected padding chart is a subfamily of the full independent padding draw. -/
def paddingDraw (base : Subfield K) (d : RawOwn K base) (v : Fin 94 → K) : Row → K :=
  fun r => ∑ j, if r = d.rows (paddingRows j) then v j else 0

/-- Deterministic target free coordinates after spec's balance at0. -/
def targetTrace (base : Subfield K) (c : Public K E Ch 10 64 22)
    (d : RawOwn K base) (C : typedColumns (n:=10) base) (i : Fin 16) : TraceVec K base :=
  fun r => ⟨balancedAt pivot c.inactive (C.val ⟨i.val,by omega⟩) (d.rows ⟨r.val,by omega⟩),
    by
      have h := (balance_typed pivot base c.inactive C.val C.property)
        (⟨i.val,by omega⟩ : Fin 29) (by change i.val < 26; omega) (d.rows ⟨r.val,by omega⟩)
      unfold balanceColumnsAt at h
      exact h⟩

/-- ONE open algebraic realization hypothesis, not an emitted-source theorem.
These are coordinate expansion/faithfulness clauses, never image/onto assumptions.
Encoding has the actual dimensions: six K entries (=24 f limbs) plus88 base
originals; padding uses all94 K entries. No numerical full-rank premise occurs. -/
structure BalancedChartRealization (base : Subfield K) (c : Public K E Ch 10 64 22)
    (d : RawOwn K base) (T : TraceVec K base →ₗ[base] (Fin 112 → base))
    (M : Fin 16 → TraceVec K base →ₗ[base] (Fin 112 → base))
    (P : (Fin 94 → K) →ₗ[K] (Fin 94 → K))
    (traceEncode : KOwn K → (Fin 112 → base))
    (paddingEncode : KOwn K → (Fin 94 → K)) : Prop where
  /-- Separate field/limb algebra: the24+88 coordinates recover every base-column
  own record; native limb order is P:1673-1675, query c0.a is P:1697. -/
  traceFaithful : ∀ v w : Column K 10,
    (∀ r, v r ∈ base) → (∀ r, w r ∈ base) →
    traceEncode (rawOwn base c d v) = traceEncode (rawOwn base c d w) →
    rawOwn base c d v = rawOwn base c d w
  /-- Separate product-coordinate algebra:94 K coordinates recover all own records. -/
  paddingFaithful : Function.Injective paddingEncode
  /-- Separate full balanced-column expansion; T is the P:1783-1791 matrix,
  rebased from Boolean zero to1023 by balanceAt_range_independent. -/
  traceTargetExpansion : ∀ (C : typedColumns (n:=10) base) (i : Fin 16),
    traceEncode (rawOwn base c d (balancedAt pivot c.inactive (C.val ⟨i.val,by omega⟩))) =
      T (targetTrace pivot base c d C i)
  /-- Separate eligible-column expansion; M is P:1731-1742, zero padded to1023 columns. -/
  traceSourceExpansion : ∀ b i,
    traceEncode (rawOwn base c d (balancedAt pivot c.inactive
      (sourceColumn pivot base c d b ⟨i.val,by omega⟩))) = M i (b.1 i)
  /-- Separate selected padding expansion; P is C4:122-129 on PADDING, not an
  arbitrary invertible matrix unrelated to the source. -/
  paddingSourceExpansion : ∀ v,
    paddingEncode (rawOwn base c d (balancedAt pivot c.inactive
      (sourceColumn pivot base c d (0,paddingDraw base d v) 26))) = P v

theorem own_lane (base : Subfield K) (c : Public K E Ch 10 64 22)
    (d : RawOwn K base) (h : OwnDictionary base c d) (C : Columns K 10) (i : Fin 17) :
    laneU (sU pivot c C) i = rawOwn base c d (balancedAt pivot c.inactive (C (uLane i))) := by
  have hb : bColumns (balanceColumnsAt pivot c.inactive C) (uLane i) =
      balancedAt pivot c.inactive (C (uLane i)) := by
    simp only [bColumns, ite_eq_right (uLane_not_a i)]
    unfold balanceColumnsAt
    rfl
  unfold laneU sU fullU columnRecord lateMap
  apply Prod.ext
  · change (fun p => mle (bColumns (balanceColumnsAt pivot c.inactive C) (uLane i))
      (claimPoints c.shift (List.ofFn c.alpha) p)) = _
    rw [hb]
    funext p
    exact h.claims _ p
  · apply Prod.ext
    · change extraL (extraCoefficients c.order c.first)
        ((List.ofFn c.alpha).getD (10-2) 0) ((List.ofFn c.alpha).getD (10-1) 0)
        (bColumns (balanceColumnsAt pivot c.inactive C) (uLane i)) = _
      rw [hb]
      simpa [rawOwn] using h.extra (balancedAt pivot c.inactive (C (uLane i)))
    · apply Prod.ext
      · change (fun p => circleL (c.zx p) (c.zy p)
          (coefficient c.order (bColumns (balanceColumnsAt pivot c.inactive C) (uLane i)))) = _
        rw [hb]
        funext p
        exact h.circle _ p
      · change (fun q s => fibreL (c.cx q) (c.cy q)
          (coefficient c.order (bColumns (balanceColumnsAt pivot c.inactive C) (uLane i))) s) = _
        rw [hb]
        funext q s
        exact h.originals _ q s

theorem balanceAt_base (base : Subfield K) (I : Finset Row) (d : Row)
    (v : Row → K) (hv : ∀ r, v r ∈ base) : ∀ r, balanceAt I d v r ∈ base := by
  intro r
  unfold balanceAt
  split_ifs
  · exact base.neg_mem (base.sum_mem (fun s _ => hv s))
  · exact hv r

theorem source_typed (base : Subfield K) (c : Public K E Ch 10 64 22)
    (d : RawOwn K base) (bSource : Draws K base →+ Columns K 10)
    (h : DrawDictionary pivot base c d bSource) : ∀ b, bSource b ∈ typedColumns base := by
  intro b l hl r
  rw [h.source]
  by_cases ht : l.val < 16
  · simp only [sourceColumn, dite_eq_left ht]
    apply balanceAt_base
    intro x
    split_ifs
    · exact Subtype.coe_prop _
    · exact base.zero_mem
    · exact base.zero_mem
  · have hn : l ≠ 26 := by intro he; subst l; omega
    simp only [sourceColumn, dite_eq_right ht, ite_eq_right hn, Pi.zero_apply]
    exact base.zero_mem

/-- Concrete independent-lane assembly on the full product draw space. -/
def assemble (base : Subfield K) (bs : Fin 17 → Draws K base) : Draws K base :=
  (fun i => (bs ⟨i.val,by omega⟩).1 i, (bs 16).2)

theorem source_assembly (base : Subfield K) (c : Public K E Ch 10 64 22)
    (d : RawOwn K base) (bSource : Draws K base →+ Columns K 10)
    (h : DrawDictionary pivot base c d bSource) (bs : Fin 17 → Draws K base) (i : Fin 17) :
    bSource (assemble base bs) (uLane i) = bSource (bs i) (uLane i) := by
  rw [h.source, h.source]
  by_cases hi : i.val < 16
  · simp [sourceColumn, uLane, hi, assemble]
  · have he : i = 16 := Fin.ext (by omega)
    subst i
    simp [sourceColumn, uLane, assemble]

/-- Every numerical hypothesis is separate from the dictionaries. This statement
retains the single named realization step above; it does not attach emitted code. -/
theorem trace_guard_onto (base : Subfield K) (c : Public K E Ch 10 64 22)
    (d : RawOwn K base) (bSource : Draws K base →+ Columns K 10)
    (T : TraceVec K base →ₗ[base] (Fin 112 → base))
    (M : Fin 16 → TraceVec K base →ₗ[base] (Fin 112 → base))
    (P : (Fin 94 → K) →ₗ[K] (Fin 94 → K))
    (traceEncode : KOwn K → (Fin 112 → base))
    (paddingEncode : KOwn K → (Fin 94 → K))
    (own : OwnDictionary base c d) (draw : DrawDictionary pivot base c d bSource)
    (chart : BalancedChartRealization pivot base c d T M P traceEncode paddingEncode)
    (trace : LateTraceGuard T M) (padding : PaddingChartPass pivot (insert pivot c.inactive) d.rows P) :
    Function.Surjective (sMT pivot base bSource c (source_typed pivot base c d bSource draw)) := by
  apply typed_M_onto pivot c base bSource (source_typed pivot base c d bSource draw)
  · intro bs
    exact ⟨assemble base bs, source_assembly pivot base c d bSource draw bs⟩
  · intro i
    apply Set.Subset.antisymm
    · rintro _ ⟨b,rfl⟩
      exact ⟨⟨bSource b,source_typed pivot base c d bSource draw b⟩,rfl⟩
    · rintro _ ⟨C,rfl⟩
      by_cases hi : i.val < 16
      · let j : Fin 16 := ⟨i.val,hi⟩
        have ht : T (targetTrace pivot base c d C j) ∈ (M j).range := by
          rw [lateTrace_ranges T M trace j]
          exact ⟨_,rfl⟩
        obtain ⟨v,hv⟩ := ht
        let b : Draws K base := (fun _ => v,0)
        refine ⟨b, ?_⟩
        change laneU (sU pivot c (bSource b)) _ = laneU (sU pivot c C.val) _
        rw [own_lane pivot base c d own, own_lane pivot base c d own]
        apply chart.traceFaithful
        · intro r
          have h := (balance_typed pivot base c.inactive (bSource b)
            (source_typed pivot base c d bSource draw b)) (uLane i) (by simp [uLane,hi]; omega) r
          unfold balanceColumnsAt at h
          exact h
        · intro r
          have h := (balance_typed pivot base c.inactive C.val C.property)
            (uLane i) (by simp [uLane,hi]; omega) r
          unfold balanceColumnsAt at h
          exact h
        · have hs := chart.traceSourceExpansion b j
          have hc := chart.traceTargetExpansion C j
          simpa [draw.source, uLane, hi, b, j] using hs.trans (hv.trans hc.symm)
      · have he : i = 16 := Fin.ext (by omega)
        subst i
        obtain ⟨e,he⟩ := padding.invertible
        let w := rawOwn base c d (balancedAt pivot c.inactive (C.val 26))
        let v := e.symm (paddingEncode w)
        let b : Draws K base := (0,paddingDraw base d v)
        refine ⟨b, ?_⟩
        change laneU (sU pivot c (bSource b)) _ = laneU (sU pivot c C.val) _
        rw [own_lane pivot base c d own, own_lane pivot base c d own]
        apply chart.paddingFaithful
        have hs := chart.paddingSourceExpansion v
        have hp : P v = paddingEncode w := by rw [← he]; exact e.apply_symm_apply _
        simpa [draw.source, uLane, b, w] using hs.trans hp

/-- Small nonvacuity check of the balancing/rank algebra only. It is NOT a
joint satisfier of the fixed10/64/22 `trace_guard_onto pivot` premises. The latter
still needs a concrete public chart; no such witness is claimed in this file. -/
def toyMask (r : Fin 2) : Prop := r = 0

def toyMasked : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v r := if toyMask r then v r else 0
  map_add' v w := by ext r; by_cases h : toyMask r <;> simp [h]
  map_smul' a v := by ext r; by_cases h : toyMask r <;> simp [h]

def toyTarget : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 0

def toySource : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := toyTarget.comp toyMasked

theorem toy_satisfier :
    ¬ toyMask 1 ∧ toySource = toyTarget ∧ Function.Surjective toySource := by
  have he : toySource = toyTarget := by ext v; simp [toySource,toyTarget,toyMasked,toyMask]
  refine ⟨by simp [toyMask],he,?_⟩
  rw [he]
  intro q
  exact ⟨fun _ => q,rfl⟩

/-- Eligibility removes row1, which is now the target's only observed direction:
source rank0 versus target rank1, and the source conclusion fails. -/
def toyBadTarget : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 1

def toyBadSource : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := toyBadTarget.comp toyMasked

theorem toy_violator :
    Module.finrank ℚ toyBadSource.range ≠ Module.finrank ℚ toyBadTarget.range ∧
    ¬ Function.Surjective toyBadSource := by
  have hz : toyBadSource = 0 := by
    ext v
    simp [toyBadSource,toyBadTarget,toyMasked,toyMask]
  have ht : toyBadTarget.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro q
    exact ⟨fun _ => q,rfl⟩
  constructor
  · rw [hz,LinearMap.range_zero,ht]
    simp
  · rw [hz]
    intro hs
    obtain ⟨v,hv⟩ := hs 1
    have hn : (0:ℚ) = 1 := hv
    exact zero_ne_one hn

#print axioms toy_satisfier
#print axioms toy_violator
#print axioms balanceAt_sum
#print axioms balanceAt_fixed
#print axioms balanceAt_range
#print axioms balanceAt_range_independent
#print axioms lateTrace_ranges
#print axioms own_lane
#print axioms balanceAt_base
#print axioms source_typed
#print axioms source_assembly
#print axioms trace_guard_onto
end PTOP.TraceLinkP
