import TraceLocalP
import TraceLayoutFixtureP
import MaskValidity3
import MaskValidity3Pivot
/- Pass 36 pivot port of lean/TraceValidity.lean (sha256 be2a2342ba5309df): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Per-proof wrapper instance. Source transcriptions below remain TO BE ATTACHED;
no emitted module is imported and no environment draw value is constrained. -/
noncomputable section
namespace PTOP.TraceValidityP
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot LinkModel LinkModelPivot TraceModelP TraceReadsP TraceLocalP
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F E Ch : Type} [Field F] [Field E]

abbrev wrapper (a : Parameters F) : (Fin 3 → Fin 17 → F) → List F → Ch → F :=
  fun U x _ => terminal a U x ()

variable (c : Public F E Ch 10 64 22)

def realCore (a : Parameters F) (r : TraceRows) (U : Fin 3 → Fin 17 → F) : F :=
  if r ∈ allInactive pivot c then coreI a r U else terminal a U (MaskValidity2.point r) ()

def realWeight (a : Parameters F) (r : TraceRows) : F :=
  if r ∈ allInactive pivot c then weight a r else 0

def realRead26 (r : TraceRows) (p : Fin 3) : Prop := p = 0 ∧ r ∉ allInactive pivot c

/-- V1: witnessBalanced is the only premise on T. -/
def realNoninterference3 (base : Subfield F) (a : Parameters F)
    (h : TerminalShape pivot c) (hz : pivot ∉ c.inactive) (T : Columns F 10)
    (hw : ∀ i, inactiveLAt pivot c.inactive (T (uLane i)) = 0) :
    MaskValidity3Pivot.MaskNoninterference3At pivot (wrapper a) c
      (ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c)) T where
  witnessBalanced := hw
  maskBalanced := (source_fields pivot c base h.toSelectedShape hz).1
  Read := ReadSel
  core := realCore pivot c a
  weight := realWeight pivot c a
  Read26 := realRead26 pivot c
  core_reads3 := by
    intro r U V ht hh
    by_cases hr : r ∈ allInactive pivot c
    · exact (ite_eq_left hr).trans ((coreI_reads a r U V ht).trans (ite_eq_left hr).symm)
    · simp only [realCore,ite_eq_right hr]
      obtain ⟨b,rfl⟩ := physical_surjective r
      exact TraceCoverageP.terminal_reads a b U V ht (hh 0 ⟨rfl,hr⟩)
  decompose := by
    intro C r
    change terminal a _ _ () = _
    by_cases hr : r ∈ allInactive pivot c
    · simp only [realCore,realWeight,ite_eq_left hr]
      rw [local_decomposition pivot c a h r hr,helper_at]
    · simp only [realCore,realWeight,ite_eq_right hr,zero_mul,add_zero]
  readSupport := (source_fields pivot c base h.toSelectedShape hz).2.2
  read26Support := by
    intro b r p s hp hs
    rcases hp with ⟨rfl,hr⟩
    change MaskValidity2.basis (MaskValidity2.point r : List F) s ≠ 0 at hs
    rw [MaskValidity2.basis_point] at hs
    have he : s = r := by
      by_contra hn
      exact hs (ite_eq_right hn)
    subst s
    exact (source_fields pivot c base h.toSelectedShape hz).2.1 b r
      (fun he => hr (he ▸ Finset.mem_insert_self _ _))
      (fun hi => hr (Finset.mem_insert_of_mem hi))
  paddingSupport := (source_fields pivot c base h.toSelectedShape hz).2.1
  paddingWeight := by
    intro r hr
    have hi : r ∈ allInactive pivot c := Finset.mem_insert.mpr hr
    change realWeight pivot c a r = realWeight pivot c a pivot
    have h0 : pivot ∈ allInactive pivot c := Finset.mem_insert_self _ _
    simp only [realWeight,ite_eq_left hi,ite_eq_left h0]
    exact padding_weight pivot c a h r hr

/-- Exact all-mask corollary; arbitrary theory a-source. -/
theorem real_all_masks3 {A : Type*} [AddCommGroup A]
    (aSource : A →+ Columns F 10) (base : Subfield F) (a : Parameters F)
    (h : TerminalShape pivot c) (hz : pivot ∉ c.inactive) (T : Columns F 10)
    (hw : ∀ i, inactiveLAt pivot c.inactive (T (uLane i)) = 0)
    (zeroBoundary : cube 10 (fun x => wrapper a
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (sourceColumns pivot c.inactive aSource
          (ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c)) T 0 0))).1)
      x c.challenge) = 0) :
    boundaryValid pivot aSource (ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c))
      (wrapper a) c T :=
  MaskValidity3Pivot.all_masks3 aSource hz (realNoninterference3 pivot c base a h hz T hw) zeroBoundary

/-- Convert the seventeen openings to the physical trace/helper lanes. -/
theorem balanced_of_lanes (T : Columns F 10)
    (ht : ∀ l : Fin 16, inactiveLAt pivot c.inactive (T ⟨l.val,by omega⟩) = 0)
    (hh : inactiveLAt pivot c.inactive (T 26) = 0) :
    ∀ i, inactiveLAt pivot c.inactive (T (uLane i)) = 0 := by
  intro i
  by_cases hi : i.val < 16
  · simpa only [uLane,dite_eq_left hi] using ht ⟨i.val,hi⟩
  · have he : i = 16 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact hh

namespace Fixture
open TraceLayoutFixtureP

/-- Fixture facts hold for every pivot that is itself an inactive row (ADDED premise `hpi`, see
TraceLayoutFixtureP).  The padding-lane test column puts unit mass on lastRow and balances at the pivot; the
second ADDED premise `hne : pivot ≠ lastRow` is needed only where that mass is read back (`balanced_nonzero`;
old statement `lastRow ≠ zeroRow`).  The fixture's trace dependent row is lastRow, a cell separate from the
pivot (lead design change); at pivot = lastRow the column `balanced` is identically zero and
`balanced_nonzero` is not claimed. -/
def balanced : Columns ℚ 10 := fun l r =>
  if l = 26 then balanceAt (allInactive pivot (pub pivot)) pivot
    (fun s => if s = lastRow then 1 else 0) r else 0

theorem zero_balanced : ∀ i, inactiveLAt pivot (pub pivot).inactive ((0 : Columns ℚ 10) (uLane i)) = 0 :=
  fun _ => map_zero _

theorem balanced_balanced : ∀ i, inactiveLAt pivot (pub pivot).inactive (balanced pivot (uLane i)) = 0 := by
  apply balanced_of_lanes pivot (pub pivot) (balanced pivot)
  · intro l
    have hn : (⟨l.val,by omega⟩ : Fin 29) ≠ 26 := by
      intro he; have hv := congrArg Fin.val he; have hl := l.isLt; change l.val = 26 at hv; omega
    have he : balanced pivot ⟨l.val,by omega⟩ = 0 := by
      funext r; exact ite_eq_right hn
    rw [he,map_zero]
  · rw [ConcreteSources2Pivot.inactive_sum pivot (pub pivot) (hzero pivot)]
    change (∑ r ∈ allInactive pivot (pub pivot), balanceAt (allInactive pivot (pub pivot)) pivot
      (fun s => if s = lastRow then (1:ℚ) else 0) r) = 0
    exact ConcreteSources2.sum_balanceAt _ _ (Finset.mem_insert_self _ _) _

theorem balanced_nonzero (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) (hne : pivot ≠ lastRow) :
    lastRow ∈ allInactive pivot (pub pivot) ∧ balanced pivot 26 lastRow = 1 := by
  refine ⟨(shape pivot hpi).lastInactive,?_⟩
  change (if lastRow = pivot then -∑ s ∈ (allInactive pivot (pub pivot)).erase pivot, (if s = lastRow then (1:ℚ) else 0) else if lastRow = lastRow then 1 else 0) = 1
  rw [ite_eq_right (lastRow_ne_zero pivot hne),ite_eq_left rfl]

def zero_instance (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) (base : Subfield ℚ) (a : Parameters ℚ) :=
  realNoninterference3 pivot (pub pivot) base a (terminal_shape pivot hpi) (hzero pivot) 0 (zero_balanced pivot)

def balanced_instance (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) (base : Subfield ℚ) (a : Parameters ℚ) :=
  realNoninterference3 pivot (pub pivot) base a (terminal_shape pivot hpi) (hzero pivot) (balanced pivot)
    (balanced_balanced pivot)

def bad : Columns ℚ 10 := fun l r => if l = 26 ∧ r = pivot then 1 else 0

theorem bad_unbalanced : inactiveLAt pivot (pub pivot).inactive (bad pivot (uLane 16)) = 1 := by
  change bad pivot 26 pivot + (∑ r ∈ (pub pivot).inactive, bad pivot 26 r) = 1
  have hs : (∑ r ∈ (pub pivot).inactive, bad pivot 26 r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hn : r ≠ pivot := fun he => hzero pivot (by subst he; exact hr)
    exact ite_eq_right (fun he => hn he.2)
  rw [hs,add_zero]
  exact ite_eq_left ⟨rfl,rfl⟩

theorem bad_no_instance (base : Subfield ℚ) (a : Parameters ℚ) :
    ¬ Nonempty (MaskValidity3Pivot.MaskNoninterference3At pivot (wrapper (Ch:=Unit) a) (pub pivot)
      (ConcreteSources2Pivot.bSource2 pivot (pub pivot) base (elig pivot (pub pivot)) (depR pivot (pub pivot)))
      (bad pivot)) := by
  rintro ⟨h⟩
  have he := h.witnessBalanced 16
  rw [bad_unbalanced] at he
  exact one_ne_zero he
end Fixture

/- V3 transcriptions TO BE ATTACHED at client pin aee17fea8c4.
helperR denotes the successful helper value, not error handling at active poles.
Sources: host_semantic.rs:478-495; pair_forest_semantic_oracle.rs:171-179;
pair_forest_trace.rs:1045-1125 (empty rows, endpoint placement);
pair_forest_hiding.rs:259-274 (active rows = registry endpoint rows);
logup.rs:192-227,618-676 (zero start, skip zero weights, inverse*weight).
PIN3 union Funs.lean TEXT ONLY: helper_row:18724, helper_term:18703,
copy_rows:27156, place_copy_endpoint:24909. The accumulated active-row
record uses the accepted R0P registry; its equality to client bank/tuple
compression remains part of HelperTranscriptionAttachment. Inactive rows
have no endpoints: all four weights are zero, so no inverse is attempted.
The explicit inactive branch records that derived successful value. -/
def helperTermR (chi value weight : F) : F :=
  if weight = 0 then 0 else (chi-value)⁻¹ * weight

def helperRowR (row : R0P.CopyRowExtension F) (chi : F) : F :=
  ((0 + helperTermR chi (row.producerValues 0) (row.producerWeights 0)) +
    helperTermR chi (row.producerValues 1) (row.producerWeights 1)) -
    helperTermR chi (row.consumerValues 0) (row.consumerWeights 0) -
    helperTermR chi (row.consumerValues 1) (row.consumerWeights 1)

def helperR (pre : Columns F 10) (appendIndex : ℕ) (variant : R0P.Variant)
    (lambda chi : F) (r : TraceRows) : F :=
  if R0P.CopyActiveRow (R0P.rowOf r) then
    helperRowR (TraceReadDecomposeP.accumulated (fun l => pre ⟨l.val,by omega⟩ r)
      (R0P.copySelectors (R0P.rowSel (R0P.rowOf r))) lambda appendIndex variant) chi
  else 0

/-- V3(a): definite cellwise property, including Boolean zero. -/
def HelperZeroOnI (pre : Columns F 10) (index : ℕ) (v : R0P.Variant)
    (lambda chi : F) : Prop := ∀ r ∈ allInactive pivot c, helperR pre index v lambda chi r = 0

theorem helper_zero_on_I (h : TerminalShape pivot c) (pre : Columns F 10)
    (index : ℕ) (v : R0P.Variant) (lambda chi : F) :
    HelperZeroOnI pivot c pre index v lambda chi := by
  intro r hr
  have hb := h.inactiveCopy (R0P.rowOf r)
    (by simpa only [show physicalRow (R0P.rowOf r) = r from R0P.rowBits_rowOf r] using hr)
  exact ite_eq_right hb

theorem helper_zero_at_zero (h : TerminalShape pivot c) (pre : Columns F 10)
    (index : ℕ) (v : R0P.Variant) (lambda chi : F) :
    helperR pre index v lambda chi pivot = 0 :=
  helper_zero_on_I pivot c h pre index v lambda chi pivot (Finset.mem_insert_self _ _)

/-- V3(b): stronger than sum cancellation and independent of lambda/chi. -/
theorem helper_balanced (h : TerminalShape pivot c) (pre : Columns F 10)
    (index : ℕ) (v : R0P.Variant) (lambda chi : F) :
    inactiveLAt pivot c.inactive (helperR pre index v lambda chi) = 0 := by
  change helperR pre index v lambda chi pivot +
    (∑ r ∈ c.inactive, helperR pre index v lambda chi r) = 0
  rw [helper_zero_at_zero pivot c h]
  have hs : (∑ r ∈ c.inactive, helperR pre index v lambda chi r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    exact helper_zero_on_I pivot c h pre index v lambda chi r (Finset.mem_insert_of_mem hr)
  rw [hs,add_zero]

/-- TO BE ATTACHED: raw compiled free cells (including depR on PublicShape)
are zero before masks. This is a statement about the deterministic compiler,
not a draw law. Source attachment is outside this pass's scope;
witness_balanced below does not assume this pending assertion.
Eligibility: prover.rs:1706-1716; inventory pair_forest_hiding.rs:334-350.
Writer source chain: pair_forest_trace.rs:364,402-422;
pair_forest_copy_builder.rs:192-230,360-367 (merged bank construction);
refine/blockwriters/src/lib.rs:13-15 (rows 13..15 zero);
refine/writers/src/lib.rs:36-61,79-105,116-152 (zero-filled aux/path,
only relation-used cells written). All paths under docs/research/v8-r0-zk-20261009
for the two refine libraries. These are read-only source observations, not a
compiled attachment of the universal RawTraceFreeCells predicate.
The dependent overwrite below is needed even with zero free cells: other
copy-inactive cells can carry semantic data (e.g. Poseidon rows). -/
def RawTraceFreeCells (pre : Columns F 10) : Prop :=
  ∀ l : Fin 16, ∀ r ∈ eligR c l, pre ⟨l.val,by omega⟩ r = 0

theorem raw_dependent_zero (h : TraceModelP.PublicShape pivot c) (pre : Columns F 10)
    (ht : RawTraceFreeCells c pre) (l : Fin 16) : pre ⟨l.val,by omega⟩ (depR pivot c l) = 0 :=
  ht l _ (raw_contains_dep pivot c h l)

/-- V3(c) TO BE ATTACHED: zero-mask application overwrites each dependent
trace cell with minus the other inactive cells, even when all sampled masks
are zero. state_only_hiding.rs:316-333,1144-1207,1253-1296;
PIN3 Funs.lean TEXT: inactive_dependent_rows:11961,
balance_trace_columns:12110. Other lanes retain their pre-helper values.
No assertion is made that pre was already balanced or zero on I. -/
def adjustedTrace (pre : Columns F 10) : Columns F 10 := fun l r =>
  if hl : l.val < 16 then balanceAt (allInactive pivot c) (depR pivot c ⟨l.val,hl⟩) (pre l) r
  else pre l r

theorem adjusted_trace_column (pre : Columns F 10) (l : Fin 16) :
    adjustedTrace pivot c pre ⟨l.val,by omega⟩ =
      balanceAt (allInactive pivot c) (depR pivot c l) (pre ⟨l.val,by omega⟩) := by
  funext r
  dsimp only [adjustedTrace]
  rw [dite_eq_left l.isLt]

theorem adjusted_trace_balanced (hz : pivot ∉ c.inactive) (pre : Columns F 10)
    (l : Fin 16) : inactiveLAt pivot c.inactive (adjustedTrace pivot c pre ⟨l.val,by omega⟩) = 0 := by
  rw [adjusted_trace_column,ConcreteSources2Pivot.inactive_sum pivot c hz]
  exact ConcreteSources2.sum_balanceAt _ _ (dep_in_inactive pivot c l) _

/-- Generic symbolic overwrite evaluation: no layout or concrete cell reduction. -/
theorem balanceAt_self (I : Finset TraceRows) (d : TraceRows) (v : Column F 10) :
    balanceAt I d v d = -∑ r ∈ I.erase d, v r := by
  exact ite_eq_left rfl

/-- Exact overwritten value; it need not be zero. -/
theorem adjusted_dependent_value (pre : Columns F 10) (l : Fin 16) :
    adjustedTrace pivot c pre ⟨l.val,by omega⟩ (depR pivot c l) =
      -∑ r ∈ (allInactive pivot c).erase (depR pivot c l), pre ⟨l.val,by omega⟩ r := by
  rw [show adjustedTrace pivot c pre ⟨l.val,by omega⟩ = _ from adjusted_trace_column pivot c pre l]
  exact balanceAt_self _ _ _

/- Free-cell zeroing alone does not imply the witness premise. This probe
uses the real public layout; it is not asserted to be a compiled honest trace. -/
namespace TraceBalanceProbe
open TraceLayoutFixtureP

/-- ADDED premise `hp0 : pivot = physicalRow 0` on the three facts that use that row 0 is not eligible in any
lane (the mask-only / padding family's pivot is the first inactive row).  At pivot = lastRow the first fact is
false (lastRow is eligible), so the probe is not claimed there. -/
def pre : Columns ℚ 10 := fun l r => if l = 0 ∧ r = pivot then 1 else 0

theorem zero_not_eligible (hp0 : pivot = physicalRow 0) (l : Fin 16) : pivot ∉ eligR (pub pivot) l := by
  intro h
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
  have hj0 : j = 0 := physical_injective (he.trans hp0)
  subst j
  have hx := (Finset.mem_filter.mp hj).2
  norm_num [TraceLinkP.eligible] at hx

theorem free_cells_zero (hp0 : pivot = physicalRow 0) : RawTraceFreeCells (pub pivot) (pre pivot) := by
  intro l r hr
  have hn : r ≠ pivot := fun he => zero_not_eligible pivot hp0 l (by subst he; exact hr)
  exact ite_eq_right (fun he => hn he.2)

theorem inactive_sum_one : inactiveLAt pivot (pub pivot).inactive ((pre pivot) (uLane 0)) = 1 := by
  change (pre pivot) 0 pivot + (∑ r ∈ (pub pivot).inactive, (pre pivot) 0 r) = 1
  have hs : (∑ r ∈ (pub pivot).inactive, (pre pivot) 0 r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hn : r ≠ pivot := fun he => hzero pivot (by subst he; exact hr)
    exact ite_eq_right (fun he => hn he.2)
  rw [hs,add_zero]
  exact ite_eq_left ⟨rfl,rfl⟩

theorem free_zero_not_sufficient (hp0 : pivot = physicalRow 0) :
    RawTraceFreeCells (pub pivot) (pre pivot) ∧
      ¬ (∀ i, inactiveLAt pivot (pub pivot).inactive ((pre pivot) (uLane i)) = 0) := by
  refine ⟨free_cells_zero pivot hp0,?_⟩
  intro h
  have he := h 0
  rw [inactive_sum_one] at he
  exact one_ne_zero he
end TraceBalanceProbe

/- V4: exact statement block read with git show, CausalWitness20P at 96e45315c60.
Verbatim (the source is not imported or merged):
structure Extension20 {F : Type*} [Field F] {n : ℕ}
    (T0 : Columns F n) (Early : Type*) where
  extend : Early → Columns F n
  agrees : ∀ e l, l ≠ 26 → ∀ x, extend e l x = T0 l x

theorem no_late20 {F TC Early Late : Type*} [Field F] {n : ℕ}
    {T0 : Columns F n} (order : ChallengeOrder20 TC Early Late)
    (W : Extension20 T0 Early) (e : Early) (l l' : Late) :
    liftExtension20 order W (order.split.symm (e,l)) =
      liftExtension20 order W (order.split.symm (e,l')) := by
  simp only [liftExtension20, Equiv.apply_symm_apply]

The two predicates below specialize agrees and the helper-only early decoding
clause. They are attachment obligations, not discharged instances. For a fixed
public layout adjustedTrace is T0 of Extension20. The helper reads the original
compiled trace, as host_semantic.rs:487-493 does; free-cell adjustment is not
silently substituted into that helper input. -/
section Witness
variable {C : Type} (issued : C → Public F E Ch 10 64 22)

def WitnessExtension (pre : Columns F 10) (W : C → Columns F 10) : Prop :=
  ∀ c l, l ≠ 26 → ∀ r, W c l r = adjustedTrace pivot (issued c) pre l r

def WitnessNoLate (pre : Columns F 10) (index : ℕ) (v : R0P.Variant)
    (early : C → F × F) (W : C → Columns F 10) : Prop :=
  ∀ c r, W c 26 r = helperR pre index v (early c).1 (early c).2 r

/-- V4 closes the witness premise pointwise, modulo exactly the two witness
attachments and public shape. RawTraceFreeCells is not an extra premise. -/
theorem witness_balanced (pre : Columns F 10) (index : ℕ) (v : R0P.Variant)
    (early : C → F × F) (W : C → Columns F 10)
    (he : WitnessExtension pivot issued pre W) (hn : WitnessNoLate pre index v early W)
    (hs : ∀ c, TerminalShape pivot (issued c)) (hz : ∀ c, pivot ∉ (issued c).inactive) :
    ∀ c i, inactiveLAt pivot (issued c).inactive (W c (uLane i)) = 0 := by
  intro j
  apply balanced_of_lanes pivot (issued j) (W j)
  · intro l
    have hl : (⟨l.val,by omega⟩ : Fin 29) ≠ 26 := by
      intro h; have hv := congrArg Fin.val h; change l.val = 26 at hv
      have hb := l.isLt; omega
    have hw : W j ⟨l.val,by omega⟩ = adjustedTrace pivot (issued j) pre ⟨l.val,by omega⟩ :=
      funext (he j _ hl)
    rw [hw]
    exact adjusted_trace_balanced pivot (issued j) (hz j) pre l
  · have hw : W j 26 = helperR pre index v (early j).1 (early j).2 := funext (hn j)
    rw [hw]
    exact helper_balanced pivot (issued j) (hs j) pre index v _ _

/-- The two obligations entail the observable no-late equality when public
layouts agree. No equality between different environment draws is asserted. -/
theorem witness_no_late (pre : Columns F 10) (index : ℕ) (v : R0P.Variant)
    (early : C → F × F) (W : C → Columns F 10)
    (he : WitnessExtension pivot issued pre W) (hn : WitnessNoLate pre index v early W)
    (j k : C) (hp : issued j = issued k) (hearly : early j = early k) : W j = W k := by
  funext l r
  by_cases hl : l = 26
  · subst l; rw [hn j,hn k,hearly]
  · rw [he j l hl r,he k l hl r,hp]
end Witness

/- V5 pending items, each represented by its existing named Prop or one new
named Prop. Reasons: no emitted source import/attachment is in scope here.
Public shapes: SelectedShape, TerminalShape.inactiveCopy, zero exclusion,
CountShape and TraceLayoutP.PhysicalOrder. Transcriptions: eligR, depR,
TraceLayoutP.positionR, TraceLayoutP.paddingOrderR, helperR and adjustedTrace.
Terminal equality: CompositionAttachment instantiated at
AspisRefine.Semantic.compositionModelValue, with packing/record maps.
Honest zero boundary remains a separate obligation. The soundness-side
AspisHonestSemanticTerminal.terminal only identifies terminal values in its
zero-challenge fixture; it is not an all-challenge cube-sum-zero theorem.
Guard facts remain LateGuardRankPending and PaddingGuardRankPending,
with GuardChartPending attaching their raw matrices.
Out of scope: emission import/attachment, Rust execution, numeric ranks,
guard ranks, early/end conditions, refusal and stop-probability statements. -/
def PublicShapesAttachment {C : Type} (issued : C → Public F E Ch 10 64 22) : Prop :=
  ∀ j, TerminalShape pivot (issued j) ∧ pivot ∉ (issued j).inactive ∧
    CountShape (issued j) ∧ TraceLayoutP.PhysicalOrder (issued j)

/-- Public argument functions only; no sampling value is quantified here. -/
def EligibilityTranscriptionAttachment (client : Fin 16 → Finset TraceRows) : Prop :=
  ∀ l, client l = eligR c l

def DependentTranscriptionAttachment (client : Fin 16 → TraceRows) : Prop :=
  ∀ l, client l = depR pivot c l

def PositionTranscriptionAttachment (h : TraceModelP.PublicShape pivot c)
    (client : TraceLayoutP.TraceDraw18 (elig pivot c) (depR pivot c) → Fin 3803) : Prop :=
  ∀ cell, client cell = TraceLayoutP.positionR pivot c h cell

def PaddingOrderTranscriptionAttachment (hz : pivot ∉ c.inactive) (hc : CountShape c)
    (client : Fin 809 → TraceLayoutP.PaddingRows18 pivot c) : Prop :=
  ∀ j, client j = TraceLayoutP.paddingOrderR pivot c hz hc j

/-- Instantiate with the model terminal assembled from
AspisRefine.Semantic.compositionModelValue and the agreed record/packing map.
The model is not imported in this pass. -/
def TerminalTranscriptionAttachment
    (model : Parameters F → (Fin 3 → Fin 17 → F) → List F → Ch → F) : Prop :=
  ∀ a U x ch, wrapper a U x ch = model a U x ch

/-- Only successful client returns are related; no success claim at active poles. -/
def HelperTranscriptionAttachment
    (clientHelper : Columns F 10 → ℕ → R0P.Variant → F → F → Option (Column F 10)) : Prop :=
  ∀ pre index v lambda chi value, clientHelper pre index v lambda chi = some value →
    value = helperR pre index v lambda chi

def TraceAdjustmentAttachment (clientAdjusted : Columns F 10 → Columns F 10) : Prop :=
  ∀ pre, clientAdjusted pre = adjustedTrace pivot c pre

def HonestZeroBoundary (a : Parameters F) (T : Columns F 10) : Prop :=
  cube 10 (fun x => terminal a (MaskValidity2.view c.shift T x) x ()) = 0

#print axioms helper_zero_on_I
#print axioms helper_zero_at_zero
#print axioms helper_balanced
#print axioms raw_dependent_zero
#print axioms adjusted_trace_column
#print axioms adjusted_trace_balanced
#print axioms balanceAt_self
#print axioms adjusted_dependent_value
#print axioms TraceBalanceProbe.zero_not_eligible
#print axioms TraceBalanceProbe.free_cells_zero
#print axioms TraceBalanceProbe.inactive_sum_one
#print axioms TraceBalanceProbe.free_zero_not_sufficient
#print axioms witness_balanced
#print axioms witness_no_late
#print axioms balanced_of_lanes
#print axioms Fixture.zero_balanced
#print axioms Fixture.balanced_balanced
#print axioms Fixture.balanced_nonzero
#print axioms Fixture.zero_instance
#print axioms Fixture.balanced_instance
#print axioms Fixture.bad_unbalanced
#print axioms Fixture.bad_no_instance
#print axioms realNoninterference3
#print axioms real_all_masks3
end PTOP.TraceValidityP
