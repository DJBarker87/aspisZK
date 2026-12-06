import ConcreteSources2
import LinkModelPivot
import MaskValidity2Pivot
import PivotInstance
import ConcreteSourcesPivot

/-! Pivot restatement of the dependent-row sites of `ConcreteSources2`.

`ConcreteSources2` writes the all-false row (through `LinkModel.zeroRow`) into the H1 padding
decoder `bSource2`, into the cardinalities `drawn_b_count`/`specialised_drawn_b_count`, and into
the hypothesis `zeroRow ∉ c.inactive` of every transport lemma.  Here the dependent row is the
explicit parameter `pivot` (the code's pivot is all-true), `allInactive` is `insert pivot c.inactive`
(from `LinkModelPivot`), and the structure produced by `noninterference` is
`MaskValidity2Pivot.MaskNoninterferenceAt pivot`.  Pivot-free items (`discardSampler`,
`discard_*`, `sum_balanceAt`, `PublicReadSupport`) are used from `ConcreteSources2` unchanged.

NOT restated: `ConcreteSources2.instantiation_check` consumes `TypedAssembly.attempt_public_lawT`
(and, through it, `T1Assembly`, `CallLaw`, `SpecBound`, `RawChallenge`, `TypedCall`,
`ConcreteSources`), whose statements mention the old `specValid`/`specPassT`/`sE`/`sL`; no pivot
version of that chain exists yet (see SPEC-PIVOT-RESULT, remaining files).
No lemma here depends on `pivot = all-false`.  Source helper statements only. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ConcreteSources2Pivot
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot
open PTOP.SpecAttempt (Public)
open PTOP.LinkModel (TraceRows balanceAt eligibleColumn)
open PTOP.LinkModelPivot (allInactive BIndependent BCell bIndependentSource bCoordinates
  bIndependentSource_typed TraceDependentCells BSourceImageAttachment balancedImage
  balance_congr_off_zero)
open PTOP.ConcreteSources2 (PublicReadSupport)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

section Source
variable {F E Ch : Type} [Field F] [Field E]
  (pivot : Fin 10 → Bool) (c : Public F E Ch 10 64 22) (base : Subfield F)
  (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)

/-- The trace columns are literally the shared decoder's. H1 has its own
Boolean-zero dependent cell, filled with minus the other inactive values. -/
def bSource2 : BIndependent pivot c base elig →+ Columns F 10 where
  toFun b l r := if l.val = 26 then
    balanceAt (allInactive pivot c) pivot
      (eligibleColumn ((allInactive pivot c).erase pivot) b.2) r
    else bIndependentSource pivot c base elig dep b l r
  map_zero' := by ext l r; dsimp; split_ifs <;> simp
  map_add' b d := by ext l r; dsimp; split_ifs <;> simp

theorem trace_eq (b : BIndependent pivot c base elig) (l : Fin 16) :
    bSource2 pivot c base elig dep b (uLane ⟨l.val, by omega⟩) =
      fun r => ((balanceAt (allInactive pivot c) (dep l)
        (eligibleColumn (elig l) (b.1 l)) r : base) : F) := by
  funext r
  have h26 : l.val ≠ 26 := by omega
  simp [bSource2, bIndependentSource, uLane, l.isLt, h26]

theorem padding_eq (b : BIndependent pivot c base elig) :
    bSource2 pivot c base elig dep b 26 = balanceAt (allInactive pivot c) pivot
      (eligibleColumn ((allInactive pivot c).erase pivot) b.2) := by
  funext r; simp [bSource2]

theorem bTyped (b : BIndependent pivot c base elig) :
    bSource2 pivot c base elig dep b ∈ typedColumns base := by
  intro l hl r
  have h26 : l.val ≠ 26 := by omega
  simpa [bSource2, h26] using bIndependentSource_typed pivot c base elig dep b l hl r

theorem same_balanced_value (hz : pivot ∉ c.inactive) (b : BIndependent pivot c base elig) :
    balanceColumnsAt pivot c.inactive (bSource2 pivot c base elig dep b) =
      balanceColumnsAt pivot c.inactive (bIndependentSource pivot c base elig dep b) := by
  apply balance_congr_off_zero pivot c hz
  intro l r hr
  by_cases hl : l.val = 26
  · simp [bSource2, hl, balanceAt, hr, bIndependentSource]
  · simp [bSource2, hl]

theorem same_balanced_image (hz : pivot ∉ c.inactive) :
    balancedImage pivot c (bSource2 pivot c base elig dep) =
      balancedImage pivot c (bIndependentSource pivot c base elig dep) := by
  have he : (balanceColumnsAt pivot c.inactive).comp (bSource2 pivot c base elig dep) =
      (balanceColumnsAt pivot c.inactive).comp (bIndependentSource pivot c base elig dep) := by
    ext b l r
    exact congrFun (congrFun (same_balanced_value pivot c base elig dep hz b) l) r
  exact congrArg AddMonoidHom.range he

/-- Either source can be used in the linking lane's image attachment. -/
theorem attachment_iff {B : Type} [AddCommGroup B] (b : B →+ Columns F 10)
    (hz : pivot ∉ c.inactive) :
    BSourceImageAttachment pivot c base elig dep b ↔
      balancedImage pivot c (bSource2 pivot c base elig dep) = balancedImage pivot c b := by
  rw [same_balanced_image pivot c base elig dep hz]; rfl
end Source


section Support
variable {F E Ch : Type} [Field F] [Field E]
  (pivot : Fin 10 → Bool) (c : Public F E Ch 10 64 22) (base : Subfield F)
  (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)

theorem inactive_sum (hz : pivot ∉ c.inactive) (v : Column F 10) :
    inactiveLAt pivot c.inactive v = ∑ r ∈ allInactive pivot c, v r := by
  change v pivot + (∑ r ∈ c.inactive, v r) = ∑ r ∈ allInactive pivot c, v r
  rw [allInactive, Finset.sum_insert hz]

/-- Only dep membership is needed for balancing: dep != zero is NOT needed.
The dep exclusion in TraceDependentCells fixes the independent-draw convention. -/
theorem maskBalanced (hz : pivot ∉ c.inactive)
    (hd : TraceDependentCells pivot c elig dep) (b : BIndependent pivot c base elig) (i : Fin 17) :
    inactiveLAt pivot c.inactive (bSource2 pivot c base elig dep b (uLane i)) = 0 := by
  rw [inactive_sum pivot c hz]
  by_cases hi : i.val < 16
  · rw [trace_eq pivot c base elig dep b ⟨i.val, hi⟩]
    have h := PTOP.ConcreteSources2.sum_balanceAt (allInactive pivot c) (dep ⟨i.val,hi⟩) (hd _).1
      (eligibleColumn (elig ⟨i.val,hi⟩) (b.1 ⟨i.val,hi⟩))
    simpa only [map_sum, map_zero, Subfield.subtype_apply] using congrArg base.subtype h
  · have he : i = 16 := Fin.ext (by omega)
    subst i
    change (∑ r ∈ allInactive pivot c, bSource2 pivot c base elig dep b 26 r) = 0
    rw [padding_eq]
    exact PTOP.ConcreteSources2.sum_balanceAt _ _ (by simp [allInactive]) _

theorem paddingSupport (b : BIndependent pivot c base elig) (r : TraceRows)
    (hr : r ≠ pivot) (hi : r ∉ c.inactive) : bSource2 pivot c base elig dep b 26 r = 0 := by
  rw [padding_eq]
  change (if r = pivot then _ else _) = 0
  rw [ite_eq_right hr]
  change (if h : r ∈ (allInactive pivot c).erase pivot then _ else 0) = 0
  rw [dite_eq_right (by simp [allInactive, hr, hi])]

theorem readSupport (Read : TraceRows → Fin 3 → Fin 16 → Prop)
    (hs : PublicReadSupport c elig dep Read) (b : BIndependent pivot c base elig)
    (r : TraceRows) (p : Fin 3) (l : Fin 16) (s : TraceRows)
    (hr : Read r p l)
    (hb : MaskValidity2.basis (claimPoints c.shift (MaskValidity2.point r) p) s ≠ 0) :
    bSource2 pivot c base elig dep b (uLane ⟨l.val, by omega⟩) s = 0 := by
  rw [trace_eq]
  obtain ⟨he, hd⟩ := hs r p l s hr hb
  simp [balanceAt, hd, eligibleColumn, he]

/-- Terminal-side obligations and witness data remain explicit. No dep != zero
is used here: PublicReadSupport itself excludes reads of whichever dep is used. -/
def noninterference
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (T : Columns F 10)
    (hz : pivot ∉ c.inactive) (hd : TraceDependentCells pivot c elig dep)
    (hw : ∀ i, inactiveLAt pivot c.inactive (T (uLane i)) = 0)
    (Read : TraceRows → Fin 3 → Fin 16 → Prop)
    (core : TraceRows → (Fin 3 → Fin 17 → F) → F) (weight : TraceRows → F)
    (hc : ∀ r U V, (∀ p i, Read r p i → U p ⟨i.val, by omega⟩ =
      V p ⟨i.val, by omega⟩) → core r U = core r V)
    (ht : ∀ C r, terminal (MaskValidity2.view c.shift C (MaskValidity2.point r))
      (MaskValidity2.point r) c.challenge =
      core r (MaskValidity2.view c.shift C (MaskValidity2.point r)) + weight r * C 26 r)
    (hs : PublicReadSupport c elig dep Read)
    (hp : ∀ r, r = pivot ∨ r ∈ c.inactive → weight r = weight pivot) :
    MaskValidity2Pivot.MaskNoninterferenceAt pivot terminal c (bSource2 pivot c base elig dep) T where
  witnessBalanced := hw
  maskBalanced := maskBalanced pivot c base elig dep hz hd
  Read := Read
  core := core
  weight := weight
  core_reads := hc
  decompose := ht
  readSupport := readSupport pivot c base elig dep Read hs
  paddingSupport := paddingSupport pivot c base elig dep
  paddingWeight := hp

/-- Once the source fields above and terminal fields are assembled, all_masks
supplies exactly boundaryValid for the unchanged a source and corrected b. -/
theorem boundary_valid
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (T : Columns F 10)
    (hz : pivot ∉ c.inactive)
    (h : MaskValidity2Pivot.MaskNoninterferenceAt pivot terminal c (bSource2 pivot c base elig dep) T)
    (hzero : cube 10 (fun x => terminal
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (sourceColumns pivot c.inactive (ConcreteSources.aSource base 10)
          (bSource2 pivot c base elig dep) T 0 0))).1) x c.challenge) = 0) :
    boundaryValid pivot (ConcreteSources.aSource base 10) (bSource2 pivot c base elig dep) terminal c T :=
  MaskValidity2Pivot.all_masks _ hz h hzero
end Support


section Samplers
variable {F E Ch : Type} [Field F] [Field E]
  (pivot : Fin 10 → Bool) (c : Public F E Ch 10 64 22) (base : Subfield F)
  (elig : Fin 16 → Finset TraceRows) (tower : PTOP.LinkModel.TowerBasis base)
  (R : Type) (k : ℕ)

/-- One first-accept sampler for every independent coordinate, plus one for
each overwritten trace draw. H1 uses four base coordinates per padding row. -/
abbrev TB2 := (BCell pivot c elig → MaskSampler.Tape base R k) ×
  (Fin 16 → MaskSampler.Tape base R k)

def bOf2 : TB2 pivot c base elig R k → Option (BIndependent pivot c base elig) :=
  PTOP.ConcreteSources2.discardSampler (ConcreteSources.assemble R k (bCoordinates pivot c base elig tower))
    (ConcreteSources.productSampler (fun _ : Fin 16 => MaskSampler.out))

variable [Fintype F] [Fintype R]
/-- Uses product_balanced and rejection_balanced through assemble_balanced. -/
theorem bBalanced (x y : BIndependent pivot c base elig) :
    Nat.card {t // bOf2 pivot c base elig tower R k t = some x} =
      Nat.card {t // bOf2 pivot c base elig tower R k t = some y} :=
  PTOP.ConcreteSources2.discard_balanced _ _ (ConcreteSources.assemble_balanced R k _) x y

theorem b_success_count :
    Nat.card {t // (bOf2 pivot c base elig tower R k t).isSome} =
      (∏ _i : BCell pivot c elig, Nat.card {t : MaskSampler.Tape base R k //
        (MaskSampler.out t).isSome}) *
      (∏ _l : Fin 16, Nat.card {t : MaskSampler.Tape base R k //
        (MaskSampler.out t).isSome}) := by
  rw [bOf2, PTOP.ConcreteSources2.discard_success_card, ConcreteSources.assemble_success_card,
    ConcreteSources.product_success_card]

example : Fintype (BIndependent pivot c base elig) := inferInstance
example : AddCommGroup (BIndependent pivot c base elig) := inferInstance
example : Nonempty (BIndependent pivot c base elig) := inferInstance
example : Fintype (TB2 pivot c base elig R k) := inferInstance
example : Nonempty (TB2 pivot c base elig R k) := inferInstance
end Samplers

section Counts
variable {F E Ch : Type} [Field F] [Field E]
  (pivot : Fin 10 → Bool) (c : Public F E Ch 10 64 22) (elig : Fin 16 → Finset TraceRows)
/-- Coordinates of the two factors of TB2, including all overwritten draws. -/
abbrev DrawnBCoord := Sum (BCell pivot c elig) (Fin 16)

theorem drawn_b_count : Fintype.card (DrawnBCoord pivot c elig) =
    (∑ l : Fin 16, ((elig l).card + 1)) +
      4 * ((allInactive pivot c).erase pivot).card := by
  simp only [DrawnBCoord, BCell, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

theorem specialised_drawn_b_count (he : (∑ l, (elig l).card) = 3787)
    (hp : ((allInactive pivot c).erase pivot).card = 809) :
    Fintype.card (DrawnBCoord pivot c elig) = 7039 := by
  rw [drawn_b_count]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, he, hp]
end Counts


section Instantiation
open PTOP.TypedAssemblyPivot PTOP.T1AssemblyPivot
variable {F E Ch C TC TR O : Type} [Field F] [Field E]
  [Fintype F] [Fintype E] [Fintype C] [Fintype TC] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty TR]
  (pivot : Fin 10 → Bool)
  (base : Subfield F) (c : Public F E Ch 10 64 22) (R : Type) [Fintype R] (k : ℕ)
  (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)
  (tower : PTOP.LinkModel.TowerBasis base)
  {m nq : ℕ}
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (issued : C → Public F E Ch 10 m nq) (cOf : TC → C)
  (publishOut : C × (PTOP.LateRowsPivot.URecord F nq × V F E 10 m nq) → TR → O)
  (failed refused : O)

/-- The existing `ConcreteSources2.instantiation_check` over an explicit dependent row. -/
theorem instantiation_check
    (degree : ∀ i, terminalDegree terminal (issued i))
    (T : Columns F 10) (hT : T ∈ typedColumns base)
    (valid : specValid pivot (ConcreteSources.aSource base 10)
      (bSource2 pivot c base elig dep) terminal issued T) :
    push PrivacyGame.uniform (attemptT pivot base (ConcreteSources.aSource base 10)
      (bSource2 pivot c base elig dep)
      terminal (bTyped pivot c base elig dep) issued cOf
      (ConcreteSources.aOf base 10 4 R k tower.coords) (bOf2 pivot c base elig tower R k)
      publishOut failed refused T hT) =
    attemptLawT pivot base (ConcreteSources.aSource base 10) (bSource2 pivot c base elig dep)
      terminal (bTyped pivot c base elig dep) issued cOf
      (ConcreteSources.aOf base 10 4 R k tower.coords) (bOf2 pivot c base elig tower R k)
      publishOut failed refused := by
  exact attempt_public_lawT pivot base (ConcreteSources.aSource base 10)
    (bSource2 pivot c base elig dep)
    terminal (bTyped pivot c base elig dep) issued cOf
    (ConcreteSources.aOf base 10 4 R k tower.coords) (bOf2 pivot c base elig tower R k)
    publishOut failed refused (ConcreteSources.aTyped_concrete base 10) degree
    (ConcreteSources.aBalanced_concrete base 10 4 R k tower.coords)
    (bBalanced pivot c base elig tower R k) T hT valid
end Instantiation

section SpecialCase
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22) (base : Subfield F)
  (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)

theorem allInactive_false :
    allInactive (fun _ => false) c = PTOP.LinkModel.allInactive c := rfl

/-- The existing `ConcreteSources2.bSource2` is the all-false instance. -/
theorem bSource2_false :
    bSource2 (fun _ => false) c base elig dep = PTOP.ConcreteSources2.bSource2 c base elig dep := rfl

/-- The existing `ConcreteSources2.boundary_valid`, from the pivot interface at the all-false vector. -/
theorem boundary_valid_of_pivot
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (T : Columns F 10)
    (hz : PTOP.LinkModel.zeroRow ∉ c.inactive)
    (h : PTOP.MaskValidity2.MaskNoninterference terminal c
      (PTOP.ConcreteSources2.bSource2 c base elig dep) T)
    (hzero : cube 10 (fun x => terminal
      ((traceClaims (row25 (PTOP.LateRows.extraCoefficients c.order c.first) c.shift x
        (PTOP.LateRows.sourceColumns c.inactive (ConcreteSources.aSource base 10)
          (PTOP.ConcreteSources2.bSource2 c base elig dep) T 0 0))).1) x c.challenge) = 0) :
    PTOP.SpecAttempt.boundaryValid (ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2.bSource2 c base elig dep) terminal c T :=
  PTOP.MaskValidity2Pivot.all_masks_of_pivot _ hz h hzero
end SpecialCase

namespace ToyAt
open PTOP.ConcreteSources2.Toy (p q pq pub elig dep)

theorem p_ne_pivot : p ≠ (allTrue : TraceRows) := by
  intro h
  have hh := congrFun h 1
  norm_num [p, allTrue] at hh

theorem q_ne_pivot : q ≠ (allTrue : TraceRows) := by
  intro h
  have hh := congrFun h 0
  norm_num [q, allTrue] at hh

theorem dependent_cells : TraceDependentCells (allTrue : TraceRows) pub elig dep := by
  intro l
  simp [pub, allInactive, elig, dep, Ne.symm pq]

theorem hpivot : (allTrue : TraceRows) ∉ pub.inactive := by
  simp [pub, Ne.symm p_ne_pivot, Ne.symm q_ne_pivot]
end ToyAt

#print axioms bSource2
#print axioms trace_eq
#print axioms padding_eq
#print axioms bTyped
#print axioms same_balanced_value
#print axioms same_balanced_image
#print axioms attachment_iff
#print axioms inactive_sum
#print axioms maskBalanced
#print axioms paddingSupport
#print axioms readSupport
#print axioms noninterference
#print axioms boundary_valid
#print axioms TB2
#print axioms bOf2
#print axioms bBalanced
#print axioms b_success_count
#print axioms DrawnBCoord
#print axioms drawn_b_count
#print axioms specialised_drawn_b_count
#print axioms instantiation_check
#print axioms allInactive_false
#print axioms bSource2_false
#print axioms boundary_valid_of_pivot
#print axioms ToyAt.p_ne_pivot
#print axioms ToyAt.q_ne_pivot
#print axioms ToyAt.dependent_cells
#print axioms ToyAt.hpivot
end PTOP.ConcreteSources2Pivot
