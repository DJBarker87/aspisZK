import ConcreteSources
import LinkModel
import EndLinkPivot
import EndDesignPivot

/-! Pivot restatement of the dependent-row sites of `LinkModel`.

`LinkModel` hard-codes the all-false row as `zeroRow` (`def zeroRow := fun _ => false`) and
balances through `LateRows.balanceColumns`; sections Image, Obstruction, SourceAgreement,
ConcreteReduction and LaneInterfaces inherit that choice.  They are restated here over an
explicit `pivot`:
`balancedImage`, `afterBalanceL`, `afterBalanceU`, the factorisation and matching lemmas
(`sE_factors` .. `sMT_onto`), `balance_singleton`, `independent_zero_cell`, `free_zero_cell`,
`balanced_image_counterexample` (the unrestricted M3 obstruction at `inactive = {pivot}`),
`independentIndex_injective`, `restrictIndependent`, `balance_congr_off_zero`,
`balance_idempotent`, `independentOfFree`, `naturalCells_match_free`, `freeOfIndependent`,
`a_balanced_image` (corrected M3, premise `pivot ∉ c.inactive`), `concrete_sE_onto`,
`concrete_endGuard`, `SlotKernelDescent`, `SlotCoverage`, `end_guard_of_slot_coverage`,
`allInactive := insert pivot c.inactive`, `BIndependent`, `BCell`, `bCoordinates`,
`bIndependentSource`, `TraceDependentCells`, `TraceRebalancing`, `BSourceImageAttachment`,
`b_sMT_onto`.  Pivot-free items (`TowerBasis`, `ProductTower`, `design_to_endGuard_kernel`,
`KernelToy`, `TraceRows`, `balanceAt` with its explicit `dep`, `eligibleColumn`,
`TraceEligibilityChain`, `TraceCellSupport`, `aUnitM`, `aUnitQuartic`) are used from `LinkModel`
unchanged.  The linking lane attaches `TraceRebalancing` by `TraceLink.balanceAt_range_independent`
(see `LateRowsPivotCarrier.balancedAt_range_independent`).  No lemma depends on
`pivot = all-false`.  Source helper statements only. -/
noncomputable section
open scoped BigOperators
namespace PTOP.LinkModelPivot
open ProtocolRecords FoldCoset EndRecord EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot
open PTOP.SpecAttempt (Public)
open PTOP.LinkModel (TraceRows balanceAt eligibleColumn)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096

section Image
variable {F E Ch A₁ A₂ : Type*} [Field F] [Field E]
  [AddCommGroup A₁] [AddCommGroup A₂] {n m nq : ℕ}
  (pivot : Fin n → Bool) (c : Public F E Ch n m nq)
  (a₁ : A₁ →+ Columns F n) (a₂ : A₂ →+ Columns F n)

def balancedImage (a : A₁ →+ Columns F n) : AddSubgroup (Columns F n) :=
  ((balanceColumnsAt pivot c.inactive).comp a).range

/-- Factoring through balancing means literal composition with this map. -/
def afterBalanceE : Columns F n →+ Chart F n :=
  earlyE (canonicalEncode c.nodes) c.alpha c.w (extraCoefficients c.order c.first)

def afterBalanceL : Columns F n →+ Full F E n m nq :=
  (columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
    c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy
    c.nodes c.w).comp aProject

def afterBalanceU : Columns F n →+ URecord F nq :=
  extractU.comp ((columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
    c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy
    c.nodes c.w).comp bProject)

theorem sE_factors : sE pivot a₁ c =
    (afterBalanceE c).comp ((balanceColumnsAt pivot c.inactive).comp a₁) := rfl

theorem sL_factors : sL pivot a₁ c =
    (afterBalanceL pivot c).comp ((balanceColumnsAt pivot c.inactive).comp a₁) := by
  simp only [sL, fullL, afterBalanceL, AddMonoidHom.comp_assoc]

theorem sU_factors : sU pivot c = (afterBalanceU pivot c).comp (balanceColumnsAt pivot c.inactive) := by
  simp only [sU, fullU, afterBalanceU, AddMonoidHom.comp_assoc]

variable (same : balancedImage pivot c a₁ = balancedImage pivot c a₂)
include same

theorem balanced_match (a : A₁) : ∃ b : A₂,
    balanceColumnsAt pivot c.inactive (a₂ b) = balanceColumnsAt pivot c.inactive (a₁ a) := by
  have h : balanceColumnsAt pivot c.inactive (a₁ a) ∈ balancedImage pivot c a₁ := ⟨a,rfl⟩
  rw [same] at h
  exact h

theorem joint_match (a : A₁) : ∃ b : A₂,
    sE pivot a₂ c b = sE pivot a₁ c a ∧ sL pivot a₂ c b = sL pivot a₁ c a := by
  obtain ⟨b,hb⟩ := balanced_match pivot c a₁ a₂ same a
  refine ⟨b, ?_, ?_⟩
  · exact congrArg (afterBalanceE c) hb
  · simpa only [sL_factors, AddMonoidHom.comp_apply] using congrArg (afterBalanceL pivot c) hb

theorem sE_range : (sE pivot a₁ c).range = (sE pivot a₂ c).range := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb,_⟩ := joint_match pivot c a₁ a₂ same a
    exact ⟨b,hb⟩
  · rintro _ ⟨b,rfl⟩
    obtain ⟨a,ha,_⟩ := joint_match pivot c a₂ a₁ same.symm b
    exact ⟨a,ha⟩

theorem sL_range : (sL pivot a₁ c).range = (sL pivot a₂ c).range := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    obtain ⟨b,_,hb⟩ := joint_match pivot c a₁ a₂ same a
    exact ⟨b,hb⟩
  · rintro _ ⟨b,rfl⟩
    obtain ⟨a,_,ha⟩ := joint_match pivot c a₂ a₁ same.symm b
    exact ⟨a,ha⟩

theorem sE_onto : Function.Surjective (sE pivot a₁ c) ↔ Function.Surjective (sE pivot a₂ c) := by
  constructor
  · intro h y
    obtain ⟨a,rfl⟩ := h y
    obtain ⟨b,hb,_⟩ := joint_match pivot c a₁ a₂ same a
    exact ⟨b,hb⟩
  · intro h y
    obtain ⟨b,rfl⟩ := h y
    obtain ⟨a,ha,_⟩ := joint_match pivot c a₂ a₁ same.symm b
    exact ⟨a,ha⟩

theorem kernel_image : (sE pivot a₁ c).ker.map (sL pivot a₁ c) =
    (sE pivot a₂ c).ker.map (sL pivot a₂ c) := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hE,hL⟩ := joint_match pivot c a₁ a₂ same a
    exact ⟨b,hE.trans ha,hL⟩
  · rintro _ ⟨b,hb,rfl⟩
    obtain ⟨a,hE,hL⟩ := joint_match pivot c a₂ a₁ same.symm b
    exact ⟨a,hE.trans hb,hL⟩

theorem endGuard_invariant {Q : Type*} [AddCommGroup Q]
    (VP : (Chart F n × Full F E n m nq) →+ Q) :
    endGuard (sE pivot a₁ c) (sL pivot a₁ c) VP ↔ endGuard (sE pivot a₂ c) (sL pivot a₂ c) VP := by
  unfold endGuard
  rw [kernel_image pivot c a₁ a₂ same]

theorem sU_range : ((sU pivot c).comp a₁).range = ((sU pivot c).comp a₂).range := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := balanced_match pivot c a₁ a₂ same a
    refine ⟨b, ?_⟩
    simpa only [sU_factors, AddMonoidHom.comp_apply] using congrArg (afterBalanceU pivot c) hb
  · rintro _ ⟨b,rfl⟩
    obtain ⟨a,ha⟩ := balanced_match pivot c a₂ a₁ same.symm b
    refine ⟨a, ?_⟩
    simpa only [sU_factors, AddMonoidHom.comp_apply] using congrArg (afterBalanceU pivot c) ha

omit same in
/-- Typed factorization is equality after the subtype inclusion; no claim
that balancing of an untyped column produces a point of UT is needed. -/
theorem sMT_factors (base : Subfield F) (typed : ∀ a, a₁ a ∈ typedColumns base) (a : A₁) :
    (sMT pivot base a₁ c typed a).val = afterBalanceU pivot c (balanceColumnsAt pivot c.inactive (a₁ a)) := by
  change sU pivot c (a₁ a) = _
  rw [sU_factors]
  rfl

theorem sMT_range (base : Subfield F)
    (typed₁ : ∀ a, a₁ a ∈ typedColumns base)
    (typed₂ : ∀ a, a₂ a ∈ typedColumns base) :
    (sMT pivot base a₁ c typed₁).range = (sMT pivot base a₂ c typed₂).range := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := balanced_match pivot c a₁ a₂ same a
    refine ⟨b, Subtype.ext ?_⟩
    simpa only [sMT_factors] using congrArg (afterBalanceU pivot c) hb
  · rintro _ ⟨b,rfl⟩
    obtain ⟨a,ha⟩ := balanced_match pivot c a₂ a₁ same.symm b
    refine ⟨a, Subtype.ext ?_⟩
    simpa only [sMT_factors] using congrArg (afterBalanceU pivot c) ha

theorem sMT_onto (base : Subfield F)
    (typed₁ : ∀ a, a₁ a ∈ typedColumns base)
    (typed₂ : ∀ a, a₂ a ∈ typedColumns base) :
    Function.Surjective (sMT pivot base a₁ c typed₁) ↔
      Function.Surjective (sMT pivot base a₂ c typed₂) := by
  constructor
  · intro h y
    have hy : y ∈ (sMT pivot base a₁ c typed₁).range := h y
    rw [sMT_range pivot c a₁ a₂ same base typed₁ typed₂] at hy
    exact hy
  · intro h y
    have hy : y ∈ (sMT pivot base a₂ c typed₂).range := h y
    rw [← sMT_range pivot c a₁ a₂ same base typed₁ typed₂] at hy
    exact hy
end Image

section Obstruction
variable {F E Ch : Type} [Field F] [Field E]
  (pivot : Fin 10 → Bool) (c : Public F E Ch 10 64 22) (base : Subfield F)

def zeroCell : ConcreteSources.A base 10 :=
  (fun j r => if j = 0 ∧ r = pivot then 1 else 0, 0, 0)

theorem balance_singleton (C : Columns F 10) :
    balanceColumnsAt pivot {pivot} C 16 pivot = - C 16 pivot := by
  simp only [balanceColumnsAt, balancedAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_singleton]
  simp

/-- Every independent-source column vanishes at the deleted cell before balancing. -/
theorem independent_zero_cell (h : c.inactive = {pivot}) (z : EndDesign.A0 base) :
    balanceColumnsAt pivot c.inactive (EndDesignPivot.naturalSource pivot c base z) 16 pivot = 0 := by
  rw [h, balance_singleton]
  change -(balanceColumnsAt pivot c.inactive (EndDesignPivot.naturalCells pivot c base z) 16 pivot) = 0
  rw [h, balance_singleton]
  change -(-((EndDesignPivot.independentColumn pivot c base (z.1 0) pivot : base) : F)) = 0
  simp [EndDesignPivot.independentColumn]

theorem free_zero_cell (h : c.inactive = {pivot}) :
    balanceColumnsAt pivot c.inactive (ConcreteSources.aSource base 10 (zeroCell pivot base)) 16 pivot = -1 := by
  rw [h, balance_singleton]
  simp [ConcreteSources.aSource, zeroCell, towerA, liftColumn]

/-- M3 as stated, without excluding the dependent row from inactive, is false.
For any Public c the update {c with inactive := {pivot}} meets h. -/
theorem balanced_image_counterexample (h : c.inactive = {pivot}) :
    balancedImage pivot c (EndDesignPivot.naturalSource pivot c base) ≠
      balancedImage pivot c (ConcreteSources.aSource base 10) := by
  intro he
  have hm : balanceColumnsAt pivot c.inactive (ConcreteSources.aSource base 10 (zeroCell pivot base)) ∈
      balancedImage pivot c (ConcreteSources.aSource base 10) := ⟨zeroCell pivot base,rfl⟩
  rw [← he] at hm
  obtain ⟨z,hz⟩ := hm
  have hc := congrArg (fun C : Columns F 10 => C 16 pivot) hz
  change balanceColumnsAt pivot c.inactive (EndDesignPivot.naturalSource pivot c base z) 16 pivot =
    balanceColumnsAt pivot c.inactive (ConcreteSources.aSource base 10 (zeroCell pivot base)) 16 pivot at hc
  rw [independent_zero_cell pivot c base h z, free_zero_cell pivot c base h] at hc
  exact one_ne_zero (neg_eq_zero.mp hc.symm)
theorem counterexample_at_update :
    balancedImage pivot {c with inactive := {pivot}} (EndDesignPivot.naturalSource pivot
      {c with inactive := {pivot}} base) ≠
    balancedImage pivot {c with inactive := {pivot}} (ConcreteSources.aSource base 10) :=
  balanced_image_counterexample pivot {c with inactive := {pivot}} base rfl
end Obstruction

section SourceAgreement
variable {F E Ch : Type} [Field F] [Field E]
  (pivot : Fin 10 → Bool) (c : Public F E Ch 10 64 22) (base : Subfield F)

/-- The deleted-index map retains all information away from Boolean zero. -/
theorem independentIndex_injective : Function.Injective
    (fun r : {r : Fin 10 → Bool // r ≠ pivot} =>
      EndDesignPivot.independentIndex pivot c r.val r.property) := by
  intro r s h
  apply Subtype.ext
  apply c.order.symm.injective
  apply Fin.ext
  have hv := congrArg Fin.val h
  change (EndDesignPivot.independentIndex pivot c r.val r.property).val =
    (EndDesignPivot.independentIndex pivot c s.val s.property).val at hv
  dsimp only [EndDesignPivot.independentIndex] at hv
  have hr := (c.order.symm r.val).isLt
  have hs := (c.order.symm s.val).isLt
  have hz := (c.order.symm pivot).isLt
  have hrz : (c.order.symm r.val).val ≠ (c.order.symm pivot).val := by
    intro he
    exact r.property (c.order.symm.injective (Fin.ext he))
  have hsz : (c.order.symm s.val).val ≠ (c.order.symm pivot).val := by
    intro he
    exact s.property (c.order.symm.injective (Fin.ext he))
  change (if (c.order.symm r.val).val < (c.order.symm pivot).val
    then (c.order.symm r.val).val else (c.order.symm r.val).val - 1) =
    (if (c.order.symm s.val).val < (c.order.symm pivot).val
    then (c.order.symm s.val).val else (c.order.symm s.val).val - 1) at hv
  by_cases hrlt : (c.order.symm r.val).val < (c.order.symm pivot).val <;>
    by_cases hslt : (c.order.symm s.val).val < (c.order.symm pivot).val <;>
    simp only [hrlt, hslt, ite_true, ite_false] at hv <;> omega

def restrictIndependent {R : Type*} [Zero R] (v : (Fin 10 → Bool) → R)
    (i : Fin 1023) : R :=
  if h : ∃ r : {r : Fin 10 → Bool // r ≠ pivot},
      EndDesignPivot.independentIndex pivot c r.val r.property = i then v h.choose.val else 0

theorem restrictIndependent_apply {R : Type*} [Zero R]
    (v : (Fin 10 → Bool) → R) (r : Fin 10 → Bool) (hr : r ≠ pivot) :
    restrictIndependent pivot c v (EndDesignPivot.independentIndex pivot c r hr) = v r := by
  have h : ∃ s : {s : Fin 10 → Bool // s ≠ pivot},
      EndDesignPivot.independentIndex pivot c s.val s.property = EndDesignPivot.independentIndex pivot c r hr :=
    ⟨⟨r,hr⟩,rfl⟩
  rw [restrictIndependent, dite_eq_left h]
  have he : h.choose = ⟨r,hr⟩ := independentIndex_injective pivot c h.choose_spec
  exact congrArg (fun s : {r : Fin 10 → Bool // r ≠ pivot} => v s.val) he

/-- Balancing forgets the input at Boolean zero, provided it is not summed. -/
theorem balance_congr_off_zero (hz : pivot ∉ c.inactive)
    (C D : Columns F 10) (h : ∀ l r, r ≠ pivot → C l r = D l r) :
    balanceColumnsAt pivot c.inactive C = balanceColumnsAt pivot c.inactive D := by
  ext l r
  simp only [balanceColumnsAt, balancedAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  change (if r = pivot then -(∑ j ∈ c.inactive, C l j) else C l r) =
    (if r = pivot then -(∑ j ∈ c.inactive, D l j) else D l r)
  split_ifs with hr
  · congr 1
    exact Finset.sum_congr rfl (fun j hj => h l j (fun he => hz (he ▸ hj)))
  · exact h l r hr

theorem balance_idempotent (hz : pivot ∉ c.inactive) (C : Columns F 10) :
    balanceColumnsAt pivot c.inactive (balanceColumnsAt pivot c.inactive C) = balanceColumnsAt pivot c.inactive C := by
  apply balance_congr_off_zero pivot c hz
  intro l r hr
  simp only [balanceColumnsAt, balancedAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right hr]

def independentOfFree (a : ConcreteSources.A base 10) : EndDesign.A0 base :=
  (fun j => restrictIndependent pivot c (a.1 j),
    fun j => restrictIndependent pivot c (if j = 0 then a.2.1 else a.2.2))

theorem naturalCells_match_free (a : ConcreteSources.A base 10)
    (l : Fin 29) (r : Fin 10 → Bool) (hr : r ≠ pivot) :
    EndDesignPivot.naturalCells pivot c base (independentOfFree pivot c base a) l r =
      ConcreteSources.aSource base 10 a l r := by
  simp only [EndDesignPivot.naturalCells, ConcreteSources.aSource, independentOfFree,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, towerA, liftColumn,
    dite_apply, ite_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by omega
  simp only [h10, ite_false, ite_true]
  split_ifs <;> first
    | rfl
    | (simp only [EndDesignPivot.independentColumn, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, dite_eq_right hr];
       rw [restrictIndependent_apply pivot c _ r hr] <;> rfl)


def freeOfIndependent (a : EndDesign.A0 base) : ConcreteSources.A base 10 :=
  (fun j => EndDesignPivot.independentColumn pivot c base (a.1 j),
    EndDesignPivot.independentColumn pivot c F (a.2 0), EndDesignPivot.independentColumn pivot c F (a.2 1))

theorem freeOfIndependent_cells (a : EndDesign.A0 base) :
    ConcreteSources.aSource base 10 (freeOfIndependent pivot c base a) =
      EndDesignPivot.naturalCells pivot c base a := by
  ext l r
  simp only [ConcreteSources.aSource, freeOfIndependent, EndDesignPivot.naturalCells,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, towerA, liftColumn, dite_apply, ite_apply]
  split_ifs <;> rfl

/-- Corrected M3: the added premise is the first conjunct of homogeneousGeometry. -/
theorem a_balanced_image (hz : pivot ∉ c.inactive) :
    balancedImage pivot c (EndDesignPivot.naturalSource pivot c base) =
      balancedImage pivot c (ConcreteSources.aSource base 10) := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    refine ⟨freeOfIndependent pivot c base a, ?_⟩
    change balanceColumnsAt pivot c.inactive _ = balanceColumnsAt pivot c.inactive
      (balanceColumnsAt pivot c.inactive (EndDesignPivot.naturalCells pivot c base a))
    rw [freeOfIndependent_cells, balance_idempotent pivot c hz]
  · rintro _ ⟨a,rfl⟩
    refine ⟨independentOfFree pivot c base a, ?_⟩
    change balanceColumnsAt pivot c.inactive (balanceColumnsAt pivot c.inactive _) = _
    rw [balance_idempotent pivot c hz]
    exact balance_congr_off_zero pivot c hz _ _ (naturalCells_match_free pivot c base a)

theorem concrete_sE_onto (hz : pivot ∉ c.inactive) :
    Function.Surjective (sE pivot (EndDesignPivot.naturalSource pivot c base) c) ↔
      Function.Surjective (sE pivot (ConcreteSources.aSource base 10) c) :=
  sE_onto pivot c _ _ (a_balanced_image pivot c base hz)

theorem concrete_endGuard {Q : Type*} [AddCommGroup Q]
    (hz : pivot ∉ c.inactive) (VP : (Chart F 10 × Full F E 10 64 22) →+ Q) :
    endGuard (sE pivot (EndDesignPivot.naturalSource pivot c base) c)
      (sL pivot (EndDesignPivot.naturalSource pivot c base) c) VP ↔
    endGuard (sE pivot (ConcreteSources.aSource base 10) c)
      (sL pivot (ConcreteSources.aSource base 10) c) VP :=
  endGuard_invariant pivot c _ _ (a_balanced_image pivot c base hz) VP
end SourceAgreement

section ConcreteReduction
variable {F E Ch R S : Type} [Field F] [Field E] [AddCommGroup R] [AddCommGroup S]
  (pivot : Fin 10 → Bool) (c : Public F E Ch 10 64 22) (base : Subfield F)
  (Vd : EndDesign.SlotSpace F E →+ R) (O : EndDesign.SlotSpace F E →+ S)

/-- E1: descend only on the typed residual's zero set. Keep the raw slot space;
M-opening typing equations belong inside Vd, preserving the existing section
and dictionaries (6224 raw base coordinates, 3584 after typing). The next pass
must show early and trace-own coordinates vanish there, then express terminal,
fold and repeat residuals using kept slots. No all-record equality is asserted. -/
def SlotKernelDescent : Prop := ∀ x, VPT pivot base c (0,x) = 0 →
  Vd (EndDesign.slotCoordinates x) = 0 ∧ O (EndDesign.slotCoordinates x) = 0

/-- C: challenge-dependent S1--S7 coverage, in independent-cell coordinates. -/
def SlotCoverage : Prop := Vd.ker ⊓ O.ker ≤ (EndDesignPivot.Ed pivot c base).ker.map (EndDesignPivot.Ld pivot c base)

/-- The result is stated for the theory's free-cell source; independent cells
are used only for the design coverage calculation. E1 and C remain obligations. -/
theorem end_guard_of_slot_coverage
    (shape : EndLinkPivot.linearSourceShape pivot c (ConcreteSources.aSource base 10))
    (geometry : EndLinkPivot.homogeneousGeometry pivot c) (geometryBase : geoBase base c)
    (E1 : SlotKernelDescent pivot c base Vd O) (C : SlotCoverage pivot c base Vd O) :
    endGuard (sE pivot (ConcreteSources.aSource base 10) c)
      (sL pivot (ConcreteSources.aSource base 10) c) (VPT pivot base c) := by
  have same := a_balanced_image pivot c base geometry.1
  have completeFree := EndLinkPivot.typed_homogeneous_complete_direct pivot c base
    (ConcreteSources.aSource base 10)
    (fun a => aColumns_typed base _ (ConcreteSources.aTyped_concrete base 10 a))
    shape geometry geometryBase
  have complete : ∀ a, sE pivot (EndDesignPivot.naturalSource pivot c base) c a = 0 →
      VPT pivot base c (0,sL pivot (EndDesignPivot.naturalSource pivot c base) c a) = 0 := by
    intro a ha
    obtain ⟨b,hE,hL⟩ := joint_match pivot c _ _ same a
    rw [← hL]
    exact completeFree b (hE.trans ha)
  apply (concrete_endGuard pivot c base geometry.1 (VPT pivot base c)).mp
  exact PTOP.LinkModel.design_to_endGuard_kernel (AddEquiv.refl (EndDesign.A0 base))
    (AddEquiv.refl (Chart F 10)) (EndDesign.slotCoordinates (K:=F) (E:=E))
    (sE pivot (EndDesignPivot.naturalSource pivot c base) c) (sL pivot (EndDesignPivot.naturalSource pivot c base) c)
    (VPT pivot base c) (EndDesignPivot.slotSectionInjective pivot c base) complete
    (EndDesignPivot.Ed pivot c base) (EndDesignPivot.Ld pivot c base) Vd O rfl rfl E1 C
/-- Pointwise E1 checks on the old records require no challenge restriction. -/
theorem earlyTest_descent : VPT pivot base c (0,EndDesign.earlyTest) = 0 →
    Vd (EndDesign.slotCoordinates (EndDesign.earlyTest (K:=F) (E:=E))) = 0 ∧
      O (EndDesign.slotCoordinates (EndDesign.earlyTest (K:=F) (E:=E))) = 0 := by
  intro _
  rw [EndDesign.earlyTest_slots]
  exact ⟨map_zero _,map_zero _⟩

theorem terminalTest_descent : VPT pivot base c (0,EndDesign.terminalTest) = 0 →
    Vd (EndDesign.slotCoordinates (EndDesign.terminalTest (K:=F) (E:=E))) = 0 ∧
      O (EndDesign.slotCoordinates (EndDesign.terminalTest (K:=F) (E:=E))) = 0 := by
  intro _
  rw [EndDesign.terminalTest_slots]
  exact ⟨map_zero _,map_zero _⟩

/-- C at either old test's slot value has the zero-source witness. This does
not assert C at other slots or produce a concrete challenge satisfier. -/
theorem record_tests_covered :
    EndDesign.slotCoordinates (EndDesign.earlyTest (K:=F) (E:=E)) ∈
      (EndDesignPivot.Ed pivot c base).ker.map (EndDesignPivot.Ld pivot c base) ∧
    EndDesign.slotCoordinates (EndDesign.terminalTest (K:=F) (E:=E)) ∈
      (EndDesignPivot.Ed pivot c base).ker.map (EndDesignPivot.Ld pivot c base) := by
  rw [EndDesign.earlyTest_slots, EndDesign.terminalTest_slots]
  exact ⟨AddSubgroup.zero_mem _,AddSubgroup.zero_mem _⟩

end ConcreteReduction

section LaneInterfaces
variable {F E Ch : Type} [Field F] [Field E]
  (pivot : Fin 10 → Bool) (c : Public F E Ch 10 64 22) (base : Subfield F)

/-- All inactive rows, including the specification's overwritten row. -/
def allInactive : Finset TraceRows := insert pivot c.inactive

/-- Draws only: dependent trace cells are overwritten by the decoder below.
The padding excludes the specification dependent row, rather than a trace dep.
The pinned sizes are 3803 trace draws and 809 quartic padding cells; this
parametric carrier makes no unproved cardinality or source-attachment claim. -/
abbrev BIndependent (elig : Fin 16 → Finset TraceRows) :=
  (∀ l, elig l → base) × ((allInactive pivot c).erase pivot → F)

abbrev BCell (elig : Fin 16 → Finset TraceRows) :=
  Sum (Σ l : Fin 16, elig l) (((allInactive pivot c).erase pivot) × Fin 4)

def bCoordinates (elig : Fin 16 → Finset TraceRows) (tower : PTOP.LinkModel.TowerBasis base) :
    _root_.Equiv (BIndependent pivot c base elig) (BCell pivot c elig → base) where
  toFun b i := match i with
    | .inl ⟨l,r⟩ => b.1 l r
    | .inr (r,j) => tower.coords (b.2 r) j
  invFun w := (fun l r => w (.inl ⟨l,r⟩),
    fun r => tower.coords.symm (fun j => w (.inr (r,j))))
  left_inv b := by simp
  right_inv w := by
    funext i
    rcases i with ⟨l,r⟩ | ⟨r,j⟩
    · rfl
    · simp

/-- Generic b decoder: each trace lane uses its own elig and dep; H1 uses the
809 non-dependent inactive rows. No current ConcreteSources.bSource occurs. -/
def bIndependentSource (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows) :
    BIndependent pivot c base elig →+ Columns F 10 where
  toFun b l r := if hl : l.val < 16 then
      ((balanceAt (allInactive pivot c) (dep ⟨l.val,hl⟩)
        (eligibleColumn (elig ⟨l.val,hl⟩) (b.1 ⟨l.val,hl⟩)) r : base) : F)
    else if l.val = 26 then eligibleColumn ((allInactive pivot c).erase pivot) b.2 r else 0
  map_zero' := by
    ext l r
    split_ifs <;> simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
      map_zero, Subfield.coe_zero]
  map_add' b d := by
    ext l r
    simp only [Pi.add_apply]
    split_ifs <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
      Subfield.coe_add, add_zero]

/-- Immediate typing of the generic decoder; attachment to a sampler is separate. -/
theorem bIndependentSource_typed (elig : Fin 16 → Finset TraceRows)
    (dep : Fin 16 → TraceRows) (b : BIndependent pivot c base elig) :
    bIndependentSource pivot c base elig dep b ∈ typedColumns base := by
  intro l hl r
  simp only [bIndependentSource, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs with ht h26
  · exact Subtype.coe_prop _
  · omega
  · exact base.zero_mem

/-- Trace-side obligation: dep is inactive and is not a drawn cell, per lane. -/
def TraceDependentCells (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows) : Prop :=
  ∀ l, dep l ∈ allInactive pivot c ∧ dep l ∉ elig l

/-- To be supplied by the trace-side lane, using balanceAt_range_independent
per lane. These are full base-column ranges; restricted draw support is the
separate TraceCellSupport/attachment obligation, not inferred from this fact.
The zero-row exclusion is the first conjunct of homogeneousGeometry. -/
def TraceRebalancing (dep : Fin 16 → TraceRows) : Prop :=
  pivot ∉ c.inactive → ∀ l, dep l ∈ allInactive pivot c →
    ((((balancedAt pivot c.inactive : Column base 10 →ₗ[base] Column base 10)).toAddMonoidHom).comp
      (balanceAt (allInactive pivot c) (dep l))).range =
    ((((balancedAt pivot c.inactive : Column base 10 →ₗ[base] Column base 10)).toAddMonoidHom).comp
      (balancedAt pivot c.inactive).toAddMonoidHom).range

/-- Attachment to a future corrected additive source; full-column rebalancing
alone does not supply equality for restricted eligible-cell draws. -/
def BSourceImageAttachment {B : Type} [AddCommGroup B]
    (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)
    (b : B →+ Columns F 10) : Prop :=
  balancedImage pivot c (bIndependentSource pivot c base elig dep) = balancedImage pivot c b

/-- The immediate b-side M2 instance, conditional on exact source attachment. -/
theorem b_sMT_onto {B : Type} [AddCommGroup B]
    (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)
    (b : B →+ Columns F 10)
    (typed₀ : ∀ x, bIndependentSource pivot c base elig dep x ∈ typedColumns base)
    (typed : ∀ x, b x ∈ typedColumns base)
    (attachment : BSourceImageAttachment pivot c base elig dep b) :
    Function.Surjective (sMT pivot base (bIndependentSource pivot c base elig dep) c typed₀) ↔
      Function.Surjective (sMT pivot base b c typed) :=
  sMT_onto pivot c _ _ attachment base typed₀ typed

end LaneInterfaces

section SpecialCase

theorem zeroRow_eq : PTOP.LinkModel.zeroRow = fun _ => false := rfl

theorem balancedImage_false {F E Ch A₁ : Type*} [Field F] [Field E] [AddCommGroup A₁]
    {n m nq : ℕ} (c : Public F E Ch n m nq) (a : A₁ →+ Columns F n) :
    balancedImage (fun _ => false) c a = PTOP.LinkModel.balancedImage c a := by
  unfold balancedImage PTOP.LinkModel.balancedImage
  rw [balanceColumnsAt_false]

/-- The existing `PTOP.LinkModel.endGuard_invariant`, from the pivot statement. -/
theorem endGuard_invariant_of_pivot {F E Ch A₁ A₂ : Type*} [Field F] [Field E]
    [AddCommGroup A₁] [AddCommGroup A₂] {n m nq : ℕ} (c : Public F E Ch n m nq)
    (a₁ : A₁ →+ Columns F n) (a₂ : A₂ →+ Columns F n)
    (same : PTOP.LinkModel.balancedImage c a₁ = PTOP.LinkModel.balancedImage c a₂)
    {Q : Type*} [AddCommGroup Q] (VP : (Chart F n × Full F E n m nq) →+ Q) :
    endGuard (PTOP.SpecAttempt.sE a₁ c) (PTOP.SpecAttempt.sL a₁ c) VP ↔
      endGuard (PTOP.SpecAttempt.sE a₂ c) (PTOP.SpecAttempt.sL a₂ c) VP := by
  have h := endGuard_invariant (fun _ => false) c a₁ a₂
    (by rw [balancedImage_false, balancedImage_false]; exact same) VP
  rwa [PTOP.SpecAttemptPivot.sE_false, PTOP.SpecAttemptPivot.sE_false,
    PTOP.SpecAttemptPivot.sL_false, PTOP.SpecAttemptPivot.sL_false] at h

/-- The existing `PTOP.LinkModel.a_balanced_image` (corrected M3), from the pivot theorem. -/
theorem a_balanced_image_of_pivot {F E Ch : Type} [Field F] [Field E]
    (c : Public F E Ch 10 64 22) (base : Subfield F) (hz : PTOP.LinkModel.zeroRow ∉ c.inactive) :
    PTOP.LinkModel.balancedImage c (PTOP.EndDesign.naturalSource c base) =
      PTOP.LinkModel.balancedImage c (ConcreteSources.aSource base 10) := by
  have h := a_balanced_image (fun _ => false) c base hz
  rwa [balancedImage_false, balancedImage_false,
    PTOP.EndDesignPivot.naturalSource_false] at h

end SpecialCase

#print axioms balancedImage
#print axioms afterBalanceE
#print axioms afterBalanceL
#print axioms afterBalanceU
#print axioms sE_factors
#print axioms sL_factors
#print axioms sU_factors
#print axioms balanced_match
#print axioms joint_match
#print axioms sE_range
#print axioms sL_range
#print axioms sE_onto
#print axioms kernel_image
#print axioms endGuard_invariant
#print axioms sU_range
#print axioms sMT_factors
#print axioms sMT_range
#print axioms sMT_onto
#print axioms balance_singleton
#print axioms independent_zero_cell
#print axioms free_zero_cell
#print axioms balanced_image_counterexample
#print axioms counterexample_at_update
#print axioms independentIndex_injective
#print axioms restrictIndependent
#print axioms restrictIndependent_apply
#print axioms balance_congr_off_zero
#print axioms balance_idempotent
#print axioms independentOfFree
#print axioms naturalCells_match_free
#print axioms freeOfIndependent
#print axioms freeOfIndependent_cells
#print axioms a_balanced_image
#print axioms concrete_sE_onto
#print axioms concrete_endGuard
#print axioms SlotKernelDescent
#print axioms SlotCoverage
#print axioms end_guard_of_slot_coverage
#print axioms earlyTest_descent
#print axioms terminalTest_descent
#print axioms record_tests_covered
#print axioms allInactive
#print axioms BIndependent
#print axioms BCell
#print axioms bCoordinates
#print axioms bIndependentSource
#print axioms bIndependentSource_typed
#print axioms TraceDependentCells
#print axioms TraceRebalancing
#print axioms BSourceImageAttachment
#print axioms b_sMT_onto
#print axioms zeroRow_eq
#print axioms balancedImage_false
#print axioms endGuard_invariant_of_pivot
#print axioms a_balanced_image_of_pivot
end PTOP.LinkModelPivot
