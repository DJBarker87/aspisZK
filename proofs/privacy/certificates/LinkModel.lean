import ConcreteSources
import EndLink
import EndDesign

/-! Shared source interface. Per-proof, at fixed argument-determined challenges.
The unrestricted M3 obstruction is retained as `balanced_image_counterexample`.
Source attachment below uses the dependent-row exclusion from geometry. -/
noncomputable section
open scoped BigOperators
namespace PTOP.LinkModel
open ProtocolRecords FoldCoset EndRecord EarlyRows LateRows SpecAttempt TypedSpec
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096

/-- The sampler consumes only the first field. The remaining laws are separate. -/
structure TowerBasis {F : Type*} [Field F] (base : Subfield F) where
  coords : F ≃+ (Fin 4 → base)
  base_linear : ∀ (a : base) x i, coords ((a : F) * x) i = a * coords x i
  basis : Fin 4 → F
  reconstruct : ∀ x, x = ∑ i, (coords x i : F) * basis i
  embedded : ∀ (a : base) i, coords (a : F) i = if i = 0 then a else 0
  basis_zero : basis 0 = 1

/- A cheap product model for the tower laws. It is a ring, not a field,
so is deliberately not an instance of TowerBasis over a Subfield. -/
namespace ProductTower
abbrev F := Fin 4 → ℚ
def embed (a : ℚ) : F := fun _ => a
def coords : F ≃+ (Fin 4 → ℚ) where
  toFun x i := if i = 0 then x 0 else x i - x 0
  invFun x i := if i = 0 then x 0 else x i + x 0
  left_inv x := by
    funext i
    by_cases hi : i = 0
    · subst i; simp
    · simp [hi]
  right_inv x := by
    funext i
    by_cases hi : i = 0
    · subst i; simp
    · simp [hi]
  map_add' x y := by funext i; dsimp; split_ifs <;> ring

def basis (i : Fin 4) : F := if i = 0 then 1 else Pi.single i 1

theorem base_linear (a : ℚ) (x : F) (i : Fin 4) :
    coords (embed a * x) i = a * coords x i := by
  change (if i = 0 then a * x 0 else a * x i - a * x 0) =
    a * (if i = 0 then x 0 else x i - x 0)
  split_ifs <;> ring

theorem embedded (a : ℚ) (i : Fin 4) :
    coords (embed a) i = if i = 0 then a else 0 := by
  change (if i = 0 then a else a-a) = _
  split_ifs <;> ring

theorem basis_zero : basis 0 = 1 := ite_eq_left rfl

theorem reconstruct (x : F) : x = ∑ i, embed (coords x i) * basis i := by
  funext j
  fin_cases j <;>
    simp [Fin.sum_univ_succ, embed, coords, basis, Pi.single_apply]
end ProductTower

section Image
variable {F E Ch A₁ A₂ : Type*} [Field F] [Field E]
  [AddCommGroup A₁] [AddCommGroup A₂] {n m nq : ℕ}
  (c : Public F E Ch n m nq)
  (a₁ : A₁ →+ Columns F n) (a₂ : A₂ →+ Columns F n)

def balancedImage (a : A₁ →+ Columns F n) : AddSubgroup (Columns F n) :=
  ((balanceColumns c.inactive).comp a).range

/-- Factoring through balancing means literal composition with this map. -/
def afterBalanceE : Columns F n →+ Chart F n :=
  earlyE (canonicalEncode c.nodes) c.alpha c.w (extraCoefficients c.order c.first)

def afterBalanceL : Columns F n →+ Full F E n m nq :=
  (columnRecord c.order c.first c.inactive c.alpha c.shift c.zx c.zy
    c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy
    c.nodes c.w).comp aProject

def afterBalanceU : Columns F n →+ URecord F nq :=
  extractU.comp ((columnRecord c.order c.first c.inactive c.alpha c.shift c.zx c.zy
    c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy
    c.nodes c.w).comp bProject)

theorem sE_factors : sE a₁ c =
    (afterBalanceE c).comp ((balanceColumns c.inactive).comp a₁) := rfl

theorem sL_factors : sL a₁ c =
    (afterBalanceL c).comp ((balanceColumns c.inactive).comp a₁) := by
  simp only [sL, fullL, afterBalanceL, AddMonoidHom.comp_assoc]

theorem sU_factors : sU c = (afterBalanceU c).comp (balanceColumns c.inactive) := by
  simp only [sU, fullU, afterBalanceU, AddMonoidHom.comp_assoc]

variable (same : balancedImage c a₁ = balancedImage c a₂)
include same

theorem balanced_match (a : A₁) : ∃ b : A₂,
    balanceColumns c.inactive (a₂ b) = balanceColumns c.inactive (a₁ a) := by
  have h : balanceColumns c.inactive (a₁ a) ∈ balancedImage c a₁ := ⟨a,rfl⟩
  rw [same] at h
  exact h

theorem joint_match (a : A₁) : ∃ b : A₂,
    sE a₂ c b = sE a₁ c a ∧ sL a₂ c b = sL a₁ c a := by
  obtain ⟨b,hb⟩ := balanced_match c a₁ a₂ same a
  refine ⟨b, ?_, ?_⟩
  · exact congrArg (afterBalanceE c) hb
  · simpa only [sL_factors, AddMonoidHom.comp_apply] using congrArg (afterBalanceL c) hb

theorem sE_range : (sE a₁ c).range = (sE a₂ c).range := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb,_⟩ := joint_match c a₁ a₂ same a
    exact ⟨b,hb⟩
  · rintro _ ⟨b,rfl⟩
    obtain ⟨a,ha,_⟩ := joint_match c a₂ a₁ same.symm b
    exact ⟨a,ha⟩

theorem sL_range : (sL a₁ c).range = (sL a₂ c).range := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    obtain ⟨b,_,hb⟩ := joint_match c a₁ a₂ same a
    exact ⟨b,hb⟩
  · rintro _ ⟨b,rfl⟩
    obtain ⟨a,_,ha⟩ := joint_match c a₂ a₁ same.symm b
    exact ⟨a,ha⟩

theorem sE_onto : Function.Surjective (sE a₁ c) ↔ Function.Surjective (sE a₂ c) := by
  constructor
  · intro h y
    obtain ⟨a,rfl⟩ := h y
    obtain ⟨b,hb,_⟩ := joint_match c a₁ a₂ same a
    exact ⟨b,hb⟩
  · intro h y
    obtain ⟨b,rfl⟩ := h y
    obtain ⟨a,ha,_⟩ := joint_match c a₂ a₁ same.symm b
    exact ⟨a,ha⟩

theorem kernel_image : (sE a₁ c).ker.map (sL a₁ c) =
    (sE a₂ c).ker.map (sL a₂ c) := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hE,hL⟩ := joint_match c a₁ a₂ same a
    exact ⟨b,hE.trans ha,hL⟩
  · rintro _ ⟨b,hb,rfl⟩
    obtain ⟨a,hE,hL⟩ := joint_match c a₂ a₁ same.symm b
    exact ⟨a,hE.trans hb,hL⟩

theorem endGuard_invariant {Q : Type*} [AddCommGroup Q]
    (VP : (Chart F n × Full F E n m nq) →+ Q) :
    endGuard (sE a₁ c) (sL a₁ c) VP ↔ endGuard (sE a₂ c) (sL a₂ c) VP := by
  unfold endGuard
  rw [kernel_image c a₁ a₂ same]

theorem sU_range : ((sU c).comp a₁).range = ((sU c).comp a₂).range := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := balanced_match c a₁ a₂ same a
    refine ⟨b, ?_⟩
    simpa only [sU_factors, AddMonoidHom.comp_apply] using congrArg (afterBalanceU c) hb
  · rintro _ ⟨b,rfl⟩
    obtain ⟨a,ha⟩ := balanced_match c a₂ a₁ same.symm b
    refine ⟨a, ?_⟩
    simpa only [sU_factors, AddMonoidHom.comp_apply] using congrArg (afterBalanceU c) ha

omit same in
/-- Typed factorization is equality after the subtype inclusion; no claim
that balancing of an untyped column produces a point of UT is needed. -/
theorem sMT_factors (base : Subfield F) (typed : ∀ a, a₁ a ∈ typedColumns base) (a : A₁) :
    (sMT base a₁ c typed a).val = afterBalanceU c (balanceColumns c.inactive (a₁ a)) := by
  change sU c (a₁ a) = _
  rw [sU_factors]
  rfl

theorem sMT_range (base : Subfield F)
    (typed₁ : ∀ a, a₁ a ∈ typedColumns base)
    (typed₂ : ∀ a, a₂ a ∈ typedColumns base) :
    (sMT base a₁ c typed₁).range = (sMT base a₂ c typed₂).range := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := balanced_match c a₁ a₂ same a
    refine ⟨b, Subtype.ext ?_⟩
    simpa only [sMT_factors] using congrArg (afterBalanceU c) hb
  · rintro _ ⟨b,rfl⟩
    obtain ⟨a,ha⟩ := balanced_match c a₂ a₁ same.symm b
    refine ⟨a, Subtype.ext ?_⟩
    simpa only [sMT_factors] using congrArg (afterBalanceU c) ha

theorem sMT_onto (base : Subfield F)
    (typed₁ : ∀ a, a₁ a ∈ typedColumns base)
    (typed₂ : ∀ a, a₂ a ∈ typedColumns base) :
    Function.Surjective (sMT base a₁ c typed₁) ↔
      Function.Surjective (sMT base a₂ c typed₂) := by
  constructor
  · intro h y
    have hy : y ∈ (sMT base a₁ c typed₁).range := h y
    rw [sMT_range c a₁ a₂ same base typed₁ typed₂] at hy
    exact hy
  · intro h y
    have hy : y ∈ (sMT base a₂ c typed₂).range := h y
    rw [← sMT_range c a₁ a₂ same base typed₁ typed₂] at hy
    exact hy
end Image

section Obstruction
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22) (base : Subfield F)

def zeroRow : Fin 10 → Bool := fun _ => false

def zeroCell : ConcreteSources.A base 10 :=
  (fun j r => if j = 0 ∧ r = zeroRow then 1 else 0, 0, 0)

theorem balance_singleton (C : Columns F 10) :
    balanceColumns {zeroRow} C 16 zeroRow = - C 16 zeroRow := by
  simp only [balanceColumns, balanced, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_singleton]
  exact ite_eq_left rfl

/-- Every independent-source column vanishes at the deleted cell before balancing. -/
theorem independent_zero_cell (h : c.inactive = {zeroRow}) (z : EndDesign.A0 base) :
    balanceColumns c.inactive (EndDesign.naturalSource c base z) 16 zeroRow = 0 := by
  rw [h, balance_singleton]
  change -(balanceColumns c.inactive (EndDesign.naturalCells c base z) 16 zeroRow) = 0
  rw [h, balance_singleton]
  change -(-((EndDesign.independentColumn c base (z.1 0) zeroRow : base) : F)) = 0
  simp only [EndDesign.independentColumn, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    dite_eq_left (show zeroRow = (fun _ => false) from rfl), Subfield.coe_zero, neg_zero]

theorem free_zero_cell (h : c.inactive = {zeroRow}) :
    balanceColumns c.inactive (ConcreteSources.aSource base 10 (zeroCell base)) 16 zeroRow = -1 := by
  rw [h, balance_singleton]
  rfl

/-- M3 as stated, without excluding the dependent row from inactive, is false.
For any Public c the update {c with inactive := {zeroRow}} meets h. -/
theorem balanced_image_counterexample (h : c.inactive = {zeroRow}) :
    balancedImage c (EndDesign.naturalSource c base) ≠
      balancedImage c (ConcreteSources.aSource base 10) := by
  intro he
  have hm : balanceColumns c.inactive (ConcreteSources.aSource base 10 (zeroCell base)) ∈
      balancedImage c (ConcreteSources.aSource base 10) := ⟨zeroCell base,rfl⟩
  rw [← he] at hm
  obtain ⟨z,hz⟩ := hm
  have hc := congrArg (fun C : Columns F 10 => C 16 zeroRow) hz
  change balanceColumns c.inactive (EndDesign.naturalSource c base z) 16 zeroRow =
    balanceColumns c.inactive (ConcreteSources.aSource base 10 (zeroCell base)) 16 zeroRow at hc
  rw [independent_zero_cell c base h z, free_zero_cell c base h] at hc
  exact one_ne_zero (neg_eq_zero.mp hc.symm)
theorem counterexample_at_update :
    balancedImage {c with inactive := {zeroRow}} (EndDesign.naturalSource
      {c with inactive := {zeroRow}} base) ≠
    balancedImage {c with inactive := {zeroRow}} (ConcreteSources.aSource base 10) :=
  balanced_image_counterexample {c with inactive := {zeroRow}} base rfl
end Obstruction

section SourceAgreement
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22) (base : Subfield F)

/-- The deleted-index map retains all information away from Boolean zero. -/
theorem independentIndex_injective : Function.Injective
    (fun r : {r : Fin 10 → Bool // r ≠ zeroRow} =>
      EndDesign.independentIndex c r.val r.property) := by
  intro r s h
  apply Subtype.ext
  apply c.order.symm.injective
  apply Fin.ext
  have hv := congrArg Fin.val h
  change (EndDesign.independentIndex c r.val r.property).val =
    (EndDesign.independentIndex c s.val s.property).val at hv
  dsimp only [EndDesign.independentIndex] at hv
  have hr := (c.order.symm r.val).isLt
  have hs := (c.order.symm s.val).isLt
  have hz := (c.order.symm zeroRow).isLt
  have hrz : (c.order.symm r.val).val ≠ (c.order.symm zeroRow).val := by
    intro he
    exact r.property (c.order.symm.injective (Fin.ext he))
  have hsz : (c.order.symm s.val).val ≠ (c.order.symm zeroRow).val := by
    intro he
    exact s.property (c.order.symm.injective (Fin.ext he))
  change (if (c.order.symm r.val).val < (c.order.symm zeroRow).val
    then (c.order.symm r.val).val else (c.order.symm r.val).val - 1) =
    (if (c.order.symm s.val).val < (c.order.symm zeroRow).val
    then (c.order.symm s.val).val else (c.order.symm s.val).val - 1) at hv
  by_cases hrlt : (c.order.symm r.val).val < (c.order.symm zeroRow).val <;>
    by_cases hslt : (c.order.symm s.val).val < (c.order.symm zeroRow).val <;>
    simp only [hrlt, hslt, ite_true, ite_false] at hv <;> omega

def restrictIndependent {R : Type*} [Zero R] (v : (Fin 10 → Bool) → R)
    (i : Fin 1023) : R :=
  if h : ∃ r : {r : Fin 10 → Bool // r ≠ zeroRow},
      EndDesign.independentIndex c r.val r.property = i then v h.choose.val else 0

theorem restrictIndependent_apply {R : Type*} [Zero R]
    (v : (Fin 10 → Bool) → R) (r : Fin 10 → Bool) (hr : r ≠ zeroRow) :
    restrictIndependent c v (EndDesign.independentIndex c r hr) = v r := by
  have h : ∃ s : {s : Fin 10 → Bool // s ≠ zeroRow},
      EndDesign.independentIndex c s.val s.property = EndDesign.independentIndex c r hr :=
    ⟨⟨r,hr⟩,rfl⟩
  rw [restrictIndependent, dite_eq_left h]
  have he : h.choose = ⟨r,hr⟩ := independentIndex_injective c h.choose_spec
  exact congrArg (fun s : {r : Fin 10 → Bool // r ≠ zeroRow} => v s.val) he

/-- Balancing forgets the input at Boolean zero, provided it is not summed. -/
theorem balance_congr_off_zero (hz : zeroRow ∉ c.inactive)
    (C D : Columns F 10) (h : ∀ l r, r ≠ zeroRow → C l r = D l r) :
    balanceColumns c.inactive C = balanceColumns c.inactive D := by
  ext l r
  simp only [balanceColumns, balanced, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  change (if r = zeroRow then -(∑ j ∈ c.inactive, C l j) else C l r) =
    (if r = zeroRow then -(∑ j ∈ c.inactive, D l j) else D l r)
  split_ifs with hr
  · congr 1
    exact Finset.sum_congr rfl (fun j hj => h l j (fun he => hz (he ▸ hj)))
  · exact h l r hr

theorem balance_idempotent (hz : zeroRow ∉ c.inactive) (C : Columns F 10) :
    balanceColumns c.inactive (balanceColumns c.inactive C) = balanceColumns c.inactive C := by
  apply balance_congr_off_zero c hz
  intro l r hr
  change r ≠ (fun _ => false) at hr
  simp only [balanceColumns, balanced, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right hr]

def independentOfFree (a : ConcreteSources.A base 10) : EndDesign.A0 base :=
  (fun j => restrictIndependent c (a.1 j),
    fun j => restrictIndependent c (if j = 0 then a.2.1 else a.2.2))

theorem naturalCells_match_free (a : ConcreteSources.A base 10)
    (l : Fin 29) (r : Fin 10 → Bool) (hr : r ≠ zeroRow) :
    EndDesign.naturalCells c base (independentOfFree c base a) l r =
      ConcreteSources.aSource base 10 a l r := by
  simp only [EndDesign.naturalCells, ConcreteSources.aSource, independentOfFree,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, towerA, liftColumn,
    dite_apply, ite_apply]
  change r ≠ (fun _ => false) at hr
  have h10 : (1 : Fin 2) ≠ 0 := by omega
  simp only [h10, ite_false, ite_true]
  split_ifs <;> first
    | rfl
    | (simp only [EndDesign.independentColumn, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, dite_eq_right hr];
       rw [restrictIndependent_apply c _ r hr] <;> rfl)


def freeOfIndependent (a : EndDesign.A0 base) : ConcreteSources.A base 10 :=
  (fun j => EndDesign.independentColumn c base (a.1 j),
    EndDesign.independentColumn c F (a.2 0), EndDesign.independentColumn c F (a.2 1))

theorem freeOfIndependent_cells (a : EndDesign.A0 base) :
    ConcreteSources.aSource base 10 (freeOfIndependent c base a) =
      EndDesign.naturalCells c base a := by
  ext l r
  simp only [ConcreteSources.aSource, freeOfIndependent, EndDesign.naturalCells,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, towerA, liftColumn, dite_apply, ite_apply]
  split_ifs <;> rfl

/-- Corrected M3: the added premise is the first conjunct of homogeneousGeometry. -/
theorem a_balanced_image (hz : zeroRow ∉ c.inactive) :
    balancedImage c (EndDesign.naturalSource c base) =
      balancedImage c (ConcreteSources.aSource base 10) := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    refine ⟨freeOfIndependent c base a, ?_⟩
    change balanceColumns c.inactive _ = balanceColumns c.inactive
      (balanceColumns c.inactive (EndDesign.naturalCells c base a))
    rw [freeOfIndependent_cells, balance_idempotent c hz]
  · rintro _ ⟨a,rfl⟩
    refine ⟨independentOfFree c base a, ?_⟩
    change balanceColumns c.inactive (balanceColumns c.inactive _) = _
    rw [balance_idempotent c hz]
    exact balance_congr_off_zero c hz _ _ (naturalCells_match_free c base a)

theorem concrete_sE_onto (hz : zeroRow ∉ c.inactive) :
    Function.Surjective (sE (EndDesign.naturalSource c base) c) ↔
      Function.Surjective (sE (ConcreteSources.aSource base 10) c) :=
  sE_onto c _ _ (a_balanced_image c base hz)

theorem concrete_endGuard {Q : Type*} [AddCommGroup Q]
    (hz : zeroRow ∉ c.inactive) (VP : (Chart F 10 × Full F E 10 64 22) →+ Q) :
    endGuard (sE (EndDesign.naturalSource c base) c)
      (sL (EndDesign.naturalSource c base) c) VP ↔
    endGuard (sE (ConcreteSources.aSource base 10) c)
      (sL (ConcreteSources.aSource base 10) c) VP :=
  endGuard_invariant c _ _ (a_balanced_image c base hz) VP
end SourceAgreement

section KernelTransport
variable {A Z H D X Y Q R S : Type*}
  [AddCommGroup A] [AddCommGroup Z] [AddCommGroup H] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Q]
  [AddCommGroup R] [AddCommGroup S]

/-- Only descent of the zero set and one coverage inclusion are consumed. -/
theorem design_to_endGuard_kernel (sourceCoordinates : A ≃+ Z)
    (earlyCoordinates : H ≃+ D) (slotCoordinates : X →+ Y)
    (E : A →+ H) (L : A →+ X) (VP : (H × X) →+ Q)
    (slotSectionInjective : Set.InjOn slotCoordinates {x | VP (0,x) = 0})
    (complete : ∀ a, E a = 0 → VP (0,L a) = 0)
    (Ed : Z →+ D) (Ld : Z →+ Y) (Vd : Y →+ R) (O : Y →+ S)
    (earlyDictionary : Ed.comp sourceCoordinates.toAddMonoidHom =
      earlyCoordinates.toAddMonoidHom.comp E)
    (recordDictionary : Ld.comp sourceCoordinates.toAddMonoidHom = slotCoordinates.comp L)
    (E1 : ∀ x, VP (0,x) = 0 → Vd (slotCoordinates x) = 0 ∧ O (slotCoordinates x) = 0)
    (C : Vd.ker ⊓ O.ker ≤ Ed.ker.map Ld) : endGuard E L VP := by
  have early (a : A) : Ed (sourceCoordinates a) = earlyCoordinates (E a) :=
    DFunLike.congr_fun earlyDictionary a
  have record (a : A) : Ld (sourceCoordinates a) = slotCoordinates (L a) :=
    DFunLike.congr_fun recordDictionary a
  apply le_antisymm
  · rintro x ⟨a,ha,rfl⟩
    exact complete a ha
  · intro x hx
    have hv : VP (0,x) = 0 := hx
    obtain ⟨z,hz,hzx⟩ := C (E1 x hv)
    let a := sourceCoordinates.symm z
    have hza : sourceCoordinates a = z := sourceCoordinates.apply_symm_apply z
    have hea : E a = 0 := by
      apply earlyCoordinates.injective
      rw [map_zero, ← early, hza]
      exact hz
    refine ⟨a,hea,?_⟩
    apply slotSectionInjective (complete a hea) hv
    rw [← record, hza, hzx]
end KernelTransport

namespace KernelToy
open EndLink.Toy
/-- Nonzero image/kernel witnesses are supplied by `nontrivial` below. -/
theorem descent : ∀ x : X, vp (0,x) = 0 →
    (0 : ℤ →+ ℤ) (slots x) = 0 ∧ (0 : ℤ →+ ℤ) (slots x) = 0 :=
  fun _ _ => ⟨rfl,rfl⟩

theorem joint_instance : endGuard early (AddMonoidHom.id X) vp :=
  design_to_endGuard_kernel (AddEquiv.refl X) (AddEquiv.refl ℤ) slots
    early (AddMonoidHom.id X) vp section_injective completeness early slots
    (0 : ℤ →+ ℤ) (0 : ℤ →+ ℤ) rfl rfl descent (le_of_eq coverage.symm)

theorem nontrivial : ((0,1) : X) ∈ early.ker.map (AddMonoidHom.id X) ∧
    ((1,0) : X) ∉ early.ker.map (AddMonoidHom.id X) := EndLink.Toy.nontrivial

theorem terminal_record : slots ((1,0) : X) = 0 ∧ vp (0,((1,0) : X)) = 1 :=
  ⟨rfl, sub_zero 1⟩

theorem old_global_dictionary_false (v : ℤ →+ ℤ) :
    v.comp slots ≠ vp.comp (laterIn (H:=ℤ)) := by
  intro h
  have he := DFunLike.congr_fun h ((1,0) : X)
  change v 0 = (1:ℤ)-0 at he
  rw [map_zero, sub_zero] at he
  exact Int.zero_ne_one he

/-- Same section, E1 and early dictionary; changed L has its own exact dictionary. -/
theorem violator_remaining :
    early.comp (AddEquiv.refl X).toAddMonoidHom =
      (AddEquiv.refl ℤ).toAddMonoidHom.comp early ∧
    (0 : X →+ ℤ).comp (AddEquiv.refl X).toAddMonoidHom = slots.comp badL ∧
    Set.InjOn slots {x | vp (0,x) = 0} ∧
    (∀ a, early a = 0 → vp (0,badL a) = 0) ∧
    (∀ x, vp (0,x) = 0 → (0 : ℤ →+ ℤ) (slots x) = 0 ∧
      (0 : ℤ →+ ℤ) (slots x) = 0) :=
  ⟨rfl,bad_record,section_injective,bad_complete,descent⟩

theorem violator_coverage : ¬ ((0 : ℤ →+ ℤ).ker ⊓ (0 : ℤ →+ ℤ).ker ≤
    early.ker.map (0 : X →+ ℤ)) := by
  intro h
  obtain ⟨a,_,ha⟩ := h (show (1:ℤ) ∈ (0 : ℤ →+ ℤ).ker ⊓ (0 : ℤ →+ ℤ).ker from ⟨rfl,rfl⟩)
  exact Int.zero_ne_one ha

theorem violator_endGuard : ¬ endGuard early badL vp := EndLink.Toy.bad_endGuard
end KernelToy

section ConcreteReduction
variable {F E Ch R S : Type} [Field F] [Field E] [AddCommGroup R] [AddCommGroup S]
  (c : Public F E Ch 10 64 22) (base : Subfield F)
  (Vd : EndDesign.SlotSpace F E →+ R) (O : EndDesign.SlotSpace F E →+ S)

/-- E1: descend only on the typed residual's zero set. Keep the raw slot space;
M-opening typing equations belong inside Vd, preserving the existing section
and dictionaries (6224 raw base coordinates, 3584 after typing). The next pass
must show early and trace-own coordinates vanish there, then express terminal,
fold and repeat residuals using kept slots. No all-record equality is asserted. -/
def SlotKernelDescent : Prop := ∀ x, VPT base c (0,x) = 0 →
  Vd (EndDesign.slotCoordinates x) = 0 ∧ O (EndDesign.slotCoordinates x) = 0

/-- C: challenge-dependent S1--S7 coverage, in independent-cell coordinates. -/
def SlotCoverage : Prop := Vd.ker ⊓ O.ker ≤ (EndDesign.Ed c base).ker.map (EndDesign.Ld c base)

/-- The result is stated for the theory's free-cell source; independent cells
are used only for the design coverage calculation. E1 and C remain obligations. -/
theorem end_guard_of_slot_coverage
    (shape : EndLink.linearSourceShape c (ConcreteSources.aSource base 10))
    (geometry : EndLink.homogeneousGeometry c) (geometryBase : geoBase base c)
    (E1 : SlotKernelDescent c base Vd O) (C : SlotCoverage c base Vd O) :
    endGuard (sE (ConcreteSources.aSource base 10) c)
      (sL (ConcreteSources.aSource base 10) c) (VPT base c) := by
  have same := a_balanced_image c base geometry.1
  have completeFree := EndLink.typed_homogeneous_complete_direct c base
    (ConcreteSources.aSource base 10)
    (fun a => aColumns_typed base _ (ConcreteSources.aTyped_concrete base 10 a))
    shape geometry geometryBase
  have complete : ∀ a, sE (EndDesign.naturalSource c base) c a = 0 →
      VPT base c (0,sL (EndDesign.naturalSource c base) c a) = 0 := by
    intro a ha
    obtain ⟨b,hE,hL⟩ := joint_match c _ _ same a
    rw [← hL]
    exact completeFree b (hE.trans ha)
  apply (concrete_endGuard c base geometry.1 (VPT base c)).mp
  exact design_to_endGuard_kernel (AddEquiv.refl (EndDesign.A0 base))
    (AddEquiv.refl (Chart F 10)) (EndDesign.slotCoordinates (K:=F) (E:=E))
    (sE (EndDesign.naturalSource c base) c) (sL (EndDesign.naturalSource c base) c)
    (VPT base c) (EndDesign.slotSectionInjective c base) complete
    (EndDesign.Ed c base) (EndDesign.Ld c base) Vd O rfl rfl E1 C
/-- Pointwise E1 checks on the old records require no challenge restriction. -/
theorem earlyTest_descent : VPT base c (0,EndDesign.earlyTest) = 0 →
    Vd (EndDesign.slotCoordinates (EndDesign.earlyTest (K:=F) (E:=E))) = 0 ∧
      O (EndDesign.slotCoordinates (EndDesign.earlyTest (K:=F) (E:=E))) = 0 := by
  intro _
  rw [EndDesign.earlyTest_slots]
  exact ⟨map_zero _,map_zero _⟩

theorem terminalTest_descent : VPT base c (0,EndDesign.terminalTest) = 0 →
    Vd (EndDesign.slotCoordinates (EndDesign.terminalTest (K:=F) (E:=E))) = 0 ∧
      O (EndDesign.slotCoordinates (EndDesign.terminalTest (K:=F) (E:=E))) = 0 := by
  intro _
  rw [EndDesign.terminalTest_slots]
  exact ⟨map_zero _,map_zero _⟩

/-- C at either old test's slot value has the zero-source witness. This does
not assert C at other slots or produce a concrete challenge satisfier. -/
theorem record_tests_covered :
    EndDesign.slotCoordinates (EndDesign.earlyTest (K:=F) (E:=E)) ∈
      (EndDesign.Ed c base).ker.map (EndDesign.Ld c base) ∧
    EndDesign.slotCoordinates (EndDesign.terminalTest (K:=F) (E:=E)) ∈
      (EndDesign.Ed c base).ker.map (EndDesign.Ld c base) := by
  rw [EndDesign.earlyTest_slots, EndDesign.terminalTest_slots]
  exact ⟨AddSubgroup.zero_mem _,AddSubgroup.zero_mem _⟩

end ConcreteReduction

section LaneInterfaces
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22) (base : Subfield F)

abbrev TraceRows := Fin 10 → Bool
/-- All inactive rows, including the specification's overwritten row. -/
def allInactive : Finset TraceRows := insert zeroRow c.inactive

/-- Draws only: dependent trace cells are overwritten by the decoder below.
The padding excludes the specification dependent row, rather than a trace dep.
The pinned sizes are 3803 trace draws and 809 quartic padding cells; this
parametric carrier makes no unproved cardinality or source-attachment claim. -/
abbrev BIndependent (elig : Fin 16 → Finset TraceRows) :=
  (∀ l, elig l → base) × ((allInactive c).erase zeroRow → F)

abbrev BCell (elig : Fin 16 → Finset TraceRows) :=
  Sum (Σ l : Fin 16, elig l) (((allInactive c).erase zeroRow) × Fin 4)

def bCoordinates (elig : Fin 16 → Finset TraceRows) (tower : TowerBasis base) :
    _root_.Equiv (BIndependent c base elig) (BCell c elig → base) where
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

/-- Overwrite one cell using the other inactive cells. Inactive here includes
that dependent cell; the specification's balancing instead takes c.inactive. -/
def balanceAt {K : Type*} [Field K] (inactive : Finset TraceRows) (dep : TraceRows) :
    Column K 10 →+ Column K 10 where
  toFun C r := if r = dep then -(∑ j ∈ inactive.erase dep, C j) else C r
  map_zero' := by ext r; simp
  map_add' C D := by ext r; simp [Finset.sum_add_distrib]; split_ifs <;> ring

def eligibleColumn {K : Type*} [AddCommGroup K] (rows : Finset TraceRows) :
    (rows → K) →+ Column K 10 where
  toFun b r := if hr : r ∈ rows then b ⟨r,hr⟩ else 0
  map_zero' := by ext r; split_ifs <;> rfl
  map_add' b d := by
    ext r
    simp only [Pi.add_apply]
    split_ifs <;> simp only [add_zero]

/-- Generic b decoder: each trace lane uses its own elig and dep; H1 uses the
809 non-dependent inactive rows. No current ConcreteSources.bSource occurs. -/
def bIndependentSource (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows) :
    BIndependent c base elig →+ Columns F 10 where
  toFun b l r := if hl : l.val < 16 then
      ((balanceAt (allInactive c) (dep ⟨l.val,hl⟩)
        (eligibleColumn (elig ⟨l.val,hl⟩) (b.1 ⟨l.val,hl⟩)) r : base) : F)
    else if l.val = 26 then eligibleColumn ((allInactive c).erase zeroRow) b.2 r else 0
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
    (dep : Fin 16 → TraceRows) (b : BIndependent c base elig) :
    bIndependentSource c base elig dep b ∈ typedColumns base := by
  intro l hl r
  simp only [bIndependentSource, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs with ht h26
  · exact Subtype.coe_prop _
  · omega
  · exact base.zero_mem

/-- Trace-side obligation: dep is inactive and is not a drawn cell, per lane. -/
def TraceDependentCells (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows) : Prop :=
  ∀ l, dep l ∈ allInactive c ∧ dep l ∉ elig l

/-- To be supplied by the trace-side lane, using balanceAt_range_independent
per lane. These are full base-column ranges; restricted draw support is the
separate TraceCellSupport/attachment obligation, not inferred from this fact.
The zero-row exclusion is the first conjunct of homogeneousGeometry. -/
def TraceRebalancing (dep : Fin 16 → TraceRows) : Prop :=
  zeroRow ∉ c.inactive → ∀ l, dep l ∈ allInactive c →
    (((balanced c.inactive : Column base 10 →ₗ[base] Column base 10).toAddMonoidHom).comp
      (balanceAt (allInactive c) (dep l))).range =
    (((balanced c.inactive : Column base 10 →ₗ[base] Column base 10).toAddMonoidHom).comp
      (balanced c.inactive).toAddMonoidHom).range

/-- Trace-side inclusion chain; it is a named obligation, not a theorem here. -/
def TraceEligibilityChain (elig : Fin 16 → Finset TraceRows) : Prop :=
  ∀ l, elig 0 ⊆ elig l

/-- Exact support of the draw schedule, BEFORE the dependent-cell overwrite.
`drawn` must be attached to the corrected source's sampler by the trace lane. -/
def TraceCellSupport (elig : Fin 16 → Finset TraceRows)
    (drawn : Fin 16 → TraceRows → Prop) : Prop := ∀ l r, drawn l r ↔ r ∈ elig l

/-- Attachment to a future corrected additive source; full-column rebalancing
alone does not supply equality for restricted eligible-cell draws. -/
def BSourceImageAttachment {B : Type} [AddCommGroup B]
    (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)
    (b : B →+ Columns F 10) : Prop :=
  balancedImage c (bIndependentSource c base elig dep) = balancedImage c b

/-- The immediate b-side M2 instance, conditional on exact source attachment. -/
theorem b_sMT_onto {B : Type} [AddCommGroup B]
    (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)
    (b : B →+ Columns F 10)
    (typed₀ : ∀ x, bIndependentSource c base elig dep x ∈ typedColumns base)
    (typed : ∀ x, b x ∈ typedColumns base)
    (attachment : BSourceImageAttachment c base elig dep b) :
    Function.Surjective (sMT base (bIndependentSource c base elig dep) c typed₀) ↔
      Function.Surjective (sMT base b c typed) :=
  sMT_onto c _ _ attachment base typed₀ typed

/-- A scheduled base unit in any independent M cell. -/
def aUnitM (j : Fin 10) (r : Fin 1023) (a : base) : EndDesign.A0 base :=
  (fun k s => if k = j ∧ s = r then a else 0, 0)

/-- A scheduled base-coordinate unit in G (j=0) or D (j=1). G and D have
separate function coordinates; neither is identified with the other stream. -/
def aUnitQuartic (tower : TowerBasis base) (j : Fin 2) (r : Fin 1023)
    (i : Fin 4) (a : base) : EndDesign.A0 base :=
  (0, fun k s => if k = j ∧ s = r then tower.coords.symm (Pi.single i a) else 0)

theorem aUnitM_at (j : Fin 10) (r : Fin 1023) (a : base) :
    (aUnitM base j r a).1 j r = a := by simp [aUnitM]

theorem aUnitQuartic_at (tower : TowerBasis base) (j : Fin 2) (r : Fin 1023)
    (i : Fin 4) (a : base) :
    tower.coords ((aUnitQuartic base tower j r i a).2 j r) = Pi.single i a := by
  simp [aUnitQuartic]
end LaneInterfaces

#print axioms independentIndex_injective
#print axioms restrictIndependent_apply
#print axioms balance_congr_off_zero
#print axioms balance_idempotent
#print axioms naturalCells_match_free
#print axioms freeOfIndependent_cells
#print axioms a_balanced_image
#print axioms concrete_sE_onto
#print axioms concrete_endGuard
#print axioms design_to_endGuard_kernel
#print axioms KernelToy.descent
#print axioms KernelToy.joint_instance
#print axioms KernelToy.nontrivial
#print axioms KernelToy.terminal_record
#print axioms KernelToy.old_global_dictionary_false
#print axioms KernelToy.violator_remaining
#print axioms KernelToy.violator_coverage
#print axioms KernelToy.violator_endGuard
#print axioms earlyTest_descent
#print axioms terminalTest_descent
#print axioms record_tests_covered
#print axioms end_guard_of_slot_coverage
#print axioms bCoordinates
#print axioms balanceAt
#print axioms eligibleColumn
#print axioms bIndependentSource
#print axioms aUnitM
#print axioms aUnitQuartic
#print axioms bIndependentSource_typed
#print axioms b_sMT_onto
#print axioms aUnitM_at
#print axioms aUnitQuartic_at

#print axioms ProductTower.base_linear
#print axioms ProductTower.embedded
#print axioms ProductTower.basis_zero
#print axioms ProductTower.reconstruct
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
#print axioms counterexample_at_update
#print axioms independent_zero_cell
#print axioms free_zero_cell
#print axioms balanced_image_counterexample
end PTOP.LinkModel
