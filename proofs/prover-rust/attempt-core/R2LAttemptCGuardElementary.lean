import R2LAttemptCGuardInsert
import R2LAttemptExtraRowSpan

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev GuardColumnCanonical (v : GuardColumn) : Prop := ∀ j,j<112 → CanonM31 v[j]!
def guardVector (n : Usize) (v : GuardColumn) : Fin n.val → M31Exact := fun j => absM31 v[j.val]!

/-- The reached canonical nonzero branch is a genuine elementary scaling on
the n live coordinates. Native coordinates outside n are still canonical. -/
theorem guard_normalize_elementary (platform : I1.PlatformWord64)
    (column : GuardColumn) (n p : Usize) (limit : n.val≤112) (hp : p<n)
    (canonical : GuardColumnCanonical column)
    (nonzero : column[p.val]!≠aspis_core.field.M31.ZERO)
    (prezero : ∀ j,j<p.val → absM31 column[j]! = 0) :
    ∃ inverse out, prover.guard_pivot_inverse column p=ok inverse ∧
      prover.guard_normalize_column column inverse p n=ok out ∧
      CanonM31 inverse ∧ GuardColumnCanonical out ∧ out[p.val]! = aspis_core.field.M31.ONE ∧
      guardVector n out=(absM31 column[p.val]!)⁻¹ • guardVector n column := by
  have pb : p.val<112 := by change p.val<n.val at hp;omega
  obtain ⟨inverse,hinv,ci,einv⟩ := guard_pivot_inverse_nonzero column p pb (canonical _ pb) nonzero
  obtain ⟨out,hout,post⟩ := guard_normalize_column_field platform column inverse p n limit canonical ci
  have nz : absM31 column[p.val]!≠0 := by
    intro h
    exact nonzero (absM31_injective_on _ _ (canonical _ pb) m31_zero_canon (h.trans absM31_zero.symm))
  have one : out[p.val]! = aspis_core.field.M31.ONE := by
    apply absM31_injective_on _ _ (post _ pb).1 m31_one_canon
    simpa only [le_refl,show p.val<n.val from hp,and_self,ite_true,einv,mul_inv_cancel₀ nz,absM31_one]
      using (post _ pb).2
  refine ⟨inverse,out,hinv,hout,ci,(fun j hj => (post j hj).1),one,?_⟩
  funext j
  change absM31 out[j.val]! = _ * absM31 column[j.val]!
  by_cases after : p.val≤j.val
  · simpa only [after,j.isLt,and_self,ite_true,einv,mul_comm] using (post j.val (by omega)).2
  · have zero := prezero j.val (by omega)
    simpa only [after,false_and,ite_false,zero,mul_zero] using (post j.val (by omega)).2

/-- Reduction by a unit-leading stored pivot eliminates exactly the current
coordinate, preserves canonicality, and is subtraction in the full live vector. -/
theorem guard_reduce_elementary (platform : I1.PlatformWord64)
    (column pivot : GuardColumn) (n p : Usize) (limit : n.val≤112) (hp : p<n)
    (cc : GuardColumnCanonical column) (cp : GuardColumnCanonical pivot)
    (prezero : ∀ j,j<p.val → absM31 pivot[j]! = 0)
    (one : pivot[p.val]! = aspis_core.field.M31.ONE) :
    ∃ out, prover.guard_reduce_column column pivot column[p.val]! p n=ok out ∧
      GuardColumnCanonical out ∧ out[p.val]! = aspis_core.field.M31.ZERO ∧
      guardVector n out=guardVector n column-absM31 column[p.val]! • guardVector n pivot := by
  have pb : p.val<112 := by change p.val<n.val at hp;omega
  obtain ⟨out,hout,post⟩ := guard_reduce_column_field platform column pivot column[p.val]! p n limit cc cp (cc _ pb)
  refine ⟨out,hout,(fun j hj => (post j hj).1),?_,?_⟩
  · apply absM31_injective_on _ _ (post _ pb).1 m31_zero_canon
    simpa only [le_refl,show p.val<n.val from hp,and_self,ite_true,one,absM31_one,mul_one,sub_self,absM31_zero]
      using (post _ pb).2
  · funext j
    change absM31 out[j.val]! = absM31 column[j.val]!-_ * absM31 pivot[j.val]!
    by_cases after : p.val≤j.val
    · simpa only [after,j.isLt,and_self,ite_true] using (post j.val (by omega)).2
    · have zero := prezero j.val (by omega)
      simpa only [after,false_and,ite_false,zero,mul_zero,sub_zero] using (post j.val (by omega)).2

theorem guard_sup_left {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S T : Submodule K V) {v : V} (h : v∈S) : v∈S⊔T :=
  (show S≤S⊔T from le_sup_left) h

theorem guard_sup_right {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S T : Submodule K V) {v : V} (h : v∈T) : v∈S⊔T :=
  (show T≤S⊔T from le_sup_right) h

/-- Pure core needed by the insertion invariant: reducing by an already
stored vector preserves the span together with that stored submodule. -/
theorem guard_augmented_sub_span {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) (v pivot : V) (a : K) (mem : pivot∈S) :
    S ⊔ Submodule.span K {v-a • pivot}=S ⊔ Submodule.span K {v} := by
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    intro w hw
    have same : w = v-a • pivot := Set.mem_singleton_iff.mp hw
    subst w
    exact Submodule.sub_mem _ (guard_sup_right _ _ (Submodule.subset_span (Set.mem_singleton v)))
      (Submodule.smul_mem _ a (guard_sup_left _ _ mem))
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    intro w hw
    have same : w = v := Set.mem_singleton_iff.mp hw
    subst w
    have h := Submodule.add_mem (S ⊔ Submodule.span K {v-a • pivot})
      (guard_sup_right _ _ (Submodule.subset_span (Set.mem_singleton (v-a • pivot))))
      (Submodule.smul_mem _ a (guard_sup_left _ _ mem))
    simpa only [SetLike.mem_coe,sub_add_cancel] using h

/-- Nonzero normalization preserves the singleton span. This pure lemma
keeps the nonzero side condition visible at every inverse use. -/
theorem guard_singleton_scale_span {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (v : V) (a : K) (nonzero : a≠0) :
    Submodule.span K {a • v}=Submodule.span K {v} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro w hw
    have same : w = a • v := Set.mem_singleton_iff.mp hw
    subst w
    exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton v))
  · apply Submodule.span_le.mpr
    intro w hw
    have same : w = v := Set.mem_singleton_iff.mp hw
    subst w
    have h := Submodule.smul_mem (Submodule.span K {a • v}) a⁻¹
      (Submodule.subset_span (Set.mem_singleton (a • v)))
    simpa only [SetLike.mem_coe,smul_smul,inv_mul_cancel₀ nonzero,one_smul] using h

#print axioms guard_sup_left
#print axioms guard_sup_right
#print axioms guard_singleton_scale_span
#print axioms guard_normalize_elementary
#print axioms guard_reduce_elementary
#print axioms guard_augmented_sub_span
end PTOP.R2L.C
end
