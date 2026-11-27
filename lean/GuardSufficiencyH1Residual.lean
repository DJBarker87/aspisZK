import GuardSufficiencyEquationResidual

/-! A cheaper EXACT H residual under the already named physical H1-selector
dictionary. The376 literal selector coordinates are removed without Gaussian
elimination, leaving a484-rank question on their3304-dimensional kernel.
This is a fallback reduction, not independence at the issued instance. -/
noncomputable section
namespace PTOP.GuardSufficiencyH1Residual
open PTOP.EndLink PTOP.GuardSufficiencyAggregate
open PTOP.GuardSufficiencyEquationResidual Module
open scoped BigOperators
variable {f : Type*} [Field f]
attribute [local instance] Classical.decEq

theorem fibre_stride_injective (i j : ℕ)
    (h : 120*(i/16)+i%16 = 120*(j/16)+j%16) : i=j := by
  omega

/-- Separate natural-number address arithmetic from dependent Fin proofs. -/
def h1Address (i : ℕ) : ℕ :=
  if i<16 then 160+i else if i<20 then 248+(i-16)
  else if i<24 then 300+(i-20) else 944+120*((i-24)/16)+40+(i-24)%16

theorem h1_address_injective : Function.Injective h1Address := by
  intro i j hij
  unfold h1Address at hij
  split_ifs at hij <;> omega

theorem h1_index_value (i : Fin 376) : (physicalH1Index i).val=h1Address i.val := by
  unfold physicalH1Index h1Address
  split_ifs <;> rfl

/-- Symbolic index arithmetic, not reduction of376 concrete entries. -/
theorem h1_index_injective : Function.Injective physicalH1Index := by
  intro i j hij
  have hv := congrArg Fin.val hij
  rw [h1_index_value,h1_index_value] at hv
  exact Fin.ext (h1_address_injective hv)

def h1Seed (p : Fin 376 → f) : Physical f :=
  ∑ j : Fin 376, p j • Pi.single (physicalH1Index j) 1

theorem h1_seed_value (p : Fin 376 → f) : physicalH1 (h1Seed p) = p := by
  funext i
  change (∑ j : Fin 376, p j • Pi.single (physicalH1Index j) 1) (physicalH1Index i)=p i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,mul_one]
  · intro j _ hji
    have hij : physicalH1Index i ≠ physicalH1Index j := by
      intro h
      exact hji (h1_index_injective h).symm
    rw [Pi.single_eq_of_ne hij,mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem h1_onto : Function.Surjective (physicalH1 (f:=f)) := by
  intro p
  exact ⟨h1Seed p,h1_seed_value p⟩

theorem h1_rank376 : finrank f (physicalH1 (f:=f)).range = 376 := by
  rw [LinearMap.range_eq_top.mpr h1_onto,finrank_top]
  simp

theorem h1_kernel3304 : finrank f (physicalH1 (f:=f)).ker = 3304 := by
  have h := (physicalH1 (f:=f)).finrank_range_add_finrank_ker
  rw [h1_rank376] at h
  have hd : finrank f (Physical f)=3680 := by simp [Physical]
  rw [hd] at h
  omega

/-- Exact rank accounting, no new guard/source premise. H1's coordinate
selectors contribute376 pivots before any Vd arithmetic. -/
theorem h1_reduced_residual {R : Type*} [AddCommGroup R] [Module f R]
    [AddedEquationRowsFinite : FiniteDimensional f R]
    (Vd : Physical f →ₗ[f] R) :
    EquationResidual860 Vd physicalH1 ↔
      484 ≤ finrank f ((physicalH1 (f:=f)).ker.map Vd) := by
  have hp := paired_rank (physicalH1 (f:=f)) Vd
  have ha := (Vd.prod (physicalH1 (f:=f))).finrank_range_add_finrank_ker
  have hb := ((physicalH1 (f:=f)).prod Vd).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod] at ha hb
  rw [inf_comm Vd.ker] at ha
  rw [h1_rank376] at hp
  unfold EquationResidual860
  omega

#print axioms fibre_stride_injective
#print axioms h1_address_injective
#print axioms h1_index_value
#print axioms h1_index_injective
#print axioms h1_seed_value
#print axioms h1_onto
#print axioms h1_rank376
#print axioms h1_kernel3304
#print axioms h1_reduced_residual
end PTOP.GuardSufficiencyH1Residual
