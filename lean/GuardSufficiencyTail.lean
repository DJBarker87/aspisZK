import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-! The family-0 aggregate tails cancel their entire seven-coordinate round-1
block. These are symbolic calculations; no concrete recurrence is normalized.
The native table/prefix/search attachments are separate named premises. -/
noncomputable section
namespace PTOP.GuardSufficiencyTail
open scoped BigOperators
open Module
variable {E : Type*} [Field E]

def suffix : (Fin 21 → E) →ₗ[E] (Fin 7 → E) where
  toFun v j := v ⟨14+j.val,by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem suffix_onto : Function.Surjective (suffix (E:=E)) := by
  intro y
  refine ⟨fun j => if h : 14 ≤ j.val then y ⟨j.val-14,by omega⟩ else 0, ?_⟩
  funext j
  simp only [suffix, LinearMap.coe_mk, AddHom.coe_mk]
  simp

theorem suffix_kernel_dimension : finrank E (suffix (E:=E)).ker = 14 := by
  have h := (suffix (E:=E)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr suffix_onto] at h
  simp only [finrank_top, finrank_pi, finrank_self, Fintype.card_fin] at h
  omega

/-- Up to the fixed PERM relabelling of t, this is exactly the last block in
prover_guard4.tail_column at j=4*d+channel: round1 weights times a0[channel]. -/
def round1Block (weight : Nat → Fin 4 → E) (a0 : Fin 4 → E)
    (d : Nat) (channel : Fin 4) : Fin 7 → E := fun k =>
  ∑ t : Fin 4, if k.val = d%4+t.val then weight (d/4) t * a0 channel else 0

theorem round1Block_scale (weight : Nat → Fin 4 → E) (a0 : Fin 4 → E)
    (AddedConstantPower : a0 0 = 1) (d : Nat) (channel : Fin 4) :
    round1Block weight a0 d channel = a0 channel • round1Block weight a0 d 0 := by
  funext k
  simp only [round1Block, Pi.smul_apply, smul_eq_mul, AddedConstantPower, mul_one]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

/-- Generic table projection: prefix interpolation can take linear combinations
of these tails without reintroducing any round-1 coordinate. -/
theorem family0_suffix_zero (table : Nat → Fin 4 → (Fin 21 → E))
    (weight : Nat → Fin 4 → E) (a0 : Fin 4 → E)
    (AddedConstantPower : a0 0 = 1)
    (AddedTableSuffix : ∀ d channel, suffix (table d channel) = round1Block weight a0 d channel)
    (d : Nat) (channel : Fin 4) :
    table d channel - a0 channel • table d 0 ∈ (suffix (E:=E)).ker := by
  change suffix (table d channel - a0 channel • table d 0) = 0
  rw [map_sub, map_smul, AddedTableSuffix, AddedTableSuffix,
    round1Block_scale weight a0 AddedConstantPower]
  exact sub_self _

/-- Every collection of family-0 residuals in this kernel has rank at most 14.
This remains true after all prefix-subtraction and normalization operations. -/
theorem family0_rank_bound {I : Type*} (tail : I → (Fin 21 → E))
    (AddedTailSuffix : ∀ i, suffix (tail i) = 0) :
    finrank E (Submodule.span E (Set.range tail)) ≤ 14 := by
  have hle : Submodule.span E (Set.range tail) ≤ (suffix (E:=E)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact AddedTailSuffix i
  have h := Submodule.finrank_mono hle
  rwa [suffix_kernel_dimension] at h

#print axioms suffix_onto
#print axioms suffix_kernel_dimension
#print axioms round1Block_scale
#print axioms family0_suffix_zero
#print axioms family0_rank_bound
end PTOP.GuardSufficiencyTail
