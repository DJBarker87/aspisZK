import GuardSufficiencyPrefix
import Mathlib.Tactic.Ring

/-! Three independent round equations on the196-prefix plus21-tail carrier.
Their independence holds also at zero fold challenges. Exact source-map round
identities remain named hypotheses; no numeric upper-rank premise is assumed. -/
noncomputable section
namespace PTOP.GuardSufficiencyRoundUpper
open PTOP.GuardSufficiencyPrefix Module
open scoped BigOperators
variable {E : Type*} [Field E]
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev Round (E : Type*) := Fin 7 → E
abbrev Tail (E : Type*) := Round E × (Round E × Round E)
abbrev Carrier (E : Type*) := Output E × Tail E

def roundSum : Round E →ₗ[E] E where
  toFun r := r 0 + r 4
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def roundEval (a : E) : Round E →ₗ[E] E :=
  ∑ i : Fin 7, a^i.val • LinearMap.proj i

/-- Unit-column evaluation; symbolic sum elimination, not a seven-cell expansion. -/
theorem eval_single (a c : E) (i : Fin 7) :
    roundEval a (Pi.single i c) = a^i.val*c := by
  simp [roundEval,Pi.single_apply]

/-- The sum and evaluation functionals are independent for every challenge. -/
theorem sum_eval_onto (a s t : E) :
    ∃ r : Round E, roundSum r = s ∧ roundEval a r = t := by
  by_cases ha : a = 0
  · subst a
    refine ⟨Pi.single 0 t + Pi.single 4 (s-t),?_,?_⟩
    · simp [roundSum,Pi.single_apply]
    · rw [map_add,eval_single,eval_single]
      simp
  · refine ⟨Pi.single 0 s + Pi.single 1 ((t-s)/a),?_,?_⟩
    · simp [roundSum,Pi.single_apply]
    · rw [map_add,eval_single,eval_single]
      simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_one,pow_one]
      rw [mul_div_cancel₀ _ ha]
      ring

/-- Tail order is (inactive+six own, round0 seven, round1 seven).
Initial dot uses only the first seven; final dot uses the output prefix. -/
def roundResidual (initial : Round E →ₗ[E] E) (finalDot : Output E →ₗ[E] E)
    (a0 a1 : E) : Carrier E →ₗ[E] (E × (E × E)) where
  toFun x := (roundSum x.2.2.1 - initial x.2.1,
    (roundSum x.2.2.2 - (4:E)⁻¹ * roundEval a0 x.2.2.1,
     finalDot x.1 - roundEval a1 x.2.2.2))
  map_add' x y := by ext <;> simp [map_add] <;> ring
  map_smul' a x := by ext <;> simp [map_smul,smul_eq_mul] <;> ring

/-- Explicit right inverse to the three equations; no nonzero a0/a1 condition. -/
theorem roundResidual_onto (initial : Round E →ₗ[E] E) (finalDot : Output E →ₗ[E] E)
    (a0 a1 : E) : Function.Surjective (roundResidual initial finalDot a0 a1) := by
  rintro ⟨s,t,u⟩
  obtain ⟨r0,hs0,he0⟩ := sum_eval_onto a0 s s
  obtain ⟨r1,hs1,he1⟩ := sum_eval_onto a1 (t+(4:E)⁻¹*s) (-u)
  refine ⟨(0,(0,(r0,r1))),?_⟩
  change (roundSum r0 - initial 0,
    (roundSum r1 - (4:E)⁻¹ * roundEval a0 r0,finalDot 0 - roundEval a1 r1)) = _
  rw [map_zero,map_zero,hs0,he0,hs1,he1]
  simp

/-- Isolated ambient dimension, independent of all equation maps. -/
theorem carrier_dim : finrank E (Carrier E) = 217 := by
  simp [Carrier,Tail,Round,Output,B,finrank_pi_fintype]

/-- Exactly three independent equations in the217-dimensional ambient image. -/
theorem round_kernel214 (initial : Round E →ₗ[E] E) (finalDot : Output E →ₗ[E] E)
    (a0 a1 : E) : finrank E (roundResidual initial finalDot a0 a1).ker = 214 := by
  have h := (roundResidual initial finalDot a0 a1).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (roundResidual_onto initial finalDot a0 a1),finrank_top] at h
  rw [carrier_dim] at h
  have hthree : finrank E (E × (E × E)) = 3 := by simp
  rw [hthree] at h
  omega

/-- Exact homogeneous round identities imply the214 upper bound; this replaces
an added numeric rank fact by a named source-equation attachment. -/
theorem round_identities_upper214 {Z : Type*} [AddCommGroup Z] [Module E Z]
    (M : Z →ₗ[E] Carrier E) (initial : Round E →ₗ[E] E)
    (finalDot : Output E →ₗ[E] E) (a0 a1 : E)
    (AddedRoundIdentities : (roundResidual initial finalDot a0 a1).comp M = 0) :
    finrank E M.range ≤ 214 := by
  have hle : M.range ≤ (roundResidual initial finalDot a0 a1).ker := by
    rintro _ ⟨z,rfl⟩
    change roundResidual initial finalDot a0 a1 (M z) = 0
    exact LinearMap.congr_fun AddedRoundIdentities z
  have h := Submodule.finrank_mono hle
  rwa [round_kernel214] at h

#print axioms eval_single
#print axioms sum_eval_onto
#print axioms roundResidual_onto
#print axioms round_kernel214
#print axioms round_identities_upper214
end PTOP.GuardSufficiencyRoundUpper
