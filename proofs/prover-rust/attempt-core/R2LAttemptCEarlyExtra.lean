import R2LAttemptCEarlyMle

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

theorem offset_delta_sum {F : Type*} [Semiring F] (n m j : Nat) (x : F) :
    (∑ i : Fin n, (if m+i.val=j then 1 else 0)*x^i.val) =
      if m≤j ∧ j<m+n then x^(j-m) else 0 := by
  classical
  by_cases inside : m≤j ∧ j<m+n
  · let k : Fin n := ⟨j-m,by omega⟩
    have same (i : Fin n) : m+i.val=j ↔ i=k := by
      rw [Fin.ext_iff]
      dsimp only [k]
      omega
    simp only [same,inside,ite_true,ite_mul,one_mul,zero_mul]
    simp [k]
  · have outside (i : Fin n) : ¬ m+i.val=j := by omega
    simp only [outside,ite_false,zero_mul,Finset.sum_const_zero,inside]

theorem extra_delta_sum {F : Type*} [Semiring F] (j : Nat) (a b : F) :
    (∑ i : Fin 28, ((if i.val=j then 1 else 0)*a^i.val +
      (if 28+i.val=j then 1 else 0)*b^i.val)) =
      if j<56 then (if j<28 then a else b)^(j%28) else 0 := by
  rw [Finset.sum_add_distrib]
  have first := offset_delta_sum 28 0 j a
  simp only [Nat.zero_add,Nat.zero_le,true_and,Nat.sub_zero] at first
  rw [first,offset_delta_sum]
  by_cases small : j<28
  · have big : j<56 := by omega
    have outside : ¬ (28≤j ∧ j<28+28) := by omega
    simp [small,big,show ¬28≤j by omega,Nat.mod_eq_of_lt small]
  · by_cases big : j<56
    · have inside : 28≤j ∧ j<28+28 := by omega
      have rem : j%28=j-28 := by omega
      simp [small,big,inside,rem]
    · have outside : ¬ (28≤j ∧ j<28+28) := by omega
      simp [small,big,outside]

/-- Literal first-56 coefficient selector, independent of the row chart. -/
def earlyFirst (i : Fin 56) : Fin 1024 := Fin.castLE (by decide) i

/-- The actual model extra functional on a coefficient unit vector. Its tail
is zero symbolically, without evaluating a 1024-row concrete table. -/
theorem model_extra_unit {F : Type*} [Field F]
    (order : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (a b : F) (j : Fin 1024) :
    PTOP.EarlyRows.extraL (PTOP.LateRows.extraCoefficients order earlyFirst) a b
      (Pi.single (order j) 1) =
      if j.val<56 then (if j.val<28 then a else b)^(j.val%28) else 0 := by
  have cells (i : Fin 56) :
      PTOP.LateRows.extraCoefficients order earlyFirst (Pi.single (order j) (1:F)) i =
        if i.val=j.val then 1 else 0 := by
    change (Pi.single (order j) (1:F) : (Fin 10 → Bool) → F) (order (earlyFirst i)) = _
    by_cases same : i.val=j.val
    · have h : earlyFirst i=j := Fin.ext same
      simp [h,same]
    · have h : earlyFirst i≠j := fun e => same (congrArg Fin.val e)
      simp [Pi.single_apply,order.injective.eq_iff,h,Ne.symm h,same]
  change (∑ i : Fin 28,
      (PTOP.LateRows.extraCoefficients order earlyFirst (Pi.single (order j) (1:F)) ⟨i.val,by omega⟩*a^i.val +
       PTOP.LateRows.extraCoefficients order earlyFirst (Pi.single (order j) (1:F)) ⟨28+i.val,by omega⟩*b^i.val)) = _
  simp_rw [cells]
  exact extra_delta_sum j.val a b

/-- Native kind four uses alpha[8], alpha[9] at precisely the model's first
56 coefficient slots, and is zero at every later coefficient. -/
theorem early_raw_extra (alpha : Array K 10#usize) (w : weights.Weights)
    (he : w.extra=Array.make 2#usize [alpha.val[8]!,alpha.val[9]!])
    (order : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (j : Fin 1024) :
    iota (earlyRawFormula w 4 j.val) =
      PTOP.EarlyRows.extraL (PTOP.LateRows.extraCoefficients order earlyFirst)
        (iota (absQM31 alpha.val[8]!)) (iota (absQM31 alpha.val[9]!))
        (Pi.single (order j) 1) := by
  rw [model_extra_unit]
  by_cases hj : j.val<56
  · by_cases small : j.val<28
    · have div : j.val/28=0 := by omega
      simp [earlyRawFormula,hj,he,div,small,map_pow]
    · have div : j.val/28=1 := by omega
      simp [earlyRawFormula,hj,he,div,small,map_pow]
  · simp only [earlyRawFormula,ite_true,hj,ite_false,map_zero]

#print axioms offset_delta_sum
#print axioms extra_delta_sum
#print axioms model_extra_unit
#print axioms early_raw_extra
end PTOP.R2L.C
end
