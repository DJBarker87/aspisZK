import GuardSufficiencyCoefficientSource

/-! The inactive coordinate of the concrete tail is exactly the balance
functional. No kernel-equality or fixed-balance premise is added. -/
noncomputable section
set_option maxRecDepth 2048
namespace PTOP.GuardSufficiencyBalancedSource
open PTOP.SpecAttemptPivot PTOP.LateRowsPivot PTOP.GuardSufficiencyGDBalance
open PTOP.GuardSufficiencyCoefficientSource PTOP.GuardSufficiencySourceNativePQ
open PTOP.GuardSufficiencyPrefix PTOP.GuardSufficiencySelectedAggregate
variable {K E Ch : Type} [Field K] [Field E] [Algebra K E]
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

theorem inactive_dot {n r : ℕ} (order : _root_.Equiv (Fin r) (Fin n → Bool))
    (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (embedding : K →+* E) (q : Fin r → E) :
    (∑ j, q j*embedding (rawVector order (inactiveLAt (F:=K) pivot inactive) j)) =
      q (order.symm pivot)+∑ row ∈ inactive, q (order.symm row) := by
  have reindex := Fintype.sum_equiv order
    (fun j => q j*embedding (rawVector order (inactiveLAt (F:=K) pivot inactive) j))
    (fun row => q (order.symm row)*embedding (inactiveLAt (F:=K) pivot inactive (Pi.single row 1)))
    (by intro j; simp [rawVector])
  rw [reindex]
  simp only [inactiveLAt,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,
    map_add,map_sum,apply_ite,map_one,map_zero,mul_add,Finset.mul_sum,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp

theorem balance_fixed {n r : ℕ} (order : _root_.Equiv (Fin r) (Fin n → Bool))
    (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool)) (q : Fin r → E)
    (h : q (order.symm pivot)+∑ row ∈ inactive, q (order.symm row)=0) :
    balanceCoefficients order pivot inactive q=q := by
  funext j
  unfold balanceCoefficients balancedAt
  change (if order j=pivot then -(∑ row ∈ inactive,q (order.symm row)) else q (order.symm (order j)))=q j
  split_ifs with hp
  · have hj : j=order.symm pivot := by rw [← hp]; simp
    rw [hj]
    exact (eq_neg_of_add_eq_zero_left h).symm
  · simp

abbrev Eval0 (pivot : Fin 10 → Bool) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) :=
  evaluation0 (fun i => c.embedding (c.cx i))
abbrev Eval1 (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) := evaluation1 c.lx
abbrev Tail (pivot : Fin 10 → Bool) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) :=
  tail c.alpha0 c.alpha1 (weights pivot c) (sourceRaw pivot c)
    (fun i => c.embedding (c.cx i)) c.lx

/-- Symbolic projection core; no concrete array length is normalized. -/
theorem coefficientMap_tail0 {n nq : ℕ} (a0 a1 : E)
    (w q : PTOP.ProtocolRecords.Vec E (4*(4*n)))
    (raw : Fin 7 → PTOP.ProtocolRecords.Vec E (4*(4*n))) (cx lx : Fin nq → E) :
    (PTOP.GuardSufficiencyPQCoefficientMap.coefficientMap a0 a1 w raw cx lx q).2 0 =
      ∑ j,q j*raw 0 j := by rfl

/-- Exact identity on the same coefficient packing and all seven raw parts. -/
theorem tail_inactive (pivot : Fin 10 → Bool)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (x : Source E) :
    Tail pivot c x 0 = packing x (c.order.symm pivot)+
      ∑ row ∈ c.inactive, packing x (c.order.symm row) := by
  unfold Tail tail
  simp only [LinearMap.comp_apply,LinearMap.snd_apply]
  rw [coefficientMap_tail0]
  simpa only [sourceRaw,functionals,Matrix.cons_val_zero] using
    inactive_dot c.order pivot c.inactive c.embedding (packing x)

/-- Every element of the ACTUAL sourcePrefix/T kernel is fixed by the
specification's coefficient balancing, with no premise about that kernel. -/
theorem balanced_packing_fixed (pivot : Fin 10 → Bool)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (x : Balanced c.alpha0 c.alpha1 (Eval0 pivot c) (Eval1 c) (Tail pivot c)) :
    balanceCoefficients c.order pivot c.inactive (packing x.val)=packing x.val := by
  apply balance_fixed
  rw [← tail_inactive pivot c x.val]
  exact x.property

#print axioms inactive_dot
#print axioms balance_fixed
#print axioms tail_inactive
#print axioms balanced_packing_fixed
end PTOP.GuardSufficiencyBalancedSource
