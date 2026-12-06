import GuardBridgeEarlyPolynomialCore

/-! Descending in-place coefficient update, isolated from the emitted array
and field readers. The model uses the source loop's read/write order. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyPowerLoop
open Polynomial PTOP.GuardBridgeEarlyPolynomialCore
variable {F : Type*} [Field F]

/-- The scalar expression in coverage_power_cell. -/
def cell (a b : F) (v : Nat → F) (k : Nat) : F :=
  v k*a + if k=0 then 0 else v (k-1)*b

/-- coverage_power_step starts k=d+2, decrements, then writes coefficient k. -/
def runDown (a b : F) : Nat → (Nat → F) → (Nat → F)
  | 0,v => v
  | m+1,v => runDown a b m (Function.update v m (cell a b v m))

/-- Earlier writes are above both cells read by a descending update. -/
theorem runDown_apply (a b : F) (m : Nat) (v : Nat → F) (k : Nat) :
    runDown a b m v k = if k<m then cell a b v k else v k := by
  induction m generalizing v with
  | zero => simp [runDown]
  | succ m ih =>
    rw [runDown,ih]
    by_cases h : k<m
    · have h' : k<m+1 := by omega
      have hk : k≠m := by omega
      have hp : k-1≠m := by omega
      simp [h,h',cell,hk,hp]
    · by_cases hk : k=m
      · subst k
        simp
      · have h' : ¬ k<m+1 := by omega
        simp [h,h',hk]

/-- The descending source order computes polynomial multiplication. The
ADDED support premise is the old degree bound, not a chart or coverage claim. -/
theorem runDown_coeff (a b : F) (p : Polynomial F) (d : Nat)
    (AddedDegreeSupport : ∀ k, d<k → p.coeff k=0) :
    runDown a b (d+2) p.coeff = (p*(C a+C b*X)).coeff := by
  funext k
  rw [runDown_apply,linear_mul_coeff]
  by_cases hk : k<d+2
  · rw [if_pos hk]
    rfl
  · have hp : p.coeff k=0 := AddedDegreeSupport k (by omega)
    have hm : p.coeff (k-1)=0 := AddedDegreeSupport (k-1) (by omega)
    have hz : k≠0 := by omega
    simp [hk,hp,hm,hz]

#print axioms runDown_apply
#print axioms runDown_coeff
end PTOP.GuardBridgeEarlyPowerLoop
