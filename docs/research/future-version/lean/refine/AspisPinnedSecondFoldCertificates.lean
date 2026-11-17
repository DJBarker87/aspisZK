import AspisPinnedArithmeticCertificates
import R1QueryResidualBridge

/-! Symbolic second-fold certificates. Concrete consumers certify bounded
field cells and circle products; no stored-domain power is normalized. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisCircleGroupOrder AspisWideTower

/-- One circle multiplication, with both coordinate operations certified. -/
theorem circle_product (a b : C) (ar ai br bi cr ci : ZMod P)
    (ha : a.val = (ar,ai)) (hb : b.val = (br,bi))
    (hr : ar*br-ai*bi = cr) (hi : ar*bi+ai*br = ci) :
    (a*b).val = (cr,ci) := by
  apply Prod.ext
  · change a.val.1*b.val.1-a.val.2*b.val.2 = cr
    rw [ha,hb]; exact hr
  · change a.val.1*b.val.2+a.val.2*b.val.1 = ci
    rw [ha,hb]; exact hi

/-- Binary powering transports a previously certified half-power. -/
theorem circle_power_even (n : Nat) (ar ai cr ci : ZMod P)
    (ha : (g^n).val = (ar,ai))
    (hr : ar*ar-ai*ai = cr) (hi : ar*ai+ai*ar = ci) :
    (g^(2*n)).val = (cr,ci) := by
  rw [show 2*n = n+n by omega,pow_add]
  exact circle_product _ _ _ _ _ _ _ _ ha ha hr hi

/-- Appending an odd bit uses one further bounded circle product. -/
theorem circle_power_odd (n : Nat) (ar ai cr ci : ZMod P)
    (ha : (g^n).val = (ar,ai))
    (hr : ar*2-ai*1268011823 = cr)
    (hi : ar*1268011823+ai*2 = ci) :
    (g^(n+1)).val = (cr,ci) := by
  rw [pow_succ]
  exact circle_product _ _ _ _ _ _ _ _ ha rfl hr hi

/-- Transport a natural power certificate to the stored-domain integer power. -/
theorem circle_nat_coordinate (n : Nat) (x y : ZMod P)
    (h : (g^n).val = (x,y)) : X (g^(n:Int)) = x := by
  rw [zpow_natCast]
  exact congrArg Prod.fst h

#print axioms circle_nat_coordinate

/-- Weighted aggregation is Horner evaluation, proved on symbolic values. -/
theorem rhs2_horner {K E : Type} [Field K] [Field E]
    (iota : K →+* E) (rho : K) (v : Fin 22 → E) :
    AspisFuture.StageD.rhs2Of iota rho v = horner (iota rho) (List.ofFn v) := by
  rw [horner_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

#print axioms circle_product
#print axioms circle_power_even
#print axioms circle_power_odd
#print axioms rhs2_horner
end AspisRefine.PinnedArithmetic
