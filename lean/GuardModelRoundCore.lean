import GuardSufficiencyCoefficientSource
import GuardSufficiencyTailCoordinates

/-! The actual initial and final round functionals, including the initial
quarter. Their identities are symbolic and do not require NonDegenerate. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix PTOP.GuardSufficiencyRoundUpper
variable {E : Type*} [Field E]

def roundInitial (kappa : E) : Round E →ₗ[E] E :=
  (4:E)⁻¹ • ∑ i : Fin 7, kappa^i.val • LinearMap.proj i

def roundFinal (w : Vec E 1024) (a0 a1 : E) : Output E →ₗ[E] E :=
  ∑ d : Fin 64, dual a1 (dual a0 w) d •
    ((LinearMap.proj d).comp (LinearMap.fst E _ _))

theorem roundInitial_apply (kappa : E) (r : Round E) :
    roundInitial kappa r = (4:E)⁻¹ * ∑ i : Fin 7, kappa^i.val * r i := by
  simp [roundInitial,smul_eq_mul]

theorem roundFinal_apply (w : Vec E 1024) (a0 a1 : E) (x : Output E) :
    roundFinal w a0 a1 x = ∑ d : Fin 64, x.1 d * dual a1 (dual a0 w) d := by
  simp [roundFinal,smul_eq_mul,mul_comm]

theorem roundEval_poly (a : E) (r : Round E) : roundEval a r = poly r a := by
  simp [roundEval,poly,smul_eq_mul,mul_comm]

theorem materialized_dot {n : Nat} (kappa : E) (raw : Fin 7 → Vec E n) (q : Vec E n) :
    (∑ j, q j * (∑ i : Fin 7, kappa^i.val * raw i j)) =
      ∑ i : Fin 7, kappa^i.val * (∑ j, q j * raw i j) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Finset.mul_sum,mul_assoc,mul_left_comm]

theorem materialized_round_boundary {n : Nat} (kappa : E)
    (raw : Fin 7 → Vec E (4*n)) (q : Vec E (4*n)) :
    roundSum (PTOP.ProtocolRecords.round (fun j => ∑ i : Fin 7, kappa^i.val * raw i j) q) =
      roundInitial kappa (fun i => ∑ j, q j * raw i j) := by
  change PTOP.ProtocolRecords.round _ q 0 + PTOP.ProtocolRecords.round _ q 4 = _
  rw [round_boundary,←sum_wire (n:=n) (fun j => q j * (∑ i : Fin 7, kappa^i.val * raw i j)),
    roundInitial_apply,materialized_dot]

theorem smallest_materialized_boundary (kappa : ZMod 3)
    (raw : Fin 7 → Vec (ZMod 3) 4) (q : Vec (ZMod 3) 4) :
    roundSum (PTOP.ProtocolRecords.round (n:=1) (fun j => ∑ i : Fin 7, kappa^i.val * raw i j) q) =
      roundInitial kappa (fun i => ∑ j, q j * raw i j) :=
  materialized_round_boundary (n:=1) kappa raw q

#print axioms materialized_round_boundary
#print axioms smallest_materialized_boundary
#print axioms roundFinal_apply
end PTOP.GuardModel
