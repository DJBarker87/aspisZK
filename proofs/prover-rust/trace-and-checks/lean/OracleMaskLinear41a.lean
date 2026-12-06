import OracleMatch41b
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem writerStage_add41 {R : Type} [Add R]
    (a b c d : Nat → R) (exponent : Nat → Nat) (k j : Nat) :
    writerStage (fun i => a i + b i) (fun i => c i + d i) exponent k j =
      writerStage a c exponent k j + writerStage b d exponent k j := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [writerStage]; split_ifs <;> first | rfl | exact ih

theorem writerStage_mul41 {R : Type} [Mul R]
    (t : R) (a b : Nat → R) (exponent : Nat → Nat) (k j : Nat) :
    writerStage (fun i => t * a i) (fun i => t * b i) exponent k j =
      t * writerStage a b exponent k j := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [writerStage]; split_ifs <;> first | rfl | exact ih

#print axioms writerStage_add41
#print axioms writerStage_mul41
end I3
