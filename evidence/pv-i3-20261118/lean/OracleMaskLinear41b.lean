import OracleMaskLinear41a
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem maskCoefficient_add41 (a b c d : Nat → Polynomial QM31Exact) (j : Nat) :
    maskCoefficientPolynomial (fun i => a i + b i) (fun i => c i + d i) j =
      maskCoefficientPolynomial a c j + maskCoefficientPolynomial b d j := by
  simp only [maskCoefficientPolynomial, maskCoefficients, add_mul]
  have h (i : Nat) :
      writerStage (fun _ => (0 : Polynomial QM31Exact))
        (fun i => a i * C (towerBasis (i%4)) + b i * C (towerBasis (i%4))) (maskExponent false) 16 i =
      writerStage (fun _ => 0) (fun i => a i * C (towerBasis (i%4))) (maskExponent false) 16 i +
      writerStage (fun _ => 0) (fun i => b i * C (towerBasis (i%4))) (maskExponent false) 16 i := by
    simpa only [zero_add] using writerStage_add41 (fun _ => (0 : Polynomial QM31Exact)) (fun _ => 0)
      (fun i => a i * C (towerBasis (i%4))) (fun i => b i * C (towerBasis (i%4))) (maskExponent false) 16 i
  have hf := funext h
  rw [hf]
  exact writerStage_add41 _ _ _ _ _ _ _

theorem maskCoefficient_mul41 (t : Polynomial QM31Exact) (a b : Nat → Polynomial QM31Exact) (j : Nat) :
    maskCoefficientPolynomial (fun i => t * a i) (fun i => t * b i) j =
      t * maskCoefficientPolynomial a b j := by
  simp only [maskCoefficientPolynomial, maskCoefficients, mul_assoc]
  have h (i : Nat) :
      writerStage (fun _ => (0 : Polynomial QM31Exact))
        (fun i => t * (a i * C (towerBasis (i%4)))) (maskExponent false) 16 i =
      t * writerStage (fun _ => 0) (fun i => a i * C (towerBasis (i%4))) (maskExponent false) 16 i := by
    simpa only [mul_zero] using writerStage_mul41 t (fun _ => (0 : Polynomial QM31Exact))
      (fun i => a i * C (towerBasis (i%4))) (maskExponent false) 16 i
  have hf := funext h
  rw [hf]
  exact writerStage_mul41 _ _ _ _ _ _

#print axioms maskCoefficient_add41
#print axioms maskCoefficient_mul41
end I3
