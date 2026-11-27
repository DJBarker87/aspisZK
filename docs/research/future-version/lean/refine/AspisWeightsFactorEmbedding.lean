import AspisWeightsNew

set_option autoImplicit false
namespace AspisRefine
open AspisV8R15.ExactTowerBase AspisCircleTensorBinding
noncomputable section
variable {K E : Type} [Field K] [Field E]

theorem weights_pair_factor_map (f : K →+* E) (x y : K) (m : Fin 4) :
    f (AspisR1.pairFactor x y m.val) = AspisR1.pairFactor (f x) (f y) m.val := by
  fin_cases m <;> simp [AspisR1.pairFactor,map_mul,map_sub]

theorem weights_point_factor_map (f : K →+* E) (p : Fin 10 → K) (d : Fin 5) (m : Fin 4) :
    f (AspisWeightsFactors.pointFactor p d m) =
      AspisWeightsFactors.pointFactor (fun j => f (p j)) d m := by
  exact weights_pair_factor_map f _ _ m

theorem weights_succ_carry_map (f : K →+* E) (p : Fin 10 → K) (n : Nat) :
    f (R0P.SemSource.succCarry p n) = R0P.SemSource.succCarry (fun j => f (p j)) n := by
  induction n with
  | zero => exact f.map_one
  | succ n ih =>
    simp only [R0P.SemSource.succCarry,map_mul,ih]
    split <;> simp

theorem weights_semantic_points_map (f : K →+* E) (p : Fin 10 → K) (k : Fin 3) (j : Fin 10) :
    f (AspisR1.SemanticTransport.points p k j) =
      AspisR1.SemanticTransport.points (fun j => f (p j)) k j := by
  fin_cases k
  · rfl
  · change f (R0P.SemSource.successorPoint p j) = R0P.SemSource.successorPoint (fun j => f (p j)) j
    simp only [R0P.SemSource.successorPoint,map_add,map_sub,map_mul,weights_succ_carry_map]
  · change f (R0P.SemSource.xor12Point p j) = R0P.SemSource.xor12Point (fun j => f (p j)) j
    simp only [R0P.SemSource.xor12Point]
    split <;> simp [map_sub]

theorem weights_doubled_factor_map (f : K →+* E) (x : K) (n : Nat) :
    f (doubledFactor x n) = doubledFactor (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [doubledFactor,map_sub,map_mul,map_pow,map_ofNat,map_one,ih]

theorem weights_line_factor_map (f : K →+* E) (x : K) (m : Fin 4) :
    f (AspisWeightsFactors.lineFactor x m) = AspisWeightsFactors.lineFactor (f x) m := by
  fin_cases m <;> simp [AspisWeightsFactors.lineFactor,weights_doubled_factor_map,map_mul]

theorem weights_circle_factor_map (f : K →+* E) (x y : K) (m : Fin 4) :
    f (AspisWeightsFactors.circleFactor x y m) = AspisWeightsFactors.circleFactor (f x) (f y) m := by
  fin_cases m <;> simp [AspisWeightsFactors.circleFactor,map_mul]

def weightsCircleCoeff (x y : E) (d : Fin 5) : Fin 4 → E :=
  (AspisWeightsFactors.circleFactors x y)[d.val]'(by rw [AspisWeightsFactors.circleFactors_length]; exact d.isLt)

theorem weights_circle_coeff_map (f : K →+* E) (x y : K) (d : Fin 5) (m : Fin 4) :
    f (weightsCircleCoeff x y d m) = weightsCircleCoeff (f x) (f y) d m := by
  fin_cases d
  · exact weights_circle_factor_map f x y m
  · change f (AspisWeightsFactors.lineFactor (doubledFactor x 1) m) = AspisWeightsFactors.lineFactor (doubledFactor (f x) 1) m
    simp only [weights_line_factor_map,weights_doubled_factor_map]
  · change f (AspisWeightsFactors.lineFactor (doubledFactor (doubledFactor x 1) 2) m) = AspisWeightsFactors.lineFactor (doubledFactor (doubledFactor (f x) 1) 2) m
    simp only [weights_line_factor_map,weights_doubled_factor_map]
  · change f (AspisWeightsFactors.lineFactor (doubledFactor (doubledFactor (doubledFactor x 1) 2) 2) m) = AspisWeightsFactors.lineFactor (doubledFactor (doubledFactor (doubledFactor (f x) 1) 2) 2) m
    simp only [weights_line_factor_map,weights_doubled_factor_map]
  · change f (AspisWeightsFactors.lineFactor (doubledFactor (doubledFactor (doubledFactor (doubledFactor x 1) 2) 2) 2) m) = AspisWeightsFactors.lineFactor (doubledFactor (doubledFactor (doubledFactor (doubledFactor (f x) 1) 2) 2) 2) m
    simp only [weights_line_factor_map,weights_doubled_factor_map]

#print axioms weights_pair_factor_map
#print axioms weights_point_factor_map
#print axioms weights_succ_carry_map
#print axioms weights_semantic_points_map
#print axioms weights_doubled_factor_map
#print axioms weights_line_factor_map
#print axioms weights_circle_factor_map
#print axioms weights_circle_coeff_map
end
end AspisRefine
