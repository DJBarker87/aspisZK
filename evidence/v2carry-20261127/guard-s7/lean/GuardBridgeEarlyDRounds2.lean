import GuardBridgeEarlyDCube3

/-! D-side round8/9 polynomials at the actual extraL interface. Coefficient
positions remain explicit; native transport and earlier-round attachment are
separate obligations. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyDRounds2
open Polynomial PTOP.EarlyRows PTOP.GuardBridgeEarlyPolynomialCore
open scoped BigOperators
variable {F : Type*} [Field F]

def side (v : Fin 56 → F) (a b : F) : F :=
  ∑ i : Fin 28, (v ⟨i.val,by omega⟩*a^i.val+v ⟨28+i.val,by omega⟩*b^i.val)

def densePoly (v : Fin 28 → F) : Polynomial F := ∑ i, monomial i.val (v i)

theorem coeff_finset_sum {I : Type*} (s : Finset I) (f : I → Polynomial F) (k : Nat) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert,hi,ih]

theorem eval_finset_sum {I : Type*} (s : Finset I) (f : I → Polynomial F) (x : F) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert,hi,ih]

theorem densePoly_coeff (v : Fin 28 → F) (k : Fin 28) :
    (densePoly v).coeff k.val = v k := by
  classical
  rw [densePoly,coeff_finset_sum,Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    have hv : i.val ≠ k.val := fun h => hi (Fin.ext h)
    simp [Polynomial.coeff_monomial,hv]
  · simp

theorem densePoly_eval (v : Fin 28 → F) (x : F) :
    (densePoly v).eval x = ∑ i, v i*x^i.val := by
  rw [densePoly,eval_finset_sum]
  simp [Polynomial.eval_monomial]

theorem densePoly_degree (v : Fin 28 → F) : (densePoly v).natDegree ≤ 27 := by
  unfold densePoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact le_trans (Polynomial.natDegree_monomial_le (v i)) (by omega)

def d8 (v : Fin 56 → F) : Polynomial F :=
  densePoly (fun i => 2*v ⟨i.val,by omega⟩)+
    C (∑ i : Fin 28, v ⟨28+i.val,by omega⟩*((0:F)^i.val+1^i.val))

def d9 (v : Fin 56 → F) (a : F) : Polynomial F :=
  C (∑ i : Fin 28, v ⟨i.val,by omega⟩*a^i.val)+
    densePoly (fun i => v ⟨28+i.val,by omega⟩)

theorem cube_d8 (v : Fin 56 → F) (X : F) :
    cube 1 (fun s => side v X (s.getD 0 0)) = (d8 v).eval X := by
  change side v X 0+side v X 1 = _
  rw [d8,Polynomial.eval_add,Polynomial.eval_C,densePoly_eval]
  simp only [side,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cube_d9 (v : Fin 56 → F) (a X : F) :
    cube 0 (fun _ => side v a X) = (d9 v a).eval X := by
  simp only [cube,d9,Polynomial.eval_add,Polynomial.eval_C,densePoly_eval,side,Finset.sum_add_distrib]

theorem d8_coeff (v : Fin 56 → F) (k : Fin 27) :
    (d8 v).coeff (k.val+1)=2*v ⟨k.val+1,by omega⟩ := by
  rw [d8,Polynomial.coeff_add]
  have h := densePoly_coeff (fun i : Fin 28 => 2*v ⟨i.val,by omega⟩)
    ⟨k.val+1,by omega⟩
  rw [h,Polynomial.coeff_C]
  simp

theorem d9_coeff (v : Fin 56 → F) (a : F) (k : Fin 27) :
    (d9 v a).coeff (k.val+1)=v ⟨28+(k.val+1),by omega⟩ := by
  rw [d9,Polynomial.coeff_add]
  have h := densePoly_coeff (fun i : Fin 28 => v ⟨28+i.val,by omega⟩)
    ⟨k.val+1,by omega⟩
  rw [h,Polynomial.coeff_C]
  simp

theorem d8_degree (v : Fin 56 → F) : (d8 v).natDegree ≤ 27 := by
  exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (densePoly_degree _) (by rw [Polynomial.natDegree_C]; omega))

theorem d9_degree (v : Fin 56 → F) (a : F) : (d9 v a).natDegree ≤ 27 := by
  exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by rw [Polynomial.natDegree_C]; omega) (densePoly_degree _))

theorem extraL_side {n : Nat} (dc : Column F n →ₗ[F] (Fin 56 → F))
    (C : Column F n) (a b : F) : extraL dc a b C = side (dc C) a b := rfl

/-- Both last-round coefficient dictionaries follow at the actual extraL
interface, assuming only the explicitly ADDED node injectivity. -/
theorem canonicalEncode_extra8 {n : Nat} (dc : Column F n →ₗ[F] (Fin 56 → F))
    (C : Column F n) (nodes : Fin 28 → F)
    (AddedNodesInjective : Function.Injective nodes) :
    canonicalEncode nodes (fun X => cube 1 (fun s => extraL dc X (s.getD 0 0) C)) =
      coeffWire (d8 (dc C)) := by
  have h : (fun X => cube 1 (fun s => extraL dc X (s.getD 0 0) C)) =
      fun X => (d8 (dc C)).eval X := by
    funext X
    exact cube_d8 (dc C) X
  rw [h]
  exact canonicalEncode_polynomial nodes AddedNodesInjective _ (by
    have hd := d8_degree (dc C)
    omega)

theorem canonicalEncode_extra9 {n : Nat} (dc : Column F n →ₗ[F] (Fin 56 → F))
    (C : Column F n) (a : F) (nodes : Fin 28 → F)
    (AddedNodesInjective : Function.Injective nodes) :
    canonicalEncode nodes (fun X => cube 0 (fun _ => extraL dc a X C)) =
      coeffWire (d9 (dc C) a) := by
  have h : (fun X => cube 0 (fun _ => extraL dc a X C)) =
      fun X => (d9 (dc C) a).eval X := by
    funext X
    exact cube_d9 (dc C) a X
  rw [h]
  exact canonicalEncode_polynomial nodes AddedNodesInjective _ (by
    have hd := d9_degree (dc C) a
    omega)

#print axioms densePoly_coeff
#print axioms cube_d8
#print axioms cube_d9
#print axioms d8_coeff
#print axioms d9_coeff
#print axioms extraL_side
#print axioms canonicalEncode_extra8
#print axioms canonicalEncode_extra9
end PTOP.GuardBridgeEarlyDRounds2
