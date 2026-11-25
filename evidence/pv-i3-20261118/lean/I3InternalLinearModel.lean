import I3InternalShiftArray
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

def internalTail {F : Type*} [AddCommMonoid F] (p : Nat → F) : F := ∑ k ∈ Finset.range 15, p (k+1)

def internalLinear {F : Type*} [CommRing F] (p : Nat → F) (i : Nat) : F :=
  if i=0 then internalTail p-p 0 else p 0+internalTail p+
    (2^aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[i-1]!.val : Nat)*p i

theorem internalPartialSum_cast (state : Array aspis_core.field.QM31 16#usize) (l : Fin 4) :
    (internalPartialSum state 15 l.val : M31Exact)=
      limbProjection l (internalTail (fun i => absQM31 state[i]!)) := by
  simp only [internalPartialSum,internalTail,Nat.cast_sum,map_sum,limbProjection_native,absM31]

theorem internalLinear_degree (p : Nat → Polynomial QM31Exact) (i d : Nat) (hi : i<16)
    (hp : ∀ j, j<16 → (p j).natDegree≤d) : (internalLinear p i).natDegree≤d := by
  have ht : (internalTail p).natDegree≤d := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact hp (j+1) (by have h := Finset.mem_range.mp hj; omega)
  unfold internalLinear
  split_ifs
  · exact (Polynomial.natDegree_sub_le _ _).trans (max_le ht (hp 0 (by decide)))
  · apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hp 0 (by decide)) ht)
    · have constant_mul_bound (n : Nat) : ((n : Polynomial QM31Exact)*p i).natDegree≤d := by
        have hn : (n : Polynomial QM31Exact).natDegree=0 := by simp
        exact (Polynomial.natDegree_mul_le).trans (by rw [hn,zero_add]; exact hp i hi)
      exact constant_mul_bound _

#print axioms internalPartialSum_cast
#print axioms internalLinear_degree
end I3
