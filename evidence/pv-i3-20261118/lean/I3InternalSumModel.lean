import I3InternalLimbAdd
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open scoped BigOperators

def internalPartialSum (state : Array aspis_core.field.QM31 16#usize) (n l : Nat) : Nat :=
  ∑ k ∈ Finset.range n, (limbWord state[k+1]! l).val

theorem internalPartialSum_zero (state : Array aspis_core.field.QM31 16#usize) (l : Nat) :
    internalPartialSum state 0 l=0 := by simp [internalPartialSum]

theorem internalPartialSum_succ (state : Array aspis_core.field.QM31 16#usize) (n l : Nat) :
    internalPartialSum state (n+1) l=internalPartialSum state n l+(limbWord state[n+1]! l).val := by
  exact Finset.sum_range_succ _ _

theorem internalPartialSum_bound (state : Array aspis_core.field.QM31 16#usize) (n l : Nat) (hn : n≤15) :
    internalPartialSum state n l<2^40 := by
  have h : internalPartialSum state n l≤n*(2^32-1) := by
    unfold internalPartialSum
    calc
      _ ≤ ∑ k ∈ Finset.range n, (2^32-1) := by
        apply Finset.sum_le_sum
        intro k hk
        have hb := (limbWord state[k+1]! l).bv.isLt
        change (limbWord state[k+1]! l).val<2^32 at hb
        omega
      _ = n*(2^32-1) := by simp
  omega

#print axioms internalPartialSum_bound
end I3
