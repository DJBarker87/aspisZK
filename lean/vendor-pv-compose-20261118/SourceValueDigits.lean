import SourceEvaluationRows
import SourceTau
import Mathlib.Algebra.BigOperators.Fin

namespace PVSim.SourceGuard

theorem rowPerm_digit (j : Nat) (t : Fin 5) :
    rowPerm j / 4^t.val % 4 = j / 4^(PVSim.Guard.tau t) % 4 := by
  have h := base4_coordinates (j/64%4) (j/256%4) (j/16%4) (j%4) (j/4%4)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hr : rowPerm j = j/64%4+4*(j/256%4)+16*(j/16%4)+64*(j%4)+256*(j/4%4) := by
    unfold rowPerm
    omega
  dsimp only at h
  rw [← hr] at h
  fin_cases t
  · simpa [PVSim.Guard.tau] using h.1
  · simpa [PVSim.Guard.tau] using h.2.1
  · simpa [PVSim.Guard.tau] using h.2.2.1
  · simpa [PVSim.Guard.tau] using h.2.2.2.1
  · simpa [PVSim.Guard.tau] using h.2.2.2.2

theorem two_bit_split (n : Nat) :
    n%4%2 = n%2 ∧ (n%4)/2 = n/2%2 := by
  have h := Nat.div_div_eq_div_mul n 2 2
  omega

/-- One bit of the actual five-digit row permutation. Symbolic in j. -/
theorem rowPerm_bit (j : Nat) (_hj : j < 1024) (b : Fin 10) :
    rowPerm j / 2^b.val % 2 =
      j / 2^(2*PVSim.Guard.tau ⟨b.val/2,by omega⟩ + b.val%2) % 2 := by
  have h := rowPerm_digit j ⟨b.val/2,by omega⟩
  have hlo := congrArg (fun n => n%2) h
  have hhi := congrArg (fun n => n/2) h
  rw [(two_bit_split _).1,(two_bit_split _).1] at hlo
  rw [(two_bit_split _).2,(two_bit_split _).2] at hhi
  fin_cases b <;> norm_num [PVSim.Guard.tau,Nat.div_div_eq_div_mul] at hlo hhi ⊢ <;>
    first | exact hlo | exact hhi

/-- Ten-coordinate tensor weight in physical row order. -/
def physicalBooleanProduct {Q : Type} [CommMonoid Q] (factor : Nat → Nat → Q) (r : Nat) : Q :=
  ∏ i ∈ Finset.range 10, factor i (r / 2^(9-i) % 2)

/-- The five pair products before selecting the four-way native factor array. -/
def pairedBooleanProduct {Q : Type} [CommMonoid Q] (factor : Nat → Nat → Q) (j : Nat) : Q :=
  ∏ d : Fin 5,
    factor (9-2*PVSim.Guard.tau d) (j/2^(2*d.val)%2) *
      factor (8-2*PVSim.Guard.tau d) (j/2^(2*d.val+1)%2)

/-- The source pairing and TAU placement agree, without expanding any row sum. -/
theorem paired_boolean_product {Q : Type} [CommMonoid Q]
    (factor : Nat → Nat → Q) (j : Nat) (hj : j < 1024) :
    pairedBooleanProduct factor j = physicalBooleanProduct factor (rowPerm j) := by
  unfold pairedBooleanProduct physicalBooleanProduct
  simp only [Fin.prod_univ_succ,Finset.prod_range_succ,Finset.prod_range_zero,
    Fin.prod_univ_zero,mul_one,one_mul,Fin.val_zero,Fin.val_succ]
  have h0 := rowPerm_bit j hj 0
  have h1 := rowPerm_bit j hj 1
  have h2 := rowPerm_bit j hj 2
  have h3 := rowPerm_bit j hj 3
  have h4 := rowPerm_bit j hj 4
  have h5 := rowPerm_bit j hj 5
  have h6 := rowPerm_bit j hj 6
  have h7 := rowPerm_bit j hj 7
  have h8 := rowPerm_bit j hj 8
  have h9 := rowPerm_bit j hj 9
  norm_num [PVSim.Guard.tau] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  ac_rfl

#print axioms rowPerm_digit
#print axioms two_bit_split
#print axioms rowPerm_bit
#print axioms paired_boolean_product
end PVSim.SourceGuard
