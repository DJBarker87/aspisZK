import I3BinarySuffixSum
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31

theorem binary_suffix_leading_bit (a n : Nat) (ha : a < 2^n) :
    (a/2^n)%2=0 ∧ ((2^n+a)/2^n)%2=1 := by
  have hp : 0 < (2 : Nat)^n := Nat.pow_pos (by decide)
  rw [Nat.div_eq_of_lt ha,Nat.add_div_left a hp,Nat.div_eq_of_lt ha]
  decide

theorem binary_suffix_lower_bit (a n k : Nat) (hk : k < n) :
    ((2^n+a)/2^k)%2=(a/2^k)%2 := by
  have he : n=k+((n-k-1)+1) := by omega
  have hp : 0 < (2 : Nat)^k := Nat.pow_pos (by decide)
  have hpow : (2 : Nat)^n=2^k*(2^(n-k-1)*2) := by
    calc
      (2 : Nat)^n=2^(k+((n-k-1)+1)) := congrArg (fun m => (2 : Nat)^m) he
      _=2^k*(2^(n-k-1)*2) := by rw [pow_add,pow_succ]
  rw [hpow,Nat.mul_add_div hp,Nat.add_mod,Nat.mul_mod]
  simp only [Nat.mod_self,Nat.mul_zero,Nat.zero_mod,Nat.zero_add,Nat.mod_mod]

#print axioms binary_suffix_leading_bit
#print axioms binary_suffix_lower_bit
end I3
