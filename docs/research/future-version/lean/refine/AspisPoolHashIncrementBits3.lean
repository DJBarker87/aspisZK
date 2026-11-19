import AspisPoolHashTreeBits3

/-! Nat bit facts for a carry stopping after a run of low one bits. -/
set_option autoImplicit false
namespace AspisRefine.PoolHash3

def bitNat3 (n i : Nat) : Nat := (n/2^i)%2

theorem bit_succ_index3 (n i : Nat) : bitNat3 n (i+1) = bitNat3 (n/2) i := by
  unfold bitNat3
  rw [pow_succ,Nat.mul_comm (2^i) 2,←Nat.div_div_eq_div_mul]

theorem low_ones_mod3 (n l : Nat) (ones : ∀ i < l, bitNat3 n i = 1) :
    n % 2^l = 2^l-1 := by
  induction l with
  | zero => simp only [pow_zero,Nat.mod_one,Nat.sub_self]
  | succ l ih =>
    have previous := ih (fun i hi => ones i (by omega))
    have last := ones l (by omega)
    have div := Nat.mod_mul_right_div_self n (2^l) 2
    have decomposition := Nat.mod_add_div (n%(2^l*2)) (2^l)
    have positive := Nat.two_pow_pos l
    change (n/2^l)%2 = 1 at last
    rw [Nat.mod_mul_right_mod,div,previous,last,Nat.mul_one] at decomposition
    rw [pow_succ]
    omega

theorem trailing_increment3 (l : Nat) : ∀ n,
    (∀ i < l, bitNat3 n i = 1) → bitNat3 n l = 0 →
    ∀ j, bitNat3 (n+1) j = if j < l then 0 else if j = l then 1 else bitNat3 n j := by
  induction l with
  | zero =>
    intro n _ stop j
    have even : n%2=0 := by simpa [bitNat3] using stop
    have half : (n+1)/2=n/2 := by omega
    cases j with
    | zero => simp [bitNat3]; omega
    | succ j => simpa only [bit_succ_index3,half,Nat.not_lt_zero,ite_false,Nat.succ_ne_zero] using
        (rfl : bitNat3 (n/2) j = bitNat3 (n/2) j)
  | succ l ih =>
    intro n ones stop j
    have odd : n%2=1 := by simpa [bitNat3] using ones 0 (by omega)
    have half : (n+1)/2=n/2+1 := by omega
    have shifted : ∀ i < l, bitNat3 (n/2) i = 1 := by
      intro i hi
      rw [←bit_succ_index3]
      exact ones (i+1) (by omega)
    have shiftedStop : bitNat3 (n/2) l = 0 := by
      rw [←bit_succ_index3]
      exact stop
    cases j with
    | zero => simp [bitNat3]; omega
    | succ j =>
      simpa only [bit_succ_index3,half,Nat.add_lt_add_iff_right,Nat.add_right_cancel_iff] using
        ih (n/2) shifted shiftedStop j

theorem bit_below_pow3 (m j : Nat) (lt : j < m) : bitNat3 (2^m) j = 0 := by
  have b := @Nat.testBit_two_pow m j
  have ne : m ≠ j := by omega
  simp only [Nat.testBit_eq_decide_div_mod_eq,ne,decide_false] at b
  have notOne : bitNat3 (2^m) j ≠ 1 := by simpa only [bitNat3,decide_eq_false_iff_not] using b
  have small := Nat.mod_lt ((2^m)/2^j) (by decide : 0 < 2)
  unfold bitNat3 at *
  omega

#print axioms bit_succ_index3
#print axioms low_ones_mod3
#print axioms trailing_increment3
#print axioms bit_below_pow3
end AspisRefine.PoolHash3
