import AspisDigDivision

/-! Symbolic integer facts for gamma's P^8-1 end-around carry.
These do not yet refine emitted add_small_base_p or gamma_sample. -/
set_option autoImplicit false
namespace AspisRefine.SamplerDivision

/-- The high quotient retained after eight divisions fits in nine bits. -/
theorem gamma_quotient_bound (n : Nat) (hn : n < 2^256) : n / P^8 < 257 := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < P^8)).2
  have hs : 2^256 ≤ 257*P^8 := by norm_num [P]
  omega

/-- The gamma quotient increment (S1) cannot wrap a u32. -/
theorem gamma_increment_no_wrap (n : Nat) (hn : n < 2^256) :
    n / P^8 + 1 < 2^32 := by
  have h := gamma_quotient_bound n hn
  omega

/-- Initial add_small_base_p digit addition is bounded in u32; subsequent
carries are at most one, hence satisfy the same bound. -/
theorem gamma_digit_sum_no_wrap (digit carry : Nat) (hd : digit < P)
    (hc : carry ≤ 257) : digit + carry < 2^32 := by
  dsimp only [P] at hd
  omega

/-- The one end-around correction in gamma is exactly reduction modulo
P^8-1 followed by the positive-rank offset. -/
theorem gamma_fold (n d q : Nat) (hinv : n = q*P^8+d)
    (hd : d < P^8) (hq : q < 257) :
    (if P^8 ≤ d+q+1 then d+q+2-P^8 else d+q+1) = n % (P^8-1)+1 := by
  dsimp only [P] at *
  norm_num only [Nat.reducePow, Nat.reduceSub] at *
  split_ifs <;> omega

open Aeneas Aeneas.Std

/-- Actual emitted gamma increment, under the proved nine-bit quotient bound. -/
theorem gamma_increment_exact (q : U32) (hq : q.val < 257) :
    (U32.wrapping_add q 1#u32).val = q.val+1 := by
  rw [U32.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  simpa [UScalar.size_def] using (show q.val+1 < 2^32 by omega)

/-- The widened addition in add_small_base_p is exact for ALL u32 operands;
canonical-digit and small-carry bounds are needed only for its base-P meaning. -/
theorem carry_add_exact (d c : U32) :
    (U64.wrapping_add (core.convert.num.FromU64U32.from d)
      (core.convert.num.FromU64U32.from c)).val = d.val+c.val := by
  rw [U64.wrapping_add_val_eq]
  have hd : d.val < 2^32 := d.bv.isLt
  have hc : c.val < 2^32 := c.bv.isLt
  have hcast (w : U32) : (core.convert.num.FromU64U32.from w).val = w.val := by
    change (w.bv.setWidth 64).toNat = w.val
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have hw : w.val < 2^32 := w.bv.isLt; change w.val < 2^64; omega)
  rw [hcast, hcast]
  exact Nat.mod_eq_of_lt (by simpa [UScalar.size_def] using (show d.val+c.val < 2^64 by omega))

#print axioms gamma_increment_exact
#print axioms carry_add_exact
#print axioms gamma_quotient_bound
#print axioms gamma_increment_no_wrap
#print axioms gamma_digit_sum_no_wrap
#print axioms gamma_fold
end AspisRefine.SamplerDivision
