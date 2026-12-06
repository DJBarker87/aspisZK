import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PTOP.AspisPrivacyCertificate62
set_option autoImplicit false

/-- Symbolic little-endian byte fold; no concrete 32-byte rank is reduced. -/
def digits68 (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f 0 + 256 * digits68 (fun i => f (i+1)) n

theorem digits_split68 (f : Nat → Nat) (k m : Nat) :
    digits68 f (k+m) = digits68 f k + 256^k * digits68 (fun i => f (k+i)) m := by
  induction k generalizing f with
  | zero => simp [digits68]
  | succ k ih =>
    simp only [Nat.succ_add,digits68,ih,pow_succ]
    have shift_added : (fun i => f (k+i+1)) = (fun i => f (k+1+i)) := by
      funext i; congr 1 <;> omega
    rw [shift_added]
    ring

theorem digits_bound68 (f : Nat → Nat) (n : Nat)
    (byte_added : ∀ i, f i < 256) : digits68 f n < 256^n := by
  induction n generalizing f with
  | zero => simp [digits68]
  | succ n ih =>
    have tail_added := ih (fun i => f (i+1)) (fun i => byte_added (i+1))
    have head_added := byte_added 0
    simp only [digits68,pow_succ]
    omega

theorem digits_block68 (f : Nat → Nat) (n k m : Nat)
    (byte_added : ∀ i, f i < 256) (range_added : k+m ≤ n) :
    (digits68 f n / 256^k) % 256^m = digits68 (fun i => f (k+i)) m := by
  have prefix_added := digits_bound68 f k byte_added
  have block_added := digits_bound68 (fun i => f (k+i)) m (fun i => byte_added (k+i))
  have split_added := digits_split68 f k (n-k)
  rw [Nat.add_sub_of_le (by omega : k ≤ n)] at split_added
  rw [split_added,Nat.add_mul_div_left _ _ (by positivity : 0 < 256^k),
    Nat.div_eq_of_lt prefix_added,zero_add]
  have tail_added := digits_split68 (fun i => f (k+i)) m (n-k-m)
  rw [Nat.add_sub_of_le (by omega : m ≤ n-k)] at tail_added
  rw [tail_added,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt block_added]

#print axioms digits_split68
#print axioms digits_bound68
#print axioms digits_block68
end PTOP.AspisPrivacyCertificate62
