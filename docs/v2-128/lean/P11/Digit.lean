import Sound.Field
import ZK.Ranks

namespace V2.ZK.Packed
open Finset
set_option autoImplicit false

def B : ℕ := 2^72
def L : ℕ := 2^31
def digit (x i : ℕ) := x / B^i % B

def small : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,x => decide (x%B < L) && small n (x/B)

theorem size {x n : ℕ} (h : small n x = true) (i : ℕ) (hi : i < n) : digit x i < L := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    simp only [small,Bool.and_eq_true,decide_eq_true_eq] at h
    cases i with
    | zero => simpa [digit] using h.1
    | succ i =>
      simpa only [digit,Nat.div_div_eq_div_mul,pow_succ'] using ih h.2 i (by omega)

theorem expand (x n : ℕ) :
    x % B^n = ∑ i : Fin n, B^i.val * digit x i.val := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,pow_succ,Nat.mod_mul,ih]
    rfl

theorem lowDigits {x n : ℕ} (h : small n x = true) (i : ℕ) (hi : i < n) :
    x % B^(i+1) < B^i * L := by
  have s := size h i hi
  rw [pow_succ,Nat.mod_mul]
  have pos : 0 < B^i := pow_pos (by decide) _
  have a := Nat.mod_lt x pos
  exact lt_of_lt_of_le (Nat.add_lt_add_right a _) (by
    rw [← mul_one (B^i)] -- factor the leading term
    simpa only [digit,Nat.succ_eq_add_one,mul_one, mul_add,add_comm] using Nat.mul_le_mul_left (B^i) s)

def cell (n x y : ℕ) := (x*y / B^(n-1) % B) % Sound.p

theorem central {x y n : ℕ} (nz : 0 < n) (hn : n ≤ 319) (hx : small n x = true)
    (hy : small n y = true) :
    (cell n x y : Sound.M) =
      ∑ i : Fin n, (digit x i.val : Sound.M) * (digit y (n-1-i.val) : Sound.M) := by
  cases n with
  | zero => omega
  | succ m =>
    let a := fun i : Fin (m+1) => digit x i.val
    let b := fun i : Fin (m+1) => digit y (m-i.val)
    let c := fun i : Fin (m+1) => B^i.val * a i * (y % B^(m-i.val))
    have bp : 0 < B := by decide
    have lo (i : Fin (m+1)) : c i * B ≤ B^m * L^2 := by
      by_cases z : m-i.val = 0
      · simp [c,z,Nat.mod_one]
      let k := m-i.val-1
      have eq : m-i.val = k+1 := by unfold k; omega
      have s : a i ≤ L := (size hx i.val i.isLt).le
      unfold c
      rw [eq]
      apply le_trans (Nat.mul_le_mul_right B (Nat.mul_le_mul (Nat.mul_le_mul_left _ s)
        (lowDigits hy k (by omega)).le))
      rw [show B^m = B^i.val * B^k * B by rw [← pow_add, ← pow_succ, show i.val+k+1 = m by omega]]
      exact le_of_eq (by ring)
    have low : (∑ i, c i) < B^m := by
      apply lt_of_mul_lt_mul_right _ bp.le
      rw [sum_mul]
      apply lt_of_le_of_lt (sum_le_sum (fun i _ => lo i))
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hn)
        (by decide : 319 * L^2 < B)) (pow_pos bp _)
    have hi : (∑ i, a i * b i) < B := by
      apply lt_of_le_of_lt (sum_le_sum (s := univ) (fun i _ =>
        Nat.mul_le_mul (size hx i.val i.isLt).le (size hy (m-i.val) (by omega)).le))
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) (by decide)
    have part (i : Fin (m+1)) :
        B^i.val * a i * y % B^(m+1) = (c i + B^m * (a i * b i)) % B^(m+1) := by
      have d : B^i.val * a i * y = c i + B^m * (a i * b i) +
          B^(m+1) * (a i * (y / B^(m-i.val+1))) := by
        have z := Nat.mod_add_div y (B^(m-i.val+1))
        rw [pow_succ,Nat.mod_mul] at z
        unfold c b digit
        conv_lhs => rhs; rw [← z]
        rw [pow_succ,show B^m = B^i.val * B^(m-i.val) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
        ring
      rw [d,Nat.add_mul_mod_self_left]
    have key : x*y % B^(m+1) = ((∑ i, c i) + B^m * ∑ i, a i * b i) % B^(m+1) := by
      rw [← Nat.mod_mul_mod x y (B^(m+1)),expand x (m+1),sum_mul,mul_sum,← sum_add_distrib,
        sum_nat_mod, sum_nat_mod (f := fun i => c i + B^m * (a i*b i))]
      exact congrArg (· % B^(m+1)) (sum_congr rfl fun i _ => part i)
    unfold cell
    rw [Nat.add_sub_cancel,← Nat.mod_mul_right_div_self,← pow_succ,key,pow_succ,
      Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _ (pow_pos bp _),
      Nat.div_eq_of_lt low,zero_add,Nat.mod_eq_of_lt hi,ZMod.natCast_mod,Nat.cast_sum]
    simp only [a,b,Nat.cast_mul]

#print axioms central
end V2.ZK.Packed
