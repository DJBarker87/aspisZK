import SourceSparseSupport
import SourceSuffixBits

namespace PVSim.SourceGuard

def binaryEvaluationWeight {Q : Type} [CommMonoid Q] (n : Nat)
    (factor : Nat → Nat → Q) (row : Nat) : Q :=
  ∏ i ∈ Finset.range n, factor i (row/2^(n-1-i)%2)

theorem packed_high_bit (p s t k : Nat) (hs : s < 2^t) :
    (2^t*p+s)/2^(t+k)%2 = p/2^k%2 := by
  rw [Nat.pow_add,← Nat.div_div_eq_div_mul]
  have hd : (2^t*p+s)/2^t = p := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hs,zero_add]
  rw [hd]

theorem packed_low_bit (p s t k : Nat) (hk : k < t) :
    (2^t*p+s)/2^k%2 = s/2^k%2 := by
  rw [← Nat.mod_mul_right_div_self _ (2^k) 2,← Nat.pow_succ]
  have ht : 2^t = 2^(k+1)*2^(t-(k+1)) := by
    rw [← Nat.pow_add,show k+1+(t-(k+1)) = t by omega]
  rw [ht,Nat.mul_assoc,Nat.mul_add_mod_self_left,Nat.pow_succ,Nat.mod_mul_right_div_self]

theorem binary_digits_ext (a b t : Nat) (ha : a < 2^t) (hb : b < 2^t)
    (hbits : ∀ k, k < t → a/2^k%2 = b/2^k%2) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
  by_cases hk : k < t
  · rw [hbits k hk]
  · have hp : 2^t ≤ 2^k := Nat.pow_le_pow_of_le (a := 2) (by omega) (by omega)
    rw [Nat.div_eq_of_lt (by omega : a < 2^k),Nat.div_eq_of_lt (by omega : b < 2^k)]

theorem binary_weight_split {Q : Type} [CommMonoid Q]
    (factor : Nat → Nat → Q) (n t p s : Nat) (hs : s < 2^t) :
    binaryEvaluationWeight (n+t) factor (2^t*p+s) =
      binaryEvaluationWeight n factor p * binaryEvaluationWeight t (fun i b => factor (n+i) b) s := by
  unfold binaryEvaluationWeight
  rw [Finset.prod_range_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    have hib : i < n := Finset.mem_range.mp hi
    rw [show n+t-1-i = t+(n-1-i) by omega,packed_high_bit p s t _ hs]
  · apply Finset.prod_congr rfl
    intro i hi
    have hib : i < t := Finset.mem_range.mp hi
    rw [show n+t-1-(n+i) = t-1-i by omega,packed_low_bit p s t _ (by omega)]

theorem binary_suffix_delta {Q : Type} [CommSemiring Q]
    (factor : Nat → Nat → Q) (n t s q : Nat)
    (hs : s < 2^t) (hq : q < 2^t)
    (hf : ∀ i, i < t → ∀ b, b < 2 →
      factor (n+i) b = if b = s/2^(t-1-i)%2 then 1 else 0) :
    binaryEvaluationWeight t (fun i b => factor (n+i) b) q = if q = s then 1 else 0 := by
  classical
  by_cases hqs : q = s
  · subst q
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i hi
    dsimp only
    rw [hf i (Finset.mem_range.mp hi) _ (Nat.mod_lt _ (by omega)),if_pos rfl]
  · rw [if_neg hqs]
    have hoff : ¬ ∀ i, i < t → q/2^(t-1-i)%2 = s/2^(t-1-i)%2 := by
      intro h
      apply hqs
      apply binary_digits_ext q s t hq hs
      intro k hk
      have h' := h (t-1-k) (by omega)
      simpa only [show t-1-(t-1-k) = k by omega] using h'
    push Not at hoff
    obtain ⟨i,hi,hne⟩ := hoff
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hi)
    dsimp only
    rw [hf i hi _ (Nat.mod_lt _ (by omega)),if_neg hne]

theorem sum_range_mul_blocks {Q : Type} [AddCommMonoid Q]
    (f : Nat → Q) (m n : Nat) :
    (∑ r ∈ Finset.range (m*n), f r) =
      ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range n, f (p*n+q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,Finset.sum_range_succ,ih]

/-- Dense evaluation contracted to the unique supported Boolean suffix.
This is the generic omitted-zero identity, before source specialisation. -/
theorem binary_sparse_contraction {Q : Type} [CommSemiring Q]
    (factor : Nat → Nat → Q) (column : Nat → Q) (n t s : Nat)
    (hs : s < 2^t)
    (hf : ∀ i, i < t → ∀ b, b < 2 →
      factor (n+i) b = if b = s/2^(t-1-i)%2 then 1 else 0) :
    (∑ r ∈ Finset.range (2^(n+t)), column r * binaryEvaluationWeight (n+t) factor r) =
      ∑ p ∈ Finset.range (2^n), column (2^t*p+s) * binaryEvaluationWeight n factor p := by
  rw [Nat.pow_add,sum_range_mul_blocks]
  apply Finset.sum_congr rfl
  intro p hp
  have he : ∀ q, q < 2^t →
      column (p*2^t+q) * binaryEvaluationWeight (n+t) factor (p*2^t+q) =
        if q = s then column (2^t*p+s) * binaryEvaluationWeight n factor p else 0 := by
    intro q hq
    rw [Nat.mul_comm p (2^t),binary_weight_split factor n t p q hq,
      binary_suffix_delta factor n t s q hs hq hf]
    by_cases hqs : q = s <;> simp only [hqs,ite_true,ite_false,mul_one,mul_zero]
  rw [Finset.sum_congr rfl (fun q hq => he q (Finset.mem_range.mp hq))]
  simp [hs]

#print axioms packed_high_bit
#print axioms packed_low_bit
#print axioms binary_digits_ext
#print axioms binary_weight_split
#print axioms binary_suffix_delta
#print axioms sum_range_mul_blocks
#print axioms binary_sparse_contraction
end PVSim.SourceGuard
