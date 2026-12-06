import I3MLEPolynomial
noncomputable section
open scoped BigOperators
namespace I3
open Polynomial

/-- Two row indices below 1024 with the same ten bits are equal. -/
theorem bits_unique_aux (n : Nat) : ∀ a b : Nat, a < 2^n → b < 2^n →
    (∀ k, k < n → a/2^k%2=b/2^k%2) → a=b := by
  induction n with
  | zero =>
    intro a b ha hb _
    simp only [pow_zero] at ha hb
    omega
  | succ n ih =>
    intro a b ha hb h
    have h0 := h 0 (by omega)
    simp only [pow_zero,Nat.div_one] at h0
    have hn : (2:Nat)^(n+1)=2*2^n := by rw [pow_succ]; omega
    have hq : a/2=b/2 := ih (a/2) (b/2) (by omega) (by omega) (by
      intro k hk
      have hk1 := h (k+1) (by omega)
      rw [pow_succ',←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul] at hk1
      exact hk1)
    omega

theorem row_bits_unique (a b : Nat) (ha : a < 1024) (hb : b < 1024)
    (h : ∀ i : Fin 10, (a/2^(9-i.val))%2=(b/2^(9-i.val))%2) : a=b := by
  apply bits_unique_aux 10 a b (by norm_num; omega) (by norm_num; omega)
  intro k hk
  have := h ⟨9-k,by omega⟩
  have e : 9-(9-k)=k := by omega
  simpa only [e] using this

/-- The tensor weight at a Boolean point is the indicator of the same row. -/
theorem tensor_boolean {F : Type*} [Field F] (p : Fin 10 → Polynomial F) (x : F) (r r' : Nat)
    (hr : r < 1024) (hr' : r' < 1024)
    (hp : ∀ i : Fin 10, (p i).eval x = if (r/2^(9-i.val))%2=0 then 0 else 1) :
    (tensorPolynomial p r').eval x = if r'=r then 1 else 0 := by
  unfold tensorPolynomial
  rw [Polynomial.eval_prod]
  have hf : ∀ i : Fin 10, (if r'/2^(9-i.val)%2=0 then 1-p i else p i).eval x =
      if (r'/2^(9-i.val))%2=(r/2^(9-i.val))%2 then 1 else 0 := by
    intro i
    have hb1 : r'/2^(9-i.val)%2=0 ∨ r'/2^(9-i.val)%2=1 := by omega
    have hb2 : r/2^(9-i.val)%2=0 ∨ r/2^(9-i.val)%2=1 := by omega
    rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
      simp [h1,h2,hp i,Polynomial.eval_sub]
  rw [Finset.prod_congr rfl (fun i _ => hf i),Finset.prod_boole]
  by_cases he : r'=r
  · subst he
    simp
  · have hn : ¬ ∀ i ∈ (Finset.univ : Finset (Fin 10)), (r'/2^(9-i.val))%2=(r/2^(9-i.val))%2 := by
      intro hall
      exact he (row_bits_unique r' r hr' hr (fun i => hall i (Finset.mem_univ i)))
    rw [if_neg hn,if_neg he]

/-- The multilinear extension of a table, read at a Boolean point, is the table entry. -/
theorem mle_boolean {F : Type*} [Field F] (table : Nat → F) (p : Fin 10 → Polynomial F) (x : F) (r : Nat)
    (hr : r < 1024)
    (hp : ∀ i : Fin 10, (p i).eval x = if (r/2^(9-i.val))%2=0 then 0 else 1) :
    (mlePolynomial table p).eval x = table r := by
  unfold mlePolynomial
  rw [Polynomial.eval_finsetSum]
  have h : ∀ r' : Fin 1024, (C (table r'.val) * tensorPolynomial p r'.val).eval x =
      if r'.val=r then table r else 0 := by
    intro r'
    rw [Polynomial.eval_mul,Polynomial.eval_C,tensor_boolean p x r r'.val hr r'.isLt hp]
    by_cases he : r'.val=r
    · simp [he]
    · simp [he]
  rw [Finset.sum_congr rfl (fun r' _ => h r')]
  rw [Finset.sum_eq_single (⟨r,hr⟩ : Fin 1024)]
  · simp
  · intro b _ hb
    have : b.val ≠ r := fun h => hb (Fin.ext h)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

#print axioms row_bits_unique
#print axioms tensor_boolean
#print axioms mle_boolean
end I3
