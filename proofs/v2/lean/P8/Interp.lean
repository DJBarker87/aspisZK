import P8.Partial

noncomputable section
namespace V2.Sound.IOP.Payment
open Finset
open scoped Classical V2.Sound.Concrete

def weightAt (y : Point) (n : ℕ) (b x : Bits) (j : Fin 10) : F :=
  if j.val < n then (if b j then y j else 1-y j) else if b j = x j then 1 else 0

theorem expandContract (y : Point) (f : Bits → F) (n : ℕ) (hn : n ≤ 10) (x : Bits) :
    contract y f n x = ∑ b, f b * ∏ j, weightAt y n b x j := by
  induction n generalizing x with
  | zero =>
    rw [contract,sum_eq_single x]
    · simp [weightAt]
    · intro b _ h
      obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      rw [prod_eq_zero (mem_univ j) (by simp [weightAt,hj]),mul_zero]
    · simp
  | succ n ih =>
    have h : n < 10 := hn
    let i : Fin 10 := ⟨n,h⟩
    simp only [contract,dif_pos h,ih (by omega),← sum_sub_distrib,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    have e (d : Bool) : (∏ j, weightAt y n b (Function.update x i d) j) =
        (if b i = d then 1 else 0) * ∏ j ∈ univ.erase i, weightAt y (n+1) b x j := by
      rw [← mul_prod_erase _ _ (mem_univ i)]
      congr 1
      · simp [weightAt,show i.val = n from rfl]
      · apply prod_congr rfl
        intro j hj
        have ne := (mem_erase.mp hj).1
        have v : j.val ≠ n := fun hh => ne (Fin.ext hh)
        simp only [weightAt,Function.update_of_ne ne,show j.val < n ↔ j.val < n+1 by omega]
    rw [e,e,← mul_prod_erase _ (weightAt y (n+1) b x) (mem_univ i)]
    rw [weightAt, if_pos (show i.val < n+1 from Nat.lt_succ_self _)]
    cases b i <;> simp [i] <;> ring

theorem interpolation (y : Point) (f : Bits → F) (x : Bits) :
    contract y f 10 x = ∑ b, (∏ i, ((1-y i)*(1-bitPoint b i)+y i*bitPoint b i))*f b := by
  rw [expandContract y f 10 (by decide)]
  apply sum_congr rfl
  intro b _
  rw [mul_comm]
  congr 1
  apply prod_congr rfl
  intro j _
  cases he : b j <;> simp [weightAt,j.isLt,bitPoint,he]

#print axioms interpolation
end V2.Sound.IOP.Payment
