import Fast

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound AspisV2.aspis_core.field.quintic

theorem next_val (i n : Usize) (h : i < n) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def, UScalar.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.hBounds)

theorem squares (x : U32) (n i : Usize) (hx : CanonM31 x) :
    ∃ z, m31_sqn_loop x n i = Result.ok z ∧ CanonM31 z ∧
      absM31 z = absM31 x ^ (2 ^ (n.val - i.val)) := by
  generalize he : n.val - i.val = k
  induction k generalizing x i with
  | zero =>
    have hg : ¬ i < n := Nat.not_lt.mpr (by change n.val ≤ i.val; omega)
    refine ⟨x, ?_, hx, by rw [pow_zero, pow_one]⟩
    unfold m31_sqn_loop
    rw [loop]
    simp only [m31_sqn_loop.body, hg, ↓reduceIte, bind_ok]
  | succ k ih =>
    have hg : i < n := by change i.val < n.val; omega
    obtain ⟨y,ey,cy,ry⟩ := fast_mul x x hx hx
    obtain ⟨z,ez,cz,rz⟩ := ih y (Usize.wrapping_add i 1#usize) cy
      (by rw [next_val i n hg]; omega)
    refine ⟨z, ?_, cz, ?_⟩
    · unfold m31_sqn_loop at ez ⊢
      rw [loop]
      simpa only [m31_sqn_loop.body, hg, ↓reduceIte, ey, bind_ok, bind_lift] using ez
    · rw [rz, ry, ← pow_two, ← pow_mul, pow_succ' 2 k]

def Power (a : M) (x : U32) (n : ℕ) := CanonM31 x ∧ absM31 x = a ^ n

theorem power_mul {a : M} {x y : U32} {m n : ℕ} (hx : Power a x m) (hy : Power a y n) :
    ∃ z, m31_mul_fast x y = Result.ok z ∧ Power a z (m+n) := by
  obtain ⟨z,e,c,r⟩ := fast_mul x y hx.1 hy.1
  exact ⟨z,e,c,by rw [r,hx.2,hy.2,pow_add]⟩

theorem power_sqn {a : M} {x : U32} {m : ℕ} (hx : Power a x m) (n : Usize) :
    ∃ z, m31_sqn x n = Result.ok z ∧ Power a z (m * 2^n.val) := by
  obtain ⟨z,e,c,r⟩ := squares x n 0#usize hx.1
  exact ⟨z,e,c,by rw [r,hx.2,pow_mul]; rfl⟩

theorem inv_exp (a : M) : a ^ (p-2) = a⁻¹ := by
  by_cases hz : a = 0
  · rw [hz, inv_zero, zero_pow (by decide : p-2 ≠ 0)]
  apply mul_right_cancel₀ hz
  rw [inv_mul_cancel₀ hz, ← pow_succ, show p-2+1 = p-1 by decide]
  exact ZMod.pow_card_sub_one_eq_one hz

theorem m31_inverse (x : U32) (hx : CanonM31 x) :
    ∃ z, m31_inv x = Result.ok z ∧ CanonM31 z ∧ absM31 z = (absM31 x)⁻¹ := by
  have a : Power (absM31 x) x 1 := ⟨hx, (pow_one _).symm⟩
  obtain ⟨_,e₁,b⟩ := power_mul a a
  obtain ⟨_,e₂,c⟩ := power_mul b a
  obtain ⟨_,e₃,d⟩ := power_mul c c
  obtain ⟨_,e₄,f⟩ := power_mul d a
  obtain ⟨_,e₅,g⟩ := power_sqn f 3#usize
  obtain ⟨_,e₆,h⟩ := power_mul g f
  obtain ⟨_,e₇,i⟩ := power_sqn h 6#usize
  obtain ⟨_,e₈,j⟩ := power_mul i h
  obtain ⟨_,e₉,k⟩ := power_sqn j 3#usize
  obtain ⟨_,e₁₀,l⟩ := power_mul k f
  obtain ⟨_,e₁₁,m⟩ := power_sqn l 14#usize
  obtain ⟨_,e₁₂,n⟩ := power_sqn j 2#usize
  obtain ⟨_,e₁₃,o⟩ := power_mul n c
  obtain ⟨_,e₁₄,q⟩ := power_mul m o
  obtain ⟨_,e₁₅,r⟩ := power_sqn q 2#usize
  obtain ⟨z,e₁₆,s⟩ := power_mul r a
  refine ⟨z, ?_, s.1, s.2.trans (inv_exp _)⟩
  simp only [m31_inv, e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,e₁₀,e₁₁,e₁₂,e₁₃,e₁₄,e₁₅,e₁₆,bind_ok]

#print axioms next_val
#print axioms squares
#print axioms power_mul
#print axioms power_sqn
#print axioms inv_exp
#print axioms m31_inverse
end V2.Refine
