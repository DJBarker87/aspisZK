import AspisPinnedTerminalCertificate
/-! Bounded coordinate certificates and named symbolic exceptional cells. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
abbrev TerminalBase := ZMod AspisCircleGroupOrder.P

theorem terminal_mul_cells (a b c d e f g h w x y z : Nat)
    (h0 : ((((a:ℤ)*e-b*f)+((c*g-d*h)*2-(c*h+d*g)) : ℤ) : TerminalBase) = w)
    (h1 : ((((a:ℤ)*f+b*e)+((c*g-d*h)+(c*h+d*g)*2) : ℤ) : TerminalBase) = x)
    (h2 : ((((a:ℤ)*g-b*h)+(c*e-d*f) : ℤ) : TerminalBase) = y)
    (h3 : ((((a:ℤ)*h+b*g)+(c*f+d*e) : ℤ) : TerminalBase) = z) :
    word a b c d 0 0 0 0 * word e f g h 0 0 0 0 = word w x y z 0 0 0 0 := by
  push_cast at h0 h1 h2 h3
  ext <;> norm_num [word,wideU,qm31R]
  all_goals first | linear_combination h0 | linear_combination h1 | linear_combination h2 | linear_combination h3

theorem terminal_add_cells (a b c d e f g h w x y z : Nat)
    (h0 : (((a:ℤ)+e:ℤ):TerminalBase) = w)
    (h1 : (((b:ℤ)+f:ℤ):TerminalBase) = x)
    (h2 : (((c:ℤ)+g:ℤ):TerminalBase) = y)
    (h3 : (((d:ℤ)+h:ℤ):TerminalBase) = z) :
    word a b c d 0 0 0 0 + word e f g h 0 0 0 0 = word w x y z 0 0 0 0 := by
  push_cast at h0 h1 h2 h3
  ext <;> simp [word]
  all_goals assumption

theorem terminal_sub_cells (a b c d e f g h w x y z : Nat)
    (h0 : (((a:ℤ)-e:ℤ):TerminalBase) = w)
    (h1 : (((b:ℤ)-f:ℤ):TerminalBase) = x)
    (h2 : (((c:ℤ)-g:ℤ):TerminalBase) = y)
    (h3 : (((d:ℤ)-h:ℤ):TerminalBase) = z) :
    word a b c d 0 0 0 0 - word e f g h 0 0 0 0 = word w x y z 0 0 0 0 := by
  push_cast at h0 h1 h2 h3
  ext <;> simp [word]
  all_goals assumption

theorem terminal_word_zero : word 0 0 0 0 0 0 0 0 = (0:WideExact) := by rfl
theorem terminal_word_one : word 1 0 0 0 0 0 0 0 = (1:WideExact) := by rfl
theorem terminal_zero_mul (x : WideExact) : word 0 0 0 0 0 0 0 0 * x = word 0 0 0 0 0 0 0 0 := by rw [terminal_word_zero,zero_mul]
theorem terminal_mul_zero (x : WideExact) : x * word 0 0 0 0 0 0 0 0 = word 0 0 0 0 0 0 0 0 := by rw [terminal_word_zero,mul_zero]
theorem terminal_pow_zero (x : WideExact) : x^0 = word 1 0 0 0 0 0 0 0 := by rw [pow_zero,terminal_word_one]
theorem terminal_power_even (x a b : WideExact) (n : Nat) (hn : x^n = a) (hab : a*a = b) : x^(2*n) = b := by
  rw [show 2*n=n+n by omega,pow_add,hn,hab]
theorem terminal_power_odd (x a b : WideExact) (n : Nat) (hn : x^n = a) (hab : a*x = b) : x^(n+1) = b := by
  rw [pow_succ,hn,hab]
#print axioms terminal_mul_cells
#print axioms terminal_add_cells
#print axioms terminal_sub_cells
#print axioms terminal_zero_mul
#print axioms terminal_mul_zero
#print axioms terminal_pow_zero
#print axioms terminal_power_even
#print axioms terminal_power_odd
end AspisRefine.PinnedArithmetic
