import RplB2cFrontierCore

/-! Path evaluation through a sparse coordinate tree; no large tree is reduced. -/
set_option autoImplicit false
namespace ManySpend.Rpl.B2c
open AspisRR.BlitzB2cW2
variable {A D : Type}

def chainAddress (node : D → D → A) (H : A → D) (a : A) (siblings : Nat → D) (j : Nat) : Nat → A
  | 0 => a
  | n+1 => if j/2^n%2 = 0 then node (H (chainAddress node H a siblings j n)) (siblings n)
    else node (siblings n) (H (chainAddress node H a siblings j n))

theorem path_step (a : A) (siblings : Nat → D) (j n : Nat) :
    path a siblings (n+1) (j%2^(n+1)) =
      if j/2^n%2 = 0 then .left (path a siblings n (j%2^n)) (siblings n)
      else .right (siblings n) (path a siblings n (j%2^n)) := by
  have pos : 0 < 2^n := by exact Nat.pow_pos (by omega)
  have low : j%2^n < 2^n := Nat.mod_lt _ pos
  have hd : j%2^(n+1)/2^n = j/2^n%2 := by
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
  have hm : j%2^(n+1)%2^n = j%2^n := by
    rw [Nat.pow_succ, Nat.mod_mul_right_mod]
  have decomp := Nat.mod_add_div (j%2^(n+1)) (2^n)
  rw [hd,hm] at decomp
  have bit : j/2^n%2 = 0 ∨ j/2^n%2 = 1 := by omega
  rcases bit with h | h
  · rw [h] at decomp
    simp only [Nat.mul_zero, Nat.add_zero] at decomp
    rw [path,if_pos (by omega),if_pos h,← decomp]
  · rw [h] at decomp
    simp only [Nat.mul_one] at decomp
    rw [path,if_neg (by omega),if_neg (by omega)]
    rw [show j%2^(n+1)-2^n = j%2^n by omega]

theorem path_mod_address (node : D → D → A) (H : A → D) (a : A) (siblings : Nat → D)
    (j n : Nat) : (path a siblings n (j%2^n)).address node H = chainAddress node H a siblings j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path_step,chainAddress]
    split <;> rw [Opening.address,Opening.digest_eq,ih]

theorem path_mod_read (node : D → D → A) (H : A → D) (a : A) (siblings : Nat → D)
    (j h n : Nat) (hn : n ≤ h) :
    chainAddress node H a siblings j n ∈ (path a siblings h (j%2^h)).reads node H := by
  induction h with
  | zero =>
    have eq : n = 0 := by omega
    subst n
    exact List.mem_cons_self
  | succ h ih =>
    by_cases eq : n = h+1
    · subst n
      rw [← path_mod_address]
      exact Opening.address_mem node H _
    · rw [path_step]
      split <;> exact List.mem_cons_of_mem _ (ih (by omega))

theorem path_mod_below (node : D → D → A) (H : A → D) (a : A) (siblings : Nat → D)
    (j h n : Nat) (hn : n ≤ h) :
    chainAddress node H a siblings j n ∈ ((path a siblings (h+1) (j%2^(h+1))).reads node H).tail := by
  rw [path_step]
  split <;> exact path_mod_read node H a siblings j h n hn

/-- Both bit cases form the same ordered pair of absolute child coordinates. -/
theorem sibling_parent (node : D → D → A) (lab : Nat → Nat → D) (j n : Nat) :
    (if j/2^n%2 = 0 then node (lab n (j/2^n)) (lab n (sibling (j/2^n)))
      else node (lab n (sibling (j/2^n))) (lab n (j/2^n))) =
    node (lab n (2*(j/2^(n+1)))) (lab n (2*(j/2^(n+1))+1)) := by
  have hd : j/2^n/2 = j/2^(n+1) := by rw [Nat.div_div_eq_div_mul,Nat.pow_succ]
  have decomp := Nat.mod_add_div (j/2^n) 2
  rw [hd] at decomp
  have bit : j/2^n%2 = 0 ∨ j/2^n%2 = 1 := by omega
  rcases bit with h | h
  · simp only [h,ite_true,sibling]
    rw [show j/2^n = 2*(j/2^(n+1)) by omega]
  · simp only [show j/2^n%2 ≠ 0 by omega,ite_false,sibling]
    rw [show j/2^n = 2*(j/2^(n+1))+1 by omega]
    simp only [Nat.add_sub_cancel]

theorem chain_digest (node : D → D → A) (H : A → D) (a : A) (lab : Nat → Nat → D)
    (j h : Nat) (leaf : H a = lab 0 j)
    (steps : ∀ n < h, H (node (lab n (2*(j/2^(n+1)))) (lab n (2*(j/2^(n+1))+1))) =
      lab (n+1) (j/2^(n+1))) :
    H (chainAddress node H a (fun n => lab n (sibling (j/2^n))) j h) = lab h (j/2^h) := by
  induction h with
  | zero => simpa only [chainAddress,Nat.pow_zero,Nat.div_one] using leaf
  | succ h ih =>
    have ih' := ih (fun n hn => steps n (by omega))
    rw [chainAddress]
    simp only [ih']
    rw [sibling_parent]
    exact steps h (by omega)

theorem chain_node_address (node : D → D → A) (H : A → D) (a : A) (lab : Nat → Nat → D)
    (j n : Nat) (leaf : H a = lab 0 j)
    (steps : ∀ m < n, H (node (lab m (2*(j/2^(m+1)))) (lab m (2*(j/2^(m+1))+1))) =
      lab (m+1) (j/2^(m+1))) :
    chainAddress node H a (fun m => lab m (sibling (j/2^m))) j (n+1) =
      node (lab n (2*(j/2^(n+1)))) (lab n (2*(j/2^(n+1))+1)) := by
  rw [chainAddress]
  simp only [chain_digest node H a lab j n leaf steps]
  exact sibling_parent node lab j n

#print axioms path_mod_address
#print axioms path_mod_below
#print axioms sibling_parent
#print axioms chain_digest
#print axioms chain_node_address
end ManySpend.Rpl.B2c
