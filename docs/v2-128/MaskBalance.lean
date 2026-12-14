import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite

/- A column has a set of inactive rows and a dependent row d among them.
   Free draws may occupy active rows too. Other rows have fixed values. -/
namespace V2.MaskBalance
open Finset
variable {R F I : Type} [DecidableEq R] [AddCommGroup F]

def balance (inactive : Finset R) (d : R) (x : R → F) (r : R) : F :=
  if r = d then -(∑ s ∈ inactive.erase d, x s) else x r

theorem zero_sum (inactive : Finset R) (d : R) (hd : d ∈ inactive) (x : R → F) :
    ∑ r ∈ inactive, balance inactive d x r = 0 := by
  rw [← add_sum_erase _ _ hd]
  have h : ∑ r ∈ inactive.erase d, balance inactive d x r =
      ∑ r ∈ inactive.erase d, x r := by
    exact sum_congr rfl fun r hr => ite_eq_right (mem_erase.mp hr).1
  rw [h]
  simp [balance]

-- If the free draws move by t, the dependent row moves by the negative
-- sum of just the inactive shifts. This holds simultaneously for all rows.
theorem translate (inactive : Finset R) (d : R) (x t : R → F) :
    balance inactive d (fun r => x r + t r) =
    fun r => balance inactive d x r + balance inactive d t r := by
  funext r
  by_cases h : r = d <;> simp [balance, h, sum_add_distrib, add_comm]

-- The index type of draws can include the draws for every column.
-- readAt assigns the selected cells to their actual draw indices.
variable {J : Type} (readAt : J → I) (h : Function.Injective readAt)

noncomputable def liftTarget (y : J → F) (i : I) : F := by
  classical
  exact if e : ∃ j, readAt j = i then y e.choose else 0

include h in
theorem lift_read (y : J → F) (j : J) : liftTarget readAt y (readAt j) = y j := by
  classical
  unfold liftTarget
  have e : ∃ k, readAt k = readAt j := ⟨j, rfl⟩
  rw [dite_eq_left e]
  exact congrArg y (h (Exists.choose_spec e))

abbrev Fibre (y : J → F) := {x : I → F // ∀ j, x (readAt j) = y j}

noncomputable def shift (h : Function.Injective readAt) (a b : J → F) : Fibre readAt a ≃ Fibre readAt b where
  toFun x := ⟨fun i => x.val i + liftTarget readAt (fun j => b j - a j) i, by
    intro j
    dsimp only
    rw [x.property j, lift_read readAt h]
    simp⟩
  invFun x := ⟨fun i => x.val i - liftTarget readAt (fun j => b j - a j) i, by
    intro j
    dsimp only
    rw [x.property j, lift_read readAt h]
    simp⟩
  left_inv x := by apply Subtype.ext; funext i; exact add_sub_cancel_right _ _
  right_inv x := by apply Subtype.ext; funext i; exact sub_add_cancel _ _

include h in
theorem equal_counts [Fintype I] [Fintype F] (a b : J → F) :
    Nat.card (Fibre readAt a) = Nat.card (Fibre readAt b) :=
  Nat.card_congr (shift readAt h a b)

-- Each j can refer to a different column. At its selected row that
-- column contains a fixed offset plus a distinct free draw.
variable (inactive : J → Finset R) (dep row : J → R)
    (before : (I → F) → J → R → F) (offset : J → F)

def observe (x : I → F) (j : J) :=
  balance (inactive j) (dep j) (before x j) (row j)

include h in
theorem joint_after_balance [Fintype I] [Fintype F]
    (free : ∀ x j, before x j (row j) = offset j + x (readAt j))
    (indep : ∀ j, row j ≠ dep j) (a b : J → F) :
    Nat.card {x : I → F // observe inactive dep row before x = a} =
    Nat.card {x : I → F // observe inactive dep row before x = b} := by
  have fibre (z : J → F) :
      {x : I → F // observe inactive dep row before x = z} =
        Fibre readAt (fun j => z j - offset j) := by
    have pred : (fun x => observe inactive dep row before x = z) =
        (fun x => ∀ j, x (readAt j) = z j - offset j) := by
      funext x
      apply propext
      rw [funext_iff]
      apply forall_congr'
      intro j
      simp only [observe, balance, ite_eq_right (indep j), free]
      rw [eq_sub_iff_add_eq, add_comm]
    exact congrArg Subtype pred
  rw [fibre a, fibre b]
  exact equal_counts readAt h _ _

#print axioms joint_after_balance
#print axioms zero_sum
#print axioms translate
#print axioms equal_counts
end V2.MaskBalance
