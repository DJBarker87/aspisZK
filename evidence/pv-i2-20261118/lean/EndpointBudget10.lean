import TupleReturns7
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def rowCount10 (f : PoolV1PairCopyRowLinkV1 → U16)
    (xs : List PoolV1PairCopyRowLinkV1) (r : Nat) : Nat :=
  xs.countP (fun x => decide ((f x).val = r))

def CounterBudget10 (f : PoolV1PairCopyRowLinkV1 → U16)
    (xs : List PoolV1PairCopyRowLinkV1) (a : Array U8 1024#usize) : Prop :=
  ∀ r, r < 1024 → (a[r]!).val + rowCount10 f xs r ≤ 2

theorem counter_head_bound10 f x xs a
    (h : CounterBudget10 f (x::xs) a) (hb : (f x).val < 1024) :
    (a[(f x).val]!).val < 2 := by
  have := h (f x).val hb
  simp only [rowCount10,List.countP_cons,decide_true,↓reduceIte] at this
  omega

theorem counter_budget_set10 f x xs a (row : Usize)
    (h : CounterBudget10 f (x::xs) a) (hb : (f x).val < 1024)
    (he : row.val = (f x).val) :
    CounterBudget10 f xs (a.set row ((a[(f x).val]!).wrapping_add 1#u8)) := by
  have hv := counter_head_bound10 f x xs a h hb
  intro r hr
  have old := h r hr
  by_cases eq : r = (f x).val
  · subst r
    rw [Array.getElem!_Nat_set_eq a row _ _ ⟨he,by simpa [Array.length] using hb⟩]
    simp only [rowCount10,List.countP_cons,decide_true,↓reduceIte] at old
    have val : ((a[(f x).val]!).wrapping_add 1#u8).val = (a[(f x).val]!).val + 1 := by
      simp only [U8.wrapping_add_val_eq,UScalar.size,UScalarTy.numBits,UScalar.ofNatCore_val_eq]
      change ((a[(f x).val]!).val + 1) % 256 = _
      exact Nat.mod_eq_of_lt (by omega)
    rw [val]
    dsimp only [rowCount10]
    omega
  · rw [Array.getElem!_Nat_set_ne a row r _ (by omega)]
    have neq : (f x).val ≠ r := Ne.symm eq
    simp only [rowCount10,List.countP_cons,neq,decide_false,↓reduceIte,Nat.add_zero] at old
    exact old

#print axioms counter_head_bound10
#print axioms counter_budget_set10
end I2
