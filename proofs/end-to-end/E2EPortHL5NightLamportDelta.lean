import E2EPortHL5NightVaultConservation

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

/-- The balance projection of a sequence of successful tracked writes.
The index type identifies loaded transaction accounts, not instruction metas.
An update records exactly the signed change of the overwritten balance. -/
inductive LamportWrites {Index : Type} [DecidableEq Index] (loaded : Finset Index) :
    (Index → Nat) → Int → (Index → Nat) → Int → Prop where
  | nil (balances delta) : LamportWrites loaded balances delta balances delta
  | write {before after : Index → Nat} {atPush atPop : Int} {i : Index}
      (member : i ∈ loaded) (value : Nat)
      (rest : LamportWrites loaded (Function.update before i value)
        (atPush + ((value : Int) - before i)) after atPop) :
      LamportWrites loaded before atPush after atPop

theorem LamportWrites.delta_eq {Index : Type} [DecidableEq Index]
    {loaded : Finset Index} {before after : Index → Nat} {atPush atPop : Int}
    (writes : LamportWrites loaded before atPush after atPop) :
    atPop - atPush =
      (∑ i ∈ loaded, (after i : Int)) - ∑ i ∈ loaded, (before i : Int) := by
  induction writes with
  | nil => simp
  | @write first last start finish i member value rest ih =>
    have restEq :
        (∑ j ∈ loaded.erase i, (Function.update first i value j : Int)) =
          ∑ j ∈ loaded.erase i, (first j : Int) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have changeSum :
        (∑ j ∈ loaded, (Function.update first i value j : Int)) -
          ∑ j ∈ loaded, (first j : Int) = (value : Int) - first i := by
      rw [← Finset.sum_erase_add _ _ member, ← Finset.sum_erase_add _ _ member,
        restEq, Function.update_self]
      omega
    omega

/-- A nested push and pop both read zero. The invariant makes those checks
sufficient for conservation, even when intermediate writes are unbalanced. -/
theorem LamportWrites.conservation {Index : Type} [DecidableEq Index]
    {loaded : Finset Index} {before after : Index → Nat}
    (writes : LamportWrites loaded before 0 after 0) :
    (∑ i ∈ loaded, after i) = ∑ i ∈ loaded, before i := by
  have delta := writes.delta_eq
  have sums : (∑ i ∈ loaded, (after i : Int)) = ∑ i ∈ loaded, (before i : Int) := by
    omega
  exact_mod_cast sums

/-- The tracked relation admits a positive debit followed by a credit to
a distinct loaded account, with a temporarily negative delta. -/
theorem LamportWrites.transfer {Index : Type} [DecidableEq Index]
    {loaded : Finset Index} {payer target : Index}
    {before : Index → Nat} {amount : Nat}
    (payerIn : payer ∈ loaded) (targetIn : target ∈ loaded) (distinct : payer ≠ target)
    (enough : amount ≤ before payer) :
    LamportWrites loaded before 0
      (Function.update (Function.update before payer (before payer - amount))
        target (before target + amount)) 0 := by
  refine .write payerIn (before payer - amount) (.write targetIn (before target + amount) ?_)
  rw [Function.update_of_ne distinct.symm]
  have zero :
      0 + (((before payer - amount : Nat) : Int) - before payer) +
        (((before target + amount : Nat) : Int) - before target) = 0 := by omega
  rw [zero]
  exact .nil _ _

#print axioms LamportWrites.delta_eq
#print axioms LamportWrites.conservation
#print axioms LamportWrites.transfer

end AspisE2E.PortH.L5.Sat
