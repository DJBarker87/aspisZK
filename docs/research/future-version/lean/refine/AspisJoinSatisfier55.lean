import AspisWorldAgreement54

/-! Round 55, part 1a. The JOIN premises of `history54` against a pair of executions.

`history54` takes the keys of the six shared accounts equal (`k0 k1 k2 k3 k6 k7`), no other key coincidence (`cross`) and ONE lamport table with the six equalities `l0 l1 l2 l3 l6 l7`.
What this file proves, with no emitted code:

* `join_satisfier55` (SATISFIER). Given the deposit's eight infos with distinct keys, and the withdrawal's seventeen infos as the withdrawal's own deserialization sees them
  (`raw_w'`: its own keys, handles), such that no non-shared withdrawal account has the key of a deposit account, there are withdrawal infos `raw_w` that agree with `raw_w'`
  except in the keys of the six shared accounts (which are the deposit's keys), and one lamport table that reads each execution's own table at its own handles, provided the
  two executions' handle sets are disjoint (every execution of the transaction processor allocates its own cells) and the shared accounts hold the same lamports in the two runs
  (`valuesAgree`). `k0 .. k7`, `cross`, the key table of the withdrawal being injective and `l0 .. l7` then hold.
  The deposit's own effect on these lamports is none (the records `PostImages54` give the shared accounts `InfoCopy10 cells lamports (a i)`-lamports, i.e. the table's value at the
  deposit's handle), so `valuesAgree` is exactly "the page, lane, master, mint, vault and Token program hold, at the withdrawal's entry, the lamports they held at the deposit's
  entry". A page that was pre-funded before the deposit satisfies it: only the table's value at the shared handle matters, not what it is.
* `credit_obstruction55` (OBSTRUCTION). If a third party credits a shared account between the two transactions, `valuesAgree` fails at that pair and no table (single or
  merged) reads both executions' values and satisfies the corresponding `l`.
* `shared_unique55`, `shared_inj55`: `Shared54` is a partial bijection (used for the key table).

The restatement on what the deposit changes is in AspisHistoryTop55.lean (`history55`: no `l`, a separate table for the withdrawal, a lamport-only third-party transaction
between the failed transaction and the withdrawal). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix55
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix54
attribute [local instance] Classical.propDecidable

abbrev LHandle55 := alloc.rc.Rc (core.cell.RefCell U64)

/-- The table that reads `lamD` at the deposit's lamport handles and `lamW` at every other handle. -/
def MergeTable55 {n : Nat} (hD : Fin n → LHandle55) (lamD lamW : PoolCellLamports) : PoolCellLamports :=
  fun h => if ∃ i, hD i = h then lamD h else lamW h

theorem merge_dep55 {n : Nat} (hD : Fin n → LHandle55) (lamD lamW : PoolCellLamports) (i : Fin n) :
    MergeTable55 hD lamD lamW (hD i) = lamD (hD i) := by
  unfold MergeTable55
  rw [if_pos ⟨i,rfl⟩]

theorem merge_wd55 {n : Nat} (hD : Fin n → LHandle55) (lamD lamW : PoolCellLamports) (h : LHandle55)
    (fresh : ∀ i, hD i ≠ h) : MergeTable55 hD lamD lamW h = lamW h := by
  unfold MergeTable55
  rw [if_neg (by rintro ⟨i,hi⟩; exact fresh i hi)]

theorem shared_unique55 (i i' : Fin 8) (j : Fin 17) (h : Shared54 i j) (h' : Shared54 i' j) : i = i' := by
  unfold Shared54 at h h'
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
  rcases h' with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> first | rfl | (exfalso; revert h2; decide) | exact h1.symm

theorem shared_inj55 (i : Fin 8) (j j' : Fin 17) (h : Shared54 i j) (h' : Shared54 i j') : j = j' := by
  unfold Shared54 at h h'
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
  rcases h' with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> first | rfl | (exfalso; revert h1; decide) | exact h2.symm

/-- The withdrawal's infos with the six shared accounts given the deposit's keys. -/
def PairWd55 (raw_d : Fin 8 → solana_account_info.AccountInfo) (raw_w' : Fin 17 → solana_account_info.AccountInfo)
    (j : Fin 17) : solana_account_info.AccountInfo :=
  if h : ∃ i, Shared54 i j then {raw_w' j with key := (raw_d (Classical.choose h)).key} else raw_w' j

theorem pair_shared55 (raw_d : Fin 8 → solana_account_info.AccountInfo) (raw_w' : Fin 17 → solana_account_info.AccountInfo)
    (i : Fin 8) (j : Fin 17) (h : Shared54 i j) :
    PairWd55 raw_d raw_w' j = {raw_w' j with key := (raw_d i).key} := by
  have hx : ∃ i, Shared54 i j := ⟨i,h⟩
  unfold PairWd55
  rw [dif_pos hx]
  have : Classical.choose hx = i := shared_unique55 _ _ j (Classical.choose_spec hx) h
  rw [this]

theorem pair_other55 (raw_d : Fin 8 → solana_account_info.AccountInfo) (raw_w' : Fin 17 → solana_account_info.AccountInfo)
    (j : Fin 17) (h : ∀ i, ¬ Shared54 i j) : PairWd55 raw_d raw_w' j = raw_w' j := by
  unfold PairWd55
  rw [dif_neg (by rintro ⟨i,hi⟩; exact h i hi)]

theorem pair_handles55 (raw_d : Fin 8 → solana_account_info.AccountInfo) (raw_w' : Fin 17 → solana_account_info.AccountInfo)
    (j : Fin 17) : (PairWd55 raw_d raw_w' j).lamports = (raw_w' j).lamports ∧ (PairWd55 raw_d raw_w' j).data = (raw_w' j).data := by
  unfold PairWd55
  split <;> exact ⟨rfl,rfl⟩

theorem join_satisfier55
    (raw_d : Fin 8 → solana_account_info.AccountInfo) (raw_w' : Fin 17 → solana_account_info.AccountInfo)
    (uniqueD : Function.Injective (fun i => (raw_d i).key)) (uniqueW' : Function.Injective (fun j => (raw_w' j).key))
    (others : ∀ i j, (∀ i', ¬ Shared54 i' j) → (raw_d i).key ≠ (raw_w' j).key)
    (lamD lamW : PoolCellLamports)
    (fresh : ∀ i j, (raw_d i).lamports ≠ (raw_w' j).lamports)
    (valuesAgree : ∀ i j, Shared54 i j → lamD (raw_d i).lamports = lamW (raw_w' j).lamports) :
    ∃ (raw_w : Fin 17 → solana_account_info.AccountInfo) (lamports : PoolCellLamports),
      (raw_d 0).key = (raw_w 0).key ∧ (raw_d 1).key = (raw_w 2).key ∧ (raw_d 2).key = (raw_w 3).key ∧
      (raw_d 3).key = (raw_w 11).key ∧ (raw_d 6).key = (raw_w 12).key ∧ (raw_d 7).key = (raw_w 15).key ∧
      (∀ i j, (raw_d i).key = (raw_w j).key → Shared54 i j) ∧
      Function.Injective (fun j => (raw_w j).key) ∧
      lamports (raw_d 0).lamports = lamports (raw_w 0).lamports ∧ lamports (raw_d 1).lamports = lamports (raw_w 2).lamports ∧
      lamports (raw_d 2).lamports = lamports (raw_w 3).lamports ∧ lamports (raw_d 3).lamports = lamports (raw_w 11).lamports ∧
      lamports (raw_d 6).lamports = lamports (raw_w 12).lamports ∧ lamports (raw_d 7).lamports = lamports (raw_w 15).lamports ∧
      (∀ i, lamports (raw_d i).lamports = lamD (raw_d i).lamports) ∧
      (∀ j, lamports (raw_w j).lamports = lamW (raw_w' j).lamports) := by
  refine ⟨PairWd55 raw_d raw_w',MergeTable55 (fun i => (raw_d i).lamports) lamD lamW,?_⟩
  have keyShared : ∀ i j, Shared54 i j → (PairWd55 raw_d raw_w' j).key = (raw_d i).key := by
    intro i j h; rw [pair_shared55 raw_d raw_w' i j h]
  have keyOther : ∀ j, (∀ i, ¬ Shared54 i j) → (PairWd55 raw_d raw_w' j).key = (raw_w' j).key := by
    intro j h; rw [pair_other55 raw_d raw_w' j h]
  have lamW_at : ∀ j, MergeTable55 (fun i => (raw_d i).lamports) lamD lamW (PairWd55 raw_d raw_w' j).lamports = lamW (raw_w' j).lamports := by
    intro j
    rw [(pair_handles55 raw_d raw_w' j).1]
    exact merge_wd55 _ _ _ _ (fun i => fresh i j)
  have lamD_at : ∀ i, MergeTable55 (fun i => (raw_d i).lamports) lamD lamW (raw_d i).lamports = lamD (raw_d i).lamports :=
    fun i => merge_dep55 (fun i => (raw_d i).lamports) lamD lamW i
  have lshared : ∀ i j, Shared54 i j →
      MergeTable55 (fun i => (raw_d i).lamports) lamD lamW (raw_d i).lamports =
        MergeTable55 (fun i => (raw_d i).lamports) lamD lamW (PairWd55 raw_d raw_w' j).lamports := by
    intro i j h
    rw [lamD_at,lamW_at]
    exact valuesAgree i j h
  refine ⟨(keyShared 0 0 (Or.inl ⟨rfl,rfl⟩)).symm,(keyShared 1 2 (Or.inr (Or.inl ⟨rfl,rfl⟩))).symm,
    (keyShared 2 3 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))).symm,
    (keyShared 3 11 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))).symm,
    (keyShared 6 12 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))).symm,
    (keyShared 7 15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))).symm,?_,?_,
    lshared 0 0 (Or.inl ⟨rfl,rfl⟩),lshared 1 2 (Or.inr (Or.inl ⟨rfl,rfl⟩)),
    lshared 2 3 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))),
    lshared 3 11 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))),
    lshared 6 12 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))),
    lshared 7 15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))),lamD_at,lamW_at⟩
  · -- cross
    intro i j e
    by_cases hs : ∃ i', Shared54 i' j
    · obtain ⟨i',hi'⟩ := hs
      rw [keyShared i' j hi'] at e
      have := uniqueD e
      subst this
      exact hi'
    · have none : ∀ i', ¬ Shared54 i' j := fun i' h => hs ⟨i',h⟩
      rw [keyOther j none] at e
      exact absurd e (others i j none)
  · -- injective
    intro j j' e
    simp only at e
    by_cases hs : ∃ i, Shared54 i j <;> by_cases hs' : ∃ i, Shared54 i j'
    · obtain ⟨i,hi⟩ := hs
      obtain ⟨i',hi'⟩ := hs'
      rw [keyShared i j hi,keyShared i' j' hi'] at e
      have := uniqueD e
      subst this
      exact shared_inj55 i j j' hi hi'
    · obtain ⟨i,hi⟩ := hs
      have none' : ∀ i', ¬ Shared54 i' j' := fun i' h => hs' ⟨i',h⟩
      rw [keyShared i j hi,keyOther j' none'] at e
      exact absurd e (others i j' none')
    · obtain ⟨i',hi'⟩ := hs'
      have none : ∀ i, ¬ Shared54 i j := fun i h => hs ⟨i,h⟩
      rw [keyShared i' j' hi',keyOther j none] at e
      exact absurd e.symm (others i' j none)
    · have none : ∀ i, ¬ Shared54 i j := fun i h => hs ⟨i,h⟩
      have none' : ∀ i', ¬ Shared54 i' j' := fun i' h => hs' ⟨i',h⟩
      rw [keyOther j none,keyOther j' none'] at e
      exact uniqueW' e

/-- A third party credits a shared account between the two transactions: no table that reads each execution's own value satisfies the join equality at that pair. -/
theorem credit_obstruction55 (raw_d : Fin 8 → solana_account_info.AccountInfo) (raw_w : Fin 17 → solana_account_info.AccountInfo)
    (lamports lamD lamW : PoolCellLamports) (i : Fin 8) (j : Fin 17)
    (readD : lamports (raw_d i).lamports = lamD (raw_d i).lamports)
    (readW : lamports (raw_w j).lamports = lamW (raw_w j).lamports)
    (credited : lamD (raw_d i).lamports ≠ lamW (raw_w j).lamports) :
    lamports (raw_d i).lamports ≠ lamports (raw_w j).lamports := by
  intro h
  rw [readD,readW] at h
  exact credited h

theorem credit_ne55 (a b : U64) (d : Nat) (pos : 0 < d) (e : b.val = a.val + d) : a ≠ b := by
  intro h
  have := congrArg (fun x : U64 => x.val) h
  omega

#print axioms shared_unique55
#print axioms shared_inj55
#print axioms join_satisfier55
#print axioms credit_obstruction55
#print axioms credit_ne55
end AspisRefine.BorrowFix55
end
