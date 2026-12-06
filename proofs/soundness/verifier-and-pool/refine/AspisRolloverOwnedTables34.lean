import AspisRolloverOwnedStatement34
import AspisRolloverSeparation30
import AspisRolloverWitness30

/-! Round 34. Eleven-account tables of the rollover deposit whose next page (index 3)
is PROGRAM-OWNED: the same entries as `Accounts30` except that the owner of index 3 is
the pool. Index 3 stays writable, not a signer, not executable. The view `V30` of the
plan and settlement does not depend on the owner of index 3. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix34
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable

def Accounts34 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (i : Nat) : solana_account_info.AccountInfo :=
  { raw i with
    owner := if i < 4 then pool else if i = 8 then loader
      else if i = 6 then (raw i).owner else if i = 9 then system else if i = 10 then nativeLoader else token
    is_signer := i = 6 ∨ i = 9
    is_writable := i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9
    executable := i = 8 ∨ i = 10 }

theorem keys34 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (i : Nat) :
    (Accounts34 pool token loader system nativeLoader raw i).key = (raw i).key := rfl

/-- Away from index 3 the tables agree except where `Accounts30` is already the
same (everything else); only the owner of index 3 differs. -/
theorem accounts34_ne3 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (i : Nat) (h : i ≠ 3) :
    Accounts34 pool token loader system nativeLoader raw i = Accounts30 pool token loader system nativeLoader raw i := by
  unfold Accounts34 Accounts30
  have : (i < 4 ↔ (i < 3)) := by omega
  simp only [this,h,if_false]

theorem view34_at (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) :
    V30 pool token loader raw 0 = Accounts34 pool token loader system nativeLoader raw 0 ∧
    V30 pool token loader raw 1 = Accounts34 pool token loader system nativeLoader raw 1 ∧
    V30 pool token loader raw 3 = Accounts34 pool token loader system nativeLoader raw 4 ∧
    V30 pool token loader raw 4 = Accounts34 pool token loader system nativeLoader raw 5 ∧
    V30 pool token loader raw 5 = Accounts34 pool token loader system nativeLoader raw 6 ∧
    V30 pool token loader raw 6 = Accounts34 pool token loader system nativeLoader raw 7 ∧
    V30 pool token loader raw 7 = Accounts34 pool token loader system nativeLoader raw 8 := by
  obtain ⟨v0,v1,v3,v4,v5,v6,v7⟩ := view30_at pool token loader system nativeLoader raw
  rw [accounts34_ne3 _ _ _ _ _ _ 0 (by decide),accounts34_ne3 _ _ _ _ _ _ 1 (by decide),
    accounts34_ne3 _ _ _ _ _ _ 4 (by decide),accounts34_ne3 _ _ _ _ _ _ 5 (by decide),
    accounts34_ne3 _ _ _ _ _ _ 6 (by decide),accounts34_ne3 _ _ _ _ _ _ 7 (by decide),
    accounts34_ne3 _ _ _ _ _ _ 8 (by decide)]
  exact ⟨v0,v1,v3,v4,v5,v6,v7⟩

theorem settle34_eq (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) :
    Settle26 (layout26 .rollover) (Accounts34 pool token loader system nativeLoader raw) =
      SettlementSlice10 (V30 pool token loader raw) := by
  obtain ⟨_,_,v3,v4,v5,v6,v7⟩ := view34_at pool token loader system nativeLoader raw
  apply Slice.ext
  simp only [settle30_val,SettlementSlice10,Slice.from_val]
  rw [v3,v4,v5,v6,v7]

theorem token_window34 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry30 (Accounts34 pool token loader system nativeLoader raw)) {start := 4#usize, «end» := 9#usize} =
      .ok (TokenSlice10 (V30 pool token loader raw)) := by
  obtain ⟨_,_,v3,v4,v5,v6,v7⟩ := view34_at pool token loader system nativeLoader raw
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index,Entry30,TokenSlice10,List.slice,Slice.eq_iff,
    v3,v4,v5,v6,v7]

theorem raw8_injective34 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (d : Distinct30 (Accounts34 pool token loader system nativeLoader raw)) :
    Function.Injective (fun i : Fin 8 => (Raw8R raw i).key) := by
  have map : ∀ i : Fin 8, Map8_30 i < 11 := by intro i; have := i.isLt; simp only [Map8_30]; split <;> omega
  intro i j h
  apply Fin.ext
  have := d (Map8_30 i) (Map8_30 j) (map i) (map j) h
  simp only [Map8_30] at this
  split at this <;> split at this <;> omega

#print axioms accounts34_ne3
#print axioms view34_at
#print axioms settle34_eq
#print axioms token_window34
#print axioms raw8_injective34
end AspisRefine.BorrowFix34
end
