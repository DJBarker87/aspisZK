import AspisRolloverPageValidate30
import AspisGenesisPlan28
import AspisDepositLayout26

/-! Round 30. Eleven-account tables of the rollover deposit. Index 0 master,
1 lane, 2 current page (program-owned, read only), 3 next page (writable,
System-owned, empty), 4 mint, 5 source, 6 authority, 7 vault, 8 Token program,
9 payer (signer, writable, System-owned), 10 System program. The eight-account
view `V30` of round 13 is the plan/settlement view: view index i is entry
index i for i < 3 and i + 1 above, so the Token window [4,9) of the entry is the
window [3,8) of the view. Index 2 of the view differs from the entry (the
view marks it writable); the plan and settlement read only keys, the master
and the token window. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix30
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix26
attribute [local instance] Classical.propDecidable

def Accounts30 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (i : Nat) : solana_account_info.AccountInfo :=
  { raw i with
    owner := if i < 3 then pool else if i = 3 then system else if i = 8 then loader
      else if i = 6 then (raw i).owner else if i = 9 then system else if i = 10 then nativeLoader else token
    is_signer := i = 6 ∨ i = 9
    is_writable := i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9
    executable := i = 8 ∨ i = 10 }

def Map8_30 (i : Fin 8) : Nat := if i.val < 3 then i.val else i.val + 1

def Raw8R (raw : Nat → solana_account_info.AccountInfo) (i : Fin 8) : solana_account_info.AccountInfo :=
  raw (Map8_30 i)

/-- The eight-account view used for the plan and the settlement. -/
def V30 (pool token loader : solana_pubkey.Pubkey) (raw : Nat → solana_account_info.AccountInfo) :
    Fin 8 → solana_account_info.AccountInfo :=
  Accounts13 pool token loader (Raw8R raw)

def Entry30 (a : Nat → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,a 9,a 10] (by scalar_tac)

theorem entry30_eq (a : Nat → solana_account_info.AccountInfo) :
    Entry26 (layout26 .rollover) a = Entry30 a := by
  apply Slice.ext
  exact list26_rollover a

theorem settle30_val (a : Nat → solana_account_info.AccountInfo) :
    (Settle26 (layout26 .rollover) a).val = [a 5, a 4, a 7, a 6, a 8] := settle26_rollover a

/-- The window entries of the view are the entries of the table. -/
theorem view30_at (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) :
    V30 pool token loader raw 0 = Accounts30 pool token loader system nativeLoader raw 0 ∧
    V30 pool token loader raw 1 = Accounts30 pool token loader system nativeLoader raw 1 ∧
    V30 pool token loader raw 3 = Accounts30 pool token loader system nativeLoader raw 4 ∧
    V30 pool token loader raw 4 = Accounts30 pool token loader system nativeLoader raw 5 ∧
    V30 pool token loader raw 5 = Accounts30 pool token loader system nativeLoader raw 6 ∧
    V30 pool token loader raw 6 = Accounts30 pool token loader system nativeLoader raw 7 ∧
    V30 pool token loader raw 7 = Accounts30 pool token loader system nativeLoader raw 8 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [V30,Accounts13,Accounts30,Raw8R,Map8_30]

theorem settle30_eq (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) :
    Settle26 (layout26 .rollover) (Accounts30 pool token loader system nativeLoader raw) =
      SettlementSlice10 (V30 pool token loader raw) := by
  obtain ⟨_,_,v3,v4,v5,v6,v7⟩ := view30_at pool token loader system nativeLoader raw
  apply Slice.ext
  simp only [settle30_val,SettlementSlice10,Slice.from_val]
  rw [v3,v4,v5,v6,v7]

theorem token_window30 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry30 (Accounts30 pool token loader system nativeLoader raw)) {start := 4#usize, «end» := 9#usize} =
      .ok (TokenSlice10 (V30 pool token loader raw)) := by
  obtain ⟨_,_,v3,v4,v5,v6,v7⟩ := view30_at pool token loader system nativeLoader raw
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index,Entry30,TokenSlice10,List.slice,Slice.eq_iff,
    v3,v4,v5,v6,v7]

theorem token_end30 : Usize.wrapping_add (4#usize) (5#usize) = 9#usize := by
  apply UScalar.eq_of_val_eq
  simp only [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq]
  have bound : 9 < UScalar.size .Usize := by
    cases System.Platform.numBits_eq <;> simp [UScalar.size,Usize.size,Usize.numBits, *]
  simpa using Nat.mod_eq_of_lt bound

theorem entry30_len (a : Nat → solana_account_info.AccountInfo) : Slice.len (Entry30 a) = 11#usize := rfl

theorem entry30_page (a : Nat → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry30 a) pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok (a 2) := by
  simp [Entry30,Slice.index_usize,pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]

theorem entry30_lane (a : Nat → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry30 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
  simp [Entry30,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]

theorem entry30_master (a : Nat → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry30 a) pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok (a 0) := by
  simp [Entry30,Slice.index_usize,pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX]

theorem entry30_next (a : Nat → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry30 a) 3#usize = .ok (a 3) := by
  simp [Entry30,Slice.index_usize]

theorem entry30_payer (a : Nat → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry30 a) 9#usize = .ok (a 9) := by
  simp [Entry30,Slice.index_usize]

theorem entry30_system (a : Nat → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry30 a) 10#usize = .ok (a 10) := by
  simp [Entry30,Slice.index_usize]

/-- Separation of the eleven supplied accounts, as in Antecedent26. -/
def Distinct30 (a : Nat → solana_account_info.AccountInfo) : Prop :=
  ∀ i j, i < 11 → j < 11 → (a i).key = (a j).key → i = j

theorem distinct30_iff (a : Nat → solana_account_info.AccountInfo) (d : Distinct30 a)
    (i j : Nat) (hi : i < 11) (hj : j < 11) : (a i).key = (a j).key ↔ i = j :=
  ⟨d i j hi hj,fun h => by rw [h]⟩

theorem keys30 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (i : Nat) :
    (Accounts30 pool token loader system nativeLoader raw i).key = (raw i).key := rfl

theorem raw8_injective30 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (d : Distinct30 (Accounts30 pool token loader system nativeLoader raw)) :
    Function.Injective (fun i : Fin 8 => (Raw8R raw i).key) := by
  have map : ∀ i : Fin 8, Map8_30 i < 11 := by intro i; have := i.isLt; simp only [Map8_30]; split <;> omega
  intro i j h
  apply Fin.ext
  have := d (Map8_30 i) (Map8_30 j) (map i) (map j) h
  simp only [Map8_30] at this
  split at this <;> split at this <;> omega

theorem view_keys30 (pool token loader : solana_pubkey.Pubkey) (raw : Nat → solana_account_info.AccountInfo)
    (i : Fin 8) : (V30 pool token loader raw i).key = (raw (Map8_30 i)).key := rfl

#print axioms settle30_eq
#print axioms token_window30
#print axioms raw8_injective30
end AspisRefine.BorrowFix30
end
