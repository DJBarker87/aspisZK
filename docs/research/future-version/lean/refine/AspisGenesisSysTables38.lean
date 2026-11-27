import AspisGenesisWhole28
import AspisGenesisSysStatement38

/-! Round 38. Ten-account tables of the genesis deposit with a System-created page.
`Accounts38` is `Accounts28` with one change: the page (index 2) is owned by the
System program (it is created by the preparation). The eight-account plan and
settlement view `V38` is the round 14 view `Accounts13 .. (Raw8 raw)`; it agrees with
the entry table at every index except the page (index 2) and the plan and the
settlement read only the master (index 0) and the token window [3,8). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix38
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28
attribute [local instance] Classical.propDecidable

def Accounts38 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (i : Nat) : solana_account_info.AccountInfo :=
  { Accounts28 pool token loader system nativeLoader raw i with
    owner := if i = 2 then system else (Accounts28 pool token loader system nativeLoader raw i).owner }

/-- The eight-account view used for the plan and the settlement. -/
def V38 (pool token loader : solana_pubkey.Pubkey) (raw : Nat → solana_account_info.AccountInfo) :
    Fin 8 → solana_account_info.AccountInfo :=
  Accounts13 pool token loader (Raw8 raw)

theorem keys38 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (i : Nat) :
    (Accounts38 pool token loader system nativeLoader raw i).key = (raw i).key := rfl

theorem accounts38_ne (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (i : Nat) (h : i ≠ 2) :
    Accounts38 pool token loader system nativeLoader raw i = Accounts28 pool token loader system nativeLoader raw i := by
  simp [Accounts38,h]

/-- The window entries of the view are the entries of the table. -/
theorem view38_at (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) :
    V38 pool token loader raw 0 = Accounts38 pool token loader system nativeLoader raw 0 ∧
    V38 pool token loader raw 1 = Accounts38 pool token loader system nativeLoader raw 1 ∧
    V38 pool token loader raw 3 = Accounts38 pool token loader system nativeLoader raw 3 ∧
    V38 pool token loader raw 4 = Accounts38 pool token loader system nativeLoader raw 4 ∧
    V38 pool token loader raw 5 = Accounts38 pool token loader system nativeLoader raw 5 ∧
    V38 pool token loader raw 6 = Accounts38 pool token loader system nativeLoader raw 6 ∧
    V38 pool token loader raw 7 = Accounts38 pool token loader system nativeLoader raw 7 := by
  have e := fun i : Fin 8 => accounts28_eight pool token loader system nativeLoader raw i
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have := (e 0).symm; simpa [V38,Accounts38] using this
  · have := (e 1).symm; simpa [V38,Accounts38] using this
  · have := (e 3).symm; simpa [V38,Accounts38] using this
  · have := (e 4).symm; simpa [V38,Accounts38] using this
  · have := (e 5).symm; simpa [V38,Accounts38] using this
  · have := (e 6).symm; simpa [V38,Accounts38] using this
  · have := (e 7).symm; simpa [V38,Accounts38] using this

theorem settle38_eq (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) :
    Settle26 (layout26 .genesis) (Accounts38 pool token loader system nativeLoader raw) =
      SettlementSlice10 (V38 pool token loader raw) := by
  obtain ⟨_,_,v3,v4,v5,v6,v7⟩ := view38_at pool token loader system nativeLoader raw
  apply Slice.ext
  rw [settle26_genesis]
  simp only [SettlementSlice10,Slice.from_val]
  rw [v3,v4,v5,v6,v7]

theorem token_window38 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry28 (Accounts38 pool token loader system nativeLoader raw)) {start := 3#usize, «end» := 8#usize} =
      .ok (TokenSlice10 (V38 pool token loader raw)) := by
  obtain ⟨_,_,v3,v4,v5,v6,v7⟩ := view38_at pool token loader system nativeLoader raw
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index,Entry28,TokenSlice10,List.slice,Slice.eq_iff,
    v3,v4,v5,v6,v7]

theorem raw8_injective38 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (d : Distinct28 (Accounts38 pool token loader system nativeLoader raw)) :
    Function.Injective (fun i : Fin 8 => (Raw8 raw i).key) := by
  intro i j h
  apply Fin.ext
  exact d i.val j.val (by omega) (by omega) h

#print axioms view38_at
#print axioms settle38_eq
#print axioms token_window38
#print axioms raw8_injective38
end AspisRefine.BorrowFix38
end
