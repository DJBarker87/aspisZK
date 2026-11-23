import AspisDepositRelativeWitness14
import AspisDepositLayer1Statement26
import AspisGenesisTargets27
import AspisGenesisPrefix27
import AspisGenesisPage27
import AspisGenesisBody27
import AspisDepositLayout26

/-! Round 28, item (a). Ten-account tables of the genesis deposit with the
program-owned zeroed page. Indices 0 to 7 carry exactly the metadata of the
eight-account witness (Accounts13); index 8 is the payer (signer, writable,
System-owned, not executable) and index 9 the System program (executable, not
signer, not writable, owned by the native loader, key `system`). Nothing here
evaluates a hash or a tree; slice facts only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix28
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix26
attribute [local instance] Classical.propDecidable

/-- Metadata of the ten supplied accounts; supplied keys and opaque handles are
retained. `system` and `nativeLoader` are the System program id and the
native-loader id. -/
def Accounts28 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (i : Nat) : solana_account_info.AccountInfo :=
  { raw i with
    owner := if i < 3 then pool else if i = 7 then loader else if i = 5 then (raw i).owner
      else if i = 8 then system else if i = 9 then nativeLoader else token
    is_signer := i = 5 ∨ i = 8
    is_writable := i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 8
    executable := i = 7 ∨ i = 9 }

/-- The eight-account view of the first eight accounts. -/
def Raw8 (raw : Nat → solana_account_info.AccountInfo) (i : Fin 8) : solana_account_info.AccountInfo := raw i.val

theorem accounts28_eight (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (i : Fin 8) :
    Accounts28 pool token loader system nativeLoader raw i.val = Accounts13 pool token loader (Raw8 raw) i := by
  have h := i.isLt
  have h8 : ¬ i.val = 8 := by omega
  have h9 : ¬ i.val = 9 := by omega
  simp [Accounts28, Accounts13, Raw8, h8, h9]

/-- The ten-account entry slice, as a literal list. -/
def Entry28 (a : Nat → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,a 9] (by scalar_tac)

theorem entry28_eq (a : Nat → solana_account_info.AccountInfo) :
    Entry26 (layout26 .genesis) a = Entry28 a := by
  apply Slice.ext
  exact list26_genesis a

theorem settle28_eq (a : Nat → solana_account_info.AccountInfo) :
    Settle26 (layout26 .genesis) a = SettlementSlice10 (fun i : Fin 8 => a i.val) := by
  apply Slice.ext
  exact settle26_genesis a

/-- The eight-account view of a ten-account table. -/
def View8 (a : Nat → solana_account_info.AccountInfo) : Fin 8 → solana_account_info.AccountInfo := fun i => a i.val

theorem view8_accounts (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) :
    View8 (Accounts28 pool token loader system nativeLoader raw) = Accounts13 pool token loader (Raw8 raw) := by
  funext i
  exact accounts28_eight pool token loader system nativeLoader raw i

theorem entry28_len (a : Nat → solana_account_info.AccountInfo) : Slice.len (Entry28 a) = 10#usize := by
  rfl

theorem entry28_index (a : Nat → solana_account_info.AccountInfo) (i : Nat) (h : i < 10) :
    Slice.index_usize (Entry28 a) (Usize.ofNatCore i (by scalar_tac)) = .ok (a i) := by
  interval_cases i <;> simp [Entry28, Slice.index_usize]

/-- The token window of the ten-account slice is the token window of the
eight-account view. -/
theorem token_suffix28 (a : Nat → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry28 a) {start := 3#usize, «end» := 8#usize} = .ok (TokenSlice10 (View8 a)) := by
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index,Entry28,TokenSlice10,View8,List.slice,Slice.eq_iff]

theorem entry28_page (a : Nat → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry28 a) pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok (a 2) := by
  simp [Entry28,Slice.index_usize,pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]

theorem entry28_lane (a : Nat → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry28 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
  simp [Entry28,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]

theorem entry28_master (a : Nat → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry28 a) pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok (a 0) := by
  simp [Entry28,Slice.index_usize,pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX]

theorem entry28_payer (a : Nat → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry28 a) 8#usize = .ok (a 8) := by
  simp [Entry28,Slice.index_usize]

theorem entry28_system (a : Nat → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry28 a) 9#usize = .ok (a 9) := by
  simp [Entry28,Slice.index_usize]

#print axioms accounts28_eight
#print axioms entry28_eq
#print axioms settle28_eq
#print axioms view8_accounts
#print axioms entry28_len
#print axioms token_suffix28
#print axioms entry28_page
#print axioms entry28_payer
end AspisRefine.BorrowFix28
end
