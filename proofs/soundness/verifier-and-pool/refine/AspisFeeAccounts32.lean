import AspisFeeAntecedent32
import AspisWithdrawRelativePrefix22

/-! Round 10, step 2 (part). The nineteen-account normalised tuple of a fee withdrawal.

`Accounts32` normalises the supplied raw accounts exactly as `Accounts22` does for the eighteen
accounts of a no-fee withdrawal (owners, signer, writable and executable flags fixed by role, the
registry and verifier-checkpoint owners from the registry key and the verifier key), and gives the
fee payout (16) the role of a writable non-signer Token-program-owned account. Every raw key, data
handle and lamport handle is retained. `Vi` is the index of the eighteen-entry view (the fee payout
dropped) and `v32_accounts` shows the view of the normalised tuple is the eighteen-account
normalised tuple of the raw view, so every eighteen-account lemma applies to it unchanged. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.FeeL1
attribute [local instance] Classical.propDecidable

/-- View index: the fee payout (16) is dropped, later entries shift down by one. -/
def Vi {n : Nat} (i : Fin (n+1)) : Fin (n+2) := if i.val < 16 then i.castSucc else i.succ

/-- Generic view of a nineteen-entry family as an eighteen-entry one. -/
def Vg {β : Type} (f : Fin 19 → β) : Fin 18 → β := fun i => f (Vi i)

theorem v19_eq_vg (a : Fin 19 → solana_account_info.AccountInfo) : V19 a = Vg a := rfl

def Raw32 (registryKey : solana_pubkey.Pubkey) (raw : Fin 19 → solana_account_info.AccountInfo)
    (i : Fin 19) : solana_account_info.AccountInfo :=
  if i = 7 ∨ i = 8 then {raw i with owner := registryKey}
  else if i = 17 then {raw i with owner := (raw 9).key} else raw i

/-- The nineteen normalised accounts. -/
def Accounts32 (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 19 → solana_account_info.AccountInfo) (i : Fin 19) : solana_account_info.AccountInfo :=
  if i = 16 then {raw i with owner := token, is_signer := false, is_writable := true, executable := false}
  else if h : i.val < 16 then
    Accounts22 pool token loader system nativeLoader registryKey (Vg raw) ⟨i.val,by omega⟩
  else
    Accounts22 pool token loader system nativeLoader registryKey (Vg raw) ⟨i.val - 1,by omega⟩

@[simp] theorem key_acc32 (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 19 → solana_account_info.AccountInfo) (i : Fin 19) :
    (Accounts32 pool token loader system nativeLoader registryKey raw i).key = (raw i).key := by
  fin_cases i <;> simp [Accounts32,Accounts22,corrected_key20,Vg,Vi]

@[simp] theorem data_acc32 (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 19 → solana_account_info.AccountInfo) (i : Fin 19) :
    (Accounts32 pool token loader system nativeLoader registryKey raw i).data = (raw i).data := by
  fin_cases i <;> simp [Accounts32,Accounts22,corrected_data20,Vg,Vi]

theorem v32_accounts (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 19 → solana_account_info.AccountInfo) :
    V19 (Accounts32 pool token loader system nativeLoader registryKey raw) =
      Accounts22 pool token loader system nativeLoader registryKey (Vg raw) := by
  funext i
  fin_cases i <;> rfl

#print axioms v19_eq_vg
#print axioms key_acc32
#print axioms data_acc32
#print axioms v32_accounts
end AspisRefine.Fee32
end
