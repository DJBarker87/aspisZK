import AspisWithdrawRelativePrefix22
import AspisV2Auth35

/-! Round 36, item 2. The two-loader tuple builder for the V2 withdrawal. It is `Accounts22` (the round 22
builder, itself `Accounts19` with the round 20 and round 22 owner corrections) with exactly one change: the
selected verifier program (account 9) is owned by the upgradeable loader `upgradeable`, while the Token program
(account 15) stays owned by the legacy loader `loader`. Keys and opaque data handles are those of `raw`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix36
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
attribute [local instance] Classical.propDecidable

def AccountsTwoLoader36 (pool token loader upgradeable system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (i : Fin 17) : solana_account_info.AccountInfo :=
  if i = 9 then {Accounts22 pool token loader system nativeLoader registryKey raw i with owner := upgradeable}
  else Accounts22 pool token loader system nativeLoader registryKey raw i

@[simp] theorem two_loader_key36 (pool token loader upgradeable system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (i : Fin 17) :
    (AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw i).key = (raw i).key := by
  unfold AccountsTwoLoader36
  split <;> simp [Accounts22]

@[simp] theorem two_loader_data36 (pool token loader upgradeable system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (i : Fin 17) :
    (AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw i).data = (raw i).data := by
  unfold AccountsTwoLoader36
  split <;> simp [Accounts22]

/-- Account 9: upgradeable-loader owner, executable, not signer, not writable. -/
theorem two_loader_verifier36 (pool token loader upgradeable system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) :
    let a := AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw
    (a 9).owner = upgradeable ∧ (a 9).is_signer = false ∧ (a 9).is_writable = false ∧ (a 9).executable = true := by
  simp [AccountsTwoLoader36,Accounts22,Accounts20,Accounts19]

/-- Account 15: the Token program keeps the legacy loader as owner. -/
theorem two_loader_token36 (pool token loader upgradeable system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) :
    let a := AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw
    (a 15).owner = loader ∧ (a 15).executable = true := by
  simp [AccountsTwoLoader36,Accounts22,Accounts20,Accounts19,Raw22]

/-- Every account other than 9 is exactly as in `Accounts22`. -/
theorem two_loader_other36 (pool token loader upgradeable system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (i : Fin 17) (h : i ≠ 9) :
    AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw i =
      Accounts22 pool token loader system nativeLoader registryKey raw i := by
  simp [AccountsTwoLoader36,h]

/-- Account 9 differs from `Accounts22` only in the owner field. -/
theorem two_loader_nine36 (pool token loader upgradeable system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) :
    AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw 9 =
      {Accounts22 pool token loader system nativeLoader registryKey raw 9 with owner := upgradeable} := by
  simp [AccountsTwoLoader36]

/-- Metadata of the transport, registry and entry accounts is that of `Accounts22`. -/
theorem two_loader_metadata36 (pool token loader upgradeable system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) :
    let a := AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw
    ((a 10).is_signer = false ∧ (a 10).is_writable = false ∧ (a 10).executable = false ∧
      (a 16).owner = (a 9).key ∧ (a 16).is_signer = false ∧ (a 16).is_writable = false ∧ (a 16).executable = false) ∧
    ((a 7).owner = registryKey ∧ (a 8).owner = registryKey ∧
      (a 7).is_signer = false ∧ (a 8).is_signer = false ∧ (a 7).is_writable = false ∧ (a 8).is_writable = false ∧
      (a 7).executable = false ∧ (a 8).executable = false) ∧
    (∀ i ∈ ([0,1,2] : List (Fin 17)), (a i).owner = pool ∧ (a i).executable = false ∧ (a i).is_signer = false) := by
  refine ⟨?_,?_,?_⟩
  · simp [AccountsTwoLoader36,Accounts22,Accounts20,Accounts19,Raw22]
  · simp [AccountsTwoLoader36,Accounts22,Accounts20,Accounts19,Raw22]
  · intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [AccountsTwoLoader36,Accounts22,Accounts20,Accounts19]

#print axioms two_loader_verifier36
#print axioms two_loader_token36
#print axioms two_loader_other36
#print axioms two_loader_metadata36
end AspisRefine.BorrowFix36
end
