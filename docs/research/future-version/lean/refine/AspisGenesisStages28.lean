import AspisGenesisPlan28

/-! Round 28, items (d) and (f) joined to round 14. The ten-account plan and
settlement equal the eight-account results on the view of indices 0 to 7. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix28
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem keys28 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (i : Nat) :
    (Accounts28 pool token loader system nativeLoader raw i).key = (raw i).key := rfl

theorem raw8_injective28 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (d : Distinct28 (Accounts28 pool token loader system nativeLoader raw)) :
    Function.Injective (fun i : Fin 8 => (Raw8 raw i).key) := by
  intro i j h
  apply Fin.ext
  exact d i.val j.val (by omega) (by omega) h

theorem plan_relative28
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (poolBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (vaultBump authorityBump : U8) (base : account_write.AccountCopyV1)
    (g : Fin 3 → Guard14) (r : Fin 3 → Release14)
    (inputs : pair_forest.DepositInputsV1) (fixed : Fixed10)
    (distinct : Distinct28 (Accounts28 pool token loader system nativeLoader raw))
    (tokenKey : (raw 7).key = token)
    (amount : inputs.amount = 1#u32)
    (mintBinding : inputs.master.identity.asset_mint = mint)
    (tokenBinding : inputs.master.identity.token_program = tokenBytes)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok poolBytes)
    (rent : solana_rent.Rent)
    (obs : ObsPlan14 pool token loader vaultAuthority (Accounts13 pool token loader (Raw8 raw))
      poolBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes vaultBump authorityBump base g r) :
    pair_forest.plan_deposit_transfer_v1 pool (Entry28 (Accounts28 pool token loader system nativeLoader raw))
      inputs 3#usize 10#usize false rent = .ok (.Ok (.Spl (Plan14 token (Accounts13 pool token loader (Raw8 raw))))) := by
  have scan := unique_ten28 _ distinct fixed.1 fixed.2.1
  have scan8 := unique_eight14 (View8 (Accounts28 pool token loader system nativeLoader raw))
    (distinct28_view8 _ distinct) fixed.1 fixed.2.1
  rw [plan_reduce28 pool _ inputs rent scan scan8, view8_accounts]
  exact plan_relative14 pool token loader vaultAuthority (Raw8 raw) poolBytes mint tokenBytes
    sourceAuthorityBytes vaultAuthorityBytes vaultBump authorityBump base g r inputs fixed
    (raw8_injective28 pool token loader system nativeLoader raw distinct) tokenKey amount mintBinding tokenBinding
    masterBytes rent obs

theorem settle_relative28
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (distinct : Distinct28 (Accounts28 pool token loader system nativeLoader raw))
    (tokenKey : (raw 7).key = token) (fixed : Fixed10)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (mint sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok (raw 3).key)
    (sourceCtor : solana_pubkey.Pubkey.new_from_array sourceAuthorityBytes = .ok (raw 5).key)
    (vaultCtor : solana_pubkey.Pubkey.new_from_array vaultAuthorityBytes = .ok vaultAuthority)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (obs : ObsSettle14 token (Accounts13 pool token loader (Raw8 raw)) cells lamports base
      (Head14 mint sourceAuthorityBytes) (Head14 mint vaultAuthorityBytes) back) :
    pair_forest.settle_deposit_transfer_v1 solana pool runtime
      (Entry28 (Accounts28 pool token loader system nativeLoader raw)) 3#usize
      (.Spl (Plan14 token (Accounts13 pool token loader (Raw8 raw)))) = .ok (.Ok (),runtime) := by
  rw [settle_reduce28, view8_accounts]
  exact settle_relative14 pool token vaultAuthority (Accounts13 pool token loader (Raw8 raw))
    (by
      intro i j h
      exact raw8_injective28 pool token loader system nativeLoader raw distinct (by simpa [Accounts13] using h))
    (by simp [Accounts13,Raw8,tokenKey]) fixed cells lamports base runtime mint sourceAuthorityBytes
    vaultAuthorityBytes (by simpa [Accounts13,Raw8] using mintCtor) (by simpa [Accounts13,Raw8] using sourceCtor)
    vaultCtor tokenId back obs

#print axioms plan_relative28
#print axioms settle_relative28
end AspisRefine.BorrowFix28
end
