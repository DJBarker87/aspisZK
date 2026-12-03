import AspisRolloverOwnedLoad34
import AspisRolloverPlan30

/-! Round 34. Transfer plan and settlement over the eleven-account slice of
`Accounts34`: the statements and proofs of `plan_relative30` and `settle_relative30`
with the table `Accounts34`. Both read only the master, the token window [4,9) and
the keys. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix34
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix28 AspisRefine.Pool.VaultCons AspisRefine.BorrowFix26 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem plan_reduce34 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1)
    (rent : solana_rent.Rent)
    (scan : processor.require_unique_accounts (Entry30 (Accounts34 pool token loader system nativeLoader raw)) =
      .ok (.Ok ()))
    (scan8 : processor.require_unique_accounts (EntrySlice10 (V30 pool token loader raw)) = .ok (.Ok ())) :
    pair_forest.plan_deposit_transfer_v1 pool (Entry30 (Accounts34 pool token loader system nativeLoader raw))
      inputs 4#usize 11#usize false rent =
      pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 (V30 pool token loader raw)) inputs 3#usize 8#usize false rent := by
  obtain ⟨v0,_⟩ := view34_at pool token loader system nativeLoader raw
  have count11 : pair_forest.require_exact_account_count
      (Entry30 (Accounts34 pool token loader system nativeLoader raw)) 11#usize = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,Entry30,Slice.len]
  have count8 : pair_forest.require_exact_account_count (EntrySlice10 (V30 pool token loader raw)) 8#usize =
      .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,EntrySlice10,Slice.len]
  have masterAt8 : Slice.index_usize (EntrySlice10 (V30 pool token loader raw))
      pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok (Accounts34 pool token loader system nativeLoader raw 0) := by
    rw [← v0]
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX]
  unfold pair_forest.plan_deposit_transfer_v1
  simp only [Bool.false_eq_true,ite_false,count11,count8,scan,scan8,try_ok10,bind_ok,uncurry_apply_pair,lift,token_end10,token_end30,
    token_window34,token_suffix10,entry30_master,masterAt8]

theorem settle_reduce34 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey) (runtime : R)
    (raw : Nat → solana_account_info.AccountInfo) (plan : vault.LegacyDepositTransferPlanV1) :
    pair_forest.settle_deposit_transfer_v1 inst pool runtime (Entry30 (Accounts34 pool token loader system nativeLoader raw))
      4#usize (.Spl plan) =
      pair_forest.settle_deposit_transfer_v1 inst pool runtime (EntrySlice10 (V30 pool token loader raw)) 3#usize (.Spl plan) := by
  unfold pair_forest.settle_deposit_transfer_v1
  simp only [lift,bind_ok,uncurry_apply_pair,token_end10,token_end30,token_window34,token_suffix10]

theorem plan_relative34
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (poolBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (vaultBump authorityBump : U8) (base : account_write.AccountCopyV1)
    (g : Fin 3 → Guard14) (r : Fin 3 → Release14)
    (inputs : pair_forest.DepositInputsV1) (rent : solana_rent.Rent) (fixed : Fixed10)
    (distinct : Distinct30 (Accounts34 pool token loader system nativeLoader raw))
    (tokenKey : (raw 8).key = token)
    (amount : inputs.amount = 1#u32)
    (mintBinding : inputs.master.identity.asset_mint = mint)
    (tokenBinding : inputs.master.identity.token_program = tokenBytes)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok poolBytes)
    (obs : ObsPlan14 pool token loader vaultAuthority (V30 pool token loader raw)
      poolBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes vaultBump authorityBump base g r) :
    pair_forest.plan_deposit_transfer_v1 pool (Entry30 (Accounts34 pool token loader system nativeLoader raw))
      inputs 4#usize 11#usize false rent = .ok (.Ok (.Spl (Plan14 token (V30 pool token loader raw)))) := by
  have scan := unique_eleven30 _ distinct fixed.1 fixed.2.1
  have inj := raw8_injective34 pool token loader system nativeLoader raw distinct
  have scan8 := unique_eight14 (V30 pool token loader raw) (by
      intro i j h
      exact inj (by simpa [V30,Accounts13,Raw8R] using h)) fixed.1 fixed.2.1
  rw [plan_reduce34 pool token loader system nativeLoader raw inputs rent scan scan8]
  exact plan_relative14 pool token loader vaultAuthority (Raw8R raw) poolBytes mint tokenBytes
    sourceAuthorityBytes vaultAuthorityBytes vaultBump authorityBump base g r inputs fixed inj
    (by simpa [Raw8R,Map8_30] using tokenKey) amount mintBinding tokenBinding
    (by simpa [Raw8R,Map8_30] using masterBytes) rent obs

theorem settle_relative34
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (distinct : Distinct30 (Accounts34 pool token loader system nativeLoader raw))
    (tokenKey : (raw 8).key = token) (fixed : Fixed10)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (mint sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok (raw 4).key)
    (sourceCtor : solana_pubkey.Pubkey.new_from_array sourceAuthorityBytes = .ok (raw 6).key)
    (vaultCtor : solana_pubkey.Pubkey.new_from_array vaultAuthorityBytes = .ok vaultAuthority)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (obs : ObsSettle14 token (V30 pool token loader raw) cells lamports base
      (Head14 mint sourceAuthorityBytes) (Head14 mint vaultAuthorityBytes) back) :
    pair_forest.settle_deposit_transfer_v1 solana pool runtime
      (Entry30 (Accounts34 pool token loader system nativeLoader raw)) 4#usize
      (.Spl (Plan14 token (V30 pool token loader raw))) = .ok (.Ok (),runtime) := by
  rw [settle_reduce34]
  have inj := raw8_injective34 pool token loader system nativeLoader raw distinct
  exact settle_relative14 pool token vaultAuthority (V30 pool token loader raw)
    (by
      intro i j h
      exact inj (by simpa [V30,Accounts13,Raw8R] using h))
    (by simp [V30,Accounts13,Raw8R,Map8_30,tokenKey]) fixed cells lamports base runtime mint sourceAuthorityBytes
    vaultAuthorityBytes (by simpa [V30,Accounts13,Raw8R,Map8_30] using mintCtor)
    (by simpa [V30,Accounts13,Raw8R,Map8_30] using sourceCtor) vaultCtor tokenId back obs

#print axioms unique_eleven30
#print axioms plan_relative34
#print axioms settle_relative34
end AspisRefine.BorrowFix34
end
