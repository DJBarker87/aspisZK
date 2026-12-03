import AspisWithdrawTokenBase21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Validation parses the returned copies; it does not borrow either
source account again after the signed Token CPI. -/
theorem withdrawal_delta21 (fixed : Fixed10) (token : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (bump : U8)
    (unique : Function.Injective (fun i => (a i).key)) (tokenKey : (a 15).key = token)
    (base : account_write.AccountCopyV1) (mint authority destination : Array U8 32#usize)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok (a 11).key)
    (authorityCtor : solana_pubkey.Pubkey.new_from_array authority = .ok (a 14).key)
    (destinationCtor : solana_pubkey.Pubkey.new_from_array destination = .ok (a 13).key)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token) :
    vault.validate_exact_withdrawal_delta_v1 (Token18 a) (Plan21 token a bump)
      (TokenImage10 base token (Head14 mint authority) 0#u8).copied_data.deref
      (TokenImage10 base token (Head14 mint destination) 1#u8).copied_data.deref = .ok (.Ok ()) := by
  have vp := token_parses14 base token (a 11).key (a 14).key mint authority 0#u8 mintCtor authorityCtor
  have dp := token_parses14 base token (a 11).key (a 13).key mint destination 1#u8 mintCtor destinationCtor
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have d0 : core.num.U64.from_le_bytes (AmountArray10 0#u8) = 0#u64 := by rfl
  have d1 : core.num.U64.from_le_bytes (AmountArray10 1#u8) = 1#u64 := by rfl
  simp [vault.validate_exact_withdrawal_delta_v1,exact_five21 a unique fixed.1,
    Array.index_usize,Array.make_val,Plan21,tokenKey,tokenId,eqRow,
    core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,vp,dp,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,d0,d1]

def ObsSigned21 (token : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (master : Array U8 32#usize) (bump : U8) (v d : account_write.AccountCopyV1)
    (back : Fin 18 → solana_account_info.AccountInfo → Unit) : Prop :=
  (∀ i ∈ ([12,11,13,14,15] : List (Fin 18)),
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a i) = .ok (a i,back i)) ∧
  account_write.invoke_signed_copy_two_v1 (Plan21 token a bump).instruction (Settlement18 a)
    (SignedSeeds18 master bump) 0#usize 2#usize = .ok (.Ok (v,d))

theorem withdrawal_infos21 (fixed : Fixed10) (a : Fin 18 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (back : Fin 18 → solana_account_info.AccountInfo → Unit)
    (clones : ∀ i ∈ ([12,11,13,14,15] : List (Fin 18)),
      solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a i) = .ok (a i,back i)) :
    ∃ release, vault.exact_withdrawal_transfer_account_infos_v1 (Token18 a) =
      .ok (.Ok (Array.make 5#usize [a 12,a 11,a 13,a 14,a 15]),release) := by
  unfold vault.exact_withdrawal_transfer_account_infos_v1
  rw [exact_five21 a unique fixed.1]
  simp [Token18,Slice.index_usize,clones 12 (by simp),clones 11 (by simp),clones 13 (by simp),
    clones 14 (by simp),clones 15 (by simp),lift,bind_tc_eq]

/-- Signed settlement at the same five-info order and exact authority seed.
Copy metadata is retained; its two byte projections feed the proven delta. -/
theorem settle21 (fixed : Fixed10) (token : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (bump : U8)
    (unique : Function.Injective (fun i => (a i).key)) (tokenKey : (a 15).key = token)
    (base v d : account_write.AccountCopyV1) (master mint authority destination : Array U8 32#usize)
    (back : Fin 18 → solana_account_info.AccountInfo → Unit) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok (a 11).key)
    (authorityCtor : solana_pubkey.Pubkey.new_from_array authority = .ok (a 14).key)
    (destinationCtor : solana_pubkey.Pubkey.new_from_array destination = .ok (a 13).key)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (vbytes : v.copied_data.deref = (TokenImage10 base token (Head14 mint authority) 0#u8).copied_data.deref)
    (dbytes : d.copied_data.deref = (TokenImage10 base token (Head14 mint destination) 1#u8).copied_data.deref)
    (pool : solana_pubkey.Pubkey)
    (obs : ObsSigned21 token a master bump v d back) :
    pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize
      (some (.Spl (Plan21 token a bump))) = .ok (.Ok (),runtime) := by
  obtain ⟨release,infos⟩ := withdrawal_infos21 fixed a unique back obs.1
  have delta := withdrawal_delta21 fixed token a bump unique tokenKey base mint authority destination
    mintCtor authorityCtor destinationCtor tokenId
  rw [← vbytes,← dbytes] at delta
  have asref := fixed.2.2.2.2.2.2.2.2.1 _ _ masterBytes
  have end16 : Usize.wrapping_add 11#usize 5#usize = 16#usize := usize_add_eq _ _ _ (by decide)
  have ss : Array.to_slice (Array.make 5#usize [a 12,a 11,a 13,a 14,a 15]) = Settlement18 a := by
    apply Slice.ext; rfl
  have signed : Array.to_slice (Array.make 1#usize [Array.to_slice (Array.make 3#usize
      [vault.POOL_V1_VAULT_AUTHORITY_SEED,Array.to_slice master,Array.to_slice (Array.make 1#usize [bump])])]) =
      SignedSeeds18 master bump := by apply Slice.ext; rfl
  simp only [pair_forest.settle_terminal_withdrawal_v1,end16,lift,bind_ok,token_suffix21,infos,
    Plan21,asref,ss,signed,processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1]
  have copy := obs.2
  simp only [Plan21] at copy delta
  simp only [uncurry_apply_pair,ss,copy,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,delta]

#print axioms withdrawal_delta21
#print axioms withdrawal_infos21
#print axioms settle21
end AspisRefine.BorrowFix21
end
