import AspisWithdrawMarkerAddress21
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

theorem token_suffix21 (a : Fin 18 → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry18 a) {start := 11#usize, «end» := 16#usize} = .ok (Token18 a) := by
  simp [Entry18,Token18,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    List.ofFn_succ,List.slice,Slice.drop]

theorem exact_five21 (a : Fin 18 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    vault.exact_five_withdrawal_accounts (Token18 a) =
      .ok (.Ok (Array.make 5#usize [a 11,a 12,a 13,a 14,a 15]),fun _ => ()) := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at row
  simp [vault.exact_five_withdrawal_accounts,Token18,Slice.len,Slice.index_usize,row,unique.eq_iff,lift,bind_tc_eq]

def Plan21 (token : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo) (bump : U8) :
    vault.LegacyWithdrawalTransferPlanV1 :=
  { instruction := AspisRefine.BorrowFix2.transferOne2 token (a 12).key (a 11).key (a 13).key (a 14).key
    vault := (a 12).key, mint := (a 11).key, destination := (a 13).key, authority := (a 14).key
    amount := 1#u64, vault_before := 1#u64, vault_after := 0#u64
    destination_before := 0#u64, destination_after := 1#u64, decimals := 0#u8, authority_bump := bump }

/-- One unit of a zero-decimal mint is one base unit: the stage-8 conversion at the plan's value. -/
theorem base_one21 : vault.value_to_base_units_v1 1#u32 0#u8 = .ok (.Ok 1#u64) := by
  have hu : vault.value_unit_from_decimals 0#u8 = .ok (.Ok 1#u64) := by
    unfold vault.value_unit_from_decimals; rfl
  have hm : U64.checked_mul (core.convert.num.FromU64U32.from 1#u32) 1#u64 = some 1#u64 := by
    first | rfl | decide
  unfold vault.value_to_base_units_v1
  simp only [hu, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Aeneas.Std.lift, hm]

/-- The one-unit checked builder with the actual ordered TransferChecked metas. -/
theorem checked_plan21 (fixed : Fixed10) (token : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (bump : U8)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token) :
    vault.withdrawal_plan_from_checked_values_v1 (a 11).key (a 12).key (a 13).key (a 14).key
      1#u32 1#u64 0#u64 0#u8 bump = .ok (.Ok (Plan21 token a bump)) := by
  have metaRow := fixed.2.2.1
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metaRow
  have sub : U64.checked_sub (1#u64) (1#u64) = some (0#u64) := by decide
  have add : U64.checked_add (0#u64) (1#u64) = some (1#u64) := by decide
  have b1 : 1 ≤ Usize.max := by scalar_tac
  have b9 : 9 ≤ Usize.max := by scalar_tac
  have b10 : 10 ≤ Usize.max := by scalar_tac
  simp only [vault.withdrawal_plan_from_checked_values_v1,base_one21,core.result.Result.Insts.CoreOpsTry.branch,promote_one10,sub,add,lift,bind_ok,encoded_one10]
  simp [Plan21,vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT,AmountArray10,
    AspisRefine.BorrowFix2.transferOne2,alloc.vec.Vec.with_capacity,alloc.vec.Vec.new,alloc.vec.Vec.push,
    alloc.vec.Vec.extend_from_slice,alloc.vec.Vec.from,alloc.vec.Vec.from_val,alloc.vec.Vec.val,
    alloc.slice.Slice.into_vec,clone_bytes14,Array.to_slice,Array.make_val,Slice.from_val,
    metaRow.1,metaRow.2,tokenId,b1,b9,b10,U32.max,U32.numBits,lift,bind_tc_eq]

#print axioms token_suffix21
#print axioms exact_five21
#print axioms checked_plan21
end AspisRefine.BorrowFix21
end
