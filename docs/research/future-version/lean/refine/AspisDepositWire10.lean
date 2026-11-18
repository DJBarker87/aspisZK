import AspisDepositPlan10

/-! Exact successful wire classification for the satisfier. Source-only:
no physical state, amount effect, handler success or Layer 1 result is proved. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix10
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultCons
attribute [local instance] Classical.propDecidable

theorem push_values10 {T : Type} (v out : alloc.vec.Vec T) (x : T)
    (success : alloc.vec.Vec.push v x = .ok out) : out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at success
  dsimp only at success
  split at success
  · have he := Result.ok_injective success
    cases he
    simp [alloc.vec.Vec.from_val,List.concat_eq_append]
  · exact False.elim (fail_not_ok success)

theorem extend_bytes10 (v out : alloc.vec.Vec U8) (bytes : Slice U8)
    (success : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v bytes = .ok out) :
    out.val = v.val ++ bytes.val := by
  unfold alloc.vec.Vec.extend_from_slice at success
  split at success
  · obtain ⟨xs,cloned,success⟩ := bind_ok_inv _ _ _ success
    have spec := @List.clone_spec U8 core.clone.CloneU8.clone bytes.val (by intros; rfl)
    rw [cloned] at spec
    have same := (spec_ok _).mp spec
    have he := Result.ok_injective success
    cases he
    simp [alloc.vec.Vec.from_val,same.1]
  · exact False.elim (fail_not_ok success)

theorem decode_built_one10 (token src mint dst authority : solana_pubkey.Pubkey)
    (metas : alloc.vec.Vec solana_instruction.account_meta.AccountMeta) (decimals : U8)
    (first middle out : alloc.vec.Vec U8)
    (metaValues : metas.val = [⟨src,false,true⟩,⟨mint,false,false⟩,⟨dst,false,true⟩,⟨authority,true,false⟩])
    (beginOk : alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 10#usize) 12#u8 = .ok first)
    (extendOk : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 first (Array.to_slice (AmountArray10 1#u8)) = .ok middle)
    (lastOk : alloc.vec.Vec.push middle decimals = .ok out) :
    instructionOp3 ({program_id := token,accounts := metas,data := out},[]) = some (.transfer src dst 1) := by
  have firstValues := push_values10 _ _ _ beginOk
  have middleValues := extend_bytes10 _ _ _ extendOk
  have finalValues := push_values10 _ _ _ lastOk
  have bytes : out.val = [12#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,decimals] := by
    rw [finalValues,middleValues,firstValues]
    simp [alloc.vec.Vec.with_capacity,AmountArray10,Array.to_slice,Array.make]
  simp only [alloc.vec.Vec.val] at bytes metaValues
  simp [instructionOp3,decodedFlow1,metaKey1,bytes,metaValues,littleEndian1]

theorem exact_five10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    vault.exact_five_accounts (TokenSlice10 a) =
      .ok (.Ok (Array.make 5#usize [a 3,a 4,a 5,a 6,a 7]),fun _ => ()) := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  simp [vault.exact_five_accounts,TokenSlice10,Slice.index_usize,Slice.len,eqRow,unique.eq_iff]

theorem promote_one10 : core.convert.num.FromU64U32.from (1#u32) = 1#u64 := by rfl
theorem encoded_one10 : core.num.U64.to_le_bytes (1#u64) = AmountArray10 (1#u8) := by rfl

/-- No numeric effect is a premise. The instruction is classified from the
actual source builder's successful return, with SDK meta constructors fixed. -/
theorem identity_wire_one10 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (plan : vault.LegacyDepositTransferPlanV1)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metaRow : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (success : vault.plan_legacy_deposit_transfer_from_identity_v1 pool (a 0).key identity
      (TokenSlice10 a) 1#u32 = .ok (.Ok plan)) :
    plan.instruction.program_id = token ∧
    instructionOp3 (plan.instruction,[]) = some (.transfer (a 4).key (a 6).key 1) := by
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metaRow
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1 at success
  rw [exact_five10 a unique eqRow] at success
  simp only [bind_ok,uncurry_apply_pair] at success
  simp [Array.index_usize,Array.make] at success
  rw [tokenId] at success
  simp only [bind_ok,uncurry_apply_pair,metaRow.1,metaRow.2] at success
  accepted_steps success
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective success)
    cases he
    simp_all only [Aeneas.Std.lift,Result.ok.injEq,promote_one10,encoded_one10,
      vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT]
    subst_vars
    refine ⟨rfl,?_⟩
    apply decode_built_one10
    · simp [alloc.slice.Slice.into_vec,Array.to_slice,Array.make,alloc.vec.Vec.val]
    · assumption
    · assumption
    · assumption

#print axioms push_values10
#print axioms extend_bytes10
#print axioms decode_built_one10
#print axioms exact_five10
#print axioms promote_one10
#print axioms encoded_one10
#print axioms identity_wire_one10
end AspisRefine.BorrowFix10
end
