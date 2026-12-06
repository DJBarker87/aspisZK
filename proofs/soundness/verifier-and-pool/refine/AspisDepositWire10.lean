import AspisPoolDepositUnit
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
    have same := (WP.spec_ok _).mp spec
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
theorem encoded_one10 : core.num.U64.to_le_bytes (1#u64) = AmountArray10 (1#u8) := by
  apply Aeneas.Std.Array.ext
  simp [core.num.U64.to_le_bytes,AmountArray10,BitVec.toLEBytes]
  <;> decide

theorem decode_built_one10' (token src mint dst authority : solana_pubkey.Pubkey)
    (metas : alloc.vec.Vec solana_instruction.account_meta.AccountMeta) (decimals : U8)
    (first middle out : alloc.vec.Vec U8) (amount : U64)
    (metaValues : metas.val = [⟨src,false,true⟩,⟨mint,false,false⟩,⟨dst,false,true⟩,⟨authority,true,false⟩])
    (beginOk : alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 10#usize) 12#u8 = .ok first)
    (extendOk : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 first
      (Array.to_slice (core.num.U64.to_le_bytes amount)) = .ok middle)
    (lastOk : alloc.vec.Vec.push middle decimals = .ok out)
    (one : amount = 1#u64) :
    instructionOp3 ({program_id := token,accounts := metas,data := out},[]) = some (.transfer src dst 1) := by
  subst one
  rw [encoded_one10] at extendOk
  exact decode_built_one10 token src mint dst authority metas decimals first middle out metaValues beginOk extendOk lastOk

open Lean Meta Elab Tactic in
elab "source_option10" h:ident : tactic => withMainContext do
  let decl ← (← getFVarId h).getDecl
  let lhs := decl.type.getAppArgs[1]!
  let some app ← matchMatcherApp? lhs true | throwError "not an option matcher"
  let mut found : Option Expr := none
  for d in app.discrs do
    if (← inferType d).isAppOf ``Option then found := some d
  let some d := found | throwError "not an option discriminant"
  let ds ← Term.exprToSyntax d
  let eqName := mkIdent (← mkFreshUserName `optionResult10)
  evalTactic (← `(tactic| (cases $eqName:ident : ($ds) <;> simp only [$eqName:ident] at $h:ident)))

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
    (plan.decimals.val ≤ 3 →
      instructionOp3 (plan.instruction,[]) = some (.transfer (a 4).key (a 6).key 1)) := by
  obtain ⟨unit0,hunit0,hamt0⟩ := AspisRefine.Pool.deposit_plan_unit pool (a 0).key identity (TokenSlice10 a) 1#u32 plan success
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metaRow
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1 at success
  rw [exact_five10 a unique eqRow] at success
  simp only [bind_ok,uncurry_apply_pair] at success
  simp [Array.index_usize,Array.make] at success
  rw [tokenId] at success
  simp only [Aeneas.Std.lift,bind_ok,uncurry_apply_pair,metaRow.1,metaRow.2,
    promote_one10,encoded_one10,vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT] at success
  accepted_steps success
  all_goals repeat' (source_option10 success <;> accepted_steps success)
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective success)
    cases he
    refine ⟨rfl,fun small => ?_⟩
    dsimp only at hunit0 hamt0 small
    have hone : unit0.val = 1 := by
      rw [(AspisRefine.Pool.value_unit_spec _ _ hunit0).2, show (Std.UScalar.val _ - 3) = 0 by omega]
      rfl
    apply decode_built_one10' token (a 4).key (a 3).key (a 6).key (a 5).key
    · simp [alloc.slice.Slice.into_vec,Array.to_slice,Array.make,alloc.vec.Vec.val]
    · assumption
    · assumption
    · assumption
    · apply UScalar.eq_of_val_eq
      rw [hamt0, hone]
      rfl

/-- Width-generic no-wrap fact at this path's one token-slice end. -/
theorem token_end10 : Usize.wrapping_add (3#usize) (5#usize) = 8#usize := by
  apply UScalar.eq_of_val_eq
  simp only [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq]
  have bound : 8 < UScalar.size .Usize := by
    cases System.Platform.numBits_eq <;> simp [UScalar.size,Usize.size,Usize.numBits, *]
  simpa using Nat.mod_eq_of_lt bound

theorem token_suffix10 (a : Fin 8 → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (EntrySlice10 a) {start := 3#usize, «end» := 8#usize} = .ok (TokenSlice10 a) := by
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index,EntrySlice10,TokenSlice10,List.slice,Slice.eq_iff]

theorem plan_wire_one10 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (inputs : pair_forest.DepositInputsV1)
    (plan : vault.LegacyDepositTransferPlanV1)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metaRow : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (amountOne : inputs.amount = 1#u32)
    (success : ∃ rent, pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize false rent = .ok (.Ok (.Spl plan))) :
    plan.instruction.program_id = token ∧
    (plan.decimals.val ≤ 3 →
      instructionOp3 (plan.instruction,[]) = some (.transfer (a 4).key (a 6).key 1)) := by
  obtain ⟨rent, success⟩ := success
  unfold pair_forest.plan_deposit_transfer_v1 at success
  simp only [Bool.false_eq_true, ite_false] at success
  rw [token_end10,amountOne] at success
  simp only [Aeneas.Std.lift,bind_ok,uncurry_apply_pair] at success
  rw [token_suffix10] at success
  have tokenAt : Slice.index_usize (TokenSlice10 a) 4#usize = .ok (a 7) := by
    simp [TokenSlice10,Slice.index_usize]
  have masterAt : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok (a 0) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX]
  simp only [tokenAt,masterAt,bind_ok,uncurry_apply_pair] at success
  accepted_steps success
  all_goals
    have hpe := pair_forest.DepositTransferPlanV1.Spl.inj (core.result.Result.Ok.inj (Result.ok_injective success))
    subst hpe
    cases ‹core.result.Result vault.LegacyDepositTransferPlanV1 _› <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at *
    subst_vars
    exact identity_wire_one10 pool token a unique inputs.master.identity _ eqRow metaRow tokenId (by assumption)

#print axioms token_end10
#print axioms token_suffix10
#print axioms plan_wire_one10
#print axioms push_values10
#print axioms extend_bytes10
#print axioms decode_built_one10
#print axioms exact_five10
#print axioms promote_one10
#print axioms encoded_one10
#print axioms identity_wire_one10
end AspisRefine.BorrowFix10
end
