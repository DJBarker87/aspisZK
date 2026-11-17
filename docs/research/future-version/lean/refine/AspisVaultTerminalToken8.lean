import AspisVaultTerminalSystem8
import AspisStateTokenStage9
import contracts.RuntimeCpi_poolTokenTransferChecked

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Prefix8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 Primitive3
open AspisRefine.State.Fold9

/-- Parsed non-native account read from the actual AccountInfo; source also
passes every clean-vault check. No physical-state assertion is stored here. -/
def ReadDomain8 (account : solana_account_info.AccountInfo) (source : Bool) : Prop :=
  ∃ guard release bytes token,
    solana_account_info.AccountInfo.try_borrow_data account = .ok (.Ok guard,release) ∧
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes ∧
    vault.parse_legacy_token_account_v1 bytes = .ok (.Ok token) ∧
    token.is_native = false ∧ (source = true → Clean token)

private theorem false8 (b : Bool) (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

theorem push_length8 (v out : alloc.vec.Vec U8) (x : U8)
    (h : alloc.vec.Vec.push v x = .ok out) : out.val.length = v.val.length + 1 := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · have he := Result.ok_injective h
    cases he
    simp [alloc.vec.Vec.from_val,List.concat_eq_append]
  · exact False.elim (fail_not_ok h)

theorem extend_length8 (v out : alloc.vec.Vec U8) (bytes : Slice U8)
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v bytes = .ok out) :
    out.val.length = v.val.length + bytes.val.length := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨xs,hxs,h⟩ := bind_ok_inv _ _ _ h
    have he := Result.ok_injective h
    cases he
    simpa only [alloc.vec.Vec.from_val,List.length_append] using
      congrArg (v.val.length + ·) xs.property
  · exact False.elim (fail_not_ok h)

theorem data_shape8 (capacity : Usize) (tag decimals : U8)
    (first middle out : alloc.vec.Vec U8) (bytes : Slice U8)
    (hp : alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 capacity) tag = .ok first)
    (he : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 first bytes = .ok middle)
    (hl : alloc.vec.Vec.push middle decimals = .ok out) (size : bytes.val.length = 8) :
    out.val.head? = some tag ∧ out.val.length = 10 := by
  obtain ⟨rest,hr⟩ := extend_head _ _ _ [] _ (initial_push _ _ _ hp) he
  obtain ⟨tail,ht⟩ := push_head _ _ _ _ rest hr hl
  refine ⟨by simp [ht],?_⟩
  rw [push_length8 _ _ _ hl,extend_length8 _ _ _ he,initial_push _ _ _ hp,size]
  rfl

/-- Exact source checks, not SafeIx's tag-12-or-18 disjunction. -/
theorem checked_instruction8
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (mint source destination authority : solana_pubkey.Pubkey)
    (amount : U32) (sb db : U64) (decimals bump : U8)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.withdrawal_plan_from_checked_values_v1 mint source destination authority
      amount sb db decimals bump = .ok (.Ok p)) :
    transferChecked4 p.instruction source destination := by
  unfold vault.withdrawal_plan_from_checked_values_v1 at h
  simp only [metas.1,metas.2,Aeneas.Std.lift,bind_ok] at h
  split at h <;> accepted_steps h
  all_goals try (split at h <;> accepted_steps h)
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    have shape := data_shape8 _ _ _ _ _ _ _ (by assumption) (by assumption) (by assumption)
      (by simp [Array.to_slice,Array.length])
    refine ⟨by assumption,by simpa only [vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT,alloc.vec.Vec.val] using shape.1,by simpa only [alloc.vec.Vec.val] using shape.2,
      {pubkey := source,is_signer := false,is_writable := true},
      {pubkey := destination,is_signer := false,is_writable := true},?_,?_,rfl,rfl⟩
    · simp [alloc.slice.Slice.into_vec,Array.to_slice,Array.make,Slice.index_usize,Slice.from_val]
    · simp [alloc.slice.Slice.into_vec,Array.to_slice,Array.make,Slice.index_usize,Slice.from_val]

theorem identity_domain8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (program pool destination : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (hints : Option vault.VaultBumpHintsV1) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool identity
      accounts destination amount hints = .ok (.Ok p)) :
    ∃ source dest,
      Slice.index_usize accounts 1#usize = .ok source ∧
      Slice.index_usize accounts 2#usize = .ok dest ∧ source.key ≠ dest.key ∧
      ReadDomain8 source true ∧ ReadDomain8 dest false ∧
      transferChecked4 p.instruction source.key dest.key := by
  unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at h
  obtain ⟨⟨res,back⟩,hf,h⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  cases res with
  | Err e => simp at h
  | Ok five =>
    obtain ⟨m,v,d,a,t,hm,hv,hd,ha,ht,he,ne⟩ := withdrawal_five_values eqRow accounts five back hf
    subst five
    simp [Array.index_usize,Array.make] at h
    accepted_steps h
    all_goals
      refine ⟨v,d,hv,hd,ne,?_,?_,checked_instruction8 metas _ _ _ _ _ _ _ _ _ p h⟩
      · refine ⟨_,_,_,_,by assumption,by assumption,
          parsed_token_branch9 _ _ _ (by assumption) (by assumption),false8 _ (by assumption),?_⟩
        intro _
        exact ⟨false8 _ (by assumption),by apply UScalar.eq_of_val_eq; simpa using (by assumption : _ = 0),
          false8 _ (by assumption),false8 _ (by assumption)⟩
      · exact ⟨_,_,_,_,by assumption,by assumption,
          parsed_token_branch9 _ _ _ (by assumption) (by assumption),false8 _ (by assumption),by simp⟩

#print axioms checked_instruction8
#print axioms identity_domain8
end AspisRefine.Pool.VaultConfig.Prefix8
end
