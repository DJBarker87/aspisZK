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
  obtain ⟨r, _, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok base =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,metas.1,metas.2,Aeneas.Std.lift,bind_ok] at h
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

theorem terminal_domain8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (rent : solana_rent.Rent)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints
      false rent = .ok (.Ok (some (.Spl p)))) :
    ∃ source dest,
      ReadDomain8 source true ∧ ReadDomain8 dest false ∧ source.key ≠ dest.key ∧
      transferChecked4 p.instruction source.key dest.key ∧
      (∀ key, instructionWritable p.instruction key ↔ key = source.key ∨ key = dest.key) := by
  cases hp : request.public with
  | PrivateTransfer payment =>
    simp only [pair_forest.plan_terminal_withdrawal_v1,hp] at h
    simp at h
  | Withdrawal payment =>
    simp only [pair_forest.plan_terminal_withdrawal_v1,hp,Bool.false_eq_true,ite_false,Aeneas.Std.lift,bind_ok] at h
    obtain ⟨tokens,hr,h⟩ := bind_ok_inv _ _ _ h
    pool_take
    pool_try
    pool_take
    pool_take
    obtain ⟨res,hplan,h⟩ := bind_ok_inv _ _ _ h
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok planned =>
      have he : planned = p := by
        simpa [core.result.Result.Insts.CoreOpsTry.branch] using h
      subst planned
      obtain ⟨v,d,hv,hd,ne,rv,rd,built⟩ := identity_domain8 eqRow metas _ _ _ _ _ _ _ _ hplan
      obtain ⟨v',d',hv',hd',_,_,writable⟩ := withdrawal_plan_tokens9 eqRow metas _ _ _ _ _ _ _ _ hplan
      have sameV := Result.ok_injective (hv.symm.trans hv')
      have sameD := Result.ok_injective (hd.symm.trans hd')
      subst v'; subst d'
      exact ⟨v,d,rv,rd,ne,built,writable⟩

/-- The only physical data used at settlement is the actual advanced prefix
state. The planner's borrow is connected to entry, then transported through
full data/owner preservation by System and the verifier. -/
theorem physical_domain8
    (entry before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (entry key).copied_data.deref))
    (key token : solana_pubkey.Pubkey)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (owner : (entry key).copied_owner = token)
    (config : systemConfig5 (before key) = systemConfig5 (entry key))
    (source dest : solana_account_info.AccountInfo)
    (rs : ReadDomain8 source true) (rd : ReadDomain8 dest false)
    (ne : source.key ≠ dest.key) (addressed : key = source.key ∨ key = dest.key) :
    transferVault4 before source.key dest.key key := by
  refine ⟨addressed,?_⟩
  have own : (before key).copied_owner = token := (congrArg Prod.fst config).trans owner
  have data : (before key).copied_data = (entry key).copied_data := congrArg Prod.snd config
  rcases addressed with same | same
  · obtain ⟨g,release,bytes,t,hb,hd,hp,native,clean⟩ := rs
    have image := borrow source g release bytes hb hd
    rw [← same] at image
    have current : (before key).copied_data.deref = bytes := by
      rw [data]; exact image.symm
    refine ⟨t,token,tokenId,own,?_,?_,native,fun _ => clean rfl⟩
    · rw [current]; exact hp
    · rw [current,token_parse_length bytes t hp]; omega
  · obtain ⟨g,release,bytes,t,hb,hd,hp,native,_⟩ := rd
    have image := borrow dest g release bytes hb hd
    rw [← same] at image
    have current : (before key).copied_data.deref = bytes := by rw [data]; exact image.symm
    refine ⟨t,token,tokenId,own,?_,?_,native,?_⟩
    · rw [current]; exact hp
    · rw [current,token_parse_length bytes t hp]; omega
    · intro equal
      exact False.elim (ne (equal.symm.trans same))

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @push_length8
#print axioms push_length8
#check @extend_length8
#print axioms extend_length8
#check @data_shape8
#print axioms data_shape8
#check @terminal_domain8
#print axioms terminal_domain8
#check @physical_domain8
#print axioms physical_domain8
#check @checked_instruction8
#print axioms checked_instruction8
#check @identity_domain8
#print axioms identity_domain8
end AspisRefine.Pool.VaultConfig.Prefix8
end
