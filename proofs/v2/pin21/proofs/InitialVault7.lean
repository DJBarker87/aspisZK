import Init7

noncomputable section
namespace V2.Pin7.Init
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Pin7.Writes V2.Pin7.Custody V2.Pin7.Credit
set_option autoImplicit false
set_option maxHeartbeats 480000

private theorem existing {p pool mint ai auth}
    (h : processor.plan_vault_initialization p pool mint ai auth = .ok (.Ok .InitializedEmpty)) :
    processor.require_initialized_empty_vault p pool mint ai auth = .ok (.Ok ()) := by
  unfold processor.plan_vault_initialization at h
  pin7takeCall h pair hp
  obtain ⟨_,_⟩ := pair
  pin7takeCall h b hb
  iterate 3
    rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
    · creditReject h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  case inr => creditReject h
  pin7takeCall h sys hs
  pin7takeCall h b1 hb1
  split at h
  · pin7takeCall h b2 hb2
    split at h
    · cases Result.ok_injective h
    creditTry h u hu
    cases u
    exact hu
  · creditTry h u hu
    cases u
    exact hu

def InitialBalance (p token mint auth : PK) (a : Slice AI) (ai : AI) : Prop :=
  (∃ ref back s, AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data ai = .ok (.Ok ref,back) ∧
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s ∧ Empty s mint auth) ∨
  (∃ ix infos copy, InitSplVaultCpiCall24 p token a ix infos ∧
    account_write.invoke_copy_v1 ix infos 0#usize = .ok (.Ok copy) ∧
    Empty (alloc.vec.Vec.deref copy.copied_data) mint auth)

theorem initial_vault {p a init mint payer sys rent token} (eq : PoolPubkeyEqRow)
    (ht : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (start : finalize_initialize_w24 rt p a init mint false 10#usize payer sys rent () =
      .ok (.Ok (), ())) :
    ∃ (plan : InitPlan24), ∃ created image lanes ai,
      pair_forest.pool_v1_pair_forest_master_address p mint =
        .ok (plan.expected_master, plan.master_bump) ∧
      vault.pool_v1_vault_authority_address p plan.expected_master =
        .ok (plan.vault_authority, plan.vault_authority_bump) ∧
      write_initialize_accounts_24 a created image lanes = .ok (.Ok ()) ∧
      (∀ s, Images image.to_slice s → AtBump s plan.vault_authority_bump) ∧
      Slice.index_usize a 10#usize = .ok ai ∧
      ∀ master mintAI, Slice.index_usize a 0#usize = .ok master →
        Slice.index_usize a 9#usize = .ok mintAI → master.key = plan.expected_master →
        mintAI.key = mint → InitialBalance p token mint plan.vault_authority a ai := by
  obtain ⟨pl,c,im,ls,hp,hc,hb,hw⟩ := initial_master start
  obtain ⟨hm,ha,ai,hi,hplan⟩ := init_authority hp
  refine ⟨pl,c,im,ls,ai,hm,ha,hw,fun _ chain => images_bump chain (image_bump hb),hi,?_⟩
  intro master mintAI hm0 hm9 key mk
  cases prep : pl.vault_prep with
  | InitializedEmpty =>
    rw [prep] at hplan
    exact .inl (require_initialized_empty_vault_sound eq (existing hplan))
  | CreateAndInitialize =>
    obtain ⟨payerAI,sysAI,po,_,_,h⟩ := create_initialize_accounts_24_vault hc
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨mi,va,tokenAI,hmi,hva,hto,call⟩ := h
    have hm' := Result.ok_injective (hmi.symm.trans hm9)
    have hv' := Result.ok_injective (hva.symm.trans hi)
    subst mi va
    rw [prep] at call
    obtain ⟨ix,infos,copy,_,_,_,_,desc,_,_,_,_,_,_,inv,read⟩ :=
      initialize_vault_account_create ht hm0 hm9 hi hto key ha call
    rw [mk] at read
    exact .inr ⟨ix,infos,copy,desc,inv,require_initialized_empty_vault_copy_v1_sound eq read⟩

#print axioms initial_vault
end V2.Pin7.Init
