import compose5.Five
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

open vault V2.Funds5P.InitState
theorem delta (eq : PoolPubkeyEqRow) {m v d a t : AI} (h : separate m v d a t)
    (plan : LegacyWithdrawalTransferPlanV1) (x y : Slice U8) (owner : PK)
    (mi : m.key = plan.mint) (va : v.key = plan.vault) (de : d.key = plan.destination)
    (au : a.key = plan.authority) (tk : LEGACY_SPL_TOKEN_PROGRAM_ID = .ok t.key)
    (px : parse_legacy_token_account_v1 x =
      .ok (.Ok (parsed plan.mint plan.authority plan.vault_after)))
    (py : parse_legacy_token_account_v1 y =
      .ok (.Ok (parsed plan.mint owner plan.destination_after))) :
    validate_exact_withdrawal_delta_v1 (group m v d a t).to_slice plan x y = .ok (.Ok ()) := by
  unfold validate_exact_withdrawal_delta_v1
  simp only [five_ok eq h,bind_ok,Aeneas.Std.uncurry,
    array_index_usize_eq (group m v d a t) 0#usize m rfl,
    array_index_usize_eq (group m v d a t) 1#usize v rfl,
    array_index_usize_eq (group m v d a t) 2#usize d rfl,
    array_index_usize_eq (group m v d a t) 3#usize a rfl,
    array_index_usize_eq (group m v d a t) 4#usize t rfl,
    mi,va,de,au,tk,same eq, Bool.false_eq_true, ↓reduceIte,px,py,try_branch_ok,
    parsed,bne_self_eq_false]

def cloned (x : AI) : Prop :=
  ∃ back, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone x = .ok (x,back)
theorem infos_ok (eq : PoolPubkeyEqRow) {m v d a t : AI} (h : separate m v d a t)
    (cm : cloned m) (cv : cloned v) (cd : cloned d) (ca : cloned a) (ct : cloned t) :
    exact_withdrawal_transfer_account_infos_v1 (group m v d a t).to_slice =
      .ok (.Ok (group v m d a t), fun _ => ()) := by
  obtain ⟨_,hm⟩ := cm
  have i0 : (group m v d a t).to_slice.index_usize 0#usize = .ok m := rfl
  obtain ⟨_,hv⟩ := cv
  have i1 : (group m v d a t).to_slice.index_usize 1#usize = .ok v := rfl
  obtain ⟨_,hd⟩ := cd
  have i2 : (group m v d a t).to_slice.index_usize 2#usize = .ok d := rfl
  obtain ⟨_,ha⟩ := ca
  have i3 : (group m v d a t).to_slice.index_usize 3#usize = .ok a := rfl
  obtain ⟨_,ht⟩ := ct
  have i4 : (group m v d a t).to_slice.index_usize 4#usize = .ok t := rfl
  unfold exact_withdrawal_transfer_account_infos_v1
  simp only [five_ok eq h,bind_ok,Aeneas.Std.uncurry,i0,i1,i2,i3,i4,hm,hv,hd,ha,ht]
  <;> rfl

#print axioms delta
#print axioms infos_ok
end V2.Compose.Step3.Capture
