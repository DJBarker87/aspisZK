import AspisBlitzRustNV4Defs

/-! Part 2a (JOB nv4a): `require_readonly_buffer`, `require_readonly_account`, and
`require_verifier_checkpoint` on `nvOwnedAccount`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1 aspis_r1_cost_probe
attribute [local instance] Classical.propDecidable

theorem pubkey_ne_of_eq_true (a b : solana_pubkey.Pubkey)
    (heq : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = .ok true) :
    core.cmp.impls.PartialEqShared.ne solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a b =
      .ok false := by
  simp [core.cmp.impls.PartialEqShared.ne, solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, heq, bind_tc_eq]

theorem pubkey_ne_trait_of_eq_true (a b : solana_pubkey.Pubkey)
    (heq : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = .ok true) :
    core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a b =
      .ok false := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, heq, bind_tc_eq]

theorem nv_checkpoint_size :
    aspis_r1_cost_probe.verifier.checkpoint_size aspis_r1_cost_probe.transport.Variant.S2 =
      .ok 1768#usize := by
  have hveq : aspis_r1_cost_probe.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
      aspis_r1_cost_probe.transport.Variant.S2 aspis_r1_cost_probe.transport.Variant.S1 =
      .ok false := by
    simp [aspis_r1_cost_probe.transport.Variant.Insts.CoreCmpPartialEqVariant.eq,
      aspis_r1_cost_probe.transport.Variant.read_discriminant]
  have hs : aspis_r1_cost_probe.verifier.checkpoint_size aspis_r1_cost_probe.transport.Variant.S2
      ⦃ fun x => x = 1768#usize ⦄ := by
    unfold aspis_r1_cost_probe.verifier.checkpoint_size
      aspis_r1_cost_probe.transport.Variant.final_len
      aspis_r1_cost_probe.transport.Variant.folds
      aspis_r1_cost_probe.verifier.CHECKPOINT_FIXED
    simp only [hveq, bind_ok, Bool.false_eq_true, ↓reduceIte]
    step*
    have hi2 : i2.val = 744 := by omega
    subst_vars
    have hmul2 : (Usize.wrapping_mul 2#usize 2#usize).val = 4 := by
      rw [Usize.wrapping_mul_val_eq]
      rcases System.Platform.numBits_eq with hnb | hnb <;>
        simp [UScalar.size_def, UScalarTy.numBits, hnb]
    have hcast4 : (UScalar.cast UScalarTy.U32 (Usize.wrapping_mul 2#usize 2#usize)).val = 4 := by
      rw [UScalar.cast_val_eq, hmul2]; decide
    have hshr : (Usize.wrapping_shr 1024#usize
        (UScalar.cast UScalarTy.U32 (Usize.wrapping_mul 2#usize 2#usize))).val = 64 := by
      rw [Usize.wrapping_shr, UScalar.wrapping_shr, UScalar.val]
      simp only [BitVec.toNat_ushiftRight, hcast4, UScalar.val]
      rcases System.Platform.numBits_eq with hnb | hnb <;>
        simp [UScalarTy.numBits, hnb, BitVec.toNat_ofNat]
    have hi1 : (Usize.wrapping_mul 16#usize (Usize.wrapping_shr 1024#usize
        (UScalar.cast UScalarTy.U32 (Usize.wrapping_mul 2#usize 2#usize)))).val = 1024 := by
      rw [Usize.wrapping_mul_val_eq, hshr]
      rcases System.Platform.numBits_eq with hnb | hnb <;>
        simp [UScalar.size_def, UScalarTy.numBits, hnb]
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq, hi2, hi1]
    rcases System.Platform.numBits_eq with hnb | hnb <;>
      simp [UScalar.size_def, UScalarTy.numBits, hnb]
  obtain ⟨_, he, rfl⟩ := spec_res_nv hs
  exact he

theorem nv_require_readonly_buffer (k o : solana_pubkey.Pubkey)
    (len : Usize) (v : alloc.vec.Vec U8) :
    r1_pool_adapter.owned.require_readonly_buffer (nvOwnedAccount k o len v) = .ok (.Ok ()) := by
  unfold r1_pool_adapter.owned.require_readonly_buffer r1_pool_adapter.readonly_buffer_meta_ok
    nvOwnedAccount
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem nv_require_readonly_account (k o : solana_pubkey.Pubkey)
    (len : Usize) (v : alloc.vec.Vec U8)
    (heq : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq o o = .ok true) :
    r1_pool_adapter.owned.require_readonly_account (nvOwnedAccount k o len v) o = .ok (.Ok ()) := by
  have hne := pubkey_ne_of_eq_true o o heq
  unfold r1_pool_adapter.owned.require_readonly_account
    r1_pool_adapter.owned.OwnedAccount.impl.owner r1_pool_adapter.readonly_meta_ok nvOwnedAccount
  simp only [hne, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem nv_require_verifier_checkpoint (k o : solana_pubkey.Pubkey) (v : alloc.vec.Vec U8)
    (heq : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq o o = .ok true)
    (hclone : core.result.Result.Insts.CoreCloneClone.clone core.clone.CloneUsize
      solana_program_error.ProgramError.Insts.CoreCloneClone
      (core.result.Result.Ok 1768#usize) = .ok (core.result.Result.Ok 1768#usize)) :
    r1_pool_adapter.owned.require_verifier_checkpoint (nvOwnedAccount k o 1768#usize v) o false =
      .ok (.Ok ()) := by
  have hne := pubkey_ne_of_eq_true o o heq
  unfold r1_pool_adapter.owned.require_verifier_checkpoint
    r1_pool_adapter.owned.OwnedAccount.impl.owner r1_pool_adapter.owned.OwnedAccount.data_len
    nvOwnedAccount
  simp only [hne, hclone, nv_checkpoint_size,
    core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

#check @nv_require_readonly_buffer
#check @nv_require_readonly_account
#check @nv_require_verifier_checkpoint
#print axioms nv_require_readonly_buffer
#print axioms nv_require_readonly_account
#print axioms nv_require_verifier_checkpoint
end AspisBlitzRustNV
end
