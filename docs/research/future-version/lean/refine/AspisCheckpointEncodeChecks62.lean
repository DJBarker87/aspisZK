import AspisPoolSourceSteps

import AspisCheckpointEncodeValidity61
import AspisWithdrawOwner60

/-! Necessary checks of successful emitted encoders. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix62
open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment.Codecs AspisRefine.BorrowFix18 AspisRefine.BorrowFix61 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts

theorem master_encode_valid62 (m : PoolV1PairForestMasterV1) (image : Array U8 384#usize)
    (h : encode_pool_v1_pair_forest_master_v1 m = .ok (.Ok image)) :
    validate_master m = .ok (.Ok ()) := by
  unfold encode_pool_v1_pair_forest_master_v1 at h
  obtain ⟨v,hv,h⟩ := bind_ok_inv _ _ _ h
  cases v with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, lift, bind_ok] at h
  | Ok u => cases u; exact hv

theorem checkpoint_encode_root_check62 (c : Checkpoint18) (image : Array U8 192#usize)
    (h : encode_pool_v1_pair_forest_checkpoint_v1 c = .ok (.Ok image)) :
    digest_is_canonical c.global_root = .ok true := by
  obtain ⟨hm,hd⟩ := checkpoint_encode_bindings61 c image h
  unfold encode_pool_v1_pair_forest_checkpoint_v1 at h
  simp only [nonzero_compare3 _ hm, nonzero_compare3 _ hd, bind_ok,
    Bool.false_eq_true, ite_false] at h
  obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | false => simp at h
  | true => exact hb

theorem master_encode_identity62 (m : PoolV1PairForestMasterV1) (image : Array U8 384#usize)
    (h : encode_pool_v1_pair_forest_master_v1 m = .ok (.Ok image)) :
    NonzeroBytes18 m.identity.pool ∧ NonzeroBytes18 m.identity.asset_mint ∧
    NonzeroBytes18 m.identity.token_program ∧ NonzeroBytes18 m.identity.deployment_domain := by
  have valid := master_encode_valid62 m image h
  have hp : NonzeroBytes18 m.identity.pool := by
    intro hz
    have eq0 : m.identity.pool = Array.repeat 32#usize (0#u8) := by
      apply Aeneas.Std.Array.ext
      simpa [Array.repeat] using hz
    unfold validate_master at valid
    simp only [eq0, byte_array_eq3, Array.repeat_val, decide_true, bind_ok, ite_true] at valid
    cases Result.ok_injective valid
  have hm : NonzeroBytes18 m.identity.asset_mint := by
    intro hz
    have eq0 : m.identity.asset_mint = Array.repeat 32#usize (0#u8) := by
      apply Aeneas.Std.Array.ext
      simpa [Array.repeat] using hz
    unfold validate_master at valid
    simp only [nonzero_compare3 _ hp, bind_ok, Bool.false_eq_true, ite_false,
      eq0, byte_array_eq3, Array.repeat_val, decide_true, ite_true] at valid
    cases Result.ok_injective valid
  have ht : NonzeroBytes18 m.identity.token_program := by
    intro hz
    have eq0 : m.identity.token_program = Array.repeat 32#usize (0#u8) := by
      apply Aeneas.Std.Array.ext
      simpa [Array.repeat] using hz
    unfold validate_master at valid
    simp only [nonzero_compare3 _ hp, nonzero_compare3 _ hm, bind_ok, Bool.false_eq_true, ite_false,
      eq0, byte_array_eq3, Array.repeat_val, decide_true, ite_true] at valid
    cases Result.ok_injective valid
  have hd : NonzeroBytes18 m.identity.deployment_domain := by
    intro hz
    have eq0 : m.identity.deployment_domain = Array.repeat 32#usize (0#u8) := by
      apply Aeneas.Std.Array.ext
      simpa [Array.repeat] using hz
    unfold validate_master at valid
    simp only [nonzero_compare3 _ hp, nonzero_compare3 _ hm, nonzero_compare3 _ ht,
      bind_ok, Bool.false_eq_true, ite_false, eq0, byte_array_eq3, Array.repeat_val,
      decide_true, ite_true] at valid
    cases Result.ok_injective valid
  exact ⟨hp,hm,ht,hd⟩

#print axioms master_encode_identity62
#print axioms master_encode_valid62
#print axioms checkpoint_encode_root_check62
end AspisRefine.BorrowFix62
end
