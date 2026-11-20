import AspisPoolHashSnapshotWrite4
import AspisPoolHashPlainValidation4

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP AspisRefine.Pool
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.Payment.Codecs
open aspis_statement.pool_v1.pair_tree_profile

@[step] theorem snapshot_binding4 : POOL_V1_PAIR_TREE_FORMAT_BINDING ⦃ fun _ => True ⦄ := by
  unfold POOL_V1_PAIR_TREE_FORMAT_BINDING POOL_V1_PAIR_TREE_DEPTH POOL_V1_PAIR_NOTE_DEPTH POOL_V1_PAIR_SECOND_SENTINEL_LANE
  step*
  all_goals (simp only [POOL_V1_PAIR_TREE_DEPTH]; scalar_tac)

@[step] theorem snapshot_write_spec4 (a : BorrowFix12.Frontier12) (bytes : Slice U8)
    (length : bytes.val.length = 800) :
    encode_pool_v1_pair_live_snapshot_v1_loop ⟨⟨Array.to_slice a,0⟩,0#usize⟩ bytes
      ⦃ fun out => out.val.length = 800 ⦄ := by
  obtain ⟨out,he,hl⟩ := snapshot_write_suffix4 a bytes length 0#usize (by scalar_tac)
  change encode_pool_v1_pair_live_snapshot_v1_loop (frontierIter a 0#usize) bytes ⦃ fun out => out.val.length = 800 ⦄
  rw [he]
  simpa only [spec_ok] using hl

@[step] theorem snapshot_encode4 (s : PoolV1PairLiveSnapshotV1) (output : Slice U8)
    (length : output.val.length = 800) (valid : validate_pool_v1_pair_live_snapshot_v1 s = .ok (.Ok ())) :
    encode_pool_v1_pair_live_snapshot_v1 s output
      ⦃ fun out => out.1 = .Ok () ∧ out.2.val.length = 800 ⦄ := by
  have len : Slice.len output = 800#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len,length]
  unfold encode_pool_v1_pair_live_snapshot_v1
  simp only [len,POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES,bne_self_eq_false,Bool.false_eq_true,ite_false,
    valid,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,lift,digest_encoder_returns,
    core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  step*
  all_goals simp_all only [Slice.length,Array.length_eq,Array.length_to_slice,
    Slice.setSlice!_val,Slice.set_val_eq,List.length_setSlice!,List.length_set]
  all_goals scalar_tac

#print axioms snapshot_binding4
#print axioms snapshot_write_spec4
#print axioms snapshot_encode4
end AspisRefine.PoolHash4
