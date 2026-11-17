import AspisPaymentFrontierNative
import AspisPoolPaymentInverse

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisX1 AspisRefine.Pool
open aspis_statement.pool_v1.pair_terminal

def afterstateHeader (a : PoolV1PairVerifiedAfterstateV1) : Array U8 688#usize :=
  Array.from ([65#u8,83#u8,74#u8,65#u8,1#u8,1#u8,1#u8,1#u8] ++
    (core.num.U64.to_le_bytes a.next_pair_index).val ++
    (digestEncoderBytes a.next_root).val ++ List.replicate 640 0#u8)
    (by
      run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-1794911318368127000-header-enter" "checked\n"
      have hi : (core.num.U64.to_le_bytes a.next_pair_index).val.length = 8 := by
        have := (core.num.U64.to_le_bytes a.next_pair_index).property; scalar_tac
      have hr : (digestEncoderBytes a.next_root).val.length = 32 := by
        have := (digestEncoderBytes a.next_root).property; scalar_tac
      simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,hi,hr]
      scalar_tac)

def afterstateWire (a : PoolV1PairVerifiedAfterstateV1) : Array U8 688#usize :=
  frontierImage a.next_frontier (afterstateHeader a)

/-- The successful afterstate encoder has passed its source validator. -/
theorem afterstate_encode_validated (a : PoolV1PairVerifiedAfterstateV1)
    (b : Array U8 688#usize)
    (h : encode_pool_v1_pair_verified_afterstate_v1 a = .ok (.Ok b)) :
    validate_verified_afterstate a = .ok (.Ok ()) := by
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-1794911318368127000-validated-enter" "checked\n"
  unfold encode_pool_v1_pair_verified_afterstate_v1 at h
  obtain ⟨v,hv,h⟩ := bind_ok_inv _ _ _ h
  cases v with
  | Ok u => cases u; exact hv
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
/-- Exact afterstate byte image with all twenty digests kept symbolic. -/
theorem afterstate_encode_wire (a : PoolV1PairVerifiedAfterstateV1)
    (hv : validate_verified_afterstate a = .ok (.Ok ())) :
    encode_pool_v1_pair_verified_afterstate_v1 a = .ok (.Ok (afterstateWire a)) := by
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-1794911318368127000-main-enter" "checked\n"
  have hr : (digestEncoderBytes a.next_root).val.length = 32 := by
    have := (digestEncoderBytes a.next_root).property; scalar_tac
  have hi : (core.num.U64.to_le_bytes a.next_pair_index).val.length = 8 := by
    have := (core.num.U64.to_le_bytes a.next_pair_index).property; scalar_tac
  have hf : a.next_frontier.val.length = 20 := by have := a.next_frontier.property; scalar_tac
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-1794911318368127000-main-prefix-enter" "checked\n"
  conv_lhs =>
    unfold encode_pool_v1_pair_verified_afterstate_v1
    rw [hv]
    simp only [Aeneas.Std.bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    simp [Aeneas.Std.bind_ok,Aeneas.Std.uncurry,Aeneas.Std.lift,
      verifier_digest_image,
      core.array.Array.index_mut,core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
      core.slice.Slice.copy_from_slice,Array.to_slice,Array.from_slice,
      Array.update,Array.repeat,Array.make,Slice.len,Slice.length,
      Slice.drop,List.slice,List.setSlice!,List.take_append,List.drop_append,
      List.take_take,List.append_assoc,hr,hi,hf,
      POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC,POOL_V1_PAIR_VERIFIER_TRANSPORT_VERSION,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_STORAGE_FORMAT_VERSION,
      aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
      core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,
      List.take_of_length_le]
    arg 1
    rw [verifier_frontier_image_native a.next_frontier]
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-1794911318368127000-main-prefix-exit" "checked\n"
  conv_lhs =>
    simp only [Aeneas.Std.bind_tc_eq,Aeneas.Std.bind_ok]
  conv_rhs => unfold afterstateWire
  all_goals
    apply congrArg (fun bytes : Array U8 688#usize =>
      (.ok (.Ok (frontierImage a.next_frontier bytes)) :
        Result (core.result.Result (Array U8 688#usize) PoolV1PairVerifierTransportErrorV1)))
    apply Aeneas.Std.Array.ext
    simp only [afterstateHeader,Array.from_val,List.append_assoc]

#print axioms afterstate_encode_validated
#print axioms afterstate_encode_wire
end AspisRefine.Payment.Codecs
