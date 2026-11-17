import AspisPaymentFrontierNative
import AspisPoolPaymentInverse

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisX1 AspisRefine.Pool
open aspis_statement.pool_v1.pair_terminal

-- Apply the symbolic writer/image lemmas before reducing any seeded loop.
attribute [local irreducible]
  AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop
  AspisX1.aspis_statement.atomic_statement.encode_digest_canonical
  AspisRefine.Pool.digestEncoderBytes
  frontierImage

def afterstateHeader (a : PoolV1PairVerifiedAfterstateV1) : Array U8 688#usize :=
  Array.from ([65#u8,83#u8,74#u8,65#u8,1#u8,1#u8,1#u8,1#u8] ++
    (core.num.U64.to_le_bytes a.next_pair_index).val ++
    (digestEncoderBytes a.next_root).val ++ List.replicate 640 0#u8)
    (by
      have hi : (core.num.U64.to_le_bytes a.next_pair_index).val.length = 8 := by
        have := (core.num.U64.to_le_bytes a.next_pair_index).property; scalar_tac
      have hr : (digestEncoderBytes a.next_root).val.length = 32 := by
        have := (digestEncoderBytes a.next_root).property; scalar_tac
      simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,hi,hr]
      scalar_tac)

def afterstateWire (a : PoolV1PairVerifiedAfterstateV1) : Array U8 688#usize :=
  frontierImage a.next_frontier (afterstateHeader a)

attribute [local irreducible] afterstateHeader afterstateWire

/-- The successful afterstate encoder has passed its source validator. -/
theorem afterstate_encode_validated (a : PoolV1PairVerifiedAfterstateV1)
    (b : Array U8 688#usize)
    (h : encode_pool_v1_pair_verified_afterstate_v1 a = .ok (.Ok b)) :
    validate_verified_afterstate a = .ok (.Ok ()) := by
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
  have hr : (digestEncoderBytes a.next_root).val.length = 32 := by
    have := (digestEncoderBytes a.next_root).property; scalar_tac
  have hi : (core.num.U64.to_le_bytes a.next_pair_index).val.length = 8 := by
    have := (core.num.U64.to_le_bytes a.next_pair_index).property; scalar_tac
  have hf : a.next_frontier.val.length = 20 := by have := a.next_frontier.property; scalar_tac
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-abs-1794913180480575000-pre-wire" "checked\n"
  generalize hWire : afterstateWire = wireFn
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-abs-1794913180480575000-post-wire" "checked\n"
  unfold encode_pool_v1_pair_verified_afterstate_v1
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-abs-1794913180480575000-post-unfold" "checked\n"
  generalize hLoop : AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop = loopFn
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-abs-1794913180480575000-post-loop" "checked\n"
  have hImageSeed : frontierImage = frontierImage := rfl
  generalize hImage : frontierImage = imageFn at hImageSeed
  clear hImageSeed
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-abs-1794913180480575000-post-image" "checked\n"
  have hWireImage : wireFn a = imageFn a.next_frontier (afterstateHeader a) := by
    exact ((congrArg (fun f => f a) hWire.symm).trans
      (show afterstateWire a = frontierImage a.next_frontier (afterstateHeader a) from by
        unfold afterstateWire
        rfl)).trans
          (congrArg (fun f => f a.next_frontier (afterstateHeader a)) hImage)
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-abs-1794913180480575000-post-wire-image" "checked\n"
  have hLoopImage (nodes : Array (Array U32 8#usize) 20#usize) (bytes : Array U8 688#usize) :
      loopFn ⟨⟨Array.to_slice nodes,0⟩,0#usize⟩ bytes = .ok (imageFn nodes bytes) := by
    exact ((congrArg
      (fun f => f ⟨⟨Array.to_slice nodes,0⟩,0#usize⟩ bytes) hLoop.symm).trans
        (verifier_frontier_image_native nodes bytes)).trans
          (congrArg (fun f => (.ok (f nodes bytes) : Result (Array U8 688#usize))) hImage)
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-abs-1794913180480575000-post-loop-image" "checked\n"
  rw [hWireImage]
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-abs-1794913180480575000-post-wire-rewrite" "checked\n"
  rw [hv]
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-abs-1794913180480575000-post-validation" "checked\n"
  simp only [Aeneas.Std.bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-abs-1794913180480575000-post-branch" "checked\n"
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
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-abs-1794913180480575000-post-prefix" "checked\n"
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-prefix-target" (← Lean.Meta.ppExpr (← Lean.Elab.Tactic.getMainTarget)).pretty
  simp only [Array.to_slice] at hLoopImage
  refine Eq.trans (congrArg
    (fun q : Result (Array U8 688#usize) => Aeneas.Std.bind q (fun bytes : Array U8 688#usize =>
      (.ok (.Ok bytes) : Result (core.result.Result (Array U8 688#usize)
        PoolV1PairVerifierTransportErrorV1))))
    (hLoopImage a.next_frontier _)) ?_
  simp only [Aeneas.Std.bind_ok]
  apply congrArg (fun bytes : Array U8 688#usize =>
    (.ok (.Ok (imageFn a.next_frontier bytes)) :
      Result (core.result.Result (Array U8 688#usize) PoolV1PairVerifierTransportErrorV1)))
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-congr" "checked"
  apply Aeneas.Std.Array.ext
  run_tac do IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/acc/aswire-ext" "checked"
  simp only [afterstateHeader,Array.from_val,List.append_assoc]

#print axioms afterstate_encode_validated
#print axioms afterstate_encode_wire
end AspisRefine.Payment.Codecs
