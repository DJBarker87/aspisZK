import AspisPaymentFrontierReadback
import AspisPaymentTreeDigest

set_option autoImplicit false
set_option pp.fullNames true
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisRefine.Pool AspisX2
open aspis_statement.pool_v1.pair_terminal

attribute [local irreducible] frontierImage frontierAt digestEncoderBytes

/-- The native bounded range read selects precisely one symbolic digest block. -/
theorem frontier_block_read (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i : Usize) (hi : i.val < 20) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice (frontierImage a bytes))
      {start := Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i),
       «end» := Usize.wrapping_add
         (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)) 32#usize} =
      .ok (Array.to_slice (digestEncoderBytes (frontierAt a ⟨i.val,hi⟩))) := by
  obtain ⟨hm,ha,he,hn⟩ := frontier_indices i hi
  have hb : (frontierImage a bytes).val.length = 688 := by
    have := (frontierImage a bytes).property; scalar_tac
  have hend : 80+32*i.val ≤ 688 := by omega
  have hguard :
      Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i) ≤
        Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)) 32#usize ∧
      (Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)) 32#usize).val ≤ 688 := by
    simp only [UScalar.le_equiv,ha,he]
    omega
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,Array.to_slice,Slice.length,
    Slice.from_val,hb,hend,hguard,UScalar.le_equiv,ha,he,and_true,true_and,ite_true]
  apply congrArg Result.ok
  apply Slice.ext
  simpa only [Slice.from_val] using frontier_image_block a bytes ⟨i.val,hi⟩

/-- Copying an already exact thirty-two-byte array preserves that array. -/
theorem afterstate_exact32 (b : Array U8 32#usize) :
    exact 32#usize (Array.to_slice b) = .ok (.Ok b) := by
  have hb : b.val.length = 32 := by have := b.property; scalar_tac
  simp [exact,core.array.TryFromSharedArraySlice.try_from,
    core.array.TryFromArrayCopySlice.try_from,Array.to_slice,hb]

/-- One successful decoder iteration, using the symbolic block and digest inverse. -/
theorem frontier_decode_step (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (state : Array (Array U32 8#usize) 20#usize)
    (i : Usize) (hi : i.val < 20)
    (hc : aspis_statement.pool_v1.payment_relation.digest_is_canonical
      (frontierAt a ⟨i.val,hi⟩) = .ok true) :
    decode_afterstate_frontier_v1_loop.body (Array.to_slice (frontierImage a bytes)) state i =
      .ok (.cont (Aeneas.Std.Array.set state i (frontierAt a ⟨i.val,hi⟩),Usize.wrapping_add i 1#usize)) := by
  have hlt : i < aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH := by
    simpa only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH,
      UScalar.lt_equiv,UScalar.ofNatCore_val_eq] using hi
  have hlen : state.val.length = 20 := by have := state.property; scalar_tac
  have hu : Array.update state i (frontierAt a ⟨i.val,hi⟩) =
      .ok (Aeneas.Std.Array.set state i (frontierAt a ⟨i.val,hi⟩)) := by
    simp [Array.update,hlen,hi]
    rfl
  simp only [decode_afterstate_frontier_v1_loop.body,hlt,ite_true,Aeneas.Std.lift,
    Aeneas.Std.bind_ok,frontier_block_read a bytes i hi,afterstate_exact32,
    core.result.Result.Insts.CoreOpsTry.branch,digest_codec_roundtrip _ hc,
    core.result.Result.map_err,hu]

#print axioms frontier_block_read
#print axioms afterstate_exact32
#print axioms frontier_decode_step
end AspisRefine.Payment.Codecs
