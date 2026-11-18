import AspisStateRawMarkerWire8

noncomputable section
namespace AspisRefine.State.RawMarker8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open aspis_statement.pool_v1.nullifier_marker
open aspis_statement.pool_v1.historical_anchor

theorem decode_wire8 (ne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (p : PoolV1NullifierMarkerV1)
    (hv : validate_pool_v1_nullifier_marker p = .ok (.Ok ())) :
    decode_pool_v1_nullifier_marker (Array.to_slice (wire8 p)) = .ok (.Ok p) := by
  unfold AspisContracts.CoreArraySliceOps.poolSliceArrayNe at ne
  obtain ⟨hnc,hac⟩ := validated_digests8 p hv
  have hn := digest_codec_roundtrip p.nullifier hnc
  have ha := digest_codec_roundtrip p.retained_anchor_root hac
  have hpool : p.pool.val.length = 32 := by have := p.pool.property; scalar_tac
  have hdep : p.deployment_domain.val.length = 32 := by have := p.deployment_domain.property; scalar_tac
  have hp : p.verifier_profile.val.length = 32 := by have := p.verifier_profile.property; scalar_tac
  have hr : p.verifier_release.val.length = 32 := by have := p.verifier_release.property; scalar_tac
  have hnl : (digestEncoderBytes p.nullifier).val.length = 32 := by simp
  have hal : (digestEncoderBytes p.retained_anchor_root).val.length = 32 := by simp
  have hs : (core.num.U64.to_le_bytes p.retained_anchor_sequence).val.length = 8 := by simp [core.num.U64.to_le_bytes]
  have h208 (h : 208 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 208 h = 208#usize := by
    apply UScalar.val_eq_imp; rfl
  have h32 (h : 32 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 32 h = 32#usize := by
    apply UScalar.val_eq_imp; rfl
  cases hk : p.transition_kind <;>
    simp [-List.reduceReplicate,decode_pool_v1_nullifier_marker,wire8,tag8,hk,hv,ne,hn,ha,h208,h32,
      Slice.index_usize,core.result.Result.unwrap,u64_bytes_roundtrip,core.array.TryFromSharedArraySlice.try_from,core.array.TryFromArrayCopySlice.try_from,
      aspis_statement.atomic_statement.unwrap_fixed_slice,core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch,core.cmp.PartialEq.ne.default,liftFun2,
      core.cmp.impls.PartialEqU8.eq,core.cmp.impls.PartialEqU8.ne,
      core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      Array.to_slice,Slice.len,Slice.length,Slice.drop,Array.index_usize,
      List.slice,List.take_append,List.drop_append,List.take_take,List.append_assoc,
      hpool,hdep,hp,hr,hnl,hal,hs,
      POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,POOL_V1_NULLIFIER_MARKER_MAGIC,POOL_V1_NULLIFIER_MARKER_VERSION,
      aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
      MARKER_POOL_OFFSET,MARKER_DEPLOYMENT_DOMAIN_OFFSET,MARKER_NULLIFIER_OFFSET,
      MARKER_ANCHOR_SEQUENCE_OFFSET,MARKER_ANCHOR_ROOT_OFFSET,MARKER_PROFILE_OFFSET,MARKER_RELEASE_OFFSET,
      bind_ok,Aeneas.Std.lift]
  all_goals
    split <;> simp_all [UScalar.ofNatCore,core.result.Result.Insts.CoreOpsTry.branch]
  all_goals simp only [← hk,hv,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]

theorem wire_nonzero8 (p : PoolV1NullifierMarkerV1) :
    history.page_bytes_are_zero (Array.to_slice (wire8 p)) = .ok false := by
  simp [-List.reduceReplicate,history.page_bytes_are_zero,wire8,Array.to_slice,Slice.len,Slice.length,
    core.slice.Slice.is_empty,Slice.index_usize]

theorem marker_codec8 (ne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (p : PoolV1NullifierMarkerV1) (image : Array U8 208#usize)
    (encoded : encode_pool_v1_nullifier_marker p = .ok (.Ok image)) :
    decode_pool_v1_nullifier_marker (Array.to_slice image) = .ok (.Ok p) ∧
    history.page_bytes_are_zero (Array.to_slice image) = .ok false := by
  have hv := encode_validated8 p image encoded
  have he := encode_wire8 p hv
  have same := core.result.Result.Ok.inj (Result.ok_injective (encoded.symm.trans he))
  rw [same]
  exact ⟨decode_wire8 ne p hv,wire_nonzero8 p⟩

#print axioms decode_wire8
#print axioms wire_nonzero8
#print axioms marker_codec8
end AspisRefine.State.RawMarker8
end
