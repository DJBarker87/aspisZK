import AspisCombinedOrder30
import AspisPoolPaymentInverse
import AspisStateMarkerPost
import contracts.CoreArraySliceOps_poolSliceArrayNe

/-! Symbolic fixed-block marker codec. The 208-byte image is kept as eight
small blocks; no concrete digest, recurrence or large numeral is reduced. -/
noncomputable section
namespace AspisRefine.State.RawMarker8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open aspis_statement.pool_v1.nullifier_marker
open aspis_statement.pool_v1.historical_anchor

def tag8 (kind : PoolV1TransitionKind) : U8 :=
  match kind with | .PrivateTransfer => 1#u8 | .Withdrawal => 2#u8

def wire8 (p : PoolV1NullifierMarkerV1) : Array U8 208#usize :=
  Array.from ([65#u8,83#u8,78#u8,77#u8,1#u8,tag8 p.transition_kind,1#u8,0#u8] ++
    p.pool.val ++ p.deployment_domain.val ++ (digestEncoderBytes p.nullifier).val ++
    (core.num.U64.to_le_bytes p.retained_anchor_sequence).val ++
    (digestEncoderBytes p.retained_anchor_root).val ++ p.verifier_profile.val ++ p.verifier_release.val)
    (by have := p.pool.property; have := p.deployment_domain.property
        have := p.verifier_profile.property; have := p.verifier_release.property
        have := (digestEncoderBytes p.nullifier).property
        have := (digestEncoderBytes p.retained_anchor_root).property
        simp_all [core.num.U64.to_le_bytes])

theorem encode_validated8 (p : PoolV1NullifierMarkerV1) (b : Array U8 208#usize)
    (h : encode_pool_v1_nullifier_marker p = .ok (.Ok b)) :
    validate_pool_v1_nullifier_marker p = .ok (.Ok ()) := by
  unfold encode_pool_v1_nullifier_marker at h
  obtain ⟨r,hv,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Ok u => cases u; exact hv
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

theorem validated_digests8 (p : PoolV1NullifierMarkerV1)
    (h : validate_pool_v1_nullifier_marker p = .ok (.Ok ())) :
    aspis_statement.pool_v1.payment_relation.digest_is_canonical p.nullifier = .ok true ∧
    aspis_statement.pool_v1.payment_relation.digest_is_canonical p.retained_anchor_root = .ok true := by
  unfold validate_pool_v1_nullifier_marker at h
  obtain ⟨b0,h0,h⟩ := bind_ok_inv _ _ _ h
  cases b0 <;> simp at h
  obtain ⟨b1,h1,h⟩ := bind_ok_inv _ _ _ h
  cases b1 <;> simp at h
  obtain ⟨b2,h2,h⟩ := bind_ok_inv _ _ _ h
  cases b2 <;> simp at h
  obtain ⟨b3,h3,h⟩ := bind_ok_inv _ _ _ h
  cases b3 <;> simp at h
  obtain ⟨cap,hcap,h⟩ := bind_ok_inv _ _ _ h
  split at h
  · simp at h
  · obtain ⟨b4,h4,h⟩ := bind_ok_inv _ _ _ h
    cases b4 <;> simp at h
    obtain ⟨b5,h5,h⟩ := bind_ok_inv _ _ _ h
    cases b5 <;> simp at h
    exact ⟨h4,h5⟩

theorem encode_wire8 (p : PoolV1NullifierMarkerV1)
    (hv : validate_pool_v1_nullifier_marker p = .ok (.Ok ())) :
    encode_pool_v1_nullifier_marker p = .ok (.Ok (wire8 p)) := by
  have hpool : p.pool.val.length = 32 := by have := p.pool.property; scalar_tac
  have hdep : p.deployment_domain.val.length = 32 := by have := p.deployment_domain.property; scalar_tac
  have hp : p.verifier_profile.val.length = 32 := by have := p.verifier_profile.property; scalar_tac
  have hr : p.verifier_release.val.length = 32 := by have := p.verifier_release.property; scalar_tac
  have hn : (digestEncoderBytes p.nullifier).val.length = 32 := by simp
  have ha : (digestEncoderBytes p.retained_anchor_root).val.length = 32 := by simp
  have hs : (core.num.U64.to_le_bytes p.retained_anchor_sequence).val.length = 8 := by simp [core.num.U64.to_le_bytes]
  cases hk : p.transition_kind <;>
    simp [-List.reduceReplicate,encode_pool_v1_nullifier_marker,hv,wire8,tag8,hk,
      digest_encoder_returns,aspis_core.field.M31.to_le_bytes,array_take_length,
      core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Aeneas.Std.lift,
      core.array.Array.index_mut,core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
      core.slice.Slice.copy_from_slice,Array.to_slice,Array.from_slice,
      Array.update,Array.repeat,Slice.len,Slice.length,Slice.drop,
      List.slice,List.setSlice!,List.take_append,List.drop_append,List.take_take,List.append_assoc,
      hpool,hdep,hp,hr,hn,ha,hs,POOL_V1_NULLIFIER_MARKER_MAGIC,POOL_V1_NULLIFIER_MARKER_VERSION,
      aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
      MARKER_POOL_OFFSET,MARKER_DEPLOYMENT_DOMAIN_OFFSET,MARKER_NULLIFIER_OFFSET,
      MARKER_ANCHOR_SEQUENCE_OFFSET,MARKER_ANCHOR_ROOT_OFFSET,MARKER_PROFILE_OFFSET,MARKER_RELEASE_OFFSET,
      PoolV1TransitionKind.read_discriminant,read_discriminant,UScalar.cast,UScalar.tryMk,UScalar.tryMkOpt,Result.ofOption]
    <;> simp only [List.take_of_length_le (by omega : p.pool.val.length ≤ 32),
      List.take_of_length_le (by omega : p.deployment_domain.val.length ≤ 32),
      List.take_of_length_le (by omega : (digestEncoderBytes p.nullifier).val.length ≤ 32),
      List.take_of_length_le (by omega : (core.num.U64.to_le_bytes p.retained_anchor_sequence).val.length ≤ 8),
      List.take_of_length_le (by omega : (digestEncoderBytes p.retained_anchor_root).val.length ≤ 32),
      List.take_of_length_le (by omega : p.verifier_profile.val.length ≤ 32),
      List.take_of_length_le (by omega : p.verifier_release.val.length ≤ 32)] <;> rfl

#print axioms encode_validated8
#print axioms validated_digests8
#print axioms encode_wire8
end AspisRefine.State.RawMarker8
end
