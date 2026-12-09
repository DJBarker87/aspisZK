import AspisPaymentResultValidation

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisRefine.Pool AspisX2
open aspis_statement.pool_v1.pair_forest_terminal
attribute [local irreducible] afterstateWire digestEncoderBytes

/-- Fixed result size, with each bounded arithmetic operation justified separately. -/
theorem pool_result_bytes : POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES = .ok 792#usize := by
  unfold POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES
  rewrite [AspisRefine.Parser.usize_mul_result 3#usize 32#usize 96#usize (by decide)]
  simp only [Aeneas.Std.bind_ok]
  rewrite [AspisRefine.Parser.usize_add_result 8#usize 96#usize 104#usize (by decide)]
  simp only [Aeneas.Std.bind_ok,pool_afterstate_bytes]
  exact AspisRefine.Parser.usize_add_result 104#usize 688#usize 792#usize (by decide)

/-- The two finite transition tags emitted by the verifier encode their Pool counterparts. -/
theorem result_transition_tag
    (k : AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind) :
    transition_kind (match k with | .PrivateTransfer => 1#u8 | .Withdrawal => 2#u8) =
      .ok (.Ok (poolPoolV1TransitionKind k)) := by
  have h1 : UScalar.cast .U8 (U8.wrapping_add 1#u8 0#u8) = 1#u8 := by
    unfold UScalar.cast U8.wrapping_add
    decide
  have h2 : UScalar.cast .U8 (U8.wrapping_add 2#u8 0#u8) = 2#u8 := by
    unfold UScalar.cast U8.wrapping_add
    decide
  cases k <;> simp only [poolPoolV1TransitionKind,transition_kind,Aeneas.Std.lift,bind_ok,h1,h2] <;> simp

#print axioms result_transition_tag

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The full result envelope parser on the verifier's canonical 792-byte image. -/
theorem result_decode_wire
    (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (hv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.validate_result r = .ok (.Ok ()))
    (ha : AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate
      r.verified_afterstate = .ok (.Ok ())) :
    decode_pool_v1_pair_forest_terminal_result_v1
      (Array.to_slice (resultWire r (afterstateWire r.verified_afterstate))) =
      .ok (.Ok (poolPoolV1PairForestTerminalResultV1 r)) := by
  obtain ⟨hm,hl,hn⟩ := result_validation_bindings r hv
  have hc := lane_success_canonical r.nullifier r.output_lane hn
  have hd := digest_codec_roundtrip r.nullifier hc
  have had := afterstate_decode_wire r.verified_afterstate ha
  have hp := result_validation_transport r hv
  have hmaster : r.master_account.val.length = 32 := by have := r.master_account.property; scalar_tac
  have hlane : r.selected_lane_account.val.length = 32 := by have := r.selected_lane_account.property; scalar_tac
  have hnull : (digestEncoderBytes r.nullifier).val.length = 32 := by
    have := (digestEncoderBytes r.nullifier).property; scalar_tac
  have hast : (afterstateWire r.verified_afterstate).val.length = 688 := by
    have := (afterstateWire r.verified_afterstate).property; scalar_tac
  have h32 (h : 32 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 32 h = 32#usize := by
    apply UScalar.val_eq_imp
    rfl
  simp only [Array.to_slice] at had
  unfold decode_pool_v1_pair_forest_terminal_result_v1
  rewrite [pool_result_bytes]
  have ht := result_transition_tag r.transition_kind
  cases hk : r.transition_kind <;>
    simp only [hk,poolPoolV1TransitionKind] at ht <;>
    simp only [poolPoolV1PairForestTerminalResultV1,poolPoolV1TransitionKind,hk] at hp ⊢ <;>
    simp [resultWire,hk,bind_ok,Aeneas.Std.lift,hd,had,hp,
      core.array.TryFromArrayCopySlice.try_from,core.array.TryFromSharedArraySlice.try_from,
      core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.SliceIndexRangeFullSlice.index,
      Array.from_slice,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      UScalar.cast,Slice.drop,Slice.from_val,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      core.slice.index.SliceIndexRangeUsizeSlice.index,
      Array.to_slice,Slice.len,Slice.length,Slice.index_usize,List.slice,
      List.take_append,List.drop_append,List.take_take,List.append_assoc,
      hmaster,hlane,hnull,hast,
      core.cmp.impls.PartialEqShared.ne,
      core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,liftFun2,
      Slice.Insts.CoreCmpPartialEqSlice,core.slice.cmp.PartialEqSlice.eq,
      core.cmp.PartialEqU8,core.cmp.impls.PartialEqU8.eq,core.cmp.impls.PartialEqU8.ne,List.allM,
      POOL_V1_PAIR_FOREST_TERMINAL_RESULT_MAGIC,POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
      aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
      ht,h32,RESULT_MASTER_OFFSET,RESULT_SELECTED_LANE_OFFSET,
      RESULT_NULLIFIER_OFFSET,RESULT_AFTERSTATE_OFFSET]

/-- Every successful verifier encoding decodes to the total field translation in the Pool. -/
theorem result_codec_roundtrip
    (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (b : Array U8 792#usize)
    (he : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok b)) :
    decode_pool_v1_pair_forest_terminal_result_v1 (Array.to_slice b) =
      .ok (.Ok (poolPoolV1PairForestTerminalResultV1 r)) := by
  have hv := result_encode_validated r b he
  obtain ⟨a,ha,hb⟩ := result_encode_layout r b he
  have hva := afterstate_encode_validated r.verified_afterstate a ha
  have hw := afterstate_encode_wire r.verified_afterstate hva
  have heq := core.result.Result.Ok.inj (Result.ok_injective (ha.symm.trans hw))
  subst a
  subst b
  exact result_decode_wire r hv hva

/-- Named discharge of CODECS-RESULT on the successful encoder domain. -/
theorem result_codec_agreement : ResultCodecAgreement :=
  result_codec_roundtrip

#print axioms pool_result_bytes
#print axioms result_decode_wire
#print axioms result_codec_roundtrip
#print axioms result_codec_agreement
end AspisRefine.Payment.Codecs
