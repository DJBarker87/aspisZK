import contracts.CoreArraySliceOps_sliceArrayEq
import AspisParserBytes
import AspisParserScalar

/-! Pinned emitted header and the unchanged summed-layout model. -/
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe
open verifier.candidate.one_tx

/-- Computed layout constant. This proof unfolds only the finite arithmetic
layout, not a parser, field recurrence, or proof-byte input. -/
theorem packed_off_nodes : compact.OFF_NODES = .ok 28359#usize := by
  simp [compact.OFF_NODES, compact.OPENING, compact.QUERIES,
    compact.OFF_OPENINGS, compact.FINAL_LEN, compact.OFF_FINAL,
    compact.OFF_ROUND1, compact.OFF_FOLDED_ROOT, compact.OFF_ROUND0,
    compact.OFF_INACTIVE, compact.OFF_Y1, compact.OFF_SEMANTIC,
    compact.COMPACT_Y1, compact.COMPACT_SEMANTIC, compact.SEMANTIC_COMPACT_VALUES,
    compact.LOGICAL_SEMANTIC, verifier.SEMANTIC_BYTES]
  rw [usize_add_result 480#usize 128#usize 608#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 608#usize 32#usize 640#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 640#usize 32#usize 672#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 672#usize 128#usize 800#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 800#usize 32#usize 832#usize (by decide)]
  simp only [bind_ok]
  rw [usize_mul_result 22#usize 832#usize 18304#usize (by decide)]
  simp only [bind_ok]
  rw [usize_mul_result 64#usize 32#usize 2048#usize (by decide)]
  simp only [bind_ok]
  rw [usize_mul_result 10#usize 28#usize 280#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 1#usize 280#usize 281#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 87#usize 29#usize 116#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 281#usize 116#usize 397#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 397#usize 29#usize 426#usize (by decide)]
  simp only [bind_ok]
  rw [usize_mul_result 16#usize 426#usize 6816#usize (by decide)]
  simp only [bind_ok]
  rw [usize_mul_result 29#usize 32#usize 928#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 12903#usize 928#usize 13831#usize (by decide)]
  simp only [bind_ok]
  rw [usize_sub_result 13831#usize 6816#usize 7015#usize (by decide) (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 16#usize 7015#usize 7031#usize (by decide)]
  simp only [bind_ok]
  rw [usize_mul_result 29#usize 16#usize 464#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 7031#usize 464#usize 7495#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 7495#usize 32#usize 7527#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 7527#usize 224#usize 7751#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 7751#usize 32#usize 7783#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 7783#usize 224#usize 8007#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 8007#usize 2048#usize 10055#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 10055#usize 18304#usize 28359#usize (by decide)]

private theorem slot_body_0 :
    format.slot_offset_loop.body 3#usize 28359#usize 0#usize =
      .ok (.cont (37831#usize, 1#usize)) := by
  unfold format.slot_offset_loop.body
  rw [if_pos (by decide)]
  rw [show Array.index_usize format.SLOT_NODES 0#usize = .ok 296#usize by unfold format.SLOT_NODES Array.index_usize; rfl]
  simp only [bind_ok, lift]
  rw [usize_wrapping_mul_eq 32#usize 296#usize 9472#usize (by decide),
    usize_wrapping_add_eq 28359#usize 9472#usize 37831#usize (by decide),
    usize_wrapping_add_eq 0#usize 1#usize 1#usize (by decide)]

private theorem slot_body_1 :
    format.slot_offset_loop.body 3#usize 37831#usize 1#usize =
      .ok (.cont (47303#usize, 2#usize)) := by
  unfold format.slot_offset_loop.body
  rw [if_pos (by decide)]
  rw [show Array.index_usize format.SLOT_NODES 1#usize = .ok 296#usize by unfold format.SLOT_NODES Array.index_usize; rfl]
  simp only [bind_ok, lift]
  rw [usize_wrapping_mul_eq 32#usize 296#usize 9472#usize (by decide),
    usize_wrapping_add_eq 37831#usize 9472#usize 47303#usize (by decide),
    usize_wrapping_add_eq 1#usize 1#usize 2#usize (by decide)]

private theorem slot_body_2 :
    format.slot_offset_loop.body 3#usize 47303#usize 2#usize =
      .ok (.cont (55431#usize, 3#usize)) := by
  unfold format.slot_offset_loop.body
  rw [if_pos (by decide)]
  rw [show Array.index_usize format.SLOT_NODES 2#usize = .ok 254#usize by unfold format.SLOT_NODES Array.index_usize; rfl]
  simp only [bind_ok, lift]
  rw [usize_wrapping_mul_eq 32#usize 254#usize 8128#usize (by decide),
    usize_wrapping_add_eq 47303#usize 8128#usize 55431#usize (by decide),
    usize_wrapping_add_eq 2#usize 1#usize 3#usize (by decide)]

private theorem slot_body_3 :
    format.slot_offset_loop.body 3#usize 55431#usize 3#usize = .ok (.done 55431#usize) := by
  unfold format.slot_offset_loop.body
  rw [if_neg (by decide)]

/-- Three layout iterations, with every wrapping operation proved equal to
ordinary arithmetic below the platform's conservative bound. -/
theorem packed_slot_offset : format.slot_offset 3#usize = .ok 55431#usize := by
  unfold format.slot_offset
  rw [format.OFF_NODES, packed_off_nodes]
  simp only [bind_ok]
  unfold format.slot_offset_loop
  rw [loop.eq_1]
  simp only [slot_body_0, bind_ok]
  rw [loop.eq_1]
  simp only [slot_body_1, bind_ok]
  rw [loop.eq_1]
  simp only [slot_body_2, bind_ok]
  rw [loop.eq_1]
  simp only [slot_body_3, bind_ok]

theorem packed_proof_bytes : format.PROOF_BYTES = .ok 55815#usize := by
  rw [format.PROOF_BYTES, format.OFF_CERTIFICATE, packed_slot_offset]
  simp [CERTIFICATE_BYTES]
  rw [usize_mul_result 6#usize 2#usize 12#usize (by decide)]
  simp only [bind_ok]
  rw [usize_mul_result 12#usize 32#usize 384#usize (by decide)]
  simp only [bind_ok]
  exact usize_add_result _ _ _ (by decide)

private theorem slice_ne_u8 (s t : Slice U8) :
    core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s t =
      .ok (decide (s.val ≠ t.val)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s t (by intro x y; simp)
  have hn := core.cmp.PartialEq.ne.trait_default.spec
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s t hs
  cases he : core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s t with
  | ret b =>
    simp only [he] at hn
    congr 1
    have hneq : (s ≠ t) ↔ (s.val ≠ t.val) :=
      not_congr ⟨fun e => by rw [e], fun e => by apply Slice.ext; exact e⟩
    cases b <;> simp_all
  | vis e k => simp [he] at hn
  | div => simp [he] at hn

private theorem slice_ne_u8_default (s t : Slice U8) :
    core.cmp.PartialEq.ne.default (core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8) s t =
      .ok (decide (s.val ≠ t.val)) :=
  slice_ne_u8 s t

/-- Exact total result, for every byte input. No input-length or platform-width
hypothesis is imposed. -/
theorem parse_packed_shape_result
    (proof : Slice U8) :
    parse_packed_shape proof =
      if AspisOneTx.acceptsSummed (modelBytes proof) then .ok (.Ok ())
      else .ok (.Err verifier.Error.Parse) := by
  unfold parse_packed_shape
  rw [packed_proof_bytes]
  simp only [bind_ok]
  by_cases hl : proof.length = 55815
  · have hl' : Slice.len proof = 55815#usize := by
      apply UScalar.val_eq_imp
      simpa using hl
    have hlen : proof.val.length = 55815 := hl
    have hb : 8 < proof.val.length := by omega
    have hm :
        proof.val.take 8 = format.MAGIC.val ↔
        (modelBytes proof).take 8 = AspisOneTx.summedMagic := by
      rw [modelBytes, ← List.map_take]
      have he : AspisOneTx.summedMagic = format.MAGIC.val.map modelByte := by
        simp [AspisOneTx.summedMagic, format.MAGIC, modelByte]
      rw [he, map_modelByte_eq]
    have hz :
        (proof.val.drop 9).take 7 = List.replicate 7 0#u8 ↔
        ((modelBytes proof).drop 9).take 7 = List.replicate 7 (0 : Fin 256) := by
      simp only [modelBytes, ← List.map_drop, ← List.map_take]
      have he : List.replicate 7 (0 : Fin 256) =
          (List.replicate 7 0#u8).map modelByte := by rfl
      rw [he, map_modelByte_eq]
    have ht : proof.val[8]? = some 2#u8 ↔
        (modelBytes proof)[8]? = some (2 : Fin 256) := by
      simp only [modelBytes, List.getElem?_map]
      cases h : proof.val[8]? with
      | none => simp
      | some x =>
        simp only [Option.map_some, Option.some.injEq]
        exact ⟨congrArg modelByte, fun h => modelByte_injective (show modelByte x = modelByte 2#u8 from h)⟩
    simp [hl', slice_ne_u8, slice_ne_u8_default,
      core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index,
      core.slice.index.SliceIndexRangeUsizeSlice.index,
      core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.SliceIndexRangeFullSlice.index,
      Array.to_slice, Array.repeat, lift,
      hl, Slice.index_usize, hb, transport.Variant.tag,
      AspisOneTx.acceptsSummed, hm, hz, ht, modelBytes]
    have hz' : List.slice 9 16 proof.val = [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] ↔
        List.take 7 (List.drop 9 (List.map modelByte proof.val)) = [0,0,0,0,0,0,0] := by
      simpa [List.slice, modelBytes] using hz
    have ht' : (proof.val[8]).val = 2 ↔ modelByte proof.val[8] = 2 := by
      change (proof.val[8]).val = 2 ↔ (⟨(proof.val[8]).val, _⟩ : Fin 256) = 2
      simp only [Fin.ext_iff]
      norm_num
    simp only [hz', ht']
    split_ifs <;> simp_all
  · have hl' : Slice.len proof ≠ 55815#usize := by
      intro h
      apply hl
      have hh := congrArg UScalar.val h
      simpa using hh
    simp [hl', AspisOneTx.acceptsSummed, modelBytes, hl]

theorem parse_packed_shape_iff
    (proof : Slice U8) :
    parse_packed_shape proof = .ok (.Ok ()) ↔
      AspisOneTx.acceptsSummed (modelBytes proof) = true := by
  rw [parse_packed_shape_result]
  cases AspisOneTx.acceptsSummed (modelBytes proof) <;> simp

theorem parse_packed_shape_reject_iff
    (proof : Slice U8) :
    parse_packed_shape proof = .ok (.Err verifier.Error.Parse) ↔
      AspisOneTx.acceptsSummed (modelBytes proof) = false := by
  rw [parse_packed_shape_result]
  cases AspisOneTx.acceptsSummed (modelBytes proof) <;> simp

#print axioms packed_off_nodes
#print axioms packed_slot_offset
#print axioms packed_proof_bytes
#print axioms parse_packed_shape_result
#print axioms parse_packed_shape_iff
#print axioms parse_packed_shape_reject_iff
#print axioms slot_body_0
#print axioms slot_body_1
#print axioms slot_body_2
#print axioms slot_body_3
end AspisRefine.Parser
