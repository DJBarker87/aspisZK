import AspisParserRecordAt

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft

/-- Fixed-width little-endian header arithmetic; symbolic in all four bytes. -/
theorem header_word_val (b0 b1 b2 b3 : U8) :
    (core.num.U32.from_le_bytes (Array.make 4#usize [b0,b1,b2,b3])).val =
      b0.val+256*b1.val+65536*b2.val+16777216*b3.val := by
  rw [AspisRefine.codec_u32_from_le_bytes]
  rfl

/-- U32-to-usize is lossless on every supported platform. -/
theorem header_cast_val (x : U32) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx := U32.le_max x
  change x.val ≤ 4294967295 at hx
  cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega

/-- The four-byte length field agrees exactly with the unchanged model's
little-endian header. No enumeration of possible input bytes. -/
theorem header_length_iff (b0 b1 b2 b3 : U8) (n : Nat) (hn : n < 65536) :
    b0.val+256*b1.val+65536*b2.val+16777216*b3.val = n ↔
      [modelByte b0,modelByte b1,modelByte b2,modelByte b3] = le32 n := by
  have h0 := U8.le_max b0
  have h1 := U8.le_max b1
  have h2 := U8.le_max b2
  have h3 := U8.le_max b3
  change b0.val ≤ 255 at h0
  change b1.val ≤ 255 at h1
  change b2.val ≤ 255 at h2
  change b3.val ≤ 255 at h3
  simp only [le32,List.range_succ,List.range_zero,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.cons.injEq,Fin.ext_iff,modelByte]
  norm_num
  omega

/-- Successful Rust `?` cannot conceal a wire error or an outer effect. -/
theorem validate_payload_accepts (row : U8) (payload : Slice U8) :
    (do let r ← r1_wire.validate_record_fields row payload
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => (.ok (.Ok payload) : Result (core.result.Result (Slice U8) r1_wire.Error))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Slice U8) (core.convert.FromSame r1_wire.Error) residual) = .ok (.Ok payload) ↔
      r1_wire.validate_record_fields row payload = .ok (.Ok ()) := by
  cases h : r1_wire.validate_record_fields row payload with
  | vis e k => simp
  | div => simp
  | ret r =>
    cases r with
    | Ok u => cases u; simp [core.result.Result.Insts.CoreOpsTry.branch]
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]

/-- Complete five-byte framing acceptance on an exact-width record, with
field validation exposed only for rows fourteen and above. -/
theorem parse_record_five_accepts (row t b0 b1 b2 b3 : U8)
    (tail : List U8) (hrow : row.val < 27)
    (hlen : tail.length = (rowShape row.val).2)
    (hb : (t::b0::b1::b2::b3::tail).length ≤ Usize.max) :
    let record := Slice.from (t::b0::b1::b2::b3::tail) hb
    let payload := byteSlice record 5 (rowShape row.val).2
    r1_wire.parse_record row record = .ok (.Ok payload) ↔
      (modelBytes record).take 5 =
        (⟨(rowShape row.val).1%256,Nat.mod_lt _ (by decide)⟩ :: le32 (rowShape row.val).2) ∧
      (14 ≤ row.val → r1_wire.validate_record_fields row payload = .ok (.Ok ())) := by
  dsimp only
  obtain ⟨tag,size,hshape,htag,hsize⟩ := row_shape_model row hrow
  have hsz : (rowShape row.val).2 < 4000 := by
    unfold rowShape
    split_ifs <;> norm_num
  have hadd : (Usize.wrapping_add 5#usize size).val = 5+size.val :=
    usize_wrapping_add_val_small _ _ (by simp; omega)
  have ht : (modelByte t = ⟨(rowShape row.val).1%256,Nat.mod_lt _ (by decide)⟩) ↔ t = tag := by
    have htagb := U8.le_max tag
    change tag.val ≤ 255 at htagb
    simp only [Fin.ext_iff, modelByte]
    rw [← htag,Nat.mod_eq_of_lt (by omega)]
    exact ⟨UScalar.val_eq_imp _ _,congrArg UScalar.val⟩
  have hn : UScalar.cast .Usize (core.num.U32.from_le_bytes
      (Array.make 4#usize [b0,b1,b2,b3])) = size ↔
      [modelByte b0,modelByte b1,modelByte b2,modelByte b3] = le32 (rowShape row.val).2 := by
    have heq : ∀ a b : Usize, a = b ↔ a.val = b.val := by
      intro a b; exact ⟨congrArg UScalar.val,UScalar.val_eq_imp _ _⟩
    rw [heq,header_cast_val,header_word_val,hsize]
    exact header_length_iff _ _ _ _ _ (by omega)
  have hp : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (Slice.from (t::b0::b1::b2::b3::tail) hb) {start := 5#usize} =
        .ok (byteSlice (Slice.from (t::b0::b1::b2::b3::tail) hb) 5 (rowShape row.val).2) := by
    simp [core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, UScalar.le_equiv]
    apply Slice.ext
    simp [byteSlice,hlen]
  simp only [modelBytes,Slice.from_val,List.map_cons,List.take_succ_cons,List.take_zero,
    List.cons.injEq,ht]
  simp only [r1_wire.parse_record,hshape,bind_ok,lift]
  have hne : Slice.len (Slice.from (t::b0::b1::b2::b3::tail) hb) =
      Usize.wrapping_add 5#usize size := by
    apply UScalar.val_eq_imp
    simp [hadd,hlen,hsize]
    omega
  simp [hne,Slice.index_usize,Slice.from_val,List.length_cons,
    show (0#usize).val = 0 by rfl,show (1#usize).val = 1 by rfl,
    show (2#usize).val = 2 by rfl,show (3#usize).val = 3 by rfl,show (4#usize).val = 4 by rfl]
  simp only [core.slice.index.Slice.index] at hp
  by_cases htv : t.val = tag.val
  · have htagEq : t = tag := UScalar.val_eq_imp _ _ htv
    subst t
    simp only [↓reduceIte,true_and]
    by_cases hwv : (core.num.U32.from_le_bytes
        (Array.make 4#usize [b0,b1,b2,b3])).val = size.val
    · have hnEq : UScalar.cast .Usize (core.num.U32.from_le_bytes
          (Array.make 4#usize [b0,b1,b2,b3])) = size := by
        apply UScalar.val_eq_imp
        rw [header_cast_val,hwv]
      simp only [hwv,↓reduceIte,hp,bind_ok,hn.mp hnEq,true_and]
      by_cases hr : 14 ≤ row.val
      · simp only [hr,↓reduceIte,true_implies]
        exact validate_payload_accepts _ _
      · simp [hr]
    · have hnEq : ¬ UScalar.cast .Usize (core.num.U32.from_le_bytes
          (Array.make 4#usize [b0,b1,b2,b3])) = size := by
        intro h; apply hwv
        have he := congrArg UScalar.val h
        simpa only [header_cast_val] using he
      simp [hwv,mt hn.mpr hnEq]
  · have htEq : ¬ t = tag := by intro h; exact htv (congrArg UScalar.val h)
    simp [htv,htEq]

#print axioms header_word_val
#print axioms header_cast_val
#print axioms header_length_iff
#print axioms validate_payload_accepts
#print axioms parse_record_five_accepts
end AspisRefine.Parser
