import AspisParserRecordFraming
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft

theorem list_five {α : Type} (xs : List α) (h : 5 ≤ xs.length) :
    ∃ a b c d e tail, xs = a::b::c::d::e::tail := by
  rcases xs with _ | ⟨a,xs⟩
  · simp at h
  rcases xs with _ | ⟨b,xs⟩
  · simp at h
  rcases xs with _ | ⟨c,xs⟩
  · simp at h
  rcases xs with _ | ⟨d,xs⟩
  · simp at h
  rcases xs with _ | ⟨e,tail⟩
  · simp at h
  exact ⟨a,b,c,d,e,tail,rfl⟩

/-- Framing acceptance for arbitrary exact-width input slices. -/
theorem parse_record_accepts (row : U8) (record : Slice U8)
    (hrow : row.val < 27) (hlen : record.val.length = 5+(rowShape row.val).2) :
    r1_wire.parse_record row record =
        .ok (.Ok (byteSlice record 5 (rowShape row.val).2)) ↔
      (modelBytes record).take 5 =
        (⟨(rowShape row.val).1%256,Nat.mod_lt _ (by decide)⟩ :: le32 (rowShape row.val).2) ∧
      (14 ≤ row.val → r1_wire.validate_record_fields row
        (byteSlice record 5 (rowShape row.val).2) = .ok (.Ok ())) := by
  obtain ⟨t,b0,b1,b2,b3,tail,hv⟩ := list_five record.val (by omega)
  have ht : tail.length = (rowShape row.val).2 := by simp only [hv,List.length_cons] at hlen; omega
  have hb : (t::b0::b1::b2::b3::tail).length ≤ Usize.max := by rw [← hv]; exact record.property
  have hr : record = Slice.from (t::b0::b1::b2::b3::tail) hb := by
    apply Slice.ext
    simpa only [Slice.from_val] using hv
  subst record
  exact parse_record_five_accepts row t b0 b1 b2 b3 tail hrow ht hb

theorem validate_payload_result (row : U8) (payload parsed : Slice U8) :
    (do let r ← r1_wire.validate_record_fields row payload
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => (.ok (.Ok payload) : Result (core.result.Result (Slice U8) r1_wire.Error))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Slice U8) (core.convert.FromSame r1_wire.Error) residual) = .ok (.Ok parsed) ↔
      r1_wire.validate_record_fields row payload = .ok (.Ok ()) ∧ parsed = payload := by
  cases h : r1_wire.validate_record_fields row payload with
  | vis e k => simp
  | div => simp
  | ret r =>
    cases r with
    | Ok u => cases u; simp [core.result.Result.Insts.CoreOpsTry.branch,eq_comm]
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]

theorem parse_record_five_result (row t b0 b1 b2 b3 : U8) (parsed : Slice U8)
    (tail : List U8) (hrow : row.val < 27)
    (hlen : tail.length = (rowShape row.val).2)
    (hb : (t::b0::b1::b2::b3::tail).length ≤ Usize.max) :
    let record := Slice.from (t::b0::b1::b2::b3::tail) hb
    let payload := byteSlice record 5 (rowShape row.val).2
    r1_wire.parse_record row record = .ok (.Ok parsed) ↔
      (modelBytes record).take 5 =
        (⟨(rowShape row.val).1%256,Nat.mod_lt _ (by decide)⟩ :: le32 (rowShape row.val).2) ∧
      (14 ≤ row.val → r1_wire.validate_record_fields row payload = .ok (.Ok ())) ∧ parsed = payload := by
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
        exact validate_payload_result _ _ _
      · simp [hr,eq_comm]
    · have hnEq : ¬ UScalar.cast .Usize (core.num.U32.from_le_bytes
          (Array.make 4#usize [b0,b1,b2,b3])) = size := by
        intro h; apply hwv
        have he := congrArg UScalar.val h
        simpa only [header_cast_val] using he
      simp [hwv,mt hn.mpr hnEq]
  · have htEq : ¬ t = tag := by intro h; exact htv (congrArg UScalar.val h)
    simp [htv,htEq]

theorem parse_record_result (row : U8) (record parsed : Slice U8)
    (hrow : row.val < 27) (hlen : record.val.length = 5+(rowShape row.val).2) :
    r1_wire.parse_record row record =
        .ok (.Ok parsed) ↔
      (modelBytes record).take 5 =
        (⟨(rowShape row.val).1%256,Nat.mod_lt _ (by decide)⟩ :: le32 (rowShape row.val).2) ∧
      (14 ≤ row.val → r1_wire.validate_record_fields row
        (byteSlice record 5 (rowShape row.val).2) = .ok (.Ok ())) ∧
      parsed = byteSlice record 5 (rowShape row.val).2 := by
  obtain ⟨t,b0,b1,b2,b3,tail,hv⟩ := list_five record.val (by omega)
  have ht : tail.length = (rowShape row.val).2 := by simp only [hv,List.length_cons] at hlen; omega
  have hb : (t::b0::b1::b2::b3::tail).length ≤ Usize.max := by rw [← hv]; exact record.property
  have hr : record = Slice.from (t::b0::b1::b2::b3::tail) hb := by
    apply Slice.ext
    simpa only [Slice.from_val] using hv
  subst record
  exact parse_record_five_result row t b0 b1 b2 b3 parsed tail hrow ht hb

/-- Bounded parse_record_at acceptance, including its returned full record,
next offset and all five framing bytes. No header or canonicality is assumed. -/
theorem parse_record_at_result (bytes : Slice U8) (row : U8) (offset : Usize)
    (hrow : row.val < 27)
    (hsmall : offset.val+5+(rowShape row.val).2 ≤ 65535)
    (hbound : offset.val+5+(rowShape row.val).2 ≤ bytes.val.length) :
    ∃ next : Usize, next.val = offset.val+5+(rowShape row.val).2 ∧
      ∀ framed off, r1_wire.parse_record_at bytes row offset = .ok (.Ok (framed,off)) ↔
        framed = byteSlice bytes offset.val (5+(rowShape row.val).2) ∧ off = next ∧
        (modelBytes framed).take 5 =
          (⟨(rowShape row.val).1%256,Nat.mod_lt _ (by decide)⟩ :: le32 (rowShape row.val).2) ∧
        (14 ≤ row.val → r1_wire.validate_record_fields row
          (byteSlice framed 5 (rowShape row.val).2) = .ok (.Ok ())) := by
  obtain ⟨next,hn,hfactor⟩ := parse_record_at_bounded bytes row offset hrow hsmall hbound
  refine ⟨next,hn,?_⟩
  intro framed off
  let record := byteSlice bytes offset.val (5+(rowShape row.val).2)
  have hl : record.val.length = 5+(rowShape row.val).2 := byteSlice_length _ _ _ (by omega)
  rw [hfactor,bind_eq_ok_iff]
  constructor
  · rintro ⟨r,hr,hk⟩
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at hk
    | Ok p =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Result.ok.injEq,
        core.result.Result.Ok.injEq,Prod.mk.injEq] at hk
      rcases hk with ⟨hf,ho⟩
      subst framed
      subst off
      obtain ⟨hh,hv,_⟩ := (parse_record_result row record p hrow hl).mp hr
      exact ⟨rfl,rfl,hh,hv⟩
  · rintro ⟨hf,ho,hh,hv⟩
    subst framed
    subst off
    have hr := (parse_record_result row record
      (byteSlice record 5 (rowShape row.val).2) hrow hl).mpr ⟨hh,hv,rfl⟩
    refine ⟨.Ok (byteSlice record 5 (rowShape row.val).2),hr,?_⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch]

#print axioms parse_record_result
#print axioms parse_record_at_result
#print axioms validate_payload_result
#print axioms parse_record_five_result
#print axioms list_five
#print axioms parse_record_accepts
end AspisRefine.Parser
