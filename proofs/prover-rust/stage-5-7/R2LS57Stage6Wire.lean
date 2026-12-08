import PlatformWord
import R2LS57Stage6Cols
import R2LFacts1Records
import Pin3ConWireTotal

/-!
# Stage 6 Wire Record & Parse Totality for Rows `0..14` (`R2LS57Stage6Wire`)

Proves `r1_wire_record_and_parse_le14`: totality of `r1_wire.record` and
`r1_wire.parse_record` for every semantic row `0..14`, including
`r1_wire.validate_record_fields` at row `14` via
`Pin3Con.wide_exact_to_le_bytes_roundtrip`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Aeneas.Std.WP Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisRR.Repaired
open PVSim PVSim.Causal PVSim.Semantic
open PTOP.R2L PTOP.R2L.B3 PTOP.R2L.Facts PTOP.R2L.Glue

/-! ## 1. `r1_wire.record` and `r1_wire.parse_record` Totality for Rows `0..14` -/

private theorem loop_done_aux {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (r : β)
    (hb : body x = ok (.done r)) : loop body x = ok r := by
  unfold loop; simp [hb, bind_tc_eq, bind_ok]

private theorem loop_cont_aux {α β : Type} (body : α → Result (ControlFlow α β)) (x x' : α) (r : β)
    (hb : body x = ok (.cont x')) (hrest : loop body x' = ok r) : loop body x = ok r := by
  conv_lhs => unfold loop
  simp [hb, hrest, bind_tc_eq, bind_ok]

private theorem u8OfNat_val_aux (n : Nat) (hn : n < 256) : (u8OfNat n).val = n := by
  show (BitVec.ofNat 8 n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hn

private theorem row_shape_le14_aux (row : U8) (hrow : row.val ≤ 14) :
    r1_wire.row_shape row = ok (some (semanticRowTagU8 row.val, semanticRowSizeUsize row.val)) := by
  have hval : row = u8OfNat row.val := by
    apply UScalar.eq_of_val_eq
    exact (u8OfNat_val_aux row.val (by omega)).symm
  have hcases : row.val = 0 ∨ row.val = 1 ∨ row.val = 2 ∨ row.val = 3 ∨ row.val = 4 ∨
      row.val = 5 ∨ row.val = 6 ∨ row.val = 7 ∨ row.val = 8 ∨ row.val = 9 ∨
      row.val = 10 ∨ row.val = 11 ∨ row.val = 12 ∨ row.val = 13 ∨ row.val = 14 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [hval, h]; rfl)

private theorem vec_push_u8_aux (v : alloc.vec.Vec U8) (b : U8)
    (hlen : v.val.length + 1 ≤ Usize.max) :
    ∃ v1 : alloc.vec.Vec U8, alloc.vec.Vec.push v b = ok v1 ∧ v1.val = v.val ++ [b] := by
  have hlt : v.length < Usize.max := by
    have : v.length = v.val.length := rfl
    omega
  obtain ⟨v1, hv1, hval⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec v b hlt)
  exact ⟨v1, hv1, hval⟩

private theorem vec_extend_u8_aux (v : alloc.vec.Vec U8) (s : Slice U8)
    (hlen : v.val.length + s.val.length ≤ Usize.max) :
    ∃ v1 : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok v1 ∧
      v1.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice
  have hlt : v.length + s.length ≤ Usize.max := hlen
  obtain ⟨l, hl, hv, _⟩ := I2.spec_to_ok29
    (List.clone_spec (l := s.val) (clone := core.clone.CloneU8.clone) (by intro x _; rfl))
  refine ⟨alloc.vec.Vec.from (v.val ++ l) (by simpa [hv] using hlen), ?_, ?_⟩
  · simp only [hlt, ↓reduceDIte, hl, bind_ok, bind_tc_ok]
  · simp [hv]

private theorem array4_from_list_eq (a : Array U8 4#usize) (b0 b1 b2 b3 : U8)
    (h : a.val = [b0, b1, b2, b3]) :
    Array.make 4#usize [b0, b1, b2, b3] = a := by
  have hv : (Array.make 4#usize [b0, b1, b2, b3]).val = a.val := by simp [h]
  have hln : ∀ {m : Nat} {x y : Data.ListN.ListN U8 m}, x.toList = y.toList → x = y := by
    intro m
    induction m with
    | zero => intro x y _; cases x; cases y; rfl
    | succ m ih =>
      intro x y hxy
      cases x with | cons x0 xs =>
      cases y with | cons y0 ys =>
        simp only [Data.ListN.ListN.toList] at hxy
        injection hxy with h1 h2
        subst h1
        exact congrArg _ (ih h2)
  have hmk : (Array.make 4#usize [b0, b1, b2, b3]).list = a.list := hln hv
  cases h1 : Array.make 4#usize [b0, b1, b2, b3]
  cases h2 : a
  rw [h1, h2] at hmk
  exact congrArg Std.Array.mk hmk

private theorem chunks_exact_single32 (s : Slice U8) (hlen : s.val.length = 32)
    (h32 : (32#usize).val = 32) :
    core.slice.Slice.chunks_exact s 32#usize =
      ok { chunks := [s], remainder := Slice.from [] (by simp) } := by
  unfold core.slice.Slice.chunks_exact
  have hpos : (32#usize).val > 0 := by rw [h32]; omega
  simp only [hpos, ↓reduceDIte]
  congr 1
  have hc : List.toChunksExact 32 (by decide) s.val = ([s.val], []) := by
    unfold List.toChunksExact
    have hnot : ¬ s.val.length < 32 := by omega
    simp only [hnot, ↓reduceDIte, List.take_of_length_le (by omega : s.val.length ≤ 32),
      List.drop_eq_nil_of_le (by omega : s.val.length ≤ 32)]
    unfold List.toChunksExact
    simp
  refine congrArg₂ core.slice.iter.ChunksExact.mk ?_ ?_
  · refine List.ext_getElem ?_ ?_
    · simp [hc]
    · intro i hi1 hi2
      have hi0 : i = 0 := by simp at hi2; omega
      subst hi0
      apply Slice.ext
      simp [Slice.from_val, hc]
  · apply Slice.ext; simp [Slice.from_val, hc]

private theorem validate_record_fields_single32 (_platform : I1.PlatformWord64)
    (row : U8) (q : aspis_core.field.QM31) (hq : PVQM31.CanonQM31 q)
    (bytes : Array U8 32#usize)
    (hto : aspis_core.field.wide_exact.WideExact.to_le_bytes
      { c0 := q, c1 := aspis_core.field.QM31.ZERO } = ok bytes)
    (payload : Slice U8) (hpay : payload.val = bytes.val) :
    r1_wire.validate_record_fields row payload = ok (.Ok ()) := by
  have h32 : (32#usize).val = 32 := rfl
  have hblen : bytes.val.length = 32 := by simpa [h32] using bytes.property
  have hplen : payload.val.length = 32 := by rw [hpay, hblen]
  obtain ⟨bytes', hto', hfrom'⟩ := Pin3Con.wide_exact_to_le_bytes_roundtrip q hq
  have hbeq : bytes = bytes' := Result.ok_injective (hto.symm.trans hto')
  subst hbeq
  have hpay_eq : payload = Array.to_slice bytes := by
    apply Slice.ext; simpa [Array.val_to_slice] using hpay
  have hfrom : aspis_core.field.wide_exact.WideExact.from_le_bytes payload =
      ok (some { c0 := q, c1 := aspis_core.field.QM31.ZERO }) := by
    rw [hpay_eq]; exact hfrom'
  have hne_zero :
      core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31
        aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO = ok false := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31,
      aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq,
      aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
      aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO,
      bind_tc_eq, bind_ok]
  have h0_plus_1 : (0#usize : Usize) + 1#usize = ok 1#usize := by
    obtain ⟨c, hc, hcv⟩ := PlatformWord.usize_add_ok 0#usize 1#usize (by decide)
    have hceq : c = 1#usize := UScalar.eq_of_val_eq (by
      simpa [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl] using hcv)
    rwa [hceq] at hc
  unfold r1_wire.validate_record_fields
  rw [chunks_exact_single32 payload hplen h32]
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default
    core.iter.traits.iterator.Iterator.enumerate.default
  simp only [bind_tc_eq, bind_ok]
  unfold r1_wire.validate_record_fields_loop
  refine loop_cont_aux _ _
    { iter := { chunks := [], remainder := Slice.from [] (by simp) }, count := 1#usize } _ ?_ ?_
  · unfold r1_wire.validate_record_fields_loop.body
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.iter.traits.iterator.IteratorChunksExact,
      core.slice.iter.IteratorChunksExact.next, h0_plus_1, hfrom,
      aspis_core.field.wide_exact.WideExact.impl.c1, hne_zero, bind_tc_eq, bind_ok]
  · apply loop_done_aux
    unfold r1_wire.validate_record_fields_loop.body
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.iter.traits.iterator.IteratorChunksExact,
      core.slice.iter.IteratorChunksExact.next]

/-- Totality of `r1_wire.record` and `r1_wire.parse_record` for every semantic row `row ≤ 14`. -/
theorem r1_wire_record_and_parse_le14 (platform : I1.PlatformWord64)
    (row : U8) (hrow : row.val ≤ 14) (payload : Slice U8)
    (hlen : payload.val.length = (semanticRowSizeUsize row.val).val)
    (h14 : row.val = 14 →
      ∃ (q : aspis_core.field.QM31) (bytes : Array U8 32#usize),
        PVQM31.CanonQM31 q ∧
        aspis_core.field.wide_exact.WideExact.to_le_bytes
          { c0 := q, c1 := aspis_core.field.QM31.ZERO } = ok bytes ∧
        payload.val = bytes.val) :
    ∃ rec : alloc.vec.Vec U8,
      r1_wire.record row payload = ok (.Ok rec) ∧
      (∃ parsed, r1_wire.parse_record row (alloc.vec.Vec.deref rec) = ok (.Ok parsed)) ∧
      (alloc.vec.Vec.deref rec).val.map sourceByte =
        framed4 (semanticRowTag row.val) (payload.val.map sourceByte) ∧
      rec.val.length = 5 + payload.val.length := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  let tag := semanticRowTagU8 row.val
  let sz := semanticRowSizeUsize row.val
  have hlen' : payload.val.length = sz.val := hlen
  have hsz_cases : sz = 0#usize ∨ sz = 32#usize := by
    dsimp [sz, semanticRowSizeUsize]
    split_ifs <;> simp
  have hsz_le : sz.val ≤ 32 := by
    rcases hsz_cases with h | h <;> (rw [h]; decide)
  have hlen_usz : Slice.len payload = sz := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hlen'
  let out0 := alloc.vec.Vec.with_capacity U8 (Usize.wrapping_add 5#usize sz)
  have hout0 : out0.val = [] := by simp [out0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨out1, hout1, hout1_val⟩ := vec_push_u8_aux out0 tag (by rw [hout0]; simp; omega)
  let i2 := UScalar.cast .U32 sz
  let a := core.num.U32.to_le_bytes i2
  have ha4 : a.val.length = 4 := by
    have h4v : (4#usize).val = 4 := rfl
    simpa [h4v] using a.property
  obtain ⟨out2, hout2, hout2_val⟩ := vec_extend_u8_aux out1 (Array.to_slice a) (by
    rw [hout1_val, hout0]; simp [Array.val_to_slice, ha4]; omega)
  obtain ⟨out3, hout3, hout3_val⟩ := vec_extend_u8_aux out2 payload (by
    rw [hout2_val, hout1_val, hout0]; simp [Array.val_to_slice, ha4, hlen']; omega)
  obtain ⟨b0, b1, b2, b3, ha_eq⟩ : ∃ b0 b1 b2 b3, a.val = [b0, b1, b2, b3] := by
    match h : a.val, ha4 with
    | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
  have hout3_list : out3.val = tag :: b0 :: b1 :: b2 :: b3 :: payload.val := by
    rw [hout3_val, hout2_val, hout1_val, hout0, Array.val_to_slice, ha_eq]; rfl
  have hout3_len : out3.val.length = 5 + sz.val := by
    rw [hout3_list]; simp [hlen']; omega
  have h5sz : (Usize.wrapping_add 5#usize sz).val = 5 + sz.val := by
    have h5v : (5#usize).val = 5 := rfl
    simpa [h5v] using PlatformWord.usize_wrapping_add_val 5#usize sz (by rw [h5v]; omega)
  have hlen_rec : Slice.len (alloc.vec.Vec.deref out3) = Usize.wrapping_add 5#usize sz := by
    apply UScalar.eq_of_val_eq
    rw [h5sz]
    simpa [Slice.len, alloc.vec.Vec.deref] using hout3_len
  have hidx0 : Slice.index_usize (alloc.vec.Vec.deref out3) 0#usize = ok tag := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, hout3_list]
  have hidx1 : Slice.index_usize (alloc.vec.Vec.deref out3) 1#usize = ok b0 := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, hout3_list]
  have hidx2 : Slice.index_usize (alloc.vec.Vec.deref out3) 2#usize = ok b1 := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, hout3_list]
  have hidx3 : Slice.index_usize (alloc.vec.Vec.deref out3) 3#usize = ok b2 := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, hout3_list]
  have hidx4 : Slice.index_usize (alloc.vec.Vec.deref out3) 4#usize = ok b3 := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, hout3_list]
  have hrt : UScalar.cast .Usize
      (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])) = sz := by
    rw [array4_from_list_eq a b0 b1 b2 b3 ha_eq]
    change UScalar.cast .Usize (core.num.U32.from_le_bytes (core.num.U32.to_le_bytes i2)) = sz
    rw [I3.u32_roundtrip36 i2]
    apply UScalar.eq_of_val_eq
    rw [PlatformWord.cast_u32_to_usize_val, PlatformWord.cast_usize_to_u32_val sz (by omega)]
  have hslice5 :
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        (alloc.vec.Vec.deref out3) { start := 5#usize } = ok payload := by
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
      core.slice.index.SliceIndexRangeFromUsizeSlice.index
    have h5le : (5#usize).val ≤ (alloc.vec.Vec.deref out3).val.length := by
      simp [alloc.vec.Vec.deref, hout3_list]
    simp only [h5le, ↓reduceIte]
    congr 1
    apply Slice.ext
    simp [Slice.drop, alloc.vec.Vec.deref, hout3_list]
  have hparse : r1_wire.parse_record row (alloc.vec.Vec.deref out3) = ok (.Ok payload) := by
    unfold r1_wire.parse_record
    rw [row_shape_le14_aux row hrow]
    simp only [bind_tc_eq, bind_ok, lift, hlen_rec, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, hidx0, hidx1, hidx2, hidx3, hidx4, hrt, hslice5]
    by_cases hge14 : row >= 14#u8
    · have hrow14 : row.val = 14 := by
        have : row.val ≥ (14#u8).val := hge14
        have h14v : (14#u8).val = 14 := rfl
        omega
      obtain ⟨q, bytes, hq, hto, hpay⟩ := h14 hrow14
      have hvf := validate_record_fields_single32 platform row q hq bytes hto payload hpay
      simp [sz, tag, hge14, hvf, bind_tc_eq, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    · simp [sz, tag, hge14]
  have hrec : r1_wire.record row payload = ok (.Ok out3) := by
    unfold r1_wire.record
    rw [row_shape_le14_aux row hrow]
    simp [sz, tag, bind_tc_eq, bind_ok, lift, hlen_usz, out0, hout1, i2, a, hout2, hout3, hparse,
      core.result.Result.Insts.CoreOpsTry.branch]
  have hbytes := r1_wire_record_ok_bytes platform row hrow payload out3 hrec
  refine ⟨out3, hrec, ⟨payload, hparse⟩, ?_, ?_⟩
  · simpa [alloc.vec.Vec.deref] using hbytes
  · rw [hout3_len, hlen']

#print axioms r1_wire_record_and_parse_le14

end PTOP.R2L.S57
end
