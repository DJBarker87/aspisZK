import R2LStages6

noncomputable section
namespace PTOP.R2L.Facts
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Exits PTOP.R2L.Stages
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-! ## Generic `WideExact.to_le_bytes` and `r1_wire.record` theorems (Fact 1) -/

/-- Construct a `U8` from a `Nat` (modulo 256). -/
def u8OfNat (n : Nat) : U8 := UScalar.mk (BitVec.ofNat 8 n)

/-- The 8 canonical `U32` limbs of a `WideExact` value in little-endian limb order. -/
def wideExactLimb (we : aspis_core.field.wide_exact.WideExact) (k : Fin 8) : U32 :=
  match k.val with
  | 0 => we.c0.c0.a
  | 1 => we.c0.c0.b
  | 2 => we.c0.c1.a
  | 3 => we.c0.c1.b
  | 4 => we.c1.c0.a
  | 5 => we.c1.c0.b
  | 6 => we.c1.c1.a
  | _ => we.c1.c1.b

private theorem usize_mul_val (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val * b.val < 2 ^ 32) :
    (Usize.wrapping_mul a b).val = a.val * b.val :=
  PlatformWord.usize_wrapping_mul_val a b h

private theorem usize_add_val (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 2 ^ 32) :
    (Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b h

private theorem array_index_usize_eq {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    Array.index_usize a i = ok a.val[i.val]! := by
  have hlt : i.val < a.val.length := by simpa [a.property] using hi
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Array.index_usize_spec a i (by simpa [Array.length] using hlt))
  rw [hx, hval, getElem!_pos a.val i.val hlt]

private theorem wide_exact_to_le_bytes_loop_eq (platform : I1.PlatformWord64)
    (limbs : Array U32 8#usize) :
    ∀ (k : Nat) (hk : k ≤ 8) (idx : Usize) (hidx : idx.val = 8 - k) (buf : Array U8 32#usize),
      ∃ out : Array U8 32#usize,
        aspis_core.field.wide_exact.WideExact.to_le_bytes_loop limbs buf idx = ok out ∧
        out.val = buf.val.take (4 * idx.val) ++
          (List.range k).flatMap (fun j =>
            (core.num.U32.to_le_bytes limbs.val[idx.val + j]!).val) := by
  intro k
  induction k with
  | zero =>
    intro hk idx hidx buf
    have hidx8 : idx.val = 8 := by omega
    have h8v : (aspis_core.field.wide_exact.WideExact.LIMB_COUNT).val = 8 := by
      unfold aspis_core.field.wide_exact.WideExact.LIMB_COUNT; rfl
    have hnotlt : ¬ (idx < aspis_core.field.wide_exact.WideExact.LIMB_COUNT) := by
      intro hlt
      have : idx.val < (aspis_core.field.wide_exact.WideExact.LIMB_COUNT).val := hlt
      omega
    refine ⟨buf, ?_, ?_⟩
    · unfold aspis_core.field.wide_exact.WideExact.to_le_bytes_loop
      rw [loop]
      simp [aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body, hnotlt]
    · have hlen32 : buf.val.length = 32 := by
        have h32 : (32#usize).val = 32 := rfl
        simpa [h32] using buf.property
      simp [hidx8, hlen32]
  | succ m ih =>
    intro hk idx hidx buf
    have hidx_lt : idx.val < 8 := by omega
    have h8v : (8#usize).val = 8 := rfl
    have hlimbv : (aspis_core.field.wide_exact.WideExact.LIMB_COUNT).val = 8 := by
      unfold aspis_core.field.wide_exact.WideExact.LIMB_COUNT; rfl
    have h4v : (4#usize).val = 4 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have h32v : (32#usize).val = 32 := rfl
    have hlt : idx < aspis_core.field.wide_exact.WideExact.LIMB_COUNT := by
      show idx.val < (aspis_core.field.wide_exact.WideExact.LIMB_COUNT).val
      omega
    let lo := Usize.wrapping_mul 4#usize idx
    let hi := Usize.wrapping_add lo 4#usize
    have hlo : lo.val = 4 * idx.val := by
      simpa [lo, h4v] using usize_mul_val platform 4#usize idx (by rw [h4v]; omega)
    have hhi : hi.val = 4 * idx.val + 4 := by
      simpa [hi, hlo, h4v] using usize_add_val platform lo 4#usize (by rw [hlo, h4v]; omega)
    let limb := limbs.val[idx.val]!
    let b4 := core.num.U32.to_le_bytes limb
    have hlimb_idx : Array.index_usize limbs idx = ok limb :=
      array_index_usize_eq limbs idx (by rw [h8v]; exact hidx_lt)
    have hord : lo ≤ hi := by show lo.val ≤ hi.val; omega
    have hbd : hi ≤ 32#usize := by show hi.val ≤ (32#usize).val; omega
    have hsize : (4#usize).val = hi.val - lo.val := by omega
    let buf1 := buf.setSlice! lo.val b4.val
    let idx1 := Usize.wrapping_add idx 1#usize
    have hidx1 : idx1.val = idx.val + 1 := by
      simpa [idx1, h1v] using usize_add_val platform idx 1#usize (by rw [h1v]; omega)
    have hstep : aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body limbs buf idx =
        ok (ControlFlow.cont (buf1, idx1)) := by
      unfold aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body
      simp only [hlt, ↓reduceIte, lift, bind_tc_ok]
      obtain ⟨⟨slice, back⟩, indexed, _, length, writeback⟩ := I2.spec_return7 _ _
        (Array.index_mut_SliceIndexRangeUsizeSlice.step buf { start := lo, «end» := hi } hord hbd)
      have lens : slice.len = b4.to_slice.len := by
        apply UScalar.eq_of_val_eq
        simpa only [Slice.len, Usize.ofNatCore_val_eq, Slice.length, Array.val_to_slice,
          Array.property] using length.trans hsize.symm
      have copied : core.slice.Slice.copy_from_slice core.marker.CopyU8 slice b4.to_slice =
          ok b4.to_slice := by simp only [core.slice.Slice.copy_from_slice, lens, ite_true]
      have written : back b4.to_slice = buf1 := by
        apply Aeneas.Std.Array.ext
        simpa only [buf1, Array.setSlice!_val, Array.val_to_slice] using writeback b4.to_slice
      simp only [lo, hi, indexed, bind_tc_eq, bind_ok, Aeneas.Std.uncurry, hlimb_idx, limb, b4,
        copied, written, idx1]
    obtain ⟨out, hout, hout_val⟩ := ih (by omega) idx1 (by omega) buf1
    refine ⟨out, ?_, ?_⟩
    · unfold aspis_core.field.wide_exact.WideExact.to_le_bytes_loop
      rw [loop]
      simp only [hstep, bind_ok]
      exact hout
    · have hbuf1_take : buf1.val.take (4 * idx1.val) = buf.val.take (4 * idx.val) ++ b4.val := by
        have hlen_buf : buf.val.length = 32 := by simpa [h32v] using buf.property
        have hlen_b4 : b4.val.length = 4 := by simpa [h4v] using b4.property
        simp only [buf1, Array.setSlice!_val, List.setSlice!, hlo, hidx1]
        have hmin : min b4.val.length (buf.val.length - 4 * idx.val) = 4 := by omega
        rw [hmin]
        have hb4_take : b4.val.take 4 = b4.val := List.take_of_length_le (by omega)
        rw [hb4_take]
        have htake1 : (buf.val.take (4 * idx.val)).length = 4 * idx.val := by
          rw [List.length_take]; omega
        have hlen12 : (buf.val.take (4 * idx.val) ++ b4.val).length = 4 * (idx.val + 1) := by
          simp [htake1, hlen_b4]; omega
        rw [List.take_append, hlen12, Nat.sub_self, List.take_zero,
          List.append_nil, List.take_of_length_le (le_of_eq hlen12)]
      rw [hout_val, hbuf1_take, List.append_assoc]
      congr 1
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp [b4, limb, hidx1, Nat.add_assoc, Nat.add_comm]

/-- `WideExact.to_le_bytes` emits the exact 32 little-endian bytes of the 8 limbs. -/
theorem wide_exact_to_le_bytes_eq (platform : I1.PlatformWord64)
    (we : aspis_core.field.wide_exact.WideExact) :
    ∃ bytes : Array U8 32#usize,
      aspis_core.field.wide_exact.WideExact.to_le_bytes we = ok bytes ∧
      bytes.val.map sourceByte =
        (List.finRange 8).flatMap (fun k => le (wideExactLimb we k).val 4) := by
  let limbs : Array U32 8#usize :=
    Array.make 8#usize [we.c0.c0.a, we.c0.c0.b, we.c0.c1.a, we.c0.c1.b,
      we.c1.c0.a, we.c1.c0.b, we.c1.c1.a, we.c1.c1.b]
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨out, hout, hout_val⟩ :=
    wide_exact_to_le_bytes_loop_eq platform limbs 8 (by omega) 0#usize (by omega)
      (Array.repeat 32#usize 0#u8)
  refine ⟨out, ?_, ?_⟩
  · unfold aspis_core.field.wide_exact.WideExact.to_le_bytes
      aspis_core.field.wide_exact.WideExact.to_limbs
    simpa [limbs, bind_ok] using hout
  · rw [hout_val, h0v]
    simp only [Nat.mul_zero, List.take_zero, List.nil_append, Nat.zero_add,
      List.map_flatMap, u32_le_bytes]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, limbs, Array.make, wideExactLimb]
    rfl

/-- Specialization of `wide_exact_to_le_bytes_eq` to a `QM31`-embedded `WideExact` (`c1 = ZERO`):
its 32 bytes equal `Semantic.wide q`. -/
theorem wide_exact_to_le_bytes_qm31 (platform : I1.PlatformWord64)
    (we : aspis_core.field.wide_exact.WideExact) (q : Semantic.Q)
    (h0 : we.c0.c0.a.val = (q 0).val) (h1 : we.c0.c0.b.val = (q 1).val)
    (h2 : we.c0.c1.a.val = (q 2).val) (h3 : we.c0.c1.b.val = (q 3).val)
    (hc1 : we.c1 = aspis_core.field.QM31.ZERO) :
    ∃ bytes : Array U8 32#usize,
      aspis_core.field.wide_exact.WideExact.to_le_bytes we = ok bytes ∧
      bytes.val.map sourceByte = Semantic.wide q := by
  obtain ⟨bytes, hbytes, hmap⟩ := wide_exact_to_le_bytes_eq platform we
  refine ⟨bytes, hbytes, ?_⟩
  rw [hmap]
  have hle0 : le (0#u32).val 4 = [0, 0, 0, 0] := by decide
  simp only [Semantic.wide, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, wideExactLimb, Fin.val_zero, Fin.val_succ,
    hc1, aspis_core.field.QM31.ZERO, h0, h1, h2, h3, hle0, List.replicate_succ, List.replicate_zero,
    List.append_assoc]
  rfl

/-! ## `r1_wire.record` exact byte specification (rows 0..14) -/

/-- Expected `(tag, size)` pair of `r1_wire.row_shape` for `row.val ≤ 14`. -/
def semanticRowTag (row : Nat) : Fin 256 :=
  if row = 2 then 1 else if row = 14 then 3 else 0

def semanticRowTagU8 (row : Nat) : U8 :=
  if row = 2 then 1#u8 else if row = 14 then 3#u8 else 0#u8

def semanticRowSizeUsize (row : Nat) : Usize :=
  if row = 2 ∨ row = 14 then 32#usize else 0#usize

private theorem u8OfNat_val (n : Nat) (hn : n < 256) : (u8OfNat n).val = n := by
  show (BitVec.ofNat 8 n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hn

private theorem row_shape_le14 (row : U8) (hrow : row.val ≤ 14) :
    r1_wire.row_shape row = ok (some (semanticRowTagU8 row.val, semanticRowSizeUsize row.val)) := by
  have hval : row = u8OfNat row.val := by
    apply UScalar.eq_of_val_eq
    exact (u8OfNat_val row.val (by omega)).symm
  have hcases : row.val = 0 ∨ row.val = 1 ∨ row.val = 2 ∨ row.val = 3 ∨ row.val = 4 ∨
      row.val = 5 ∨ row.val = 6 ∨ row.val = 7 ∨ row.val = 8 ∨ row.val = 9 ∨
      row.val = 10 ∨ row.val = 11 ∨ row.val = 12 ∨ row.val = 13 ∨ row.val = 14 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [hval, h]; rfl)

private theorem vec_push_ok_bytes (v : alloc.vec.Vec U8) (b : U8)
    (hlen : v.val.length + 1 ≤ Usize.max) :
    ∃ v1 : alloc.vec.Vec U8, alloc.vec.Vec.push v b = ok v1 ∧ v1.val = v.val ++ [b] := by
  have hlt : v.length < Usize.max := by
    have : v.length = v.val.length := rfl
    omega
  obtain ⟨v1, hv1, hval⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec v b hlt)
  exact ⟨v1, hv1, hval⟩

private theorem vec_extend_ok_bytes (v : alloc.vec.Vec U8) (s : Slice U8)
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

/-- Core theorem for Fact 1: for EVERY semantic row `row ≤ 14`, whenever `r1_wire.record row payload`
returns `Ok out`, the bytes of `out` equal `framed4 (semanticRowTag row.val) (payload.val.map sourceByte)`.
This covers rows 0..1, row 2 (C2 root), rows 3..13, and row 14 (WideExact maskSum). -/
theorem r1_wire_record_ok_bytes (_platform : I1.PlatformWord64) (row : U8) (hrow : row.val ≤ 14)
    (payload : Slice U8) (out : alloc.vec.Vec U8)
    (hrec : r1_wire.record row payload = ok (.Ok out)) :
    out.val.map sourceByte = framed4 (semanticRowTag row.val) (payload.val.map sourceByte) := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  unfold r1_wire.record at hrec
  rw [row_shape_le14 row hrow] at hrec
  simp only [bind_ok] at hrec
  let tag := semanticRowTagU8 row.val
  let sz := semanticRowSizeUsize row.val
  change (do
    let i := Slice.len payload
    if i != sz then ok (core.result.Result.Err (r1_wire.Error.Length row))
    else
      let i1 ← lift (Usize.wrapping_add 5#usize sz)
      let out0 := alloc.vec.Vec.with_capacity U8 i1
      let out1 ← alloc.vec.Vec.push out0 tag
      let i2 ← lift (UScalar.cast .U32 sz)
      let a ← lift (core.num.U32.to_le_bytes i2)
      let s ← lift (Array.to_slice a)
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
      let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 payload
      let s1 := alloc.vec.Vec.deref out3
      let r ← r1_wire.parse_record row s1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok out3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (alloc.vec.Vec U8) (core.convert.FromSame r1_wire.Error) residual) =
    ok (core.result.Result.Ok out) at hrec
  by_cases hlen : Slice.len payload = sz
  · have hbne : (Slice.len payload != sz) = false := by simp [hlen]
    simp only [hbne, Bool.false_eq_true, ↓reduceIte, lift, bind_tc_ok] at hrec
    have hlen_eq : payload.val.length = sz.val := by
      have hv := congrArg UScalar.val hlen
      simpa [Slice.len, Slice.length] using hv
    have hsz_le : sz.val ≤ 32 := by
      dsimp [sz, semanticRowSizeUsize]
      split <;> decide
    let out0 := alloc.vec.Vec.with_capacity U8 (Usize.wrapping_add 5#usize sz)
    have hout0 : out0.val = [] := by simp [out0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
    obtain ⟨out1, hout1, hout1_val⟩ := vec_push_ok_bytes out0 tag (by rw [hout0]; simp; omega)
    let i2 := UScalar.cast .U32 sz
    let a := core.num.U32.to_le_bytes i2
    have ha4 : a.val.length = 4 := by
      have h4v : (4#usize).val = 4 := rfl
      simpa [h4v] using a.property
    obtain ⟨out2, hout2, hout2_val⟩ := vec_extend_ok_bytes out1 (Array.to_slice a) (by
      simp [hout1_val, hout0, ha4]; omega)
    obtain ⟨out3, hout3, hout3_val⟩ := vec_extend_ok_bytes out2 payload (by
      simp [hout2_val, hout1_val, hout0, ha4, hlen_eq]; omega)
    simp only [out0, hout1, bind_ok, i2, a, hout2, hout3] at hrec
    have hout_eq : out = out3 := by
      cases hparse : r1_wire.parse_record row (alloc.vec.Vec.deref out3) with
      | vis _ _ => simp [hparse] at hrec
      | div => simp [hparse] at hrec
      | ret res =>
        cases res with
        | Ok _ =>
          simp [hparse, core.result.Result.Insts.CoreOpsTry.branch] at hrec
          exact hrec.symm
        | Err _ =>
          simp [hparse, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hrec
    rw [hout_eq, hout3_val, hout2_val, hout1_val, hout0]
    have htag : sourceByte tag = semanticRowTag row.val := by
      dsimp [tag, semanticRowTagU8, semanticRowTag]
      split <;> [rfl; (split <;> rfl)]
    have hi2 : i2.val = payload.val.length := by
      rw [hlen_eq]
      exact PlatformWord.cast_usize_to_u32_val sz (by omega)
    simp only [List.nil_append, List.map_append, List.map_cons, List.map_nil, Array.val_to_slice,
      a, u32_le_bytes, hi2, htag, framed4, List.length_map, List.cons_append, List.nil_append]
  · have hbne : (Slice.len payload != sz) = true := by simp [hlen]
    simp [hbne] at hrec

/-- Fact 1 instantiation for Stage 6 rows 0..1 (empty payloads): `SemanticRecordsMatchModel` holds
whenever `framed r` is the slice returned by `r1_wire.record` on an empty slice. -/
theorem semantic_records_match_model_0_2 (platform : I1.PlatformWord64)
    (framed : Nat → Slice U8) (empty : Slice U8) (hempty : empty.val = [])
    (hrec : ∀ r, r < 2 → ∃ out : alloc.vec.Vec U8,
      r1_wire.record (u8OfNat r) empty = ok (.Ok out) ∧ framed r = alloc.vec.Vec.deref out) :
    SemanticRecordsMatchModel framed (fun _ => (0, [])) 0 2 := by
  intro j hj
  simp only [Nat.zero_add]
  obtain ⟨out, hout, hfr⟩ := hrec j hj
  have hval : (u8OfNat j).val = j := u8OfNat_val j (by omega)
  have hbytes := r1_wire_record_ok_bytes platform (u8OfNat j) (by rw [hval]; omega) empty out hout
  have htag : semanticRowTag (u8OfNat j).val = 0 := by
    rw [hval]
    have hne2 : j ≠ 2 := by omega
    have hne14 : j ≠ 14 := by omega
    simp [semanticRowTag, hne2, hne14]
  have hderef : (alloc.vec.Vec.deref out).val = out.val := by simp [alloc.vec.Vec.deref]
  rw [hfr, hderef, hbytes, htag, hempty]
  rfl

/-- Fact 1 instantiation for Stage 6 rows 2..14 (`Semantic.payloads c2Root maskSum`):
`SemanticRecordsMatchModel` holds whenever `framed r` is the slice returned by `r1_wire.record`
on `sourceState c2Root` (row 2), `WideExact.to_le_bytes maskWe` (row 14), and empty slice (rows 3..13). -/
theorem semantic_records_match_model_2_13 (platform : I1.PlatformWord64)
    (framed : Nat → Slice U8) (c2Root : State) (maskSum : Semantic.Q)
    (maskWe : aspis_core.field.wide_exact.WideExact)
    (hm0 : maskWe.c0.c0.a.val = (maskSum 0).val) (hm1 : maskWe.c0.c0.b.val = (maskSum 1).val)
    (hm2 : maskWe.c0.c1.a.val = (maskSum 2).val) (hm3 : maskWe.c0.c1.b.val = (maskSum 3).val)
    (hmc1 : maskWe.c1 = aspis_core.field.QM31.ZERO)
    (maskBytes : Array U8 32#usize)
    (hmaskBytes : aspis_core.field.wide_exact.WideExact.to_le_bytes maskWe = ok maskBytes)
    (empty : Slice U8) (hempty : empty.val = [])
    (hrec2 : ∃ out : alloc.vec.Vec U8,
      r1_wire.record 2#u8 (sourceState c2Root).to_slice = ok (.Ok out) ∧
      framed 2 = alloc.vec.Vec.deref out)
    (hrec313 : ∀ r, 3 ≤ r → r ≤ 13 → ∃ out : alloc.vec.Vec U8,
      r1_wire.record (u8OfNat r) empty = ok (.Ok out) ∧ framed r = alloc.vec.Vec.deref out)
    (hrec14 : ∃ out : alloc.vec.Vec U8,
      r1_wire.record 14#u8 maskBytes.to_slice = ok (.Ok out) ∧
      framed 14 = alloc.vec.Vec.deref out) :
    SemanticRecordsMatchModel framed (Semantic.payloads c2Root maskSum) 2 13 := by
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0
    obtain ⟨out, hout, hfr⟩ := hrec2
    have hbytes := r1_wire_record_ok_bytes platform 2#u8 (by decide) _ out hout
    have hderef : (alloc.vec.Vec.deref out).val = out.val := by simp [alloc.vec.Vec.deref]
    rw [hfr, hderef, hbytes]
    simp [Semantic.payloads, semanticRowTag, Array.val_to_slice, sourceState_bytes]
  · by_cases hj12 : j = 12
    · subst hj12
      obtain ⟨out, hout, hfr⟩ := hrec14
      have hbytes := r1_wire_record_ok_bytes platform 14#u8 (by decide) _ out hout
      obtain ⟨mb, hmb, hmb_map⟩ :=
        wide_exact_to_le_bytes_qm31 platform maskWe maskSum hm0 hm1 hm2 hm3 hmc1
      have hmb_eq : maskBytes = mb := by rw [hmaskBytes] at hmb; simpa using hmb
      have hderef : (alloc.vec.Vec.deref out).val = out.val := by simp [alloc.vec.Vec.deref]
      rw [hfr, hderef, hbytes, hmb_eq]
      simp [Semantic.payloads, semanticRowTag, Array.val_to_slice, hmb_map]
    · have hr3 : 3 ≤ 2 + j := by omega
      have hr13 : 2 + j ≤ 13 := by omega
      obtain ⟨out, hout, hfr⟩ := hrec313 (2 + j) hr3 hr13
      have hval : (u8OfNat (2 + j)).val = 2 + j := u8OfNat_val (2 + j) (by omega)
      have hbytes := r1_wire_record_ok_bytes platform (u8OfNat (2 + j)) (by rw [hval]; omega) empty out hout
      have htag : semanticRowTag (u8OfNat (2 + j)).val = 0 := by
        rw [hval]
        have hne14 : 2 + j ≠ 14 := by omega
        simp [semanticRowTag, hj0, hne14]
      have hderef : (alloc.vec.Vec.deref out).val = out.val := by simp [alloc.vec.Vec.deref]
      rw [hfr, hderef, hbytes, htag, hempty]
      have hne14 : 2 + j ≠ 14 := by omega
      simp [Semantic.payloads, hj0, hne14]

#print axioms wide_exact_to_le_bytes_eq
#print axioms wide_exact_to_le_bytes_qm31
#print axioms r1_wire_record_ok_bytes
#print axioms semantic_records_match_model_0_2
#print axioms semantic_records_match_model_2_13
end PTOP.R2L.Facts
end
