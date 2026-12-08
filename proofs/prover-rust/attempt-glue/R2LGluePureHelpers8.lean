import R2LGluePureHelpers14
import R2LFacts1Records
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std ProverAspis Classical
open PTOP.R2L PTOP.R2L.Exits PTOP.R2L.Stages
attribute [local instance] Classical.propDecidable

/-!
# Discharging Pure Helpers in Stage 8

Proves the deterministic, oracle-free Rust helper calls in Stage 8 directly from their Aeneas
definitions (under `PlatformWord64` only, zero Aspis-code assumptions):
- `hne_s2`: `Variant.ne .S2 .S2 = ok false`
- `hscp`: `Array.index_usize sem.z 1#usize = ok scp`
- `hwe`, `hwe1`: `WideExact.from_qm31` totality
- `hsemState`: `SemanticTranscript.impl.state oracleDigest sem.transcript = ok sem.transcript.state`
- `ha1`: `WideExact.to_le_bytes` totality (via `wide_exact_to_le_bytes_eq`)
- `hsome_or`: `prover.some_or (some t) e = ok (.Ok t)`
- `hpayload`: `alloc.slice.Slice.to_vec CloneU8 (Array.to_slice root)` totality & length 32
- `hpayload1`: `alloc.vec.Vec.extend_from_slice CloneU8` totality & length
- `hc0bytes`, `hc1bytes`, `hfbytes`: `prover.encoded_slice` totality & length `32 * values.val.length`
-/

/-- `hne_s2`: `Variant.S2 != Variant.S2` returns `ok false`. -/
theorem variant_s2_ne_s2 :
    core.cmp.PartialEq.ne.trait_default
      transport.Variant.Insts.CoreCmpPartialEqVariant transport.Variant.S2 transport.Variant.S2 =
      Aeneas.Std.Result.ok false := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    transport.Variant.Insts.CoreCmpPartialEqVariant.eq]

/-- `hscp`: indexing `sem.z : Array SecureCirclePoint 2#usize` at `1#usize` always succeeds. -/
theorem sem_z_index_1_ok {H : Type} (sem : host_semantic.BuiltSemantics H) :
    ∃ scp, Array.index_usize sem.z 1#usize = Aeneas.Std.Result.ok scp := by
  have hlt : (1#usize).val < sem.z.val.length := by
    rw [sem.z.property]; decide
  refine ⟨sem.z.val[(1#usize).val]'hlt, ?_⟩
  unfold Array.index_usize
  rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]

private theorem canonical_m31_total (x : aspis_core.field.M31) :
    ∃ m, aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
      () x = Aeneas.Std.Result.ok m := by
  unfold aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
  have hp_nz : (aspis_core.field.P : U32).val ≠ 0 := by unfold aspis_core.field.P; decide
  obtain ⟨r, hr, _⟩ := exists_of_wp_spec (UScalar.rem_spec (x := x) (y := aspis_core.field.P) hp_nz)
  exact ⟨r, by simp [hr]⟩

/-- `hwe`, `hwe1`: `WideExact.from_qm31` is unconditionally total on every `QM31`. -/
theorem wide_exact_from_qm31_total (q : aspis_core.field.QM31) :
    ∃ we, aspis_core.field.wide_exact.WideExact.from_qm31 q = Aeneas.Std.Result.ok we := by
  unfold aspis_core.field.wide_exact.WideExact.from_qm31
    aspis_core.field.wide_exact.canonical_qm31
  obtain ⟨m, hm⟩ := canonical_m31_total q.c0.a
  obtain ⟨m1, hm1⟩ := canonical_m31_total q.c0.b
  obtain ⟨m2, hm2⟩ := canonical_m31_total q.c1.a
  obtain ⟨m3, hm3⟩ := canonical_m31_total q.c1.b
  exact ⟨{ c0 := { c0 := { a := m, b := m1 }, c1 := { a := m2, b := m3 } },
           c1 := aspis_core.field.QM31.ZERO },
    by simp [hm, hm1, hm2, hm3]⟩

/-- `hsemState`: `SemanticTranscript.impl.state` always returns `ok sem.transcript.state`. -/
theorem sem_transcript_state_eq {H : Type}
    (inst : aspis_core.digest.Digest32 H) (sem : host_semantic.BuiltSemantics H) :
    r1_wire.SemanticTranscript.impl.state inst sem.transcript =
      Aeneas.Std.Result.ok sem.transcript.state := rfl

/-- `ha1`: `WideExact.to_le_bytes` is unconditionally total under `PlatformWord64`. -/
theorem wide_exact_to_le_bytes_total (platform : I1.PlatformWord64)
    (we : aspis_core.field.wide_exact.WideExact) :
    ∃ bytes : Array U8 32#usize,
      aspis_core.field.wide_exact.WideExact.to_le_bytes we = Aeneas.Std.Result.ok bytes :=
  let ⟨bytes, hbytes, _⟩ := PTOP.R2L.Facts.wide_exact_to_le_bytes_eq platform we
  ⟨bytes, hbytes⟩

/-- `hsome_or`: `prover.some_or (some val4) err` always returns `ok (.Ok val4)`. -/
theorem some_or_some_eq {T X : Type} (val : T) (err : X) :
    prover.some_or (some val) err = Aeneas.Std.Result.ok (core.result.Result.Ok val) := rfl

/-- `hpayload`: `Slice.to_vec CloneU8 (Array.to_slice root)` always succeeds with length 32. -/
theorem slice_to_vec_root_ok (root : Array U8 32#usize) :
    ∃ payload : alloc.vec.Vec U8,
      alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice root) =
        Aeneas.Std.Result.ok payload ∧
      payload.val.length = 32 := by
  have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 (Array.to_slice root)
    (fun _ _ => rfl)
  obtain ⟨v, hv, heq⟩ := exists_of_wp_spec hsp
  refine ⟨v, hv, ?_⟩
  have hlen : v.val.length = (Array.to_slice root).val.length := by
    change v.slice.val.length = (Array.to_slice root).val.length
    rw [← heq]
  simpa [Array.to_slice, root.property] using hlen

/-- `hpayload1`: `Vec.extend_from_slice CloneU8` always succeeds whenever the combined length
fits in `Usize.max`, with exact output length `v.val.length + s.val.length`. -/
theorem vec_extend_from_slice_u8_ok (v : alloc.vec.Vec U8) (s : Slice U8)
    (hfit : v.val.length + s.val.length ≤ Usize.max) :
    ∃ out : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = Aeneas.Std.Result.ok out ∧
      out.val.length = v.val.length + s.val.length := by
  unfold alloc.vec.Vec.extend_from_slice
  have hfit' : v.length + s.length ≤ Usize.max := hfit
  rw [dif_pos hfit']
  have hsp : List.clone core.clone.CloneU8.clone s.val
      ⦃ l => l.val = s.val ∧ l.val.length = s.val.length ⦄ :=
    List.clone_spec (fun _ _ => rfl)
  obtain ⟨l, hl, heq, _⟩ := exists_of_wp_spec hsp
  refine ⟨alloc.vec.Vec.from (v.val ++ l.val) (by simpa [heq] using hfit), ?_, ?_⟩
  · simp [hl]
  · simp [alloc.vec.Vec.from_val, heq]

private theorem encoded_slice_loop_total (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.wide_exact.WideExact)
    (hlen : values.val.length ≤ 1024) :
    ∀ n (out : alloc.vec.Vec U8) (i : Usize),
      i.val + n = values.val.length →
      out.val.length = 32 * i.val →
      ∃ res : alloc.vec.Vec U8,
        prover.encoded_slice_loop values out i = Aeneas.Std.Result.ok res ∧
        res.val.length = 32 * values.val.length := by
  intro n
  induction n with
  | zero =>
    intro out i hi hout
    have hnotlt : ¬ (i < Slice.len values) := by
      change ¬ i.val < values.val.length; omega
    refine ⟨out, ?_, by omega⟩
    unfold prover.encoded_slice_loop
    rw [loop]
    simp [prover.encoded_slice_loop.body, hnotlt]
  | succ m ih =>
    intro out i hi hout
    have hlt : i < Slice.len values := by
      change i.val < values.val.length; omega
    have hidx : Slice.index_usize values i =
        Aeneas.Std.Result.ok (values.val[i.val]'(by omega)) := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    obtain ⟨a, ha⟩ := wide_exact_to_le_bytes_total platform (values.val[i.val]'(by omega))
    have hmax : 65536 ≤ Usize.max := by
      have hm := PlatformWord.usize_max_ge
      omega
    have hal : (Array.to_slice a).val.length = 32 := by simp [Array.to_slice, a.property]
    obtain ⟨out1, hout1, hout1_len⟩ := vec_extend_from_slice_u8_ok out (Array.to_slice a)
      (by omega)
    have hstep : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_add_one_eq platform i (by omega)
    have hbody : prover.encoded_slice_loop.body values out i =
        Aeneas.Std.Result.ok (ControlFlow.cont (out1, Std.Usize.wrapping_add i 1#usize)) := by
      unfold prover.encoded_slice_loop.body
      simp only [hlt, ↓reduceIte, hidx, ha, hout1, lift, bind_tc_eq, bind_ok]
    obtain ⟨res, hres, hres_len⟩ := ih out1 (Std.Usize.wrapping_add i 1#usize)
      (by omega) (by omega)
    refine ⟨res, ?_, hres_len⟩
    unfold prover.encoded_slice_loop
    rw [loop]
    simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
    exact hres

/-- `hc0bytes`, `hc1bytes`, `hfbytes`: `prover.encoded_slice` is total on any slice of length
`≤ 1024` under `PlatformWord64`, returning a `Vec U8` of length `32 * values.val.length`. -/
theorem encoded_slice_total (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.wide_exact.WideExact)
    (hlen : values.val.length ≤ 1024) :
    ∃ res : alloc.vec.Vec U8,
      prover.encoded_slice values = Aeneas.Std.Result.ok res ∧
      res.val.length = 32 * values.val.length := by
  unfold prover.encoded_slice
  simp only [lift, bind_tc_eq, bind_ok]
  exact encoded_slice_loop_total platform values hlen values.val.length
    (alloc.vec.Vec.with_capacity U8
      (Std.Usize.wrapping_mul aspis_core.field.wide_exact.WideExact.BYTE_LEN (Slice.len values)))
    0#usize (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])

/-- Combined `hpayload` + `hpayload1` for `c1 : Array WideExact 7#usize`: `encoded_slice`,
`Slice.to_vec`, and `Vec.extend_from_slice` all unconditionally succeed under `PlatformWord64`. -/
theorem stage8_c1_payload_ok (platform : I1.PlatformWord64)
    (root : Array U8 32#usize)
    (c1 : Array aspis_core.field.wide_exact.WideExact 7#usize) :
    ∃ (c1bytes payload payload1 : alloc.vec.Vec U8),
      prover.encoded_slice (Array.to_slice c1) = Aeneas.Std.Result.ok c1bytes ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice root) =
        Aeneas.Std.Result.ok payload ∧
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 payload (alloc.vec.Vec.deref c1bytes) =
        Aeneas.Std.Result.ok payload1 := by
  have hc1_len : (Array.to_slice c1).val.length ≤ 1024 := by
    simp [Array.to_slice, c1.property]
  obtain ⟨c1bytes, hc1bytes, hc1b_len⟩ := encoded_slice_total platform (Array.to_slice c1) hc1_len
  obtain ⟨payload, hpayload, hpay_len⟩ := slice_to_vec_root_ok root
  have hmax : 65536 ≤ Usize.max := by
    have hm := PlatformWord.usize_max_ge
    omega
  have hc1_7 : (Array.to_slice c1).val.length = 7 := by simp [Array.to_slice, c1.property]
  have hderef_len : (alloc.vec.Vec.deref c1bytes).val.length = c1bytes.val.length := by
    simp [alloc.vec.Vec.deref]
  obtain ⟨payload1, hpayload1, _⟩ := vec_extend_from_slice_u8_ok payload
    (alloc.vec.Vec.deref c1bytes) (by omega)
  exact ⟨c1bytes, payload, payload1, hc1bytes, hpayload, hpayload1⟩

#print axioms variant_s2_ne_s2
#print axioms sem_z_index_1_ok
#print axioms wide_exact_from_qm31_total
#print axioms sem_transcript_state_eq
#print axioms wide_exact_to_le_bytes_total
#print axioms some_or_some_eq
#print axioms slice_to_vec_root_ok
#print axioms vec_extend_from_slice_u8_ok
#print axioms encoded_slice_total
#print axioms stage8_c1_payload_ok

end PTOP.R2L.Glue
