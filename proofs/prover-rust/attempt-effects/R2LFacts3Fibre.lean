import R2LFacts1Records

noncomputable section
namespace PTOP.R2L.Facts
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Stages
set_option autoImplicit false
set_option maxHeartbeats 800000

/-! ## Fact 3: `FibrePayloadMatchesModel` (`R2LStages5.lean:22`, C1 & C2) -/

private local instance : Inhabited host_commitment.Word :=
  ⟨.Base (alloc.vec.Vec.new _)⟩

/-- Lane width in bytes: 4 bytes for base M31 lanes (`lane < 26`), 16 bytes for QM31 lanes (`lane ≥ 26`). -/
def laneWidth (lane : Usize) : Nat :=
  if lane.val < 26 then 4 else 16

/-- Expected bytes of one lane word at evaluation index `idx` (canonical mod `P = 2^31 - 1`). -/
def laneWordBytes (w : host_commitment.Word) (lane : Usize) (idx : Nat) : Bytes :=
  match w with
  | .Base v =>
    let m := v.val[idx]!
    if lane.val < 26 then le (m.val % 2147483647) 4
    else le (m.val % 2147483647) 4 ++ List.replicate 12 0
  | .Secure v =>
    let q := v.val[idx]!
    let limbs : Fin 4 → Nat := fun k =>
      match k.val with
      | 0 => q.c0.a.val % 2147483647
      | 1 => q.c0.b.val % 2147483647
      | 2 => q.c1.a.val % 2147483647
      | _ => q.c1.b.val % 2147483647
    if lane.val < 26 then le (limbs 0) 4
    else (List.finRange 4).flatMap (fun k => le (limbs k) 4)

/-- Total byte width of one evaluation row across a list of lanes. -/
def rowWidth (lanes : List Usize) : Nat :=
  (lanes.map laneWidth).sum

/-- Expected model payload for fibre `u < 2^18` across 4 rows `4*u + s` (`s ∈ 0..3`). -/
def fibreModelBytes (words : Slice host_commitment.Word) (lanes : Slice Usize) (u : Nat) : Bytes :=
  (List.finRange 4).flatMap fun s =>
    (List.range lanes.val.length).flatMap fun j =>
      laneWordBytes words.val[j]! lanes.val[j]! (4 * u + s.val)

private theorem usize_mul_val3 (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val * b.val < 2 ^ 32) :
    (Usize.wrapping_mul a b).val = a.val * b.val :=
  PlatformWord.usize_wrapping_mul_val a b h

private theorem usize_add_val3 (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 2 ^ 32) :
    (Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b h

private theorem slice_index_usize_eq3 {α : Type} [Inhabited α] (s : Slice α) (i : Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val]! := by
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec s i (by simpa [Slice.length] using hi))
  rw [hx, hval, getElem!_pos s.val i.val hi]

private theorem vec_index_usize_eq3 {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val]! := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
  exact slice_index_usize_eq3 v.slice i hi

private theorem u32_rem_p (x : U32) :
    ∃ y : U32, x % aspis_core.field.P = ok y ∧ y.val = x.val % 2147483647 := by
  have hp : aspis_core.field.P = 2147483647#u32 := by unfold aspis_core.field.P; rfl
  have hp_val : (2147483647#u32).val = 2147483647 := by decide
  have hp_ne : (2147483647#u32).val ≠ 0 := by omega
  rw [hp]
  obtain ⟨y, hy, hval⟩ := I2.spec_to_ok29 (U32.rem_spec hp_ne (x := x))
  exact ⟨y, hy, by simpa [hp_val] using hval⟩

private theorem array32_slice_take (_platform : I1.PlatformWord64)
    (b : Array U8 32#usize) (w : Usize) (hw : w.val ≤ 32) :
    ∃ s : Slice U8,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) b { «end» := w } = ok s ∧
      s.val = b.val.take w.val := by
  have h32v : (32#usize).val = 32 := rfl
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  have hlen : b.val.length = 32 := by simpa [h32v] using b.property
  have hcond : w ≤ (Array.to_slice b).len := by
    show w.val ≤ (Array.to_slice b).len.val
    simpa [Slice.len, Slice.length, Array.val_to_slice, hlen] using hw
  have htake_le : (b.val.take w.val).length ≤ Usize.max := by
    simp [List.length_take]; omega
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  refine ⟨Slice.from (b.val.take w.val) htake_le, ?_, Slice.from_val _ _⟩
  simp [hcond, Array.val_to_slice, List.slice, hw]

private theorem array480_slice_take (_platform : I1.PlatformWord64)
    (b : Array U8 480#usize) (w : Usize) (hw : w.val ≤ 480) :
    ∃ s : Slice U8,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) b { «end» := w } = ok s ∧
      s.val = b.val.take w.val := by
  have h480v : (480#usize).val = 480 := rfl
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  have hlen : b.val.length = 480 := by simpa [h480v] using b.property
  have hcond : w ≤ (Array.to_slice b).len := by
    show w.val ≤ (Array.to_slice b).len.val
    simpa [Slice.len, Slice.length, Array.val_to_slice, hlen] using hw
  have htake_le : (b.val.take w.val).length ≤ Usize.max := by
    simp [List.length_take]; omega
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  refine ⟨Slice.from (b.val.take w.val) htake_le, ?_, Slice.from_val _ _⟩
  simp [hcond, Array.val_to_slice, List.slice, hw]

/-- `Word.value` + `WideExact.to_le_bytes` + prefix slice of length `laneWidth lane`
equals `laneWordBytes w lane idx.val`. -/
private theorem word_value_lane_bytes_eq (platform : I1.PlatformWord64)
    (w : host_commitment.Word) (lane : Usize) (idx : Usize)
    (hidx : match w with | .Base v => idx.val < v.val.length | .Secure v => idx.val < v.val.length) :
    ∃ (we : aspis_core.field.wide_exact.WideExact) (b : Array U8 32#usize),
      host_commitment.Word.value w idx = ok we ∧
      aspis_core.field.wide_exact.WideExact.to_le_bytes we = ok b ∧
      (b.val.take (laneWidth lane)).map sourceByte = laneWordBytes w lane idx.val := by
  cases w with
  | Base v =>
    have hvi := vec_index_usize_eq3 v idx hidx
    obtain ⟨y0, hy0, hy0v⟩ := u32_rem_p v.val[idx.val]!
    obtain ⟨y1, hy1, hy1v⟩ := u32_rem_p y0
    obtain ⟨y2, hy2, hy2v⟩ := u32_rem_p 0#u32
    have hy1_eq : y1.val = v.val[idx.val]!.val % 2147483647 := by
      rw [hy1v, hy0v, Nat.mod_mod]
    have hy2_eq : y2.val = 0 := by rw [hy2v]; decide
    let we : aspis_core.field.wide_exact.WideExact :=
      { c0 := { c0 := { a := y1, b := y2 }, c1 := { a := y2, b := y2 } },
        c1 := aspis_core.field.QM31.ZERO }
    have hval_ok : host_commitment.Word.value (.Base v) idx = ok we := by
      unfold host_commitment.Word.value
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
        aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
        aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
        aspis_core.field.CM31.from_m31 aspis_core.field.QM31.from_cm31
        aspis_core.field.CM31.ZERO aspis_core.field.M31.ZERO
        aspis_core.field.wide_exact.WideExact.from_qm31
        aspis_core.field.wide_exact.canonical_qm31
        aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
      simp only [hvi, bind_tc_eq, bind_ok, hy0, hy1, hy2, we]
    obtain ⟨b, hb, hb_map⟩ := wide_exact_to_le_bytes_eq platform we
    refine ⟨we, b, hval_ok, hb, ?_⟩
    rw [List.map_take, hb_map]
    have hle0 : le 0 4 = [0, 0, 0, 0] := by decide
    have hle_len : ∀ n, (le n 4).length = 4 := fun n => by simp [le]
    have hflat : (List.finRange 8).flatMap (fun k => le (wideExactLimb we k).val 4) =
        le y1.val 4 ++ le y2.val 4 ++ le y2.val 4 ++ le y2.val 4 ++
        le 0 4 ++ le 0 4 ++ le 0 4 ++ le 0 4 := by
      simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, wideExactLimb, Fin.val_zero,
        Fin.val_succ, we, aspis_core.field.QM31.ZERO, List.append_assoc]
      rfl
    rw [hflat, hy1_eq, hy2_eq, hle0]
    unfold laneWidth laneWordBytes
    by_cases hlt : lane.val < 26
    · simp only [hlt, ↓reduceIte]
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        List.append_assoc, List.append_assoc]
      rw [List.take_append_of_le_length (by rw [hle_len]), List.take_of_length_le (by rw [hle_len])]
    · simp only [hlt, ↓reduceIte]
      have h16 : (le (v.val[idx.val]!.val % 2147483647) 4 ++ [0, 0, 0, 0] ++ [0, 0, 0, 0] ++
          [0, 0, 0, 0]).length = 16 := by simp [hle_len]
      rw [show le (v.val[idx.val]!.val % 2147483647) 4 ++ [0, 0, 0, 0] ++ [0, 0, 0, 0] ++
          [0, 0, 0, 0] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0] =
          (le (v.val[idx.val]!.val % 2147483647) 4 ++ [0, 0, 0, 0] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0]) ++
          ([0, 0, 0, 0] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0]) by simp [List.append_assoc]]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      simp [List.append_assoc, List.replicate_succ]
  | Secure v =>
    have hvi := vec_index_usize_eq3 v idx hidx
    let q := v.val[idx.val]!
    obtain ⟨y0, hy0, hy0v⟩ := u32_rem_p q.c0.a
    obtain ⟨y1, hy1, hy1v⟩ := u32_rem_p q.c0.b
    obtain ⟨y2, hy2, hy2v⟩ := u32_rem_p q.c1.a
    obtain ⟨y3, hy3, hy3v⟩ := u32_rem_p q.c1.b
    let we : aspis_core.field.wide_exact.WideExact :=
      { c0 := { c0 := { a := y0, b := y1 }, c1 := { a := y2, b := y3 } },
        c1 := aspis_core.field.QM31.ZERO }
    have hval_ok : host_commitment.Word.value (.Secure v) idx = ok we := by
      unfold host_commitment.Word.value
        aspis_core.field.wide_exact.WideExact.from_qm31
        aspis_core.field.wide_exact.canonical_qm31
        aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
      simp only [hvi, bind_tc_eq, bind_ok, q, hy0, hy1, hy2, hy3, we]
    obtain ⟨b, hb, hb_map⟩ := wide_exact_to_le_bytes_eq platform we
    refine ⟨we, b, hval_ok, hb, ?_⟩
    rw [List.map_take, hb_map]
    have hle_len : ∀ n, (le n 4).length = 4 := fun n => by simp [le]
    have hflat : (List.finRange 8).flatMap (fun k => le (wideExactLimb we k).val 4) =
        (le y0.val 4 ++ le y1.val 4 ++ le y2.val 4 ++ le y3.val 4) ++
        (le 0 4 ++ le 0 4 ++ le 0 4 ++ le 0 4) := by
      simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, wideExactLimb, Fin.val_zero,
        Fin.val_succ, we, aspis_core.field.QM31.ZERO, List.append_assoc]
      rfl
    rw [hflat, hy0v, hy1v, hy2v, hy3v]
    unfold laneWidth laneWordBytes
    by_cases hlt : lane.val < 26
    · simp only [hlt, ↓reduceIte]
      rw [List.append_assoc, List.append_assoc, List.append_assoc]
      rw [List.take_append_of_le_length (by rw [hle_len]), List.take_of_length_le (by rw [hle_len])]
      rfl
    · simp only [hlt, ↓reduceIte]
      have h16 : (le (q.c0.a.val % 2147483647) 4 ++ le (q.c0.b.val % 2147483647) 4 ++
          le (q.c1.a.val % 2147483647) 4 ++ le (q.c1.b.val % 2147483647) 4).length = 16 := by
        simp [hle_len]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_zero, Fin.val_succ,
        List.append_assoc, q]

private theorem rowWidth_drop_cons (lanes : List Usize) (j : Nat) (hj : j < lanes.length) :
    rowWidth (lanes.drop j) = laneWidth lanes[j]! + rowWidth (lanes.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj, getElem!_pos lanes j hj]
  rfl

private theorem leaf_row_bytes_loop_eq (platform : I1.PlatformWord64)
    (words : Slice host_commitment.Word) (lanes : Slice Usize) (index : Usize)
    (hwlen : lanes.val.length ≤ words.val.length)
    (hword_len : ∀ j, j < lanes.val.length →
      match words.val[j]! with
      | .Base v => index.val < v.val.length
      | .Secure v => index.val < v.val.length) :
    ∀ (k : Nat) (hk : k ≤ lanes.val.length) (j : Usize) (hj : j.val = lanes.val.length - k)
      (buf : Array U8 480#usize) (atPos : Usize)
      (hat : atPos.val + rowWidth (lanes.val.drop j.val) ≤ 480),
      ∃ (atOut : Usize) (bufOut : Array U8 480#usize),
        host_commitment.leaf_row_bytes_loop buf atPos words lanes index j = ok (atOut, bufOut) ∧
        atOut.val = atPos.val + rowWidth (lanes.val.drop j.val) ∧
        (bufOut.val.take atOut.val).map sourceByte =
          (buf.val.take atPos.val).map sourceByte ++
          (List.range k).flatMap (fun r =>
            laneWordBytes words.val[j.val + r]! lanes.val[j.val + r]! index.val) := by
  intro k
  induction k with
  | zero =>
    intro hk j hj buf atPos hat
    have hnotlt : ¬ (j < Slice.len lanes) := by
      intro hlt
      have : j.val < lanes.val.length := hlt
      omega
    have hdrop : lanes.val.drop j.val = [] := List.drop_of_length_le (by omega)
    refine ⟨atPos, buf, ?_, by simp [hdrop, rowWidth], by simp [hdrop, rowWidth]⟩
    unfold host_commitment.leaf_row_bytes_loop
    rw [loop]
    simp [host_commitment.leaf_row_bytes_loop.body, hnotlt]
  | succ m ih =>
    intro hk j hj buf atPos hat
    have h480v : (480#usize).val = 480 := rfl
    have h26v : (26#usize).val = 26 := rfl
    have h4v : (4#usize).val = 4 := rfl
    have h16v : (16#usize).val = 16 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have hj_lt : j.val < lanes.val.length := by omega
    have hlt : j < Slice.len lanes := by
      show j.val < (Slice.len lanes).val
      simpa [Slice.len, Slice.length] using hj_lt
    have hw_idx := slice_index_usize_eq3 words j (by omega)
    have hl_idx := slice_index_usize_eq3 lanes j hj_lt
    let w := words.val[j.val]!
    let lane := lanes.val[j.val]!
    obtain ⟨we, b, hwe, hb, hb_bytes⟩ :=
      word_value_lane_bytes_eq platform w lane index (hword_len j.val hj_lt)
    let widthU : Usize := if lane < 26#usize then 4#usize else 16#usize
    have hwidthU : widthU.val = laneWidth lane := by
      dsimp [widthU, laneWidth]
      by_cases h26 : lane.val < 26
      · have : lane < 26#usize := by show lane.val < (26#usize).val; omega
        simp [this, h26, h4v]
      · have : ¬ (lane < 26#usize) := by intro h; have : lane.val < (26#usize).val := h; omega
        simp [this, h26, h16v]
    have hrow_split := rowWidth_drop_cons lanes.val j.val hj_lt
    have hat_split : atPos.val + laneWidth lane + rowWidth (lanes.val.drop (j.val + 1)) ≤ 480 := by
      dsimp only [lane]; rw [hrow_split] at hat; omega
    have hw_le32 : widthU.val ≤ 32 := by
      rw [hwidthU]; dsimp [laneWidth]; split <;> omega
    let hi := Usize.wrapping_add atPos widthU
    have hhi : hi.val = atPos.val + widthU.val :=
      usize_add_val3 platform atPos widthU (by rw [hwidthU]; omega)
    have hord : atPos ≤ hi := by show atPos.val ≤ hi.val; omega
    have hbd : hi ≤ 480#usize := by show hi.val ≤ (480#usize).val; rw [h480v, hhi, hwidthU]; omega
    obtain ⟨s1, hs1, hs1_val⟩ := array32_slice_take platform b widthU hw_le32
    obtain ⟨⟨sl, back⟩, indexed, _, length, writeback⟩ := I2.spec_return7 _ _
      (Array.index_mut_SliceIndexRangeUsizeSlice.step buf { start := atPos, «end» := hi } hord hbd)
    have hlen_b : b.val.length = 32 := by
      have h32v : (32#usize).val = 32 := rfl
      simpa [h32v] using b.property
    have hs1_len : s1.val.length = widthU.val := by
      rw [hs1_val, List.length_take]; omega
    have lens : sl.len = s1.len := by
      apply UScalar.eq_of_val_eq
      have : sl.len.val = hi.val - atPos.val := by simpa [Slice.len, Slice.length] using length
      have : s1.len.val = widthU.val := by simpa [Slice.len, Slice.length] using hs1_len
      omega
    have copied : core.slice.Slice.copy_from_slice core.marker.CopyU8 sl s1 = ok s1 := by
      simp only [core.slice.Slice.copy_from_slice, lens, ite_true]
    let buf1 := buf.setSlice! atPos.val s1.val
    have written : back s1 = buf1 := by
      apply Aeneas.Std.Array.ext
      simpa only [buf1, Array.setSlice!_val] using writeback s1
    let j1 := Usize.wrapping_add j 1#usize
    have hj1 : j1.val = j.val + 1 := by
      have hjl_max : lanes.val.length ≤ Usize.max := lanes.property
      have hms : Usize.max < UScalar.size .Usize := by
        rw [← PlatformWord.uscalar_usize_max_eq_usize_max, UScalar.max, UScalar.size_def]
        have := PlatformWord.two_pow_32_le_two_pow_usize_numBits
        omega
      rw [Usize.wrapping_add_val_eq, h1v]
      exact Nat.mod_eq_of_lt (by omega)
    have hstep : host_commitment.leaf_row_bytes_loop.body words lanes index buf atPos j =
        ok (ControlFlow.cont (buf1, hi, j1)) := by
      unfold host_commitment.leaf_row_bytes_loop.body
      have hwidth_if : (if lanes.val[j.val]! < 26#usize then ok 4#usize else ok 16#usize) = ok widthU := by
        dsimp [widthU, lane]; split <;> rfl
      dsimp only [w] at hwe
      simp only [hlt, ↓reduceIte, hw_idx, bind_tc_eq, bind_ok, hwe, hb, hl_idx, hwidth_if,
        lift, bind_tc_ok, hi, indexed, Aeneas.Std.uncurry, hs1, copied, written, j1]
    obtain ⟨atOut, bufOut, hloop1, hatOut, hbytesOut⟩ :=
      ih (by omega) j1 (by omega) buf1 hi (by rw [hhi, hwidthU, hj1]; omega)
    refine ⟨atOut, bufOut, ?_, ?_, ?_⟩
    · unfold host_commitment.leaf_row_bytes_loop
      rw [loop]; simp only [hstep, bind_ok]; exact hloop1
    · rw [hatOut, hhi, hwidthU, hj1, hrow_split]; dsimp only [lane]; omega
    · have hbuf1_take : buf1.val.take hi.val = buf.val.take atPos.val ++ s1.val := by
        have hlen_buf : buf.val.length = 480 := by simpa [h480v] using buf.property
        simp only [buf1, Array.setSlice!_val, List.setSlice!, hhi]
        have hmin : min s1.val.length (buf.val.length - atPos.val) = widthU.val := by
          rw [hs1_len, hlen_buf]; rw [hwidthU] at *; omega
        rw [hmin, List.take_of_length_le (by omega : s1.val.length ≤ widthU.val)]
        have htake1 : (buf.val.take atPos.val).length = atPos.val := by
          rw [List.length_take]; omega
        have hlen12 : (buf.val.take atPos.val ++ s1.val).length = atPos.val + widthU.val := by
          simp [htake1, hs1_len]
        rw [List.take_append, hlen12, Nat.sub_self, List.take_zero, List.append_nil,
          List.take_of_length_le (le_of_eq hlen12)]
      rw [hbytesOut, hbuf1_take, List.map_append, List.append_assoc]
      congr 1
      rw [hs1_val, hwidthU, hb_bytes]
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp [w, lane, hj1, Nat.add_assoc, Nat.add_comm]

private theorem leaf_bytes_loop_eq (platform : I1.PlatformWord64)
    (words : Slice host_commitment.Word) (lanes : Slice Usize) (u : Usize) (hu : u.val < 2 ^ 18)
    (hwlen : lanes.val.length ≤ words.val.length)
    (hrow4 : 4 * rowWidth lanes.val ≤ 480)
    (hword_len : ∀ j, j < lanes.val.length →
      match words.val[j]! with
      | .Base v => 2 ^ 20 ≤ v.val.length
      | .Secure v => 2 ^ 20 ≤ v.val.length) :
    ∀ (k : Nat) (hk : k ≤ 4) (s : Usize) (hs : s.val = 4 - k)
      (buf : Array U8 480#usize) (atPos : Usize)
      (hat : atPos.val = s.val * rowWidth lanes.val),
      ∃ (bufOut : Array U8 480#usize) (atOut : Usize),
        host_commitment.leaf_bytes_loop words lanes u buf atPos s = ok (bufOut, atOut) ∧
        atOut.val = 4 * rowWidth lanes.val ∧
        (bufOut.val.take atOut.val).map sourceByte =
          (buf.val.take atPos.val).map sourceByte ++
          (List.range k).flatMap (fun r =>
            (List.range lanes.val.length).flatMap (fun j =>
              laneWordBytes words.val[j]! lanes.val[j]! (4 * u.val + (s.val + r)))) := by
  intro k
  induction k with
  | zero =>
    intro hk s hs buf atPos hat
    have h4v : (4#usize).val = 4 := rfl
    have hnotlt : ¬ (s < 4#usize) := by
      intro h; have : s.val < (4#usize).val := h; omega
    refine ⟨buf, atPos, ?_, by rw [hat, hs], by simp⟩
    unfold host_commitment.leaf_bytes_loop
    rw [loop]
    simp [host_commitment.leaf_bytes_loop.body, hnotlt]
  | succ m ih =>
    intro hk s hs buf atPos hat
    have h4v : (4#usize).val = 4 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have h0v : (0#usize).val = 0 := rfl
    have hs_lt : s.val < 4 := by omega
    have hlt : s < 4#usize := by show s.val < (4#usize).val; omega
    let i4u := Usize.wrapping_mul 4#usize u
    have hi4u : i4u.val = 4 * u.val := by
      simpa [i4u, h4v] using usize_mul_val3 platform 4#usize u (by rw [h4v]; omega)
    let idx := Usize.wrapping_add i4u s
    have hidx : idx.val = 4 * u.val + s.val := by
      simpa [idx, hi4u] using usize_add_val3 platform i4u s (by rw [hi4u]; omega)
    have hidx_lt : idx.val < 2 ^ 20 := by omega
    have hwl : ∀ j, j < lanes.val.length →
        match words.val[j]! with
        | .Base v => idx.val < v.val.length
        | .Secure v => idx.val < v.val.length := fun j hj => by
      have h := hword_len j hj
      cases hw : words.val[j]! with
      | Base v => rw [hw] at h; omega
      | Secure v => rw [hw] at h; omega
    obtain ⟨at1, buf1, hrow_ok, hat1, hrow_bytes⟩ :=
      leaf_row_bytes_loop_eq platform words lanes idx hwlen hwl
        lanes.val.length (le_refl _) 0#usize (by omega) buf atPos
        (by rw [h0v, List.drop_zero, hat]; have : s.val + 1 ≤ 4 := by omega
            have : (s.val + 1) * rowWidth lanes.val ≤ 4 * rowWidth lanes.val :=
              Nat.mul_le_mul_right _ this
            have : s.val * rowWidth lanes.val + rowWidth lanes.val = (s.val + 1) * rowWidth lanes.val := by
              rw [Nat.add_mul, Nat.one_mul]
            omega)
    let s1 := Usize.wrapping_add s 1#usize
    have hs1 : s1.val = s.val + 1 := by
      simpa [s1, h1v] using usize_add_val3 platform s 1#usize (by rw [h1v]; omega)
    have hat1_eq : at1.val = s1.val * rowWidth lanes.val := by
      rw [hat1, h0v, List.drop_zero, hat, hs1, Nat.add_mul, Nat.one_mul]
    have hstep : host_commitment.leaf_bytes_loop.body words lanes u buf atPos s =
        ok (ControlFlow.cont (buf1, at1, s1)) := by
      unfold host_commitment.leaf_bytes_loop.body host_commitment.leaf_row_bytes
      simp only [hlt, ↓reduceIte, lift, bind_tc_ok, i4u, idx, hrow_ok, bind_tc_eq, bind_ok,
        Aeneas.Std.uncurry, s1]
    obtain ⟨bufOut, atOut, hloop1, hatOut, hbytesOut⟩ :=
      ih (by omega) s1 (by omega) buf1 at1 hat1_eq
    refine ⟨bufOut, atOut, ?_, hatOut, ?_⟩
    · unfold host_commitment.leaf_bytes_loop
      rw [loop]; simp only [hstep, bind_ok]; exact hloop1
    · rw [hbytesOut, hrow_bytes, h0v, hidx, List.append_assoc]
      congr 1
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp [hs1, Nat.add_assoc, Nat.add_comm]

/-- General theorem for Fact 3: for EVERY fibre `u < 2^18`, `host_commitment.leaf_bytes`
sliced to `0..len` emits `fibreModelBytes words lanes u.val`, whenever `lanes.length ≤ words.length`,
`4 * rowWidth lanes ≤ 480`, and each word vector has length `≥ 2^20`. -/
theorem leaf_bytes_matches_model_general (platform : I1.PlatformWord64)
    (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (hwlen : lanes.val.length ≤ words.val.length)
    (hrow4 : 4 * rowWidth lanes.val ≤ 480)
    (hword_len : ∀ j, j < lanes.val.length →
      match words.val[j]! with
      | .Base v => 2 ^ 20 ≤ v.val.length
      | .Secure v => 2 ^ 20 ≤ v.val.length)
    (d : PModel.Input)
    (hmodel : ∀ u, u < 2 ^ 18 → fibreModelBytes words lanes u = d.payload u) :
    FibrePayloadMatchesModel lanes words d := by
  intro u hu
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨bufOut, atOut, hloop, hatOut, hbytesOut⟩ :=
    leaf_bytes_loop_eq platform words lanes u hu hwlen hrow4 hword_len
      4 (le_refl 4) 0#usize (by omega) (Array.repeat 480#usize 0#u8) 0#usize (by simp [h0v])
  obtain ⟨sl, hsl, hsl_val⟩ := array480_slice_take platform bufOut atOut (by omega)
  refine ⟨(bufOut, atOut), sl, ?_, hsl, ?_⟩
  · unfold host_commitment.leaf_bytes; exact hloop
  · rw [hsl_val, hbytesOut, h0v]
    simp only [List.take_zero, List.map_nil, List.nil_append, Nat.zero_add]
    rw [← hmodel u.val hu]
    unfold fibreModelBytes
    simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, Fin.val_zero, Fin.val_succ, List.append_assoc]

/-- Fact 3 specialization for **C1** (Stage 5): 26 canonical base M31 columns + 1 canonical QM31
extension column (`lanes.length = 27`, first 26 lanes `< 26`, lane 26 `≥ 26`; 120 bytes/row × 4 = 480). -/
theorem fibre_payload_matches_model_c1 (platform : I1.PlatformWord64)
    (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (hlen : lanes.val.length = 27) (hwlen : 27 ≤ words.val.length)
    (hbase_lane : ∀ j, j < 26 → lanes.val[j]!.val < 26)
    (hsec_lane : 26 ≤ lanes.val[26]!.val)
    (hbase_word : ∀ j, j < 26 → ∃ v : alloc.vec.Vec aspis_core.field.M31,
      words.val[j]! = .Base v ∧ 2 ^ 20 ≤ v.val.length)
    (hsec_word : ∃ v : alloc.vec.Vec aspis_core.field.QM31,
      words.val[26]! = .Secure v ∧ 2 ^ 20 ≤ v.val.length)
    (d : PModel.Input)
    (hmodel : ∀ u, u < 2 ^ 18 → fibreModelBytes words lanes u = d.payload u) :
    FibrePayloadMatchesModel lanes words d := by
  have hrow : rowWidth lanes.val = 120 := by
    have hsum : ∀ (k : Nat), k ≤ 26 →
        ((lanes.val.take k).map laneWidth).sum = 4 * k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm26 : m < lanes.val.length := by omega
        rw [List.take_succ_eq_append_getElem hm26, List.map_append, List.sum_append, ih (by omega)]
        have hl : laneWidth lanes.val[m] = 4 := by
          have h := hbase_lane m (by omega)
          rw [getElem!_pos lanes.val m hm26] at h
          simp [laneWidth, h]
        simp [hl]; omega
    have hsplit : lanes.val = lanes.val.take 26 ++ [lanes.val[26]!] := by
      have h27 : lanes.val.take 27 = lanes.val := List.take_of_length_le (by omega)
      conv_lhs => rw [← h27]
      rw [List.take_succ_eq_append_getElem (by omega), getElem!_pos lanes.val 26 (by omega)]
    unfold rowWidth
    rw [hsplit, List.map_append, List.sum_append, hsum 26 (le_refl 26)]
    have hl26 : laneWidth lanes.val[26]! = 16 := by
      unfold laneWidth; rw [if_neg (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hl26]
    omega
  apply leaf_bytes_matches_model_general platform lanes words (by omega) (by omega) _ d hmodel
  intro j hj
  by_cases hj26 : j < 26
  · obtain ⟨v, hv, hvl⟩ := hbase_word j hj26
    rw [hv]; exact hvl
  · have hj_eq : j = 26 := by omega
    subst hj_eq
    obtain ⟨v, hv, hvl⟩ := hsec_word
    rw [hv]; exact hvl

/-- Fact 3 specialization for **C2** (Stage 6): 2 canonical QM31 extension columns
(`lanes.length = 2`, both lanes `≥ 26`; 32 bytes/row × 4 = 128 ≤ 480). -/
theorem fibre_payload_matches_model_c2 (platform : I1.PlatformWord64)
    (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (hlen : lanes.val.length = 2) (hwlen : 2 ≤ words.val.length)
    (hsec_lane : ∀ j, j < 2 → 26 ≤ lanes.val[j]!.val)
    (hsec_word : ∀ j, j < 2 → ∃ v : alloc.vec.Vec aspis_core.field.QM31,
      words.val[j]! = .Secure v ∧ 2 ^ 20 ≤ v.val.length)
    (d : PModel.Input)
    (hmodel : ∀ u, u < 2 ^ 18 → fibreModelBytes words lanes u = d.payload u) :
    FibrePayloadMatchesModel lanes words d := by
  have hrow : rowWidth lanes.val = 32 := by
    have hsplit : lanes.val = [lanes.val[0]!, lanes.val[1]!] := by
      cases hl : lanes.val with
      | nil => simp [hl] at hlen
      | cons a tl =>
        cases tl with
        | nil => simp [hl] at hlen
        | cons b tl2 =>
          cases tl2 with
          | nil => simp
          | cons c tl3 => simp [hl] at hlen
    unfold rowWidth
    rw [hsplit]
    have h0 : laneWidth lanes.val[0]! = 16 := by
      have := hsec_lane 0 (by omega); unfold laneWidth; rw [if_neg (by omega)]
    have h1 : laneWidth lanes.val[1]! = 16 := by
      have := hsec_lane 1 (by omega); unfold laneWidth; rw [if_neg (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1]
    omega
  apply leaf_bytes_matches_model_general platform lanes words (by omega) (by omega) _ d hmodel
  intro j hj
  obtain ⟨v, hv, hvl⟩ := hsec_word j (by omega)
  rw [hv]; exact hvl

#print axioms leaf_bytes_matches_model_general
#print axioms fibre_payload_matches_model_c1
#print axioms fibre_payload_matches_model_c2
end PTOP.R2L.Facts
end
