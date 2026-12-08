import R2LS8CompactValues
import PlatformWord

/-!
# Stage 8 Compact Publication — Query Openings (`R2LS8PublishOpenings`)

Proves `append_query_openings_spec`: `prover.append_query_openings` appends
`(assemble8 o op qs).openings.flatMap queryOpeningBytes` (18,304 bytes = 22 × 832 bytes)
from `hI.c1_values`, `hI.c2_values`, `CommitmentWordsLenOk`, and `w8.val2`/`w8.val3`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Stages PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.X8 PTOP.R2L.S57

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local instance : Inhabited aspis_core.field.M31 := ⟨aspis_core.field.M31.ZERO⟩
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited host_commitment.Word :=
  ⟨host_commitment.Word.Base (alloc.vec.Vec.new aspis_core.field.M31)⟩
local instance : Inhabited (Array U8 32#usize) := ⟨Array.repeat 32#usize 0#u8⟩
local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 29#usize) :=
  ⟨Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO⟩

/-! ## 6. `prover.append_query_openings` Specification -/

private theorem lt_usize_pow (_platform : I1.PlatformWord64) (n : Nat) (h : n < 2 ^ 32) :
    n < 2 ^ UScalarTy.Usize.numBits :=
  PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 h

private theorem m31_rem_P_spec (m : aspis_core.field.M31) :
    ∃ r : aspis_core.field.M31,
      m % aspis_core.field.P = ok r ∧
      r.val = m.val % 2147483647 := by
  have hP : aspis_core.field.P.val = 2147483647 := by
    unfold aspis_core.field.P; decide
  obtain ⟨r, hr, hrv⟩ := u32_rem_ok_pub m aspis_core.field.P (by omega)
  exact ⟨r, hr, by rw [hrv, hP]⟩

private theorem word_value_to_le_bytes_take4 (platform : I1.PlatformWord64)
    (w : host_commitment.Word) (lane : Usize) (idx : Usize)
    (hlen : match w with | .Base v => v.val.length = 2 ^ 20 | .Secure v => v.val.length = 2 ^ 20)
    (hidx : idx.val < 2 ^ 20)
    (hlane : lane.val < 26) :
    ∃ we a sub,
      host_commitment.Word.value w idx = ok we ∧
      aspis_core.field.wide_exact.WideExact.to_le_bytes we = ok a ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := 4#usize } = ok sub ∧
      sub.val.map sourceByte = laneWordBytes w lane idx.val := by
  have h4v : (4#usize).val = 4 := rfl
  cases w with
  | Base v =>
    dsimp only at hlen
    have hvlen : v.val.length = 2 ^ 20 := hlen
    have hvidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v idx =
        ok v.val[idx.val]! := vec_index_usize_pub v idx (by omega)
    obtain ⟨m', hm', hm'v⟩ := m31_rem_P_spec v.val[idx.val]!
    have h0P : (0#u32 : U32) % aspis_core.field.P = ok 0#u32 := by
      obtain ⟨r, hr, hrv⟩ := m31_rem_P_spec 0#u32
      rw [hr]; congr 1; apply UScalar.eq_of_val_eq
      have : (0#u32).val = 0 := rfl
      omega
    have hm'_rem : m' % aspis_core.field.P = ok m' := by
      obtain ⟨r, hr, hrv⟩ := m31_rem_P_spec m'
      rw [hr]; congr 1; apply UScalar.eq_of_val_eq
      rw [hrv, hm'v, Nat.mod_mod]
    let we : aspis_core.field.wide_exact.WideExact :=
      { c0 := { c0 := { a := m', b := 0#u32 }, c1 := { a := 0#u32, b := 0#u32 } },
        c1 := aspis_core.field.QM31.ZERO }
    have hwe_ok : host_commitment.Word.value (host_commitment.Word.Base v) idx = ok we := by
      unfold host_commitment.Word.value
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
        aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
        aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
        aspis_core.field.CM31.from_m31 aspis_core.field.QM31.from_cm31
        aspis_core.field.wide_exact.WideExact.from_qm31
        aspis_core.field.wide_exact.canonical_qm31
        aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
      simp only [hvidx, bind_ok, hm', hm'_rem, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO,
        h0P]
      rfl
    obtain ⟨a, ha, hamap⟩ := wide_exact_to_le_bytes_eq platform we
    obtain ⟨sub, hsub, hsubval⟩ := array_index_range_to_u8 a 4#usize
      (by rw [a.property, h4v, show (32#usize).val = 32 from rfl]; omega)
    refine ⟨we, a, sub, hwe_ok, ha, hsub, ?_⟩
    rw [hsubval, h4v, List.map_take, hamap]
    unfold laneWordBytes
    simp only [hlane, ↓reduceIte]
    rw [show List.finRange 8 = ⟨0, by omega⟩ :: (List.finRange 8).tail from rfl, List.flatMap_cons]
    rw [List.take_left' (by simp [le])]
    simp only [we, wideExactLimb, hm'v]
    have hget : ∀ (inst : Inhabited aspis_core.field.M31),
        @GetElem?.getElem! (List aspis_core.field.M31) Nat aspis_core.field.M31 _ _ inst v.val idx.val =
          v.val[idx.val]'(by omega) := fun inst => by
      letI := inst; exact getElem!_pos v.val idx.val (by omega)
    simp only [hget]
  | Secure v =>
    dsimp only at hlen
    have hvlen : v.val.length = 2 ^ 20 := hlen
    have hvidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31) v idx =
        ok v.val[idx.val]! := vec_index_usize_pub v idx (by omega)
    set q := v.val[idx.val]!
    obtain ⟨m0, hm0, hm0v⟩ := m31_rem_P_spec q.c0.a
    obtain ⟨m1, hm1, hm1v⟩ := m31_rem_P_spec q.c0.b
    obtain ⟨m2, hm2, hm2v⟩ := m31_rem_P_spec q.c1.a
    obtain ⟨m3, hm3, hm3v⟩ := m31_rem_P_spec q.c1.b
    let we : aspis_core.field.wide_exact.WideExact :=
      { c0 := { c0 := { a := m0, b := m1 }, c1 := { a := m2, b := m3 } },
        c1 := aspis_core.field.QM31.ZERO }
    have hwe_ok : host_commitment.Word.value (host_commitment.Word.Secure v) idx = ok we := by
      unfold host_commitment.Word.value
        aspis_core.field.wide_exact.WideExact.from_qm31
        aspis_core.field.wide_exact.canonical_qm31
        aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
      simp only [hvidx, bind_ok, hm0, hm1, hm2, hm3]
      rfl
    obtain ⟨a, ha, hamap⟩ := wide_exact_to_le_bytes_eq platform we
    obtain ⟨sub, hsub, hsubval⟩ := array_index_range_to_u8 a 4#usize
      (by rw [a.property, h4v, show (32#usize).val = 32 from rfl]; omega)
    refine ⟨we, a, sub, hwe_ok, ha, hsub, ?_⟩
    rw [hsubval, h4v, List.map_take, hamap]
    unfold laneWordBytes
    simp only [hlane, ↓reduceIte]
    rw [show List.finRange 8 = ⟨0, by omega⟩ :: (List.finRange 8).tail from rfl, List.flatMap_cons]
    rw [List.take_left' (by simp [le])]
    simp only [we, wideExactLimb, hm0v, q]
    have hget : ∀ (inst : Inhabited aspis_core.field.QM31),
        @GetElem?.getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _ inst v.val idx.val =
          v.val[idx.val]'(by omega) := fun inst => by
      letI := inst; exact getElem!_pos v.val idx.val (by omega)
    simp only [hget]
    rfl

private theorem word_value_to_le_bytes_take16 (platform : I1.PlatformWord64)
    (w : host_commitment.Word) (lane : Usize) (idx : Usize)
    (hlen : match w with | .Base v => v.val.length = 2 ^ 20 | .Secure v => v.val.length = 2 ^ 20)
    (hidx : idx.val < 2 ^ 20)
    (hlane : ¬(lane.val < 26)) :
    ∃ we a sub,
      host_commitment.Word.value w idx = ok we ∧
      aspis_core.field.wide_exact.WideExact.to_le_bytes we = ok a ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := 16#usize } = ok sub ∧
      sub.val.map sourceByte = laneWordBytes w lane idx.val := by
  have h16v : (16#usize).val = 16 := rfl
  cases w with
  | Base v =>
    dsimp only at hlen
    have hvlen : v.val.length = 2 ^ 20 := hlen
    have hvidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v idx =
        ok v.val[idx.val]! := vec_index_usize_pub v idx (by omega)
    obtain ⟨m', hm', hm'v⟩ := m31_rem_P_spec v.val[idx.val]!
    have h0P : (0#u32 : U32) % aspis_core.field.P = ok 0#u32 := by
      obtain ⟨r, hr, hrv⟩ := m31_rem_P_spec 0#u32
      rw [hr]; congr 1; apply UScalar.eq_of_val_eq
      have : (0#u32).val = 0 := rfl
      omega
    have hm'_rem : m' % aspis_core.field.P = ok m' := by
      obtain ⟨r, hr, hrv⟩ := m31_rem_P_spec m'
      rw [hr]; congr 1; apply UScalar.eq_of_val_eq
      rw [hrv, hm'v, Nat.mod_mod]
    let we : aspis_core.field.wide_exact.WideExact :=
      { c0 := { c0 := { a := m', b := 0#u32 }, c1 := { a := 0#u32, b := 0#u32 } },
        c1 := aspis_core.field.QM31.ZERO }
    have hwe_ok : host_commitment.Word.value (host_commitment.Word.Base v) idx = ok we := by
      unfold host_commitment.Word.value
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
        aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
        aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
        aspis_core.field.CM31.from_m31 aspis_core.field.QM31.from_cm31
        aspis_core.field.wide_exact.WideExact.from_qm31
        aspis_core.field.wide_exact.canonical_qm31
        aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
      simp only [hvidx, bind_ok, hm', hm'_rem, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO,
        h0P]
      rfl
    obtain ⟨a, ha, hamap⟩ := wide_exact_to_le_bytes_eq platform we
    obtain ⟨sub, hsub, hsubval⟩ := array_index_range_to_u8 a 16#usize
      (by rw [a.property, h16v, show (32#usize).val = 32 from rfl]; omega)
    refine ⟨we, a, sub, hwe_ok, ha, hsub, ?_⟩
    rw [hsubval, h16v, List.map_take, hamap]
    unfold laneWordBytes
    simp only [hlane, ↓reduceIte]
    rw [show List.finRange 8 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] ++
        [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩] from rfl,
        List.flatMap_append]
    rw [List.take_left' (by simp [le])]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, we, wideExactLimb, hm'v,
      List.append_assoc]
    have h0v : (0#u32).val = 0 := rfl
    have hget : ∀ (inst : Inhabited aspis_core.field.M31),
        @GetElem?.getElem! (List aspis_core.field.M31) Nat aspis_core.field.M31 _ _ inst v.val idx.val =
          v.val[idx.val]'(by omega) := fun inst => by
      letI := inst; exact getElem!_pos v.val idx.val (by omega)
    simp only [h0v, hget]
    congr 1
  | Secure v =>
    dsimp only at hlen
    have hvlen : v.val.length = 2 ^ 20 := hlen
    have hvidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31) v idx =
        ok v.val[idx.val]! := vec_index_usize_pub v idx (by omega)
    set q := v.val[idx.val]!
    obtain ⟨m0, hm0, hm0v⟩ := m31_rem_P_spec q.c0.a
    obtain ⟨m1, hm1, hm1v⟩ := m31_rem_P_spec q.c0.b
    obtain ⟨m2, hm2, hm2v⟩ := m31_rem_P_spec q.c1.a
    obtain ⟨m3, hm3, hm3v⟩ := m31_rem_P_spec q.c1.b
    let we : aspis_core.field.wide_exact.WideExact :=
      { c0 := { c0 := { a := m0, b := m1 }, c1 := { a := m2, b := m3 } },
        c1 := aspis_core.field.QM31.ZERO }
    have hwe_ok : host_commitment.Word.value (host_commitment.Word.Secure v) idx = ok we := by
      unfold host_commitment.Word.value
        aspis_core.field.wide_exact.WideExact.from_qm31
        aspis_core.field.wide_exact.canonical_qm31
        aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
      simp only [hvidx, bind_ok, hm0, hm1, hm2, hm3]
      rfl
    obtain ⟨a, ha, hamap⟩ := wide_exact_to_le_bytes_eq platform we
    obtain ⟨sub, hsub, hsubval⟩ := array_index_range_to_u8 a 16#usize
      (by rw [a.property, h16v, show (32#usize).val = 32 from rfl]; omega)
    refine ⟨we, a, sub, hwe_ok, ha, hsub, ?_⟩
    rw [hsubval, h16v, List.map_take, hamap]
    unfold laneWordBytes
    simp only [hlane, ↓reduceIte]
    rw [show List.finRange 8 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] ++
        [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩] from rfl,
        List.flatMap_append]
    rw [List.take_left' (by simp [le])]
    simp only [show List.finRange 4 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] from rfl,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, we, wideExactLimb, hm0v, hm1v, hm2v, hm3v, q]
    have hget : ∀ (inst : Inhabited aspis_core.field.QM31),
        @GetElem?.getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _ inst v.val idx.val =
          v.val[idx.val]'(by omega) := fun inst => by
      letI := inst; exact getElem!_pos v.val idx.val (by omega)
    simp only [hget]

abbrev OpeningVals := Array (Array aspis_core.field.wide_exact.WideExact 29#usize) 4#usize

theorem opening_values_spec (platform : I1.PlatformWord64)
    (c : host_commitment.Commitment)
    (hlen_eq : c.words.val.length = c.lanes.val.length)
    (hwlen : CommitmentWordsLenOk c)
    (hlanes_lt : ∀ l ∈ c.lanes.val, l.val < 29)
    (hlanes_nodup : c.lanes.val.Nodup)
    (atPos : Usize) (hat : atPos.val + 3 < 2 ^ 20) :
    ∀ (rem : Nat) (j : Usize) (vals : OpeningVals),
      j.val + rem = c.lanes.val.length →
      ∃ vals' : OpeningVals,
        host_commitment.opening_values c atPos vals j = ok vals' ∧
        (∀ s : Fin 4, ∀ k : Nat, k < c.lanes.val.length → j.val ≤ k →
          host_commitment.Word.value c.words.val[k]!
            (Usize.wrapping_add atPos (Usize.ofNatCore s.val (lt_usize_pow platform _ (by omega)))) =
          ok (vals'.val[s.val]!).val[(c.lanes.val[k]!).val]!) ∧
        (∀ s : Fin 4, ∀ lane : Nat, lane < 29 →
          (∀ k, j.val ≤ k → k < c.lanes.val.length → (c.lanes.val[k]!).val ≠ lane) →
          (vals'.val[s.val]!).val[lane]! = (vals.val[s.val]!).val[lane]!) := by
  intro rem
  induction rem with
  | zero =>
      intro j vals hjr
      have hjeq : j = alloc.vec.Vec.len c.lanes := by
        apply UScalar.eq_of_val_eq
        change j.val = c.lanes.val.length; omega
      rw [host_commitment.opening_values]
      simp only [hjeq, ↓reduceIte]
      exact ⟨vals, rfl, fun _ _ hk hjk => by change c.lanes.val.length ≤ _ at hjk; exact absurd hk (Nat.not_lt.mpr hjk), fun _ _ _ _ => rfl⟩
  | succ rem ih =>
      intro j vals hjr
      have hjlt : j.val < c.lanes.val.length := by omega
      have hjne : j ≠ alloc.vec.Vec.len c.lanes := by
        intro h; have := congrArg UScalar.val h; change j.val = c.lanes.val.length at this; omega
      have hlane_ok := vec_index_usize_pub c.lanes j hjlt
      have hword_ok := vec_index_usize_pub c.words j (by omega)
      set lane := c.lanes.val[j.val]!
      set w := c.words.val[j.val]!
      have hlane_lt : lane.val < 29 := hlanes_lt lane (by
        change c.lanes.val[j.val]! ∈ c.lanes.val
        rw [getElem!_pos c.lanes.val j.val hjlt]; exact List.getElem_mem _)
      have hw_mem : w ∈ c.words.val := by
        change c.words.val[j.val]! ∈ c.words.val
        rw [getElem!_pos c.words.val j.val (by omega)]; exact List.getElem_mem _
      have hw_len := hwlen w hw_mem
      have hval_ok : ∀ s : Fin 4, ∃ we,
          host_commitment.Word.value w
            (Usize.wrapping_add atPos (Usize.ofNatCore s.val (lt_usize_pow platform _ (by omega)))) = ok we := by
        intro s
        have hs4 : s.val < 4 := s.isLt
        have had : (Usize.wrapping_add atPos (Usize.ofNatCore s.val (lt_usize_pow platform _ (by omega)))).val = atPos.val + s.val := by
          exact (usize_add_val_pub platform _ _ (by simp [Usize.ofNatCore_val_eq]; omega)).trans
            (by simp [Usize.ofNatCore_val_eq])
        by_cases hlt26 : lane.val < 26
        · obtain ⟨we, _, _, hwe, _, _, _⟩ := word_value_to_le_bytes_take4 platform w lane _
            hw_len (by rw [had]; omega) hlt26
          exact ⟨we, hwe⟩
        · obtain ⟨we, _, _, hwe, _, _, _⟩ := word_value_to_le_bytes_take16 platform w lane _
            hw_len (by rw [had]; omega) hlt26
          exact ⟨we, hwe⟩
      have h0_eq : Usize.wrapping_add atPos (Usize.ofNatCore 0 (lt_usize_pow platform _ (by omega))) = atPos := by
        apply UScalar.eq_of_val_eq
        exact (usize_add_val_pub platform _ _ (by simp [Usize.ofNatCore_val_eq]; omega)).trans
          (by simp [Usize.ofNatCore_val_eq])
      have h1_eq : Usize.ofNatCore 1 (lt_usize_pow platform _ (by omega)) = 1#usize := by
        apply UScalar.eq_of_val_eq; rw [Usize.ofNatCore_val_eq]; rfl
      have h2_eq : Usize.ofNatCore 2 (lt_usize_pow platform _ (by omega)) = 2#usize := by
        apply UScalar.eq_of_val_eq; rw [Usize.ofNatCore_val_eq]; rfl
      have h3_eq : Usize.ofNatCore 3 (lt_usize_pow platform _ (by omega)) = 3#usize := by
        apply UScalar.eq_of_val_eq; rw [Usize.ofNatCore_val_eq]; rfl
      obtain ⟨we0, hwe0⟩ := hval_ok ⟨0, by omega⟩
      obtain ⟨we1, hwe1⟩ := hval_ok ⟨1, by omega⟩
      obtain ⟨we2, hwe2⟩ := hval_ok ⟨2, by omega⟩
      obtain ⟨we3, hwe3⟩ := hval_ok ⟨3, by omega⟩
      rw [h0_eq] at hwe0
      rw [h1_eq] at hwe1
      rw [h2_eq] at hwe2
      rw [h3_eq] at hwe3
      have h4v_arr : (4#usize).val = 4 := rfl
      have h29v_arr : (29#usize).val = 29 := rfl
      have hvals_len : vals.val.length = 4 := vals.property.trans h4v_arr
      have him0 := Array.index_mut_usize_spec vals 0#usize (by
        have h0v : (0#usize).val = 0 := rfl
        simp [Array.length, hvals_len, h0v])
      obtain ⟨⟨a0, back0⟩, hback0, ha0_eq, hback0_eq⟩ := I2.spec_to_ok29 him0
      obtain ⟨a0', ha0', ha0'val⟩ := array_update_pub a0 lane we0 (by
        have := a0.property.trans h29v_arr; omega)
      set vals1 := back0 a0'
      have hvals1_val : vals1.val = vals.val.set 0 a0' := by
        have h0v : (0#usize).val = 0 := rfl
        simpa [vals1, Array.set_val_eq, h0v] using congrArg (fun f => (f a0').val) hback0_eq
      have him1 := Array.index_mut_usize_spec vals1 1#usize (by
        have h1v : (1#usize).val = 1 := rfl
        simp [Array.length, hvals1_val, hvals_len, h1v])
      obtain ⟨⟨a1, back1⟩, hback1, ha1_eq, hback1_eq⟩ := I2.spec_to_ok29 him1
      obtain ⟨a1', ha1', ha1'val⟩ := array_update_pub a1 lane we1 (by
        have := a1.property.trans h29v_arr; omega)
      set vals2 := back1 a1'
      have hvals2_val : vals2.val = vals1.val.set 1 a1' := by
        have h1v : (1#usize).val = 1 := rfl
        simpa [vals2, Array.set_val_eq, h1v] using congrArg (fun f => (f a1').val) hback1_eq
      have him2 := Array.index_mut_usize_spec vals2 2#usize (by
        have h2v : (2#usize).val = 2 := rfl
        simp [Array.length, hvals2_val, hvals1_val, hvals_len, h2v])
      obtain ⟨⟨a2, back2⟩, hback2, ha2_eq, hback2_eq⟩ := I2.spec_to_ok29 him2
      obtain ⟨a2', ha2', ha2'val⟩ := array_update_pub a2 lane we2 (by
        have := a2.property.trans h29v_arr; omega)
      set vals3 := back2 a2'
      have hvals3_val : vals3.val = vals2.val.set 2 a2' := by
        have h2v : (2#usize).val = 2 := rfl
        simpa [vals3, Array.set_val_eq, h2v] using congrArg (fun f => (f a2').val) hback2_eq
      have him3 := Array.index_mut_usize_spec vals3 3#usize (by
        have h3v : (3#usize).val = 3 := rfl
        simp [Array.length, hvals3_val, hvals2_val, hvals1_val, hvals_len, h3v])
      obtain ⟨⟨a3, back3⟩, hback3, ha3_eq, hback3_eq⟩ := I2.spec_to_ok29 him3
      obtain ⟨a3', ha3', ha3'val⟩ := array_update_pub a3 lane we3 (by
        have := a3.property.trans h29v_arr; omega)
      set vals4 := back3 a3'
      have hvals4_val : vals4.val = vals3.val.set 3 a3' := by
        have h3v : (3#usize).val = 3 := rfl
        simpa [vals4, Array.set_val_eq, h3v] using congrArg (fun f => (f a3').val) hback3_eq
      have hj1v : (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
        have h1v : (1#usize).val = 1 := rfl
        have hclen_le : c.lanes.val.length ≤ Usize.max := c.lanes.property
        rw [Usize.wrapping_add_val_eq, h1v]
        exact Nat.mod_eq_of_lt (lt_uscalar_usize_size_of_le_max (by omega))
      obtain ⟨vals', hvals', hset', hpres'⟩ := ih (Usize.wrapping_add j 1#usize) vals4 (by omega)
      have hstep : host_commitment.opening_values c atPos vals j = ok vals' := by
        rw [host_commitment.opening_values]
        simp [hjne, hlane_ok, hword_ok, hwe0, hback0, ha0', lift, bind_tc_eq,
          hwe1, hback1, ha1', hwe2, hback2, ha2', hwe3, hback3, ha3',
          vals1, vals2, vals3, vals4, hvals']
      have h0v : (0#usize).val = 0 := rfl
      have h1v : (1#usize).val = 1 := rfl
      have h2v : (2#usize).val = 2 := rfl
      have h3v : (3#usize).val = 3 := rfl
      have ha0_val : a0.val = (vals.val[0]!).val := by
        rw [ha0_eq, getElem!_pos vals.val 0 (by omega)]; simp [h0v]
      have ha1_val : a1.val = (vals.val[1]!).val := by
        rw [ha1_eq, getElem!_pos vals.val 1 (by omega)]
        simp [hvals1_val, h1v]
      have ha2_val : a2.val = (vals.val[2]!).val := by
        rw [ha2_eq, getElem!_pos vals.val 2 (by omega)]
        simp [hvals2_val, hvals1_val, h2v]
      have ha3_val : a3.val = (vals.val[3]!).val := by
        rw [ha3_eq, getElem!_pos vals.val 3 (by omega)]
        simp [hvals3_val, hvals2_val, hvals1_val, h3v]
      have hv4_at : ∀ s : Fin 4, ∀ l : Nat, l < 29 →
          (vals4.val[s.val]!).val[l]! =
            if l = lane.val then
              match s.val with | 0 => we0 | 1 => we1 | 2 => we2 | _ => we3
            else (vals.val[s.val]!).val[l]! := by
        intro s l hl
        have hlen_row : ∀ r : Array aspis_core.field.wide_exact.WideExact 29#usize, r.val.length = 29 :=
          fun r => r.property.trans h29v_arr
        fin_cases s
        · have hv40 : vals4.val[0]! = a0' := by
            rw [getElem!_pos vals4.val 0 (by rw [hvals4_val, hvals3_val, hvals2_val, hvals1_val]; simp [hvals_len])]
            simp [hvals4_val, hvals3_val, hvals2_val, hvals1_val, hvals_len]
          rw [hv40, ha0'val, getElem!_pos (a0.val.set lane.val we0) l (by simp [hlen_row]; omega), List.getElem_set]
          by_cases heq : l = lane.val
          · subst heq; simp
          · simp only [heq, Ne.symm heq, ↓reduceIte]
            rw [← getElem!_pos a0.val l (by rw [hlen_row]; omega), ha0_val]
        · have hv41 : vals4.val[1]! = a1' := by
            rw [getElem!_pos vals4.val 1 (by rw [hvals4_val, hvals3_val, hvals2_val, hvals1_val]; simp [hvals_len])]
            simp [hvals4_val, hvals3_val, hvals2_val, hvals1_val, hvals_len]
          rw [hv41, ha1'val, getElem!_pos (a1.val.set lane.val we1) l (by simp [hlen_row]; omega), List.getElem_set]
          by_cases heq : l = lane.val
          · subst heq; simp
          · simp only [heq, Ne.symm heq, ↓reduceIte]
            rw [← getElem!_pos a1.val l (by rw [hlen_row]; omega), ha1_val]
        · have hv42 : vals4.val[2]! = a2' := by
            rw [getElem!_pos vals4.val 2 (by rw [hvals4_val, hvals3_val, hvals2_val, hvals1_val]; simp [hvals_len])]
            simp [hvals4_val, hvals3_val, hvals2_val, hvals1_val, hvals_len]
          rw [hv42, ha2'val, getElem!_pos (a2.val.set lane.val we2) l (by simp [hlen_row]; omega), List.getElem_set]
          by_cases heq : l = lane.val
          · subst heq; simp
          · simp only [heq, Ne.symm heq, ↓reduceIte]
            rw [← getElem!_pos a2.val l (by rw [hlen_row]; omega), ha2_val]
        · have hv43 : vals4.val[3]! = a3' := by
            rw [getElem!_pos vals4.val 3 (by rw [hvals4_val, hvals3_val, hvals2_val, hvals1_val]; simp [hvals_len])]
            simp [hvals4_val, hvals3_val, hvals2_val, hvals1_val, hvals_len]
          rw [hv43, ha3'val, getElem!_pos (a3.val.set lane.val we3) l (by simp [hlen_row]; omega), List.getElem_set]
          by_cases heq : l = lane.val
          · subst heq; simp
          · simp only [heq, Ne.symm heq, ↓reduceIte]
            rw [← getElem!_pos a3.val l (by rw [hlen_row]; omega), ha3_val]
      refine ⟨vals', hstep, ?_, ?_⟩
      · intro s k hk hjk
        by_cases hkj : k = j.val
        · subst hkj
          have hnot_later : ∀ k', (Usize.wrapping_add j 1#usize).val ≤ k' →
              k' < c.lanes.val.length → (c.lanes.val[k']!).val ≠ lane.val := by
            intro k' hk'1 hk'2 heq
            have hne : k' ≠ j.val := by omega
            have hnod := List.pairwise_iff_getElem.mp hlanes_nodup
            have hne_u : c.lanes.val[j.val] ≠ c.lanes.val[k'] := hnod j.val k' hjlt hk'2 (by omega)
            apply hne_u
            apply UScalar.eq_of_val_eq
            rw [← getElem!_pos c.lanes.val j.val hjlt, ← getElem!_pos c.lanes.val k' hk'2]
            exact heq.symm
          rw [hpres' s lane.val hlane_lt hnot_later, hv4_at s lane.val hlane_lt]
          simp only [↓reduceIte]
          fin_cases s
          · change host_commitment.Word.value w _ = _; rw [h0_eq]; exact hwe0
          · change host_commitment.Word.value w _ = _; rw [h1_eq]; exact hwe1
          · change host_commitment.Word.value w _ = _; rw [h2_eq]; exact hwe2
          · change host_commitment.Word.value w _ = _; rw [h3_eq]; exact hwe3
        · exact hset' s k hk (by omega)
      · intro s l hl hnone
        have hnone' : ∀ k', (Usize.wrapping_add j 1#usize).val ≤ k' →
            k' < c.lanes.val.length → (c.lanes.val[k']!).val ≠ l :=
          fun k' hk'1 hk'2 => hnone k' (by omega) hk'2
        rw [hpres' s l hl hnone', hv4_at s l hl]
        have hne : l ≠ lane.val := Ne.symm (hnone j.val (le_refl _) hjlt)
        simp [hne]

private theorem append_opening_base_row_loop_spec (platform : I1.PlatformWord64)
    (row : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (words : Slice host_commitment.Word)
    (hwords_len : words.val.length = 27)
    (hwlen : ∀ j < 26, match words.val[j]! with
      | .Base v => v.val.length = 2 ^ 20 | .Secure v => v.val.length = 2 ^ 20)
    (idx : Usize) (hidx : idx.val < 2 ^ 20)
    (hrow : ∀ j, j < 26 → host_commitment.Word.value words.val[j]! idx = ok row.val[j]!) :
    ∀ (rem : Nat) (out : alloc.vec.Vec U8) (lane : Usize),
      lane.val + rem = 26 →
      out.val.length + 4 * rem ≤ Usize.max →
      ∃ out' : alloc.vec.Vec U8,
        prover.append_opening_base_row_loop out row lane = ok out' ∧
        out'.val.map sourceByte = out.val.map sourceByte ++
          ((List.range rem).flatMap fun j =>
            laneWordBytes words.val[lane.val + j]! 0#usize idx.val) ∧
        out'.val.length = out.val.length + 4 * rem
  | 0, out, lane, hlr, _ => by
      have h26 : (26#usize).val = 26 := rfl
      have hnotlt : ¬(lane < 26#usize) := by
        change ¬(lane.val < (26#usize).val); omega
      unfold prover.append_opening_base_row_loop
      rw [loop.eq_def]; dsimp only [prover.append_opening_base_row_loop.body]
      simp [hnotlt]
  | rem + 1, out, lane, hlr, hfit => by
      have h26 : (26#usize).val = 26 := rfl
      have hlt : lane < 26#usize := by
        change lane.val < (26#usize).val; omega
      have hrlen : row.val.length = 29 := row.property.trans (show (29#usize).val = 29 from rfl)
      have hri := array_index_usize_pub row lane (by omega)
      obtain ⟨we, a, sub, hwe, ha, hsub, hsubmap⟩ :=
        word_value_to_le_bytes_take4 platform words.val[lane.val]! lane idx
          (hwlen lane.val (by omega)) hidx (by omega)
      have hwe_eq : row.val[lane.val]! = we := Result.ok_injective ((hrow lane.val (by omega)).symm.trans hwe)
      rw [← hwe_eq] at ha
      have hsub_len : sub.val.length = 4 := by
        have := congrArg List.length hsubmap
        rw [List.length_map] at this
        have h4 : (laneWordBytes words.val[lane.val]! lane idx.val).length = 4 := by
          unfold laneWordBytes; cases words.val[lane.val]! <;> simp [le, show lane.val < 26 by omega]
        omega
      obtain ⟨out1, hout1, hout1val⟩ := vec_extend_from_slice_u8_spec out sub (by omega)
      have hlane1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
        PlatformWord.usize_wrapping_add_one lane (by omega)
      have hbody : prover.append_opening_base_row_loop.body row out lane =
          ok (.cont (out1, Usize.wrapping_add lane 1#usize)) := by
        unfold prover.append_opening_base_row_loop.body
        simp only [hlt, ↓reduceIte, hri, bind_ok, ha, hsub, hout1, lift]
      unfold prover.append_opening_base_row_loop
      rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
      obtain ⟨out', hout', hout'_map, hout'_len⟩ := append_opening_base_row_loop_spec platform
        row words hwords_len hwlen idx hidx hrow rem out1 (Usize.wrapping_add lane 1#usize)
        (by omega) (by rw [hout1val, List.length_append, hsub_len]; omega)
      refine ⟨out', hout', ?_, by rw [hout'_len, hout1val, List.length_append, hsub_len]; omega⟩
      rw [hout'_map, hout1val, List.map_append, hsubmap, List.append_assoc,
          List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [Nat.add_zero]
      have hlane_lw : laneWordBytes words.val[lane.val]! lane idx.val =
          laneWordBytes words.val[lane.val]! 0#usize idx.val := by
        have h0v : (0#usize).val = 0 := rfl
        unfold laneWordBytes
        cases words.val[lane.val]! <;> simp [show lane.val < 26 by omega, h0v]
      congr 1
      apply congrArg₂ (· ++ ·)
      · rw [hlane_lw]
      · apply List.flatMap_congr
        intro j _
        have har : lane.val + 1 + j = lane.val + j.succ := by omega
        simp [hlane1, har]

theorem append_opening_values_spec (platform : I1.PlatformWord64)
    (cc1 cc2 : host_commitment.Commitment)
    (hc1_lanes : cc1.lanes.val = c1Lanes)
    (hc2_lanes : cc2.lanes.val = c2Lanes)
    (hc1_wlen : cc1.words.val.length = 27)
    (hc2_wlen : cc2.words.val.length = 2)
    (hc1_ok : CommitmentWordsLenOk cc1)
    (hc2_ok : CommitmentWordsLenOk cc2)
    (u : Nat) (hu : u < 2 ^ 18)
    (opening : aspis_core.r0.wire.FibreOpening)
    (h1 : ∀ s : Fin 4, ∀ j : Nat, j < 27 →
      host_commitment.Word.value cc1.words.val[j]!
        (Usize.ofNatCore (4 * u + s.val) (lt_usize_pow platform _ (by omega))) =
      ok (opening.values.val[s.val]!).val[(c1Lanes[j]!).val]!)
    (h2 : ∀ s : Fin 4, ∀ j : Nat, j < 2 →
      host_commitment.Word.value cc2.words.val[j]!
        (Usize.ofNatCore (4 * u + s.val) (lt_usize_pow platform _ (by omega))) =
      ok (opening.values.val[s.val]!).val[(c2Lanes[j]!).val]!)
    (out : alloc.vec.Vec U8) (hfit : out.val.length + 608 ≤ Usize.max) :
    ∃ out' : alloc.vec.Vec U8,
      prover.append_opening_values out opening = ok out' ∧
      out'.val.map sourceByte = out.val.map sourceByte ++
        fibreModelBytes (alloc.vec.Vec.deref cc1.words) (alloc.vec.Vec.deref cc1.lanes) u ++
        fibreModelBytes (alloc.vec.Vec.deref cc2.words) (alloc.vec.Vec.deref cc2.lanes) u ∧
      out'.val.length = out.val.length + 608 := by
  have hbase : ∀ (s : Fin 4) (cur : alloc.vec.Vec U8), cur.val.length + 120 ≤ Usize.max →
      ∃ cur' : alloc.vec.Vec U8,
        prover.append_opening_base_row cur opening.values.val[s.val]! = ok cur' ∧
        cur'.val.map sourceByte = cur.val.map sourceByte ++
          ((List.range 27).flatMap fun j =>
            laneWordBytes (alloc.vec.Vec.deref cc1.words).val[j]!
              (alloc.vec.Vec.deref cc1.lanes).val[j]! (4 * u + s.val)) ∧
        cur'.val.length = cur.val.length + 120 := by
    intro s cur hcur
    set idx := Usize.ofNatCore (4 * u + s.val) (lt_usize_pow platform _ (by omega))
    have hidxv : idx.val = 4 * u + s.val := UScalar.ofNatCore_val_eq _
    have hc1_j : ∀ j < 26, (c1Lanes[j]!).val = j := by
      intro j hj; interval_cases j <;>
        (rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits])
    have hc1_26 : (c1Lanes[26]!).val = 28 := by
      rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits]
    obtain ⟨cur1, hcur1, hcur1_map, hcur1_len⟩ :=
      append_opening_base_row_loop_spec platform opening.values.val[s.val]!
        (alloc.vec.Vec.deref cc1.words) (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hc1_wlen)
        (fun j hj => hc1_ok _ (by
          simp only [alloc.vec.Vec.deref, Slice.from_val]
          rw [getElem!_pos cc1.words.val j (by omega)]
          exact List.getElem_mem _))
        idx (by omega)
        (fun j hj => by
          have h := h1 s j (by omega)
          rw [hc1_j j hj] at h
          simpa [alloc.vec.Vec.deref, Slice.from_val] using h)
        26 cur 0#usize (by rw [show (0#usize).val = 0 from rfl]) (by omega)
    have h28v : (28#usize).val = 28 := rfl
    have hri28 := array_index_usize_pub opening.values.val[s.val]! 28#usize (by
      rw [opening.values.val[s.val]!.property, h28v, show (29#usize).val = 29 from rfl]; omega)
    obtain ⟨we28, a28, sub28, hwe28, ha28, hsub28, hsub28_map⟩ :=
      word_value_to_le_bytes_take16 platform cc1.words.val[26]! 28#usize idx
        (hc1_ok _ (by rw [getElem!_pos _ 26 (by omega)]; exact List.getElem_mem _))
        (by omega) (by omega)
    have hwe28_eq : (opening.values.val[s.val]!).val[28]! = we28 := by
      have h1s := h1 s 26 (by omega)
      rw [hc1_26] at h1s
      exact Result.ok_injective (h1s.symm.trans hwe28)
    rw [h28v, hwe28_eq] at hri28
    have hsub28_len : sub28.val.length = 16 := by
      have := congrArg List.length hsub28_map
      rw [List.length_map] at this
      have h16 : (laneWordBytes cc1.words.val[26]! 28#usize idx.val).length = 16 := by
        unfold laneWordBytes
        cases cc1.words.val[26]!
        · simp [le, h28v]
        · simp [le, h28v, show List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] from rfl]
      omega
    obtain ⟨cur2, hcur2, hcur2val⟩ := vec_extend_from_slice_u8_spec cur1 sub28 (by omega)
    refine ⟨cur2, ?_, ?_, by simp only [hcur2val, List.length_append, hcur1_len, hsub28_len]⟩
    · unfold prover.append_opening_base_row
      simp only [hcur1, bind_ok, hri28, ha28, hsub28, hcur2]
    · rw [hcur2val, List.map_append, hcur1_map, hsub28_map, List.append_assoc,
          show List.range 27 = List.range 26 ++ [26] from List.range_succ,
          List.flatMap_append, List.flatMap_singleton]
      congr 1
      apply congrArg₂ (· ++ ·)
      · apply List.flatMap_congr
        intro j hj
        have hjlt : j < 26 := List.mem_range.mp hj
        have h0v : (0#usize).val = 0 := rfl
        have hlt_j : ((alloc.vec.Vec.deref cc1.lanes).val[j]!).val < 26 := by
          simp only [alloc.vec.Vec.deref, Slice.from_val, hc1_lanes]
          rw [hc1_j j hjlt]; exact hjlt
        simp only [h0v, Nat.zero_add, hidxv]
        unfold laneWordBytes
        cases (alloc.vec.Vec.deref cc1.words).val[j]! <;>
          simp only [h0v, hlt_j, ↓reduceIte, Nat.zero_lt_succ]
      · have hle26 : (alloc.vec.Vec.deref cc1.lanes).val[26]! = 28#usize := by
          apply UScalar.eq_of_val_eq
          simp only [alloc.vec.Vec.deref, Slice.from_val, hc1_lanes, h28v]
          exact hc1_26
        rw [hle26, hidxv]
        simp only [alloc.vec.Vec.deref, Slice.from_val]
  have hsec : ∀ (s : Fin 4) (cur : alloc.vec.Vec U8), cur.val.length + 32 ≤ Usize.max →
      ∃ cur' : alloc.vec.Vec U8,
        prover.append_opening_secure_row cur opening.values.val[s.val]! = ok cur' ∧
        cur'.val.map sourceByte = cur.val.map sourceByte ++
          ((List.range 2).flatMap fun j =>
            laneWordBytes (alloc.vec.Vec.deref cc2.words).val[j]!
              (alloc.vec.Vec.deref cc2.lanes).val[j]! (4 * u + s.val)) ∧
        cur'.val.length = cur.val.length + 32 := by
    intro s cur hcur
    set idx := Usize.ofNatCore (4 * u + s.val) (lt_usize_pow platform _ (by omega))
    have hidxv : idx.val = 4 * u + s.val := UScalar.ofNatCore_val_eq _
    have h26v : (26#usize).val = 26 := rfl
    have h27v : (27#usize).val = 27 := rfl
    have hri26 := array_index_usize_pub opening.values.val[s.val]! 26#usize (by
      rw [opening.values.val[s.val]!.property, h26v, show (29#usize).val = 29 from rfl]; omega)
    have hri27 := array_index_usize_pub opening.values.val[s.val]! 27#usize (by
      rw [opening.values.val[s.val]!.property, h27v, show (29#usize).val = 29 from rfl]; omega)
    obtain ⟨we26, a26, sub26, hwe26, ha26, hsub26, hsub26_map⟩ :=
      word_value_to_le_bytes_take16 platform cc2.words.val[0]! 26#usize idx
        (hc2_ok _ (by rw [getElem!_pos _ 0 (by omega)]; exact List.getElem_mem _))
        (by omega) (by omega)
    obtain ⟨we27, a27, sub27, hwe27, ha27, hsub27, hsub27_map⟩ :=
      word_value_to_le_bytes_take16 platform cc2.words.val[1]! 27#usize idx
        (hc2_ok _ (by rw [getElem!_pos _ 1 (by omega)]; exact List.getElem_mem _))
        (by omega) (by omega)
    have hwe26_eq : (opening.values.val[s.val]!).val[26]! = we26 := by
      have h2s := h2 s 0 (by omega)
      have hc2_0 : (c2Lanes[0]!).val = 26 := by
        rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c2Lanes, UScalar.val, hbits]
      rw [hc2_0] at h2s
      exact Result.ok_injective (h2s.symm.trans hwe26)
    have hwe27_eq : (opening.values.val[s.val]!).val[27]! = we27 := by
      have h2s := h2 s 1 (by omega)
      have hc2_1 : (c2Lanes[1]!).val = 27 := by
        rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c2Lanes, UScalar.val, hbits]
      rw [hc2_1] at h2s
      exact Result.ok_injective (h2s.symm.trans hwe27)
    rw [h26v, hwe26_eq] at hri26
    rw [h27v, hwe27_eq] at hri27
    have hsub26_len : sub26.val.length = 16 := by
      have := congrArg List.length hsub26_map
      rw [List.length_map] at this
      have h16 : (laneWordBytes cc2.words.val[0]! 26#usize idx.val).length = 16 := by
        unfold laneWordBytes; cases cc2.words.val[0]!
        · simp [le, h26v]
        · simp [le, h26v, show List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] from rfl]
      omega
    have hsub27_len : sub27.val.length = 16 := by
      have := congrArg List.length hsub27_map
      rw [List.length_map] at this
      have h16 : (laneWordBytes cc2.words.val[1]! 27#usize idx.val).length = 16 := by
        unfold laneWordBytes; cases cc2.words.val[1]!
        · simp [le, h27v]
        · simp [le, h27v, show List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] from rfl]
      omega
    obtain ⟨cur1, hcur1, hcur1val⟩ := vec_extend_from_slice_u8_spec cur sub26 (by omega)
    obtain ⟨cur2, hcur2, hcur2val⟩ := vec_extend_from_slice_u8_spec cur1 sub27
      (by rw [hcur1val, List.length_append, hsub26_len]; omega)
    refine ⟨cur2, ?_, ?_, by simp only [hcur2val, hcur1val, List.length_append, hsub26_len, hsub27_len]⟩
    · unfold prover.append_opening_secure_row
      simp only [hri26, bind_ok, ha26, hsub26, hcur1, hri27, ha27, hsub27, hcur2]
    · rw [hcur2val, hcur1val, List.map_append, List.map_append, hsub26_map, hsub27_map, List.append_assoc]
      congr 1
      have hr2 : List.range 2 = [0, 1] := rfl
      rw [hr2, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simp [alloc.vec.Vec.deref, hc2_lanes, c2Lanes, hidxv]
  have hvlen : opening.values.val.length = 4 :=
    opening.values.property.trans (show (4#usize).val = 4 from rfl)
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  have hi0 := array_index_usize_pub opening.values 0#usize (by rw [h0v, hvlen]; omega)
  have hi1 := array_index_usize_pub opening.values 1#usize (by rw [h1v, hvlen]; omega)
  have hi2 := array_index_usize_pub opening.values 2#usize (by rw [h2v, hvlen]; omega)
  have hi3 := array_index_usize_pub opening.values 3#usize (by rw [h3v, hvlen]; omega)
  rw [h0v] at hi0; rw [h1v] at hi1; rw [h2v] at hi2; rw [h3v] at hi3
  obtain ⟨o1, ho1, ho1m, ho1l⟩ := hbase ⟨0, by omega⟩ out (by omega)
  obtain ⟨o2, ho2, ho2m, ho2l⟩ := hbase ⟨1, by omega⟩ o1 (by omega)
  obtain ⟨o3, ho3, ho3m, ho3l⟩ := hbase ⟨2, by omega⟩ o2 (by omega)
  obtain ⟨o4, ho4, ho4m, ho4l⟩ := hbase ⟨3, by omega⟩ o3 (by omega)
  obtain ⟨o5, ho5, ho5m, ho5l⟩ := hsec ⟨0, by omega⟩ o4 (by omega)
  obtain ⟨o6, ho6, ho6m, ho6l⟩ := hsec ⟨1, by omega⟩ o5 (by omega)
  obtain ⟨o7, ho7, ho7m, ho7l⟩ := hsec ⟨2, by omega⟩ o6 (by omega)
  obtain ⟨o8, ho8, ho8m, ho8l⟩ := hsec ⟨3, by omega⟩ o7 (by omega)
  refine ⟨o8, ?_, ?_, by omega⟩
  · unfold prover.append_opening_values
    simp only [hi0, bind_ok, ho1, hi1, ho2, hi2, ho3, hi3, ho4, ho5, ho6, ho7, ho8]
  · rw [ho8m, ho7m, ho6m, ho5m, ho4m, ho3m, ho2m, ho1m]
    unfold fibreModelBytes
    have hfr4 : List.finRange 4 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := rfl
    have hc1l_len : (alloc.vec.Vec.deref cc1.lanes).val.length = 27 := by
      simp [alloc.vec.Vec.deref, hc1_lanes, c1Lanes]
    have hc2l_len : (alloc.vec.Vec.deref cc2.lanes).val.length = 2 := by
      simp [alloc.vec.Vec.deref, hc2_lanes, c2Lanes]
    rw [hfr4, hc1l_len, hc2l_len]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]


#print axioms opening_values_spec
#print axioms append_opening_values_spec

end PTOP.R2L.S8
end
