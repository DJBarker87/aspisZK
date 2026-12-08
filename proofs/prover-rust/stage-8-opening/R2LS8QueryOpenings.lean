import R2LS8OpeningValues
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

private theorem append_query_openings_loop_spec (platform : I1.PlatformWord64)
    (es : List SEvent)
    (cc1 cc2 : host_commitment.Commitment)
    (hc1 : CommitmentValuesMatch cc1 es .C1 c1Lanes)
    (hc2 : CommitmentValuesMatch cc2 es .C2 c2Lanes)
    (hc1_ok : CommitmentWordsLenOk cc1)
    (hc2_ok : CommitmentWordsLenOk cc2)
    (queries : Array U32 22#usize)
    (hq_lt : ∀ i : Nat, i < 22 → queries.val[i]!.val < 2 ^ 18)
    (folded_word : Slice aspis_core.field.wide_exact.WideExact)
    (hfw_len : folded_word.val.length = 2 ^ 18)
    (hfw_canon : ∀ idx, idx < 2 ^ 18 → CanonWide folded_word.val[idx]!)
    (hfw_payload : ∀ v, v < 2 ^ 16 →
      (PTOP.ComposeArithmetic23P.encodeE23 (fun j : Fin 4 =>
        FieldInstanceVb.ext54.symm (absWide folded_word.val[4 * v + j.val]!))).1 =
      ((leafData8 es .folded v).map OpenedLeaf8.payload).getD [])
    (folded_salts : host_commitment.PrivateSalts)
    (hfs_len : 2 ^ 16 ≤ folded_salts.val.length)
    (hfs_eq : ∀ v, v < 2 ^ 16 →
      folded_salts.val[v]! = sourceState (((leafData8 es .folded v).map OpenedLeaf8.salt).getD zero)) :
    ∀ (rem : Nat) (out : alloc.vec.Vec U8) (i : Usize),
      i.val + rem = 22 →
      out.val.length + 832 * rem ≤ Usize.max →
      ∃ out' : alloc.vec.Vec U8,
        prover.append_query_openings_loop out cc1 cc2 queries folded_word folded_salts i = ok out' ∧
        out'.val.map sourceByte = out.val.map sourceByte ++
          ((List.range rem).flatMap fun j =>
            let q := queries.val[i.val + j]!.val
            queryOpeningBytes ⟨q, openingData8 es .C1 q, openingData8 es .C2 q,
              openingData8 es .folded (q / 4)⟩) ∧
        out'.val.length = out.val.length + 832 * rem
  | 0, out, i, hir, _ => by
      have h22 : (22#usize).val = 22 := rfl
      have hnotlt : ¬(i < 22#usize) := by
        change ¬(i.val < (22#usize).val); omega
      unfold prover.append_query_openings_loop
      rw [loop.eq_def]; dsimp only [prover.append_query_openings_loop.body]
      simp [hnotlt]
  | rem + 1, out, i, hir, hfit => by
      have h22 : (22#usize).val = 22 := rfl
      have hlt : i < 22#usize := by
        change i.val < (22#usize).val; omega
      have hqlen : queries.val.length = 22 := queries.property.trans h22
      have hqi := array_index_usize_pub queries i (by omega)
      set qU32 := queries.val[i.val]!
      set q : Nat := qU32.val
      have hq_bound : q < 2 ^ 18 := hq_lt i.val (by omega)
      set qUs : Usize := UScalar.cast .Usize qU32
      have hqUs_val : qUs.val = q := PlatformWord.cast_u32_to_usize_val qU32
      have hfib_new : aspis_core.r0.domain.FibreIndex.new qUs =
          ok (core.result.Result.Ok qUs) := by
        unfold aspis_core.r0.domain.FibreIndex.new
        have hfc : aspis_core.r0.FIBRE_COUNT = ok (Usize.ofNatCore (2 ^ 18) (lt_usize_pow platform _ (by omega))) := by
          unfold aspis_core.r0.FIBRE_COUNT
          exact PlatformWord.usize_shiftLeft_iscalar_eq 1#usize 18#i32
            (by decide) (by decide) (by decide) _ (by rw [Usize.ofNatCore_val_eq]; decide)
        rw [hfc, bind_ok]
        have hltf : qUs < Usize.ofNatCore (2 ^ 18) (lt_usize_pow platform _ (by omega)) := by
          change qUs.val < (Usize.ofNatCore (2 ^ 18) _).val
          rw [Usize.ofNatCore_val_eq, hqUs_val]; exact hq_bound
        simp [hltf]
        omega
      have hfib_get : aspis_core.r0.domain.FibreIndex.get qUs = ok qUs := rfl
      set atPos := Usize.wrapping_mul 4#usize qUs
      have hat_val : atPos.val = 4 * q := by
        have h4v : (4#usize).val = 4 := rfl
        exact (usize_mul_val_pub platform 4#usize qUs (by rw [h4v, hqUs_val]; omega)).trans
          (by rw [h4v, hqUs_val])
      have hc1_nodup : cc1.lanes.val.Nodup := by rw [hc1.lanes_eq]; decide
      have hc2_nodup : cc2.lanes.val.Nodup := by rw [hc2.lanes_eq]; decide
      have hc1_lt29 : ∀ l ∈ cc1.lanes.val, l.val < 29 := by
        rw [hc1.lanes_eq]; intro l hl
        simp only [c1Lanes, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          (rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [UScalar.val, hbits])
      have hc2_lt29 : ∀ l ∈ cc2.lanes.val, l.val < 29 := by
        rw [hc2.lanes_eq]; intro l hl
        simp only [c2Lanes, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;>
          (rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [UScalar.val, hbits])
      let initVals := Array.repeat 4#usize (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO)
      let initPaths := Array.repeat 2#usize (Array.repeat 6#usize (Array.repeat 7#usize (Array.repeat 32#usize 0#u8)))
      obtain ⟨vals1, hvals1, hv1_set, _⟩ := opening_values_spec platform cc1
        (by rw [hc1.words_len, hc1.lanes_eq]) hc1_ok hc1_lt29 hc1_nodup atPos (by omega)
        27 0#usize initVals (by simp [hc1.lanes_eq, c1Lanes, show (0#usize).val = 0 from rfl])
      obtain ⟨paths1, hpaths1, _⟩ := array_update_pub initPaths
        (match cc1.time with | .C1 => 0#usize | .C2 => 1#usize)
        (Array.repeat 6#usize (Array.repeat 7#usize (Array.repeat 32#usize 0#u8)))
        (by rw [initPaths.property]; cases cc1.time <;>
            (rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [UScalar.val, hbits]))
      have hfill1 : host_commitment.Commitment.fill_opening cc1 qUs { values := initVals, paths := initPaths } =
          ok { values := vals1, paths := paths1 } := by
        unfold host_commitment.Commitment.fill_opening host_commitment.opening_path
        have hv1' : host_commitment.opening_values cc1 (Usize.wrapping_mul 4#usize qUs) initVals 0#usize = ok vals1 := hvals1
        cases hct : cc1.time <;>
          simp only [hct, hfib_get, lift, bind_tc_eq, bind_ok, hv1'] at hpaths1 ⊢ <;>
          simp only [hpaths1, bind_ok]
      obtain ⟨vals2, hvals2, hv2_set, hv2_pres⟩ := opening_values_spec platform cc2
        (by rw [hc2.words_len, hc2.lanes_eq]) hc2_ok hc2_lt29 hc2_nodup atPos (by omega)
        2 0#usize vals1 (by simp [hc2.lanes_eq, c2Lanes, show (0#usize).val = 0 from rfl])
      obtain ⟨paths2, hpaths2, _⟩ := array_update_pub paths1
        (match cc2.time with | .C1 => 0#usize | .C2 => 1#usize)
        (Array.repeat 6#usize (Array.repeat 7#usize (Array.repeat 32#usize 0#u8)))
        (by rw [paths1.property]; cases cc2.time <;>
            (rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [UScalar.val, hbits]))
      have hfill2 : host_commitment.Commitment.fill_opening cc2 qUs { values := vals1, paths := paths1 } =
          ok { values := vals2, paths := paths2 } := by
        unfold host_commitment.Commitment.fill_opening host_commitment.opening_path
        have hv2' : host_commitment.opening_values cc2 (Usize.wrapping_mul 4#usize qUs) vals1 0#usize = ok vals2 := hvals2
        cases hct : cc2.time <;>
          simp only [hct, hfib_get, lift, bind_tc_eq, bind_ok, hv2'] at hpaths2 ⊢ <;>
          simp only [hpaths2, bind_ok]
      have hat_s_eq : ∀ s : Fin 4,
          Usize.wrapping_add atPos (Usize.ofNatCore s.val (lt_usize_pow platform _ (by omega))) =
          Usize.ofNatCore (4 * q + s.val) (lt_usize_pow platform _ (by omega)) := by
        intro s; apply UScalar.eq_of_val_eq
        exact (usize_add_val_pub platform _ _ (by simp [Usize.ofNatCore_val_eq]; omega)).trans
          (by simp [Usize.ofNatCore_val_eq, hat_val])
      have h0v : (0#usize).val = 0 := rfl
      have hv2_c1 : ∀ s : Fin 4, ∀ j : Nat, j < 27 →
          host_commitment.Word.value cc1.words.val[j]!
            (Usize.ofNatCore (4 * q + s.val) (lt_usize_pow platform _ (by omega))) =
          ok (vals2.val[s.val]!).val[(c1Lanes[j]!).val]! := by
        intro s j hj
        have hdisj : ∀ k, (0#usize).val ≤ k → k < cc2.lanes.val.length →
            (cc2.lanes.val[k]!).val ≠ (c1Lanes[j]!).val := by
          intro k _ hk
          rw [hc2.lanes_eq] at hk ⊢
          have hk2 : k < 2 := by simpa [c2Lanes] using hk
          have h26 : (c1Lanes[j]!).val ≠ 26 ∧ (c1Lanes[j]!).val ≠ 27 := by
            interval_cases j <;>
              (rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits])
          have hc2_0 : (c2Lanes[0]!).val = 26 := by
            rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c2Lanes, UScalar.val, hbits]
          have hc2_1 : (c2Lanes[1]!).val = 27 := by
            rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c2Lanes, UScalar.val, hbits]
          interval_cases k
          · rw [hc2_0]; omega
          · rw [hc2_1]; omega
        have hlt29 : (c1Lanes[j]!).val < 29 := by
          have := hc1_lt29 c1Lanes[j]! (by rw [hc1.lanes_eq, getElem!_pos c1Lanes j (by simp [c1Lanes]; exact hj)]; exact List.getElem_mem _)
          exact this
        rw [hv2_pres s (c1Lanes[j]!).val hlt29 hdisj, ← hat_s_eq s]
        have hv1 := hv1_set s j (by rw [hc1.lanes_eq]; simp [c1Lanes]; omega) (by omega)
        rw [hc1.lanes_eq] at hv1
        exact hv1
      have hv2_c2 : ∀ s : Fin 4, ∀ j : Nat, j < 2 →
          host_commitment.Word.value cc2.words.val[j]!
            (Usize.ofNatCore (4 * q + s.val) (lt_usize_pow platform _ (by omega))) =
          ok (vals2.val[s.val]!).val[(c2Lanes[j]!).val]! := by
        intro s j hj
        rw [← hat_s_eq s]
        have hv2 := hv2_set s j (by rw [hc2.lanes_eq]; simp [c2Lanes]; omega) (by omega)
        rw [hc2.lanes_eq] at hv2
        exact hv2
      obtain ⟨out1, hout1, hout1_map, hout1_len⟩ := append_opening_values_spec platform cc1 cc2
        hc1.lanes_eq hc2.lanes_eq (by rw [hc1.words_len]; rfl) (by rw [hc2.words_len]; rfl)
        hc1_ok hc2_ok q hq_bound { values := vals2, paths := paths2 } hv2_c1 hv2_c2 out
        (le_trans (Nat.add_le_add_left (Nat.le_trans (by decide : 608 ≤ 832) (Nat.le_mul_of_pos_right 832 (Nat.succ_pos rem))) _) hfit)
      obtain ⟨salts1, hsalts1_eq, hsalts1_len, hsalts1_at⟩ := hc1.salts_eq
      obtain ⟨salts2, hsalts2_eq, hsalts2_len, hsalts2_at⟩ := hc2.salts_eq
      have hsalt1_ok : host_commitment.Commitment.opening_salt cc1 qUs = ok (some salts1.val[q]!) := by
        unfold host_commitment.Commitment.opening_salt host_commitment.PrivateSalts.get
        simp only [hsalts1_eq, hfib_get, bind_ok]
        rw [vec_index_usize_pub salts1 qUs (by omega), hqUs_val, bind_ok]
      have hsalt2_ok : host_commitment.Commitment.opening_salt cc2 qUs = ok (some salts2.val[q]!) := by
        unfold host_commitment.Commitment.opening_salt host_commitment.PrivateSalts.get
        simp only [hsalts2_eq, hfib_get, bind_ok]
        rw [vec_index_usize_pub salts2 qUs (by omega), hqUs_val, bind_ok]
      have hs1_len : (Array.to_slice salts1.val[q]!).val.length = 32 := by
        simpa [Array.to_slice] using salts1.val[q]!.property.trans (show (32#usize).val = 32 from rfl)
      have hs2_len : (Array.to_slice salts2.val[q]!).val.length = 32 := by
        simpa [Array.to_slice] using salts2.val[q]!.property.trans (show (32#usize).val = 32 from rfl)
      obtain ⟨out2, hout2, hout2val⟩ := vec_extend_from_slice_u8_spec out1 (Array.to_slice salts1.val[q]!) (by omega)
      obtain ⟨out3, hout3, hout3val⟩ := vec_extend_from_slice_u8_spec out2 (Array.to_slice salts2.val[q]!)
        (by rw [hout2val, List.length_append, hs1_len]; omega)
      have h4v : (4#usize).val = 4 := rfl
      obtain ⟨qDiv, hqDiv, hqDiv_val⟩ := usize_div_ok_pub qUs 4#usize (by omega)
      have hqDiv_eq : qDiv.val = q / 4 := by rw [hqDiv_val, hqUs_val, h4v]
      set fat := Usize.wrapping_mul 4#usize qDiv
      have hfat_val : fat.val = 4 * (q / 4) :=
        (usize_mul_val_pub platform 4#usize qDiv (by rw [h4v, hqDiv_eq]; omega)).trans (by rw [h4v, hqDiv_eq])
      have hfat4_val : (Usize.wrapping_add fat 4#usize).val = 4 * (q / 4) + 4 :=
        (usize_add_val_pub platform fat 4#usize (by rw [hfat_val, h4v]; omega)).trans (by rw [hfat_val, h4v])
      obtain ⟨sf, hsf, hsfval⟩ := slice_index_range_u8 folded_word fat (Usize.wrapping_add fat 4#usize)
        (by omega) (by omega)
      have hsflen : sf.val.length = 4 := by
        rw [hsfval, List.length_take, List.length_drop, hfat4_val, hfat_val, hfw_len]; omega
      have hsf_get : ∀ j : Fin 4, sf.val[j.val]! = folded_word.val[4 * (q / 4) + j.val]! := by
        intro j
        rw [getElem!_pos sf.val j.val (by omega), getElem!_pos folded_word.val _ (by omega)]
        simp [hsfval, List.getElem_take, List.getElem_drop, hfat_val]
      obtain ⟨vf, hvf, hvf_len, hvf_map⟩ := encoded_slice_eq_encodeE23 platform (n := 4) (by omega) sf hsflen
        (fun j : Fin 4 => FieldInstanceVb.ext54.symm (absWide folded_word.val[4 * (q / 4) + j.val]!))
        (fun j => by
          apply wideExactEqE5_of_absWide_eq_ext54
          · rw [hsf_get j]; exact hfw_canon _ (by omega)
          · rw [hsf_get j, FieldInstanceVb.ext54.apply_symm_apply])
      obtain ⟨out4, hout4, hout4val⟩ := vec_extend_from_slice_u8_spec out3 (alloc.vec.Vec.deref vf)
        (by simp only [alloc.vec.Vec.deref, Slice.from_val]; rw [hout3val, hout2val, List.length_append, List.length_append,
            hs1_len, hs2_len, hvf_len]; omega)
      have hfsalt_ok : host_commitment.PrivateSalts.get folded_salts qDiv = ok folded_salts.val[q / 4]! := by
        unfold host_commitment.PrivateSalts.get
        rw [vec_index_usize_pub folded_salts qDiv (by omega), hqDiv_eq]
      have hfs_slen : (Array.to_slice folded_salts.val[q / 4]!).val.length = 32 := by
        simpa [Array.to_slice] using folded_salts.val[q / 4]!.property.trans (show (32#usize).val = 32 from rfl)
      obtain ⟨out5, hout5, hout5val⟩ := vec_extend_from_slice_u8_spec out4 (Array.to_slice folded_salts.val[q / 4]!)
        (by rw [hout4val, hout3val, hout2val]; simp [alloc.vec.Vec.deref, Slice.from_val, hs1_len, hs2_len, hvf_len, hfs_slen]; omega)
      have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        PlatformWord.usize_wrapping_add_one i (by omega)
      have hbody : prover.append_query_openings_loop.body cc1 cc2 queries folded_word folded_salts out i =
          ok (.cont (out5, Usize.wrapping_add i 1#usize)) := by
        unfold prover.append_query_openings_loop.body
        have hfib_new' : aspis_core.r0.domain.FibreIndex.new (UScalar.cast UScalarTy.Usize qU32) =
            ok (core.result.Result.Ok qUs) := hfib_new
        have hfill1' : host_commitment.Commitment.fill_opening cc1 qUs
            { values := Array.repeat 4#usize (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO),
              paths := Array.repeat 2#usize (Array.repeat 6#usize (Array.repeat 7#usize (Array.repeat 32#usize 0#u8))) } =
            ok { values := vals1, paths := paths1 } := hfill1
        have hsf' : core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice aspis_core.field.wide_exact.WideExact)
            folded_word { start := Usize.wrapping_mul 4#usize qDiv, «end» := (Usize.wrapping_mul 4#usize qDiv).wrapping_add 4#usize } = ok sf := hsf
        simp only [hlt, ↓reduceIte, hqi, lift, bind_tc_eq, bind_ok, hfib_new',
          core.result.Result.unwrap, hfill1', hfill2, hout1, hsalt1_ok, core.option.Option.unwrap,
          ofOption, hout2, hsalt2_ok, hout3, hfib_get, hqDiv, hsf', hvf, hout4, hfsalt_ok, hout5]
      unfold prover.append_query_openings_loop
      rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
      have hout5_len : out5.val.length = out.val.length + 832 := by
        rw [hout5val, hout4val, hout3val, hout2val]
        simp only [List.length_append, alloc.vec.Vec.deref, Slice.from_val, hout1_len, hs1_len, hs2_len, hvf_len, hfs_slen]
      obtain ⟨out', hout', hout'_map, hout'_len⟩ := append_query_openings_loop_spec platform es cc1 cc2
        hc1 hc2 hc1_ok hc2_ok queries hq_lt folded_word hfw_len hfw_canon hfw_payload
        folded_salts hfs_len hfs_eq rem out5 (Usize.wrapping_add i 1#usize) (by omega) (by omega)
      refine ⟨out', hout', ?_, by omega⟩
      rw [hout'_map, hout5val, hout4val, hout3val, hout2val,
          List.map_append, List.map_append, List.map_append, List.map_append, hout1_map]
      rw [hc1.fibre_payload_eq q hq_bound, hc2.fibre_payload_eq q hq_bound]
      have hmap_ss : ∀ st : State, (Array.to_slice (sourceState st)).val.map sourceByte = bytes st := by
        intro st
        simpa [Array.to_slice] using sourceState_bytes st
      rw [hsalts1_at q hq_bound, hmap_ss, hsalts2_at q hq_bound, hmap_ss,
          hfs_eq (q / 4) (by omega), hmap_ss]
      have hvf_eq : (alloc.vec.Vec.deref vf).val.map sourceByte =
          ((leafData8 es .folded (q / 4)).map OpenedLeaf8.payload).getD [] := by
        simp only [alloc.vec.Vec.deref, Slice.from_val]
        rw [hvf_map]
        exact hfw_payload (q / 4) (by omega)
      rw [hvf_eq]
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [Nat.add_zero, List.append_assoc]
      have hleaf_pay : ∀ t idx, (openingData8 es t idx).leaf.payload =
          ((leafData8 es t idx).map OpenedLeaf8.payload).getD [] := by
        intro t idx; unfold openingData8; cases leafData8 es t idx <;> rfl
      have hleaf_salt : ∀ t idx, (openingData8 es t idx).leaf.salt =
          ((leafData8 es t idx).map OpenedLeaf8.salt).getD zero := by
        intro t idx; unfold openingData8; cases leafData8 es t idx <;> rfl
      unfold queryOpeningBytes
      simp only [hleaf_pay, hleaf_salt, q, qU32, List.append_assoc]
      congr 7
      apply List.flatMap_congr
      intro j _
      have har : i.val + 1 + j = i.val + (j + 1) := by omega
      simp [hi1v, har]

theorem append_query_openings_spec (platform : I1.PlatformWord64)
    (es : List SEvent)
    (cc1 cc2 : host_commitment.Commitment)
    (hc1 : CommitmentValuesMatch cc1 es .C1 c1Lanes)
    (hc2 : CommitmentValuesMatch cc2 es .C2 c2Lanes)
    (hc1_ok : CommitmentWordsLenOk cc1)
    (hc2_ok : CommitmentWordsLenOk cc2)
    (queries : Array U32 22#usize)
    (hq_lt : ∀ i : Nat, i < 22 → queries.val[i]!.val < 2 ^ 18)
    (folded_word : Slice aspis_core.field.wide_exact.WideExact)
    (hfw_len : folded_word.val.length = 2 ^ 18)
    (hfw_canon : ∀ idx, idx < 2 ^ 18 → CanonWide folded_word.val[idx]!)
    (hfw_payload : ∀ v, v < 2 ^ 16 →
      (PTOP.ComposeArithmetic23P.encodeE23 (fun j : Fin 4 =>
        FieldInstanceVb.ext54.symm (absWide folded_word.val[4 * v + j.val]!))).1 =
      ((leafData8 es .folded v).map OpenedLeaf8.payload).getD [])
    (folded_salts : host_commitment.PrivateSalts)
    (hfs_len : 2 ^ 16 ≤ folded_salts.val.length)
    (hfs_eq : ∀ v, v < 2 ^ 16 →
      folded_salts.val[v]! = sourceState (((leafData8 es .folded v).map OpenedLeaf8.salt).getD zero))
    (out : alloc.vec.Vec U8)
    (hfit : out.val.length + 18304 ≤ Usize.max) :
    ∃ out' : alloc.vec.Vec U8,
      prover.append_query_openings out cc1 cc2 queries folded_word folded_salts = ok out' ∧
      out'.val.map sourceByte = out.val.map sourceByte ++
        ((queries.val.map UScalar.val).map fun q =>
          QueryOpening8.mk q (openingData8 es .C1 q) (openingData8 es .C2 q)
            (openingData8 es .folded (q / 4))).flatMap queryOpeningBytes ∧
      out'.val.length = out.val.length + 18304 := by
  have h0v : (0#usize).val = 0 := rfl
  have hqlen : queries.val.length = 22 :=
    queries.property.trans (show (22#usize).val = 22 from rfl)
  obtain ⟨out', hout', hout'_map, hout'_len⟩ := append_query_openings_loop_spec platform es cc1 cc2
    hc1 hc2 hc1_ok hc2_ok queries hq_lt folded_word hfw_len hfw_canon hfw_payload
    folded_salts hfs_len hfs_eq 22 out 0#usize (by omega) (by omega)
  refine ⟨out', hout', ?_, by omega⟩
  rw [hout'_map]
  congr 1
  rw [List.flatMap_map, List.flatMap_map]
  have hrange : (List.range 22).map (fun j => queries.val[j]!) = queries.val := by
    apply List.ext_getElem
    · simp [hqlen]
    · intro idx h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact getElem!_pos queries.val idx (by omega)
  conv_rhs => rw [← hrange, List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  dsimp only
  rw [h0v, Nat.zero_add]

#print axioms append_query_openings_spec

end PTOP.R2L.S8
end
