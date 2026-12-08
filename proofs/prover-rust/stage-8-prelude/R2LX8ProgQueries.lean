import PlatformWord
import R2LX8ProgTranscriptSalts
import R2LFacts2Queries

/-!
# Stage 8 `Program` Exit #24 (`ht5_ok`): `transcriptQueriesProgram`

Proves totality of `transcriptQueriesProgram` for Exit #24 (`ht5_ok`) using
`PTOP.R2L.Facts.queries_post_step_matches_model` (`R2LFacts2Queries.lean`),
together with transcript state/hash preservation across `transcriptNewProgram`
and `transcriptScalarProgram`.
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis Pin3Con
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim PVSim.Prelude PVSim.Causal PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Stages PTOP.R2L.Facts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

private local instance : Inhabited Pair5 :=
  ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0⟩⟩

private theorem array8_update_ok_x8 (a : Array (Array U8 32#usize) 8#usize) (i : Usize)
    (v : Array U8 32#usize) (hi : i.val < 8) :
    ∃ a1 : Array (Array U8 32#usize) 8#usize,
      Array.update a i v = ok a1 ∧ a1.val = a.val.set i.val v := by
  obtain ⟨a1, h1, hval⟩ := I2.spec_to_ok29 (Array.update_spec a i v (by simpa [Array.length] using hi))
  exact ⟨a1, h1, by simp [hval]⟩

private theorem array8_index_ok_x8 (a : Array (Array U8 32#usize) 8#usize) (i : Usize)
    (hi : i.val < 8) :
    Array.index_usize a i = ok a.val[i.val]! := by
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Array.index_usize_spec a i (by simpa [Array.length] using hi))
  rw [hx, hval, getElem!_pos a.val i.val (by rw [a.property]; exact hi)]

private theorem array8_index_mut_0_ok_x8 (a : Array (Array U8 32#usize) 8#usize) :
    ∃ im : Array U8 32#usize × (Array U8 32#usize → Array (Array U8 32#usize) 8#usize),
      Array.index_mut_usize a 0#usize = ok im ∧
      ∀ v, (im.2 v).val = a.val.set 0 v := by
  obtain ⟨im, h1, _, hback⟩ :=
    I2.spec_to_ok29 (Array.index_mut_usize_spec a 0#usize (by simp [Array.length]))
  refine ⟨im, h1, fun v => ?_⟩
  rw [hback]
  simp

/-- `transcriptNewProgram H semState .S2` produces a transcript with `.hash = H`. -/
theorem transcript_new_program_s2_hash (H : Hash) (semState : Array U8 32#usize)
    {t0 : transcript.Transcript Hash}
    (ht0 : (eval H (transcriptNewProgram H semState .S2 (fun t0 => .done (ok t0)))).2 = ok t0) :
    t0.hash = H := by
  have htag : transport.Variant.tag .S2 = ok 2#u8 := by
    unfold transport.Variant.tag; rfl
  unfold transcriptNewProgram at ht0
  rw [eval_resultProgram_ok_x8 H htag] at ht0
  simp only [eval] at ht0
  have hinj := Result.ok_injective ht0
  rw [← hinj]

/-- `transcriptScalarProgram` preserves `.hash` and outputs a `sourceState _`. -/
theorem transcript_scalar_program_state_hash (platform : I1.PlatformWord64)
    (H : Hash) (tr : transcript.Transcript Hash) (row : U8) (payload : Slice U8) (nonzero : Bool)
    {p : aspis_core.field.wide_exact.WideExact × transcript.Transcript Hash}
    (hp : (eval H (transcriptScalarProgram tr row payload nonzero (fun p => .done (ok p)))).2 = ok p) :
    p.2.hash = tr.hash ∧ ∃ s : State, p.2.state = sourceState s := by
  unfold transcriptScalarProgram transcriptBlockProgram at hp
  simp only [eval] at hp
  cases nonzero with
  | true =>
    obtain ⟨w, hw⟩ := gamma_sample_total platform _
    simp only [↓reduceIte] at hp
    rw [eval_resultProgram_ok_x8 H hw] at hp
    simp only [eval] at hp
    have hinj := Result.ok_injective hp
    rw [← hinj]
    exact ⟨rfl, _, rfl⟩
  | false =>
    obtain ⟨w, hw⟩ := ordinary_sample_total platform _
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    rw [eval_resultProgram_ok_x8 H hw] at hp
    simp only [eval] at hp
    have hinj := Result.ok_injective hp
    rw [← hinj]
    exact ⟨rfl, _, rfl⟩

/-- Exit #24 (`ht5_ok`): `transcriptQueriesProgram` always succeeds with `ok p` for any
transcript `{ state := sourceState s, hash := H }` and payload of length `< 2 ^ 32`. -/
theorem transcript_queries_program_total (platform : I1.PlatformWord64)
    (hmap : ArrayMapQueryWords8) (H : Hash) (s : State) (payload : Slice U8)
    (hlen : payload.val.length < 2 ^ 32) :
    ∃ p, (eval H (transcriptQueriesProgram { state := sourceState s, hash := H } 31#u8 payload
      (fun p => .done (ok p)))).2 = ok p := by
  have hcast : (UScalar.cast .U32 (Slice.len payload)).val = payload.val.length := by
    simpa [Slice.len] using PlatformWord.cast_usize_to_u32_val (Slice.len payload) (by simpa [Slice.len] using hlen)
  have hrow : sourceByte (U8.wrapping_add 160#u8 31#u8) = ⟨(0xa0 + 31) % 256, by omega⟩ := rfl
  have habsorb : digestAddress (transcriptAbsorbParts (sourceState s) 31#u8 payload) =
      (OpeningFrame5.absorb s 31 (payload.val.map sourceByte)).address := by
    rw [transcript_absorb_model_address, u32_le_bytes, hcast, hrow]
    simp only [AspisV8R19.DuplexFrames.absorb, OpeningFrame5.address, List.length_map,
      List.append_assoc]
  have hsq : ∀ a : State, duplexSqueezeAddr (sourceState a) = (OpeningFrame5.squeeze a).address := by
    intro a; simp only [duplexSqueezeAddr, sourceState_bytes]; rfl
  have hadv : ∀ a : State, duplexAdvanceAddr (sourceState a) = (OpeningFrame5.advance a).address := by
    intro a; simp only [duplexAdvanceAddr, sourceState_bytes]; rfl
  let p := payload.val.map sourceByte
  let u0 := H (OpeningFrame5.absorb s 31 p).address
  let sq0 := H (OpeningFrame5.squeeze u0).address
  let u1 := H (OpeningFrame5.advance u0).address
  let sq1 := H (OpeningFrame5.squeeze u1).address
  let u2 := H (OpeningFrame5.advance u1).address
  let sq2 := H (OpeningFrame5.squeeze u2).address
  let u3 := H (OpeningFrame5.advance u2).address
  let sq3 := H (OpeningFrame5.squeeze u3).address
  let u4 := H (OpeningFrame5.advance u3).address
  let sq4 := H (OpeningFrame5.squeeze u4).address
  let u5 := H (OpeningFrame5.advance u4).address
  let sq5 := H (OpeningFrame5.squeeze u5).address
  let u6 := H (OpeningFrame5.advance u5).address
  let sq6 := H (OpeningFrame5.squeeze u6).address
  let u7 := H (OpeningFrame5.advance u6).address
  let sq7 := H (OpeningFrame5.squeeze u7).address
  let u8 := H (OpeningFrame5.advance u7).address
  let blocks0 := Array.repeat 8#usize (Array.repeat 32#usize 0#u8)
  obtain ⟨im, him, him_back⟩ := array8_index_mut_0_ok_x8 blocks0
  let blocks1 := im.2 (sourceState u1)
  have hb1_v : blocks1.val = blocks0.val.set 0 (sourceState u1) := him_back (sourceState u1)
  let blocks2 := im.2 (sourceState sq0)
  have hb2_v : blocks2.val = blocks0.val.set 0 (sourceState sq0) := him_back (sourceState sq0)
  have h0 : (0#usize).val = 0 := rfl
  have h1 : (1#usize).val = 1 := rfl
  have h2 : (2#usize).val = 2 := rfl
  have h3 : (3#usize).val = 3 := rfl
  have h4 : (4#usize).val = 4 := rfl
  have h5 : (5#usize).val = 5 := rfl
  have h6 : (6#usize).val = 6 := rfl
  have h7 : (7#usize).val = 7 := rfl
  obtain ⟨blocks3, hu3, hb3v⟩ := array8_update_ok_x8 blocks2 1#usize (sourceState sq1) (by omega)
  obtain ⟨blocks4, hu4, hb4v⟩ := array8_update_ok_x8 blocks1 1#usize (sourceState u2) (by omega)
  obtain ⟨blocks5, hu5, hb5v⟩ := array8_update_ok_x8 blocks3 2#usize (sourceState sq2) (by omega)
  obtain ⟨blocks6, hu6, hb6v⟩ := array8_update_ok_x8 blocks4 2#usize (sourceState u3) (by omega)
  obtain ⟨blocks7, hu7, hb7v⟩ := array8_update_ok_x8 blocks5 3#usize (sourceState sq3) (by omega)
  obtain ⟨blocks8, hu8, hb8v⟩ := array8_update_ok_x8 blocks6 3#usize (sourceState u4) (by omega)
  obtain ⟨blocks9, hu9, hb9v⟩ := array8_update_ok_x8 blocks7 4#usize (sourceState sq4) (by omega)
  obtain ⟨blocks10, hu10, hb10v⟩ := array8_update_ok_x8 blocks8 4#usize (sourceState u5) (by omega)
  obtain ⟨blocks11, hu11, hb11v⟩ := array8_update_ok_x8 blocks9 5#usize (sourceState sq5) (by omega)
  obtain ⟨blocks12, hu12, hb12v⟩ := array8_update_ok_x8 blocks10 5#usize (sourceState u6) (by omega)
  obtain ⟨blocks13, hu13, hb13v⟩ := array8_update_ok_x8 blocks11 6#usize (sourceState sq6) (by omega)
  obtain ⟨blocks14, hu14, hb14v⟩ := array8_update_ok_x8 blocks12 6#usize (sourceState u7) (by omega)
  obtain ⟨blocks15, hu15, hb15v⟩ := array8_update_ok_x8 blocks13 7#usize (sourceState sq7) (by omega)
  obtain ⟨blocks16, hu16, hb16v⟩ := array8_update_ok_x8 blocks14 7#usize (sourceState u8) (by omega)
  have hb0_len : blocks0.val.length = 8 := by simp [blocks0, Array.repeat_val]
  have hb1_0 : blocks1.val[0]! = sourceState u1 := by
    rw [hb1_v, getElem!_pos _ _ (by rw [List.length_set, hb0_len]; omega)]; exact List.getElem_set_self _
  have hb4_1 : blocks4.val[1]! = sourceState u2 := by
    rw [hb4v, h1, getElem!_pos _ _ (by rw [List.length_set, blocks1.property]; decide)]; exact List.getElem_set_self _
  have hb6_2 : blocks6.val[2]! = sourceState u3 := by
    rw [hb6v, h2, getElem!_pos _ _ (by rw [List.length_set, blocks4.property]; decide)]; exact List.getElem_set_self _
  have hb8_3 : blocks8.val[3]! = sourceState u4 := by
    rw [hb8v, h3, getElem!_pos _ _ (by rw [List.length_set, blocks6.property]; decide)]; exact List.getElem_set_self _
  have hb10_4 : blocks10.val[4]! = sourceState u5 := by
    rw [hb10v, h4, getElem!_pos _ _ (by rw [List.length_set, blocks8.property]; decide)]; exact List.getElem_set_self _
  have hb12_5 : blocks12.val[5]! = sourceState u6 := by
    rw [hb12v, h5, getElem!_pos _ _ (by rw [List.length_set, blocks10.property]; decide)]; exact List.getElem_set_self _
  have hb14_6 : blocks14.val[6]! = sourceState u7 := by
    rw [hb14v, h6, getElem!_pos _ _ (by rw [List.length_set, blocks12.property]; decide)]; exact List.getElem_set_self _
  have hi0 : Array.index_usize blocks1 0#usize = ok (sourceState u1) := by
    rw [array8_index_ok_x8 blocks1 0#usize (by omega), h0, hb1_0]
  have hi1 : Array.index_usize blocks4 1#usize = ok (sourceState u2) := by
    rw [array8_index_ok_x8 blocks4 1#usize (by omega), h1, hb4_1]
  have hi2 : Array.index_usize blocks6 2#usize = ok (sourceState u3) := by
    rw [array8_index_ok_x8 blocks6 2#usize (by omega), h2, hb6_2]
  have hi3 : Array.index_usize blocks8 3#usize = ok (sourceState u4) := by
    rw [array8_index_ok_x8 blocks8 3#usize (by omega), h3, hb8_3]
  have hi4 : Array.index_usize blocks10 4#usize = ok (sourceState u5) := by
    rw [array8_index_ok_x8 blocks10 4#usize (by omega), h4, hb10_4]
  have hi5 : Array.index_usize blocks12 5#usize = ok (sourceState u6) := by
    rw [array8_index_ok_x8 blocks12 5#usize (by omega), h5, hb12_5]
  have hi6 : Array.index_usize blocks14 6#usize = ok (sourceState u7) := by
    rw [array8_index_ok_x8 blocks14 6#usize (by omega), h6, hb14_6]
  have hb15_list : blocks15.val = [sourceState sq0, sourceState sq1, sourceState sq2, sourceState sq3,
      sourceState sq4, sourceState sq5, sourceState sq6, sourceState sq7] := by
    have hb0_eq : blocks0.val = List.replicate 8 (Array.repeat 32#usize 0#u8) := by
      simp [blocks0, Array.repeat_val]
    rw [hb15v, hb13v, hb11v, hb9v, hb7v, hb5v, hb3v, hb2_v, hb0_eq, h1, h2, h3, h4, h5, h6, h7]
    rfl
  have hb16_list : blocks16.val = [sourceState u1, sourceState u2, sourceState u3, sourceState u4,
      sourceState u5, sourceState u6, sourceState u7, sourceState u8] := by
    have hb0_eq : blocks0.val = List.replicate 8 (Array.repeat 32#usize 0#u8) := by
      simp [blocks0, Array.repeat_val]
    rw [hb16v, hb14v, hb12v, hb10v, hb8v, hb6v, hb4v, hb1_v, hb0_eq, h1, h2, h3, h4, h5, h6, h7]
    rfl
  have h15 : ∀ j, j < 8 → blocks15.val[j]! = sourceState (queryAnswers5 H s p).pairs[j]!.squeezed := by
    intro j hj
    rw [hb15_list]
    have hq_pairs : (queryAnswers5 H s p).pairs =
        [⟨u0, sq0, u1⟩, ⟨u1, sq1, u2⟩, ⟨u2, sq2, u3⟩, ⟨u3, sq3, u4⟩,
         ⟨u4, sq4, u5⟩, ⟨u5, sq5, u6⟩, ⟨u6, sq6, u7⟩, ⟨u7, sq7, u8⟩] := rfl
    rw [hq_pairs]
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | j + 8 => omega
  have h16 : ∀ j, j < 8 → blocks16.val[j]! = sourceState (queryAnswers5 H s p).pairs[j]!.advanced := by
    intro j hj
    rw [hb16_list]
    have hq_pairs : (queryAnswers5 H s p).pairs =
        [⟨u0, sq0, u1⟩, ⟨u1, sq1, u2⟩, ⟨u2, sq2, u3⟩, ⟨u3, sq3, u4⟩,
         ⟨u4, sq4, u5⟩, ⟨u5, sq5, u6⟩, ⟨u6, sq6, u7⟩, ⟨u7, sq7, u8⟩] := rfl
    rw [hq_pairs]
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | j + 8 => omega
  obtain ⟨res, trOut, hpost, _⟩ :=
    queries_post_step_matches_model platform hmap H s p blocks15 blocks16 h15 h16
  unfold transcriptQueriesProgram queriesBodyProgram
  rw [eval_ask_snd_x8, habsorb]
  rw [eval_ask_snd_x8, hsq]
  rw [eval_resultProgram_ok_x8 H him]
  rw [eval_ask_snd_x8, hadv]
  rw [eval_resultProgram_ok_x8 H hi0, eval_ask_snd_x8, hsq]
  rw [eval_resultProgram_ok_x8 H hu3, eval_ask_snd_x8, hadv]
  rw [eval_resultProgram_ok_x8 H hu4, eval_resultProgram_ok_x8 H hi1, eval_ask_snd_x8, hsq]
  rw [eval_resultProgram_ok_x8 H hu5, eval_ask_snd_x8, hadv]
  rw [eval_resultProgram_ok_x8 H hu6, eval_resultProgram_ok_x8 H hi2, eval_ask_snd_x8, hsq]
  rw [eval_resultProgram_ok_x8 H hu7, eval_ask_snd_x8, hadv]
  rw [eval_resultProgram_ok_x8 H hu8, eval_resultProgram_ok_x8 H hi3, eval_ask_snd_x8, hsq]
  rw [eval_resultProgram_ok_x8 H hu9, eval_ask_snd_x8, hadv]
  rw [eval_resultProgram_ok_x8 H hu10, eval_resultProgram_ok_x8 H hi4, eval_ask_snd_x8, hsq]
  rw [eval_resultProgram_ok_x8 H hu11, eval_ask_snd_x8, hadv]
  rw [eval_resultProgram_ok_x8 H hu12, eval_resultProgram_ok_x8 H hi5, eval_ask_snd_x8, hsq]
  rw [eval_resultProgram_ok_x8 H hu13, eval_ask_snd_x8, hadv]
  rw [eval_resultProgram_ok_x8 H hu14, eval_resultProgram_ok_x8 H hi6, eval_ask_snd_x8, hsq]
  rw [eval_resultProgram_ok_x8 H hu15, eval_ask_snd_x8, hadv]
  rw [eval_resultProgram_ok_x8 H hu16]
  have hpost' : queriesPostStep { state := sourceState u0, hash := H } blocks15 blocks16 =
      ok (res, trOut) := hpost
  rw [eval_resultProgram_ok_x8 H hpost']
  exact ⟨(res, trOut), rfl⟩

#print axioms transcript_new_program_s2_hash
#print axioms transcript_scalar_program_state_hash
#print axioms transcript_queries_program_total

end PTOP.R2L.X8
end
