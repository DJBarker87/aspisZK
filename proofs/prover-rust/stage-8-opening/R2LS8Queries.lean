import R2LS8Transcript
import PlatformWord

/-!
# Stage 8 Row-31 Query Scanner Outcome Equivalence (`R2LS8Queries`)

Proves exact outcome equivalence for Stage 8 row 31 (`transcriptQueriesProgram` ↔ `queryAnswers5`):
- on `qr.outcome = .exhausted _`, returns `.Err verifier.Error.Transcript` (which `query_error`
  maps to `verifier.Error.Rejected`);
- on `qr.outcome = .accepted _ sel`, returns `.Ok qs` and `t5 = { state := sourceState sel, hash := H }`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Stages PTOP.R2L.Facts PTOP.R2L.X8

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance : Inhabited (Array U8 32#usize) := ⟨Array.repeat 32#usize 0#u8⟩
local instance : Inhabited Pair5 := ⟨⟨zero, zero, zero⟩⟩

private theorem array8_index_mut_0_ok_q (a : Array (Array U8 32#usize) 8#usize) :
    ∃ im : Array U8 32#usize × (Array U8 32#usize → Array (Array U8 32#usize) 8#usize),
      Array.index_mut_usize a 0#usize = ok im ∧
      ∀ v, (im.2 v).val = a.val.set 0 v := by
  obtain ⟨im, h1, _, hback⟩ :=
    I2.spec_to_ok29 (Array.index_mut_usize_spec a 0#usize (by simp [Array.length]))
  refine ⟨im, h1, fun v => ?_⟩
  rw [hback]; simp

private theorem array8_update_ok_q (a : Array (Array U8 32#usize) 8#usize) (i : Usize)
    (v : Array U8 32#usize) (hi : i.val < 8) :
    ∃ a1 : Array (Array U8 32#usize) 8#usize,
      Array.update a i v = ok a1 ∧ a1.val = a.val.set i.val v := by
  obtain ⟨a1, h1, hval⟩ := I2.spec_to_ok29 (Array.update_spec a i v (by simpa [Array.length] using hi))
  exact ⟨a1, h1, by simp [hval]⟩

private theorem array8_index_ok_q {α : Type} [Inhabited α] (a : Array α 8#usize) (i : Usize)
    (hi : i.val < 8) :
    Array.index_usize a i = ok a.val[i.val]! := by
  have hlen : a.val.length = 8 := by simpa using a.property
  have hi_val : i.val < a.val.length := by omega
  have hi_len : i.val < a.length := by simpa [Array.length] using hi_val
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Array.index_usize_spec a i hi_len)
  rw [hx, hval]
  exact congrArg ok (getElem!_pos a.val i.val hi_val).symm

/-- On `.exhausted`, `queriesPostStep` cannot return `.Ok` and must return `.Err .Transcript`. -/
private theorem queries_post_step_err_is_transcript
    (_platform : I1.PlatformWord64) (H : Hash) (st : State)
    (b15 b16 : Array (Array U8 32#usize) 8#usize)
    (e : verifier.Error) (trOut : transcript.Transcript Hash)
    (hpost : queriesPostStep { state := sourceState st, hash := H } b15 b16 = ok (.Err e, trOut)) :
    e = verifier.Error.Transcript := by
  have hadv7 : Array.index_usize b16 7#usize = ok b16.val[7]! :=
    array8_index_ok_q b16 7#usize (by decide)
  have hq_err : ∀ (r : core.result.Result (Array U32 22#usize × Array U8 32#usize)
      aspis_core.transcript.QuerySampleError),
      core.result.Result.map_err
        (transcript.Transcript.queries.closure.Insts.CoreOpsFunctionFnOnceTupleQuerySampleErrorError oracleDigest)
        r () =
      match r with
      | .Ok v => ok (.Ok v)
      | .Err _ => ok (.Err verifier.Error.Transcript) := by
    intro r
    cases r with
    | Ok v => rfl
    | Err qe =>
      simp [core.result.Result.map_err,
        transcript.Transcript.queries.closure.Insts.CoreOpsFunctionFnOnceTupleQuerySampleErrorError,
        transcript.Transcript.queries.closure.Insts.CoreOpsFunctionFnOnceTupleQuerySampleErrorError.call_once]
  unfold queriesPostStep at hpost
  rw [hadv7] at hpost
  simp only [bind_tc_eq, bind_ok] at hpost
  cases hqfp : aspis_core.r0_transcript.queries_from_pairs b15 b16 with
  | div => simp [hqfp] at hpost
  | vis _ _ => simp [hqfp] at hpost
  | ret r =>
    cases r with
    | Err qe =>
      simp only [hqfp, hq_err, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at hpost
      have hfst := congrArg Prod.fst (Result.ok_injective hpost)
      cases hfst; rfl
    | Ok v =>
      exfalso
      rcases v with ⟨vq, vst⟩
      simp only [hqfp, hq_err, bind_tc_eq, bind_ok, Aeneas.Std.uncurry,
        core.result.Result.Insts.CoreOpsTry.branch] at hpost
      have hstep_ok : ∀ {α : Type} (k : Usize) (hk : k.val < 22) (next : Result α),
          (do let u ← Array.index_usize vq k
              let we ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u
              trace.value 5#u16 k we
              next) = next := fun k hk next => by
        have hk' : k.val < vq.val.length := by rw [vq.property]; exact hk
        obtain ⟨u, hu, _⟩ := I2.spec_to_ok29 (Array.index_usize_spec vq k (by rw [Array.length]; exact hk'))
        have hp : aspis_core.field.P = 2147483647#u32 := by unfold aspis_core.field.P; rfl
        have hp_ne : (2147483647#u32).val ≠ 0 := by decide
        have hm31 : ∀ x : U32, ∃ y : U32, x % aspis_core.field.P = ok y := fun x => by
          rw [hp]
          obtain ⟨y, hy, _⟩ := I2.spec_to_ok29 (U32.rem_spec hp_ne (x := x))
          exact ⟨y, hy⟩
        obtain ⟨y0, hy0⟩ := hm31 u
        obtain ⟨y1, hy1⟩ := hm31 y0
        obtain ⟨y2, hy2⟩ := hm31 0#u32
        have hwe : ∃ we, aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u = ok we := by
          refine ⟨{ c0 := { c0 := { a := y1, b := y2 }, c1 := { a := y2, b := y2 } },
                    c1 := aspis_core.field.QM31.ZERO }, ?_⟩
          unfold aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
            aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
            aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
            aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
            aspis_core.field.CM31.from_m31
            aspis_core.field.QM31.from_cm31
            aspis_core.field.CM31.ZERO
            aspis_core.field.M31.ZERO
            aspis_core.field.wide_exact.WideExact.from_qm31
            aspis_core.field.wide_exact.canonical_qm31
            aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
          simp [hy0, hy1, hy2, bind_ok]
        obtain ⟨we, hwe⟩ := hwe
        simp [hu, hwe, trace.value]
      repeat rw [hstep_ok _ (by rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [UScalar.val, hbits])] at hpost
      have hfst := congrArg Prod.fst (Result.ok_injective hpost)
      cases hfst

/-- Exact outcome equivalence for row 31 (`transcriptQueriesProgram` ↔ `queryAnswers5`):
on `.exhausted _`, returns `.Err .Transcript`; on `.accepted _ sel`, returns `.Ok qs` and
`t5 = { state := sourceState sel, hash := H }`. -/
theorem transcript_queries_outcome_eq_model
    (platform : I1.PlatformWord64) (hmap : ArrayMapQueryWords8)
    (H : Hash) (s : State) (fbytes : Slice U8) (hlen : fbytes.val.length < 2 ^ 32)
    (qres : core.result.Result (Array U32 22#usize) verifier.Error)
    (t5 : transcript.Transcript Hash)
    (ht5 : (eval H (transcriptQueriesProgram { state := sourceState s, hash := H } 31#u8 fbytes
      (fun out => .done (ok out)))).2 = ok (qres, t5)) :
    let q := queryAnswers5 H s (fbytes.val.map sourceByte)
    match q.outcome with
    | .exhausted _ => qres = .Err verifier.Error.Transcript
    | .accepted _ sel => (∃ qs, qres = .Ok qs) ∧ t5 = { state := sourceState sel, hash := H } := by
  have hcast : (UScalar.cast .U32 (Slice.len fbytes)).val = fbytes.val.length := by
    simpa [Slice.len] using PlatformWord.cast_usize_to_u32_val (Slice.len fbytes) (by simpa [Slice.len] using hlen)
  have hrow : sourceByte (U8.wrapping_add 160#u8 31#u8) = ⟨(0xa0 + 31) % 256, by omega⟩ := rfl
  have habsorb : digestAddress (transcriptAbsorbParts (sourceState s) 31#u8 fbytes) =
      (OpeningFrame5.absorb s 31 (fbytes.val.map sourceByte)).address := by
    rw [transcript_absorb_model_address, u32_le_bytes, hcast, hrow]
    simp only [AspisV8R19.DuplexFrames.absorb, OpeningFrame5.address, List.length_map,
      List.append_assoc]
  have hsq : ∀ a : State, duplexSqueezeAddr (sourceState a) = (OpeningFrame5.squeeze a).address := by
    intro a; simp only [duplexSqueezeAddr, sourceState_bytes]; rfl
  have hadv : ∀ a : State, duplexAdvanceAddr (sourceState a) = (OpeningFrame5.advance a).address := by
    intro a; simp only [duplexAdvanceAddr, sourceState_bytes]; rfl
  let p := fbytes.val.map sourceByte
  let q := queryAnswers5 H s p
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
  have h1 : (1#usize).val = 1 := rfl
  have h2 : (2#usize).val = 2 := rfl
  have h3 : (3#usize).val = 3 := rfl
  have h4 : (4#usize).val = 4 := rfl
  have h5 : (5#usize).val = 5 := rfl
  have h6 : (6#usize).val = 6 := rfl
  have h7 : (7#usize).val = 7 := rfl
  obtain ⟨im, him, him_eq⟩ := array8_index_mut_0_ok_q blocks0
  let blocks2 := im.2 (sourceState sq0)
  have hb2v : blocks2.val = blocks0.val.set 0 (sourceState sq0) := him_eq (sourceState sq0)
  let blocks1 := im.2 (sourceState u1)
  have hb1v : blocks1.val = blocks0.val.set 0 (sourceState u1) := him_eq (sourceState u1)
  obtain ⟨blocks3, hu3, hb3v⟩ := array8_update_ok_q blocks2 1#usize (sourceState sq1) (by omega)
  obtain ⟨blocks4, hu4, hb4v⟩ := array8_update_ok_q blocks1 1#usize (sourceState u2) (by omega)
  obtain ⟨blocks5, hu5, hb5v⟩ := array8_update_ok_q blocks3 2#usize (sourceState sq2) (by omega)
  obtain ⟨blocks6, hu6, hb6v⟩ := array8_update_ok_q blocks4 2#usize (sourceState u3) (by omega)
  obtain ⟨blocks7, hu7, hb7v⟩ := array8_update_ok_q blocks5 3#usize (sourceState sq3) (by omega)
  obtain ⟨blocks8, hu8, hb8v⟩ := array8_update_ok_q blocks6 3#usize (sourceState u4) (by omega)
  obtain ⟨blocks9, hu9, hb9v⟩ := array8_update_ok_q blocks7 4#usize (sourceState sq4) (by omega)
  obtain ⟨blocks10, hu10, hb10v⟩ := array8_update_ok_q blocks8 4#usize (sourceState u5) (by omega)
  obtain ⟨blocks11, hu11, hb11v⟩ := array8_update_ok_q blocks9 5#usize (sourceState sq5) (by omega)
  obtain ⟨blocks12, hu12, hb12v⟩ := array8_update_ok_q blocks10 5#usize (sourceState u6) (by omega)
  obtain ⟨blocks13, hu13, hb13v⟩ := array8_update_ok_q blocks11 6#usize (sourceState sq6) (by omega)
  obtain ⟨blocks14, hu14, hb14v⟩ := array8_update_ok_q blocks12 6#usize (sourceState u7) (by omega)
  obtain ⟨blocks15, hu15, hb15v⟩ := array8_update_ok_q blocks13 7#usize (sourceState sq7) (by omega)
  obtain ⟨blocks16, hu16, hb16v⟩ := array8_update_ok_q blocks14 7#usize (sourceState u8) (by omega)
  have hb0_val : blocks0.val = List.replicate 8 (Array.repeat 32#usize 0#u8) := by
    have h8v : (8#usize).val = 8 := rfl
    simp [blocks0, Array.repeat_val, h8v]
  have hb15_list : blocks15.val =
      [sourceState sq0, sourceState sq1, sourceState sq2, sourceState sq3,
       sourceState sq4, sourceState sq5, sourceState sq6, sourceState sq7] := by
    rw [hb15v, hb13v, hb11v, hb9v, hb7v, hb5v, hb3v, hb2v, hb0_val,
      h1, h2, h3, h4, h5, h6, h7]
    rfl
  have hb16_list : blocks16.val =
      [sourceState u1, sourceState u2, sourceState u3, sourceState u4,
       sourceState u5, sourceState u6, sourceState u7, sourceState u8] := by
    rw [hb16v, hb14v, hb12v, hb10v, hb8v, hb6v, hb4v, hb1v, hb0_val,
      h1, h2, h3, h4, h5, h6, h7]
    rfl
  have h15 : ∀ j, j < 8 → blocks15.val[j]! = sourceState q.pairs[j]!.squeezed := by
    intro j hj
    rw [hb15_list]
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have h16 : ∀ j, j < 8 → blocks16.val[j]! = sourceState q.pairs[j]!.advanced := by
    intro j hj
    rw [hb16_list]
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hb1_0 : blocks1.val[0]! = sourceState u1 := by rw [hb1v, hb0_val]; rfl
  have hb4_1 : blocks4.val[1]! = sourceState u2 := by rw [hb4v, hb1v, hb0_val, h1]; rfl
  have hb6_2 : blocks6.val[2]! = sourceState u3 := by rw [hb6v, hb4v, hb1v, hb0_val, h1, h2]; rfl
  have hb8_3 : blocks8.val[3]! = sourceState u4 := by rw [hb8v, hb6v, hb4v, hb1v, hb0_val, h1, h2, h3]; rfl
  have hb10_4 : blocks10.val[4]! = sourceState u5 := by rw [hb10v, hb8v, hb6v, hb4v, hb1v, hb0_val, h1, h2, h3, h4]; rfl
  have hb12_5 : blocks12.val[5]! = sourceState u6 := by rw [hb12v, hb10v, hb8v, hb6v, hb4v, hb1v, hb0_val, h1, h2, h3, h4, h5]; rfl
  have hb14_6 : blocks14.val[6]! = sourceState u7 := by rw [hb14v, hb12v, hb10v, hb8v, hb6v, hb4v, hb1v, hb0_val, h1, h2, h3, h4, h5, h6]; rfl
  have hi0 : Array.index_usize blocks1 0#usize = ok (sourceState u1) := by
    rw [array8_index_ok_q blocks1 0#usize (by simp), show (0#usize).val = 0 from rfl, hb1_0]
  have hi1 : Array.index_usize blocks4 1#usize = ok (sourceState u2) := by
    rw [array8_index_ok_q blocks4 1#usize (by omega), h1, hb4_1]
  have hi2 : Array.index_usize blocks6 2#usize = ok (sourceState u3) := by
    rw [array8_index_ok_q blocks6 2#usize (by omega), h2, hb6_2]
  have hi3 : Array.index_usize blocks8 3#usize = ok (sourceState u4) := by
    rw [array8_index_ok_q blocks8 3#usize (by omega), h3, hb8_3]
  have hi4 : Array.index_usize blocks10 4#usize = ok (sourceState u5) := by
    rw [array8_index_ok_q blocks10 4#usize (by omega), h4, hb10_4]
  have hi5 : Array.index_usize blocks12 5#usize = ok (sourceState u6) := by
    rw [array8_index_ok_q blocks12 5#usize (by omega), h5, hb12_5]
  have hi6 : Array.index_usize blocks14 6#usize = ok (sourceState u7) := by
    rw [array8_index_ok_q blocks14 6#usize (by omega), h6, hb14_6]
  have hstep :
      (eval H (transcriptQueriesProgram { state := sourceState s, hash := H } 31#u8 fbytes
        (fun out => .done (ok out)))).2 =
      queriesPostStep { state := sourceState q.absorbed, hash := H } blocks15 blocks16 := by
    unfold transcriptQueriesProgram queriesBodyProgram
    dsimp only [blocks0, blocks1, blocks2, u0, sq0, u1, sq1, u2, sq2, u3, sq3, u4, sq4,
      u5, sq5, u6, sq6, u7, sq7, u8, p, q, queryAnswers5] at *
    simp only [eval, habsorb, hsq, hadv]
    rw [him, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hi0, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu3, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu4, result_program_ok, hi1, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu5, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu6, result_program_ok, hi2, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu7, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu8, result_program_ok, hi3, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu9, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu10, result_program_ok, hi4, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu11, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu12, result_program_ok, hi5, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu13, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu14, result_program_ok, hi6, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu15, result_program_ok]; simp only [eval, hsq, hadv]
    rw [hu16, result_program_ok, result_program_eval]
    simp [eval]
  rw [hstep] at ht5
  obtain ⟨res, trOut, hpost, hmatch⟩ :=
    queries_post_step_matches_model platform hmap H s p blocks15 blocks16 h15 h16
  rw [hpost] at ht5
  have heq := Result.ok_injective ht5
  have hres_eq : res = qres := congrArg Prod.fst heq
  have htr_eq : trOut = t5 := congrArg Prod.snd heq
  subst hres_eq; subst htr_eq
  dsimp only [q] at hmatch ⊢
  cases hout : (queryAnswers5 H s p).outcome with
  | exhausted pos =>
    rw [hout] at hmatch
    obtain ⟨e, he⟩ := hmatch
    rw [he] at hpost ⊢
    exact congrArg core.result.Result.Err
      (queries_post_step_err_is_transcript platform H q.absorbed blocks15 blocks16 e trOut hpost)
  | accepted pos sel =>
    rw [hout] at hmatch
    exact hmatch

#print axioms transcript_queries_outcome_eq_model

end PTOP.R2L.S8
end
