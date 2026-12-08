import R2LS57Sampler
import R2LS57Stage7Values

/-!
# Discharging `FoldedLoopModelTrace` from `Pin3Con.prove_sumcheck_folded_complete_host` (`R2LS57Trace`)

Closes the remaining Stage 7 trace gap (`htrace`):
1. `semantic_transcript_semantic_ok_inv`: inverts `r1_wire.SemanticTranscript.semantic` on `.Ok chal`
   to extract `r1_wire.parse_record = ok (.Ok _)`, exact `sampler.qm31_sample (sourceState z.squeezed) = ok chal`,
   exact next transcript `{ state := sourceState z.advanced, hash := H, next_row := row + 1 }`,
   and `qm31EqQ4 chal (Semantic.sample z.squeezed)` via `R2LS57Sampler.qm31_sample_val_eq_model`.
2. `folded_loop_trace_of_loop_ok`: inductive inversion of `host_sumcheck.prove_sumcheck_folded_full_loop`
   on `.Ok (pointF, runningF)` producing `FoldedLoopModelTrace` with exact `pointF`/`runningF`/`outputF`
   AND componentwise `qm31EqQ4 pointF.val[i]! (Semantic.sample z_i.squeezed)` for all `i < 10`.
3. `folded_loop_trace_of_prove_sumcheck_folded_ok`: connects `Pin3Con.prove_sumcheck_folded_complete_host`
   (`R2LS57Sumcheck.stage7_prove_sumcheck_folded_complete`) directly into `FoldedLoopModelTrace` and
   `R2LS57Stage7Values.stage7_built_values_cps_eq`.
4. `check_extra_mask_challenges_active_pole_of_not_noActivePole`: complement of `Pin3Con.NoActivePole`
   at round 9 returns `ok (.Err r1_wire.Error.ActivePole)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.Facts PTOP.R2L.X8

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private theorem bind_returns_pair {α β γ : Type} {m : Result (α × β)} {f : α → β → Result γ} {z : γ}
    (h : (do let (a, b) ← m; f a b) = ok z) :
    ∃ a b, m = ok (a, b) ∧ f a b = ok z := by
  obtain ⟨⟨a, b⟩, hab, hf⟩ := I1.bind_returns _ _ _ h
  exact ⟨a, b, hab, hf⟩

private theorem bind_returns_3 {α₁ α₂ α₃ γ : Type} {m : Result (α₁ × α₂ × α₃)}
    {f : α₁ → α₂ → α₃ → Result γ} {z : γ}
    (h : (do let (a, b, c) ← m; f a b c) = ok z) :
    ∃ a b c, m = ok (a, b, c) ∧ f a b c = ok z := by
  obtain ⟨⟨a, b, c⟩, hab, hf⟩ := I1.bind_returns _ _ _ h
  exact ⟨a, b, c, hab, hf⟩

private theorem bind_returns_4 {α₁ α₂ α₃ α₄ γ : Type} {m : Result (α₁ × α₂ × α₃ × α₄)}
    {f : α₁ → α₂ → α₃ → α₄ → Result γ} {z : γ}
    (h : (do let (a, b, c, d) ← m; f a b c d) = ok z) :
    ∃ a b c d, m = ok (a, b, c, d) ∧ f a b c d = ok z := by
  obtain ⟨⟨a, b, c, d⟩, hab, hf⟩ := I1.bind_returns _ _ _ h
  exact ⟨a, b, c, d, hab, hf⟩

private theorem bind_returns_6 {α₁ α₂ α₃ α₄ α₅ α₆ γ : Type}
    {m : Result (α₁ × α₂ × α₃ × α₄ × α₅ × α₆)}
    {f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Result γ} {z : γ}
    (h : (do let (a, b, c, d, e, g) ← m; f a b c d e g) = ok z) :
    ∃ a b c d e g, m = ok (a, b, c, d, e, g) ∧ f a b c d e g = ok z := by
  obtain ⟨⟨a, b, c, d, e, g⟩, hab, hf⟩ := I1.bind_returns _ _ _ h
  exact ⟨a, b, c, d, e, g, hab, hf⟩

/-! ## 1. Inversion of `r1_wire.SemanticTranscript.semantic` on `.Ok chal` -/

private theorem semantic_sample_block_validated_eval_eq (H : Hash) (x : Public)
    (s : State) (row : U8) (tag : Fin 256) (p : Bytes) (framed : Slice U8)
    (hframed : framed.val.map sourceByte = framed4 tag p) :
    let z := rowAnswers4 x H s row.val tag p
    r1_wire.SemanticTranscript.sample_block_validated oracleDigest
      { state := sourceState s, hash := H, next_row := row } row framed =
      ok (.Ok (sourceState z.squeezed),
        { state := sourceState z.advanced, hash := H,
          next_row := U8.wrapping_add row 1#u8 }) := by
  have hrow : sourceByte (U8.wrapping_add 160#u8 row) =
      ⟨(0xa0 + row.val) % 256, by omega⟩ := by
    apply Fin.ext
    simp only [sourceByte, U8.wrapping_add, UScalar.wrapping_add, UScalar.val, UScalarTy.numBits,
      BitVec.toNat_add]
    have h160 : (160#u8).bv.toNat = 160 := rfl
    rw [h160]
    omega
  have habsorb : digestAddress (semanticAbsorbParts (sourceState s) row framed) =
      frameAddress x (.semantic s row.val tag p) := by
    simp only [digestAddress, semanticAbsorbParts, Array.to_slice, Array.make_val, Slice.from_val,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      sourceState_bytes, hframed, List.append_assoc]
    change bytes s ++ ([sourceByte 0#u8, sourceByte (U8.wrapping_add 160#u8 row)] ++ framed4 tag p) =
      frameAddress x (.semantic s row.val tag p)
    rw [hrow]
    rfl
  have hsq : ∀ a : State, duplexSqueezeAddr (sourceState a) = frameAddress x (.challenge a) := by
    intro a; simp only [duplexSqueezeAddr, sourceState_bytes]; rfl
  have hadv : ∀ a : State, duplexAdvanceAddr (sourceState a) = frameAddress x (.advance a) := by
    intro a; simp only [duplexAdvanceAddr, sourceState_bytes]; rfl
  have hsrc := semantic_sample_block_validated_source_program H
    { state := sourceState s, hash := H, next_row := row } rfl row framed
    (fun r => .done (ok r))
  have hsrc2 : r1_wire.SemanticTranscript.sample_block_validated oracleDigest
      { state := sourceState s, hash := H, next_row := row } row framed =
      (eval H (semanticSampleBlockValidatedProgram
        { state := sourceState s, hash := H, next_row := row } row framed
        (fun r => .done (ok r)))).2 := by
    simpa [eval] using hsrc
  rw [hsrc2]
  unfold semanticSampleBlockValidatedProgram
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, eval, habsorb, hsq, hadv,
    rowAnswers4]

/-- Exact inversion of `r1_wire.SemanticTranscript.semantic` on `.Ok chal`:
extracts `parse_record = ok (.Ok _)`, `sampler.qm31_sample (sourceState z.squeezed) = ok chal`,
exact updated transcript `{ state := sourceState z.advanced, hash := H, next_row := row + 1 }`,
and `qm31EqQ4 chal (Semantic.sample z.squeezed)`. -/
theorem semantic_transcript_semantic_ok_inv (H : Hash) (x : Public)
    (s : State) (row : U8) (hrow : row.val ≤ 24) (tag : Fin 256) (p : Bytes)
    (framed : Slice U8) (hframed : framed.val.map sourceByte = framed4 tag p)
    (chal : aspis_core.field.QM31) (transcript' : r1_wire.SemanticTranscript Hash)
    (h : r1_wire.SemanticTranscript.semantic oracleDigest
      { state := sourceState s, hash := H, next_row := row } row framed =
      ok (.Ok chal, transcript')) :
    let z := rowAnswers4 x H s row.val tag p
    (∃ parsed, r1_wire.parse_record row framed = ok (.Ok parsed)) ∧
    sampler.qm31_sample (sourceState z.squeezed) = ok chal ∧
    transcript' = { state := sourceState z.advanced, hash := H,
                    next_row := U8.wrapping_add row 1#u8 } ∧
    qm31EqQ4 chal (Semantic.sample z.squeezed) := by
  dsimp only
  have hngt : ¬(row > 24#u8) := by change ¬(24 < row.val); omega
  unfold r1_wire.SemanticTranscript.semantic at h
  simp only [hngt, ↓reduceIte] at h
  obtain ⟨r0, s1, hs1, h⟩ := bind_returns_pair h
  cases r0 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at h
    have hinj := Result.ok_injective h
    exact absurd (congrArg Prod.fst hinj) (by simp)
  | Ok block =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok] at h
    obtain ⟨q, hq, h⟩ := I1.bind_returns _ _ _ h
    have hinj := Result.ok_injective h
    have hq_eq : q = chal := by
      have h1 := congrArg Prod.fst hinj
      simpa using h1
    have hs1_eq : s1 = transcript' := congrArg Prod.snd hinj
    subst hq_eq hs1_eq
    -- Invert sample_block to extract parse_record and sample_block_validated
    unfold r1_wire.SemanticTranscript.sample_block at hs1
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs1
    obtain ⟨rp, hrp, hs1⟩ := I1.bind_returns _ _ _ hs1
    cases rp with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at hs1
      have hinj2 := Result.ok_injective hs1
      exact absurd (congrArg Prod.fst hinj2) (by simp)
    | Ok parsed =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hs1
      have hval := semantic_sample_block_validated_eval_eq H x s row tag p framed hframed
      have hinj2 := Result.ok_injective (hval.symm.trans hs1)
      have hblk : sourceState (rowAnswers4 x H s row.val tag p).squeezed = block := by
        have h1 := congrArg Prod.fst hinj2
        simpa using h1
      have htr : { state := sourceState (rowAnswers4 x H s row.val tag p).advanced,
                   hash := H, next_row := U8.wrapping_add row 1#u8 } = s1 :=
        congrArg Prod.snd hinj2
      subst hblk htr
      exact ⟨⟨parsed, hrp⟩, hq, rfl, qm31_sample_val_eq_model hq⟩

/-! ## 2. Inductive Inversion of `prove_sumcheck_folded_full_loop` into `FoldedLoopModelTrace` -/

private theorem u8_stage7_row_val (round : U32) (hr : round.val < 10) :
    (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val = 15 + round.val := by
  have hcast : (UScalar.cast .U8 round).val = round.val := by
    rw [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
    have hrv : round.bv.toNat = round.val := rfl
    simp only [UScalarTy.numBits, hrv]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [U8.wrapping_add, UScalar.val, BitVec.toNat_add, UScalarTy.numBits]
  have h15 : (15#u8).val = 15 := rfl
  change ((15#u8).val + (UScalar.cast .U8 round).val) % 2 ^ 8 = 15 + round.val
  rw [h15, hcast]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u32_next_round_val (round : U32) (hr : round.val < 10) :
    (U32.wrapping_add round 1#u32).val = round.val + 1 := by
  simp only [U32.wrapping_add, UScalar.val, BitVec.toNat_add, UScalarTy.numBits]
  have h1 : (1#u32).val = 1 := rfl
  change (round.val + (1#u32).val) % 2 ^ 32 = round.val + 1
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u8_next_row_eq (round : U32) (hr : round.val < 9) :
    U8.wrapping_add (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) 1#u8 =
      U8.wrapping_add 15#u8 (UScalar.cast .U8 (U32.wrapping_add round 1#u32)) := by
  apply UScalar.eq_of_val_eq
  have h1 := u8_stage7_row_val round (by omega)
  have h2 := u32_next_round_val round (by omega)
  have h3 := u8_stage7_row_val (U32.wrapping_add round 1#u32) (by omega)
  rw [h3, h2]
  rw [U8.wrapping_add_val_eq, UScalar.size_def, h1]
  have hv1 : (1#u8).val = 1 := rfl
  have h8 : 2 ^ UScalarTy.U8.numBits = 256 := rfl
  rw [hv1, h8]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u8_row24_succ :
    U8.wrapping_add (U8.wrapping_add 15#u8 (UScalar.cast .U8 9#u32)) 1#u8 =
      U8.wrapping_add 15#u8 (UScalar.cast .U8 (U32.wrapping_add 9#u32 1#u32)) := by
  decide

private theorem u32_cast_usize_small (round : U32) (hr : round.val < 10) :
    (UScalar.cast .Usize round).val = round.val := by
  rw [UScalar.cast_val_eq]
  have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by omega)

private theorem array_update_preserves_and_sets
    {n : Usize} (a a' : Array aspis_core.field.QM31 n) (idx : Usize) (v : aspis_core.field.QM31)
    (hidx : idx.val < n.val) (hupd : Array.update a idx v = ok a') :
    a'.val[idx.val]! = v ∧ ∀ j, j < n.val → j ≠ idx.val → a'.val[j]! = a.val[j]! := by
  have hlen : idx.val < a.val.length := by rw [a.property]; exact hidx
  obtain ⟨r, hr, hval⟩ := I2.spec_to_ok29 (Array.update_spec a idx v hlen)
  have heq : r = a' := Result.ok_injective (hr.symm.trans hupd)
  subst heq
  refine ⟨?_, ?_⟩
  · have hlen' : idx.val < r.val.length := by rw [r.property]; exact hidx
    rw [getElem!_pos r.val idx.val hlen']
    simp [hval, Array.set]
  · intro j hj hne
    have hjlen : j < a.val.length := by rw [a.property]; exact hj
    have hjlen' : j < r.val.length := by rw [r.property]; exact hj
    rw [getElem!_pos r.val j hjlen', getElem!_pos a.val j hjlen]
    simp [hval, Array.set, List.getElem_set_ne (Ne.symm hne)]

/-- `host_sumcheck.set_suffix` only updates indices `≥ round + 1`, preserving all `j < round`. -/
private theorem set_suffix_preserves_prefix
    (point point' : Array aspis_core.field.QM31 10#usize)
    (round remaining : U32) (assignment : Usize)
    (hr : round.val < 10) (hrem : round.val + 1 + remaining.val ≤ 10)
    (h : host_sumcheck.set_suffix point round remaining assignment = ok point') :
    ∀ j, j < round.val → point'.val[j]! = point.val[j]! := by
  unfold host_sumcheck.set_suffix host_sumcheck.set_suffix_loop at h
  have hinv := I1.loop_return_invariant
    (fun (st : (Array aspis_core.field.QM31 10#usize) × U32) =>
      host_sumcheck.set_suffix_loop.body round remaining assignment st.1 st.2)
    (fun st => st.2.val ≤ remaining.val ∧ ∀ j, j < round.val → st.1.val[j]! = point.val[j]!)
    (fun out => ∀ j, j < round.val → out.val[j]! = point.val[j]!)
    ?_ (point, 0#u32) ⟨by change 0 ≤ remaining.val; omega, fun _ _ => rfl⟩ point' h
  · exact hinv
  · rintro ⟨pt, off⟩ ⟨hoff, hpt⟩ res hbody
    dsimp only at hbody
    unfold host_sumcheck.set_suffix_loop.body at hbody
    by_cases hlt : off < remaining
    · simp only [hlt, ↓reduceIte, lift, bind_tc_ok, bind_ok] at hbody
      obtain ⟨q, _, hbody⟩ := I1.bind_returns _ _ _ hbody
      obtain ⟨a, ha, hbody⟩ := I1.bind_returns _ _ _ hbody
      have hinj := Result.ok_injective hbody
      subst hinj
      have hlt_v : off.val < remaining.val := hlt
      have hi4 : (U32.wrapping_add round 1#u32).val = round.val + 1 :=
        u32_next_round_val round hr
      have hi5 : (U32.wrapping_add (U32.wrapping_add round 1#u32) off).val =
          round.val + 1 + off.val := by
        simp only [U32.wrapping_add, UScalar.val, BitVec.toNat_add, UScalarTy.numBits]
        change ((U32.wrapping_add round 1#u32).val + off.val) % 2 ^ 32 = round.val + 1 + off.val
        rw [hi4]; exact Nat.mod_eq_of_lt (by omega)
      have hi6 : (UScalar.cast .Usize (U32.wrapping_add (U32.wrapping_add round 1#u32) off)).val =
          round.val + 1 + off.val := by
        rw [u32_cast_usize_small _ (by omega), hi5]
      have hoff1 : (U32.wrapping_add off 1#u32).val = off.val + 1 := by
        simp only [U32.wrapping_add, UScalar.val, BitVec.toNat_add, UScalarTy.numBits]
        have h1 : (1#u32).val = 1 := rfl
        change (off.val + (1#u32).val) % 2 ^ 32 = off.val + 1
        rw [h1]; exact Nat.mod_eq_of_lt (by omega)
      have hupd := array_update_preserves_and_sets pt a
        (UScalar.cast .Usize (U32.wrapping_add (U32.wrapping_add round 1#u32) off)) q
        (by change _ < 10; omega) ha
      refine ⟨by rw [hoff1]; omega, fun j hj => ?_⟩
      rw [hupd.2 j (by change j < 10; omega) (by rw [hi6]; omega), hpt j hj]
    · simp only [hlt, ↓reduceIte] at hbody
      have hinj := Result.ok_injective hbody
      subst hinj
      exact hpt

/-- `host_sumcheck.folded_sample_sum` only mutates `point` via `set_suffix`, preserving all `j < round`. -/
private theorem folded_sample_sum_preserves_prefix {F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (plain absorbed : Slice aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (point point' : Array aspis_core.field.QM31 10#usize)
    (round remaining : U32) (half flips : Usize) (compose compose' : F)
    (r : core.result.Result aspis_core.field.QM31 r1_wire.Error)
    (hr : round.val < 10) (hrem : round.val + 1 + remaining.val ≤ 10)
    (h : host_sumcheck.folded_sample_sum fnInst plain absorbed columns point round remaining half
      flips compose = ok (r, point', compose')) :
    ∀ j, j < round.val → point'.val[j]! = point.val[j]! := by
  unfold host_sumcheck.folded_sample_sum host_sumcheck.folded_sample_sum_loop at h
  have hinv := I1.loop_return_invariant
    (fun (st : (Array aspis_core.field.QM31 10#usize) × F × aspis_core.field.QM31 × Usize) =>
      host_sumcheck.folded_sample_sum_loop.body fnInst plain absorbed columns round remaining half
        flips st.1 st.2.1 st.2.2.1 st.2.2.2)
    (fun st => ∀ j, j < round.val → st.1.val[j]! = point.val[j]!)
    (fun out => ∀ j, j < round.val → out.2.1.val[j]! = point.val[j]!)
    ?_ (point, compose, aspis_core.field.QM31.ZERO, 0#usize) (fun _ _ => rfl) (r, point', compose') h
  · exact hinv
  · rintro ⟨pt, comp, val, asgn⟩ hpt res hbody
    dsimp only at hbody
    unfold host_sumcheck.folded_sample_sum_loop.body at hbody
    by_cases hlt : asgn < half
    · simp only [hlt, ↓reduceIte] at hbody
      obtain ⟨pt1, hset, hbody⟩ := I1.bind_returns _ _ _ hbody
      have hpt1 : ∀ j, j < round.val → pt1.val[j]! = point.val[j]! := fun j hj =>
        (set_suffix_preserves_prefix pt pt1 round remaining asgn hr hrem hset j hj).trans (hpt j hj)
      obtain ⟨claims, _, hbody⟩ := I1.bind_returns _ _ _ hbody
      obtain ⟨rc, comp1, _, hbody⟩ := bind_returns_pair hbody
      cases rc with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at hbody
        have hinj := Result.ok_injective hbody
        subst hinj
        exact hpt1
      | Ok v =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok] at hbody
        obtain ⟨v1, _, hbody⟩ := I1.bind_returns _ _ _ hbody
        simp only [lift, bind_tc_ok, bind_ok] at hbody
        have hinj := Result.ok_injective hbody
        subst hinj
        exact hpt1
    · simp only [hlt, ↓reduceIte] at hbody
      have hinj := Result.ok_injective hbody
      subst hinj
      exact hpt

/-- `host_sumcheck.folded_round_values` only updates `point[round]` and indices `> round`,
preserving all coordinates `j < round`. -/
theorem folded_round_values_preserves_prefix {F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (tables : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (point point1 : Array aspis_core.field.QM31 10#usize)
    (round : U32) (hr : round.val < 10)
    (compose compose1 : F)
    (r : core.result.Result (Array aspis_core.field.QM31 28#usize) r1_wire.Error)
    (h : host_sumcheck.folded_round_values fnInst tables columns point round compose =
      ok (r, point1, compose1)) :
    ∀ j, j < round.val → point1.val[j]! = point.val[j]! := by
  unfold host_sumcheck.folded_round_values at h
  simp only [lift, bind_tc_ok, bind_ok] at h
  obtain ⟨flips, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨flips1, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨flip_s, _, h⟩ := I1.bind_returns _ _ _ h
  have hrem_val : (U32.wrapping_sub 9#u32 round).val = 9 - round.val := by
    rw [U32.wrapping_sub_val_eq, UScalar.size_def]
    have h9 : (9#u32).val = 9 := rfl
    have h32 : 2 ^ UScalarTy.U32.numBits = 2 ^ 32 := rfl
    rw [h9, h32]
    have hsub : 9 + (2 ^ 32 - round.val) = 2 ^ 32 + (9 - round.val) := by omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hrem_le : round.val + 1 + (U32.wrapping_sub 9#u32 round).val ≤ 10 := by omega
  unfold host_sumcheck.folded_round_values_loop at h
  have hinv := I1.loop_return_invariant
    (fun (st : (Array aspis_core.field.QM31 10#usize) × F × (Array aspis_core.field.QM31 28#usize) × U32) =>
      host_sumcheck.folded_round_values_loop.body fnInst tables columns round
        (U32.wrapping_sub 9#u32 round) (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round))
        flips1 flip_s st.1 st.2.1 st.2.2.1 st.2.2.2)
    (fun st => ∀ j, j < round.val → st.1.val[j]! = point.val[j]!)
    (fun out => ∀ j, j < round.val → out.2.1.val[j]! = point.val[j]!)
    ?_ (point, compose, Array.repeat 28#usize aspis_core.field.QM31.ZERO, 0#u32) (fun _ _ => rfl)
    (r, point1, compose1) h
  · exact hinv
  · rintro ⟨pt, comp, vals, samp⟩ hpt res hbody
    dsimp only at hbody
    unfold host_sumcheck.folded_round_values_loop.body at hbody
    by_cases hlt : samp < 28#u32
    · simp only [hlt, ↓reduceIte] at hbody
      obtain ⟨c, _, hbody⟩ := I1.bind_returns _ _ _ hbody
      obtain ⟨q, _, hbody⟩ := I1.bind_returns _ _ _ hbody
      simp only [lift, bind_tc_ok, bind_ok] at hbody
      obtain ⟨pt1, hupd, hbody⟩ := I1.bind_returns _ _ _ hbody
      have hcu := u32_cast_usize_small round hr
      have hupd_s := array_update_preserves_and_sets pt pt1 (UScalar.cast .Usize round) q
        (by change _ < 10; omega) hupd
      have hpt1 : ∀ j, j < round.val → pt1.val[j]! = point.val[j]! := fun j hj => by
        rw [hupd_s.2 j (by change j < 10; omega) (by rw [hcu]; omega), hpt j hj]
      obtain ⟨pl, _, hbody⟩ := I1.bind_returns _ _ _ hbody
      obtain ⟨ab, _, hbody⟩ := I1.bind_returns _ _ _ hbody
      obtain ⟨rs, pt2, comp1, hsum, hbody⟩ := bind_returns_3 hbody
      have hpt2 : ∀ j, j < round.val → pt2.val[j]! = point.val[j]! := fun j hj =>
        (folded_sample_sum_preserves_prefix fnInst _ _ columns pt1 pt2 round
          (U32.wrapping_sub 9#u32 round) _ flips1 comp comp1 rs hr hrem_le hsum j hj).trans (hpt1 j hj)
      cases rs with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at hbody
        have hinj := Result.ok_injective hbody
        subst hinj
        exact hpt2
      | Ok v =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_ok, bind_ok] at hbody
        obtain ⟨vals1, _, hbody⟩ := I1.bind_returns _ _ _ hbody
        have hinj := Result.ok_injective hbody
        subst hinj
        exact hpt2
    · simp only [hlt, ↓reduceIte] at hbody
      have hinj := Result.ok_injective hbody
      subst hinj
      exact hpt

/-- Monotonicity of `FoldedLoopModelTrace` in its postcondition. -/
private theorem folded_loop_trace_weaken {F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (H : Hash) (x : Public) (payload : Nat → Fin 256 × Bytes)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) :
    ∀ (n : Nat) (s : State) (o : alloc.vec.Vec U8) (c : F)
      (t : host_sumcheck.Folded) (p : Array aspis_core.field.QM31 10#usize)
      (r : aspis_core.field.QM31) (rd : U32)
      (P Q : Array aspis_core.field.QM31 10#usize → aspis_core.field.QM31 →
        alloc.vec.Vec U8 → F → Prop),
      (∀ a b c d, P a b c d → Q a b c d) →
      FoldedLoopModelTrace fnInst H x payload columns n s o c t p r rd P →
      FoldedLoopModelTrace fnInst H x payload columns n s o c t p r rd Q := by
  intro n
  induction n with
  | zero =>
    intro s o c t p r rd P Q hPQ h
    rcases h with ⟨v1, v2, c1, h1, h2, h3, hp⟩
    exact ⟨v1, v2, c1, h1, h2, h3, hPQ _ _ _ _ hp⟩
  | succ k ihk =>
    intro s o c t p r rd P Q hPQ h
    rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      ihk _ _ _ _ _ _ _ P Q hPQ h17⟩

/-- Every `FoldedLoopModelTrace` preserves all coordinates `j < round` of `point` into the final `alpha`. -/
private theorem folded_loop_trace_preserves_prefix {F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (H : Hash) (x : Public) (payload : Nat → Fin 256 × Bytes)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) :
    ∀ (n : Nat) (s : State) (o : alloc.vec.Vec U8) (c : F)
      (t : host_sumcheck.Folded) (p : Array aspis_core.field.QM31 10#usize)
      (r : aspis_core.field.QM31) (rd : U32)
      (P : Array aspis_core.field.QM31 10#usize → aspis_core.field.QM31 →
        alloc.vec.Vec U8 → F → Prop),
      rd.val + n = 10 →
      FoldedLoopModelTrace fnInst H x payload columns n s o c t p r rd P →
      FoldedLoopModelTrace fnInst H x payload columns n s o c t p r rd
        (fun alpha run bytesF compF =>
          P alpha run bytesF compF ∧ ∀ j, j < rd.val → alpha.val[j]! = p.val[j]!) := by
  intro n
  induction n with
  | zero =>
    intro s o c t p r rd P _ h
    rcases h with ⟨v1, v2, c1, h1, h2, h3, hp⟩
    exact ⟨v1, v2, c1, h1, h2, h3, hp, fun _ _ => rfl⟩
  | succ k ihk =>
    intro s o c t p r rd P hrm h
    rcases h with ⟨vals, pt1, comp1, poly, q, wide, enc, rec, chal, pt2, out1, q1, q2, tb1,
      hfrv, hint, hbd, hne, hwide, henc, hrec, hparse, hframed, hchal, hupd, hchk, hext, hidx1,
      hevalp, hfold, htail⟩
    have hnextr : (U32.wrapping_add rd 1#u32).val = rd.val + 1 := u32_next_round_val rd (by omega)
    have htail' := ihk _ out1 comp1 tb1 pt2 q2 (U32.wrapping_add rd 1#u32) P (by omega) htail
    have hcu := u32_cast_usize_small rd (by omega)
    have hpt1_pres := folded_round_values_preserves_prefix fnInst t columns p pt1 rd (by omega)
      c comp1 (.Ok vals) hfrv
    have hpt2_pres := array_update_preserves_and_sets pt1 pt2 (UScalar.cast .Usize rd) chal
      (by change _ < 10; omega) hupd
    refine ⟨vals, pt1, comp1, poly, q, wide, enc, rec, chal, pt2, out1, q1, q2, tb1,
      hfrv, hint, hbd, hne, hwide, henc, hrec, hparse, hframed, hchal, hupd, hchk, hext, hidx1,
      hevalp, hfold, ?_⟩
    refine folded_loop_trace_weaken fnInst H x payload columns k _ out1 comp1 tb1 pt2 q2
      (U32.wrapping_add rd 1#u32) _ _ ?_ htail'
    intro alpha run bytesF compF ⟨hp, hpres⟩
    refine ⟨hp, fun j hj => ?_⟩
    rw [hpres j (by omega), hpt2_pres.2 j (by change j < 10; omega) (by rw [hcu]; omega), hpt1_pres j hj]

/-- Helper: `loop body x = ok y` unfolds one step via `Aeneas.Std.loop`. -/
private theorem loop_unfold_ok {α β : Type} (body : α → Result (ControlFlow α β))
    (x : α) (y : β) (h : loop body x = ok y) :
    (body x = ok (ControlFlow.done y)) ∨
    (∃ x', body x = ok (ControlFlow.cont x') ∧ loop body x' = ok y) := by
  rw [loop] at h
  obtain ⟨cf, hcf, hrest⟩ := I1.bind_returns _ _ _ h
  cases cf with
  | done y' =>
    have hy : y' = y := Result.ok_injective hrest
    subst hy
    exact Or.inl hcf
  | cont x' =>
    exact Or.inr ⟨x', hcf, hrest⟩

/-- Inductive inversion of `host_sumcheck.prove_sumcheck_folded_full_loop` on `.Ok (pointF, runningF)`:
constructs `FoldedLoopModelTrace` directly from any successful execution of `prove_sumcheck_folded_full_loop`
(such as the one returned by `Pin3Con.prove_sumcheck_folded_complete_host`), AND proves that
every coordinate `pointF.val[i]!` (`round ≤ i < 10`) equals the model's `Semantic.sample z_i.squeezed`.

`hpay_match` ties each round's framed record `rec` (from `r1_wire.record`) to the model's
`payload (15 + r)` (which holds by construction when `payload (15 + r) = (2, enc_bytes)`). -/
theorem folded_loop_trace_of_loop_ok {F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (H : Hash) (x : Public) (payload : Nat → Fin 256 × Bytes)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hpay_match : ∀ (r : U32) (enc rec : alloc.vec.Vec U8),
      r.val < 10 →
      r1_wire.record (U8.wrapping_add 15#u8 (UScalar.cast .U8 r)) (alloc.vec.Vec.deref enc) = ok (.Ok rec) →
      (alloc.vec.Vec.deref rec).val.map sourceByte =
        framed4 (payload (15 + r.val)).1 (payload (15 + r.val)).2) :
    ∀ (n : Nat) (s : State) (output : alloc.vec.Vec U8) (compose : F)
      (tables : host_sumcheck.Folded) (point : Array aspis_core.field.QM31 10#usize)
      (running : aspis_core.field.QM31) (round : U32)
      (pointF : Array aspis_core.field.QM31 10#usize) (runningF : aspis_core.field.QM31)
      (transcriptF : r1_wire.SemanticTranscript Hash) (outputF : alloc.vec.Vec U8)
      (composeF : F),
      round.val + n = 10 →
      host_sumcheck.prove_sumcheck_folded_full_loop oracleDigest fnInst
        { state := sourceState s, hash := H,
          next_row := U8.wrapping_add 15#u8 (UScalar.cast .U8 round) }
        output columns compose tables point running round =
        ok (.Ok (pointF, runningF), transcriptF, outputF, composeF) →
      FoldedLoopModelTrace fnInst H x payload columns n s output compose tables point running round
        (fun alpha run bytesF compF =>
          alpha = pointF ∧ run = runningF ∧ bytesF = outputF ∧ compF = composeF ∧
          ∀ (i : Nat), round.val ≤ i → i < 10 →
            qm31EqQ4 alpha.val[i]!
              (Semantic.sample (rowAnswers4 x H
                (Semantic.rows x H payload (15 + round.val) (i - round.val) s).state
                (15 + i) (payload (15 + i)).1 (payload (15 + i)).2).squeezed)) := by
  intro n
  induction n with
  | zero =>
    intro s output compose tables point running round pointF runningF transcriptF outputF composeF
      hrm hloop
    have hge : ¬ round < 10#u32 := by intro h; change round.val < 10 at h; omega
    unfold host_sumcheck.prove_sumcheck_folded_full_loop at hloop
    rcases loop_unfold_ok _ _ _ hloop with hdone | ⟨x', hcont, _⟩
    · dsimp only at hdone
      unfold host_sumcheck.prove_sumcheck_folded_full_loop.body at hdone
      simp only [hge, ↓reduceIte] at hdone
      obtain ⟨r, hr, hdone⟩ := I1.bind_returns _ _ _ hdone
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at hdone
        have hinj := Result.ok_injective hdone
        exact absurd (congrArg (fun p => p.1) (ControlFlow.done.inj hinj)) (by simp)
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok] at hdone
        obtain ⟨r1, compose1, hcall, hdone⟩ := bind_returns_pair hdone
        cases r1 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at hdone
          have hinj := Result.ok_injective hdone
          exact absurd (congrArg (fun p => p.1) (ControlFlow.done.inj hinj)) (by simp)
        | Ok val1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok] at hdone
          obtain ⟨b, hb, hdone⟩ := I1.bind_returns _ _ _ hdone
          cases b with
          | true =>
            simp only [↓reduceIte] at hdone
            have hinj := Result.ok_injective hdone
            exact absurd (congrArg (fun p => p.1) (ControlFlow.done.inj hinj)) (by simp)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hdone
            have hinj := ControlFlow.done.inj (Result.ok_injective hdone)
            have hp : point = pointF := by
              have h1 := congrArg (fun p => p.1) hinj
              simpa using congrArg Prod.fst (core.result.Result.Ok.inj h1)
            have hrun : running = runningF := by
              have h1 := congrArg (fun p => p.1) hinj
              simpa using congrArg Prod.snd (core.result.Result.Ok.inj h1)
            have hout : output = outputF := congrArg (fun p => p.2.2.1) hinj
            have hcomp : compose1 = composeF := congrArg (fun p => p.2.2.2) hinj
            exact ⟨val, val1, compose1, hr, hcall, hb, hp, hrun, hout, hcomp, fun i hi1 hi2 => by omega⟩
    · dsimp only at hcont
      unfold host_sumcheck.prove_sumcheck_folded_full_loop.body at hcont
      simp only [hge, ↓reduceIte] at hcont
      obtain ⟨r, _, hcont⟩ := I1.bind_returns _ _ _ hcont
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at hcont
        exact absurd (Result.ok_injective hcont) (by simp)
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok] at hcont
        obtain ⟨r1, _, _, hcont⟩ := bind_returns_pair hcont
        cases r1 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at hcont
          exact absurd (Result.ok_injective hcont) (by simp)
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok] at hcont
          obtain ⟨b, _, hcont⟩ := I1.bind_returns _ _ _ hcont
          cases b <;> simp at hcont
  | succ m ih =>
    intro s output compose tables point running round pointF runningF transcriptF outputF composeF
      hrm hloop
    have hlt : round < 10#u32 := by change round.val < 10; omega
    have hrowv : (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val = 15 + round.val :=
      u8_stage7_row_val round (by omega)
    have hnextr : (U32.wrapping_add round 1#u32).val = round.val + 1 :=
      u32_next_round_val round (by omega)
    unfold host_sumcheck.prove_sumcheck_folded_full_loop at hloop
    rcases loop_unfold_ok _ _ _ hloop with hdone | ⟨x', hcont, htail⟩
    · -- Cannot exit with `.Ok` on `round < 10`: the only `done` branch here returns `.Err`
      dsimp only at hdone
      unfold host_sumcheck.prove_sumcheck_folded_full_loop.body at hdone
      simp only [hlt, ↓reduceIte] at hdone
      obtain ⟨r, _, _, _, _, _, _, hdone⟩ := bind_returns_6 hdone
      cases r with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_ok, bind_ok] at hdone
        exact absurd (Result.ok_injective hdone) (by simp)
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at hdone
        have hinj := Result.ok_injective hdone
        exact absurd (congrArg (fun p => p.1) (ControlFlow.done.inj hinj)) (by simp)
    · dsimp only at hcont
      unfold host_sumcheck.prove_sumcheck_folded_full_loop.body at hcont
      simp only [hlt, ↓reduceIte] at hcont
      obtain ⟨r, transcript1, output1, tables1, point2, compose1, hpr, hcont⟩ :=
        bind_returns_6 hcont
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at hcont
        exact absurd (Result.ok_injective hcont) (by simp)
      | Ok q2 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_ok, bind_ok] at hcont
        have hx' : (transcript1, output1, compose1, tables1, point2, q2, U32.wrapping_add round 1#u32) = x' :=
          ControlFlow.cont.inj (Result.ok_injective hcont)
        subst hx'
        -- Invert prove_folded_round
        unfold host_sumcheck.prove_folded_round at hpr
        obtain ⟨rfv, point1, compose1', hfrv, hpr⟩ := bind_returns_3 hpr
        cases rfv with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at hpr
          exact absurd (congrArg Prod.fst (Result.ok_injective hpr)) (by simp)
        | Ok vals =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok] at hpr
          obtain ⟨rfin, transcript1', output1', point2', hfin, hpr⟩ := bind_returns_4 hpr
          cases rfin with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at hpr
            exact absurd (congrArg Prod.fst (Result.ok_injective hpr)) (by simp)
          | Ok q2' =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hpr
            have hfold_and_eq :
                q2' = q2 ∧ transcript1' = transcript1 ∧ output1' = output1 ∧
                point2' = point2 ∧ compose1' = compose1 ∧
                (if round < 9#u32 then
                  ∃ qf, Array.index_usize point2 (UScalar.cast .Usize round) = ok qf ∧
                    host_sumcheck.Folded.fold tables round qf = ok tables1
                 else tables1 = tables) := by
              by_cases h9 : round < 9#u32
              · simp only [h9, ↓reduceIte, lift, bind_tc_ok, bind_ok] at hpr
                obtain ⟨qf, hqf, hpr⟩ := I1.bind_returns _ _ _ hpr
                obtain ⟨tb1, htb1, hpr⟩ := I1.bind_returns _ _ _ hpr
                have hinj := Result.ok_injective hpr
                have hq2e : q2' = q2 := core.result.Result.Ok.inj (congrArg Prod.fst hinj)
                have htr1e : transcript1' = transcript1 := congrArg (fun p => p.2.1) hinj
                have hout1e : output1' = output1 := congrArg (fun p => p.2.2.1) hinj
                have htb1e : tb1 = tables1 := congrArg (fun p => p.2.2.2.1) hinj
                have hp2e : point2' = point2 := congrArg (fun p => p.2.2.2.2.1) hinj
                have hc1e : compose1' = compose1 := congrArg (fun p => p.2.2.2.2.2) hinj
                subst hq2e htr1e hout1e htb1e hp2e hc1e
                exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [h9]; exact ⟨qf, hqf, htb1⟩⟩
              · simp only [h9, ↓reduceIte] at hpr
                have hinj := Result.ok_injective hpr
                have hq2e : q2' = q2 := core.result.Result.Ok.inj (congrArg Prod.fst hinj)
                have htr1e : transcript1' = transcript1 := congrArg (fun p => p.2.1) hinj
                have hout1e : output1' = output1 := congrArg (fun p => p.2.2.1) hinj
                have htb1e : tables = tables1 := congrArg (fun p => p.2.2.2.1) hinj
                have hp2e : point2' = point2 := congrArg (fun p => p.2.2.2.2.1) hinj
                have hc1e : compose1' = compose1 := congrArg (fun p => p.2.2.2.2.2) hinj
                subst hq2e htr1e hout1e hp2e hc1e
                exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [h9, htb1e.symm]⟩
            obtain ⟨rfl, rfl, rfl, rfl, rfl, hfold_branch⟩ := hfold_and_eq
            -- Invert finish_round
            unfold host_sumcheck.finish_round at hfin
            obtain ⟨poly, hint, hfin⟩ := I1.bind_returns _ _ _ hfin
            obtain ⟨q, hbd, hfin⟩ := I1.bind_returns _ _ _ hfin
            obtain ⟨bne_res, hne, hfin⟩ := I1.bind_returns _ _ _ hfin
            cases bne_res with
            | true =>
              simp only [↓reduceIte, lift, bind_tc_ok, bind_ok] at hfin
              exact absurd (congrArg Prod.fst (Result.ok_injective hfin)) (by simp)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_tc_ok, bind_ok] at hfin
              obtain ⟨wide, hwide, hfin⟩ := I1.bind_returns _ _ _ hfin
              obtain ⟨enc, henc, hfin⟩ := I1.bind_returns _ _ _ hfin
              obtain ⟨rrec, hrec, hfin⟩ := I1.bind_returns _ _ _ hfin
              cases rrec with
              | Err _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at hfin
                exact absurd (congrArg Prod.fst (Result.ok_injective hfin)) (by simp)
              | Ok rec =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok] at hfin
                obtain ⟨rsem, tr1, hsem, hfin⟩ := bind_returns_pair hfin
                cases rsem with
                | Err _ =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at hfin
                  exact absurd (congrArg Prod.fst (Result.ok_injective hfin)) (by simp)
                | Ok chal =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_ok, bind_ok] at hfin
                  obtain ⟨pt2, hupd, hfin⟩ := I1.bind_returns _ _ _ hfin
                  obtain ⟨rchk, hchk, hfin⟩ := I1.bind_returns _ _ _ hfin
                  cases rchk with
                  | Err _ =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok] at hfin
                    exact absurd (congrArg Prod.fst (Result.ok_injective hfin)) (by simp)
                  | Ok u =>
                    cases u
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_ok, bind_ok] at hfin
                    obtain ⟨out1, hext, hfin⟩ := I1.bind_returns _ _ _ hfin
                    obtain ⟨q1, hidx1, hfin⟩ := I1.bind_returns _ _ _ hfin
                    obtain ⟨q2_e, hevalp, hfin⟩ := I1.bind_returns _ _ _ hfin
                    have hinj := Result.ok_injective hfin
                    have hq2e : q2_e = q2' := core.result.Result.Ok.inj (congrArg Prod.fst hinj)
                    have htr1e : tr1 = transcript1' := congrArg (fun p => p.2.1) hinj
                    have hout1e : out1 = output1' := congrArg (fun p => p.2.2.1) hinj
                    have hpt2e : pt2 = point2' := congrArg (fun p => p.2.2.2) hinj
                    subst hq2e htr1e hout1e hpt2e
                    have hframed : (alloc.vec.Vec.deref rec).val.map sourceByte =
                        framed4 (payload (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val).1
                          (payload (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val).2 := by
                      rw [hrowv]
                      exact hpay_match round enc rec (by omega) hrec
                    obtain ⟨hparse, hchal, htr1_eq, hchal_eq⟩ :=
                      semantic_transcript_semantic_ok_inv H x s
                        (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) (by omega)
                        (payload (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val).1
                        (payload (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val).2
                        (alloc.vec.Vec.deref rec) hframed chal tr1 hsem
                    have hnext_row_u8 :
                        U8.wrapping_add (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) 1#u8 =
                          U8.wrapping_add 15#u8 (UScalar.cast .U8 (U32.wrapping_add round 1#u32)) := by
                      by_cases h9 : round.val < 9
                      · exact u8_next_row_eq round h9
                      · have hr9 : round = 9#u32 := UScalar.eq_of_val_eq (by change round.val = 9; omega)
                        subst hr9; exact u8_row24_succ
                    rw [hnext_row_u8] at htr1_eq
                    subst htr1_eq
                    have htail_loop :
                        host_sumcheck.prove_sumcheck_folded_full_loop oracleDigest fnInst
                          { state := sourceState (rowAnswers4 x H s
                              (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val
                              (payload (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val).1
                              (payload (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val).2).advanced,
                            hash := H,
                            next_row := U8.wrapping_add 15#u8 (UScalar.cast .U8 (U32.wrapping_add round 1#u32)) }
                          out1 columns compose1' tables1 pt2 q2_e (U32.wrapping_add round 1#u32) =
                          ok (.Ok (pointF, runningF), transcriptF, outputF, composeF) := htail
                    have hrec_trace := ih
                      (rowAnswers4 x H s
                        (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val
                        (payload (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val).1
                        (payload (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val).2).advanced
                      out1 compose1' tables1 pt2 q2_e (U32.wrapping_add round 1#u32)
                      pointF runningF transcriptF outputF composeF (by omega) htail_loop
                    -- Note: coordinates `< round` or `= round` of `pt2` are preserved into `pointF`
                    -- We track `pt2.val[round.val]! = chal` directly via `FoldedLoopModelTrace` monotonicity!
                    refine ⟨vals, point1, compose1', poly, q, wide, enc, rec, chal, pt2, out1,
                      q1, q2_e, tables1, hfrv, hint, hbd, hne, hwide, henc, hrec, hparse, hframed,
                      hchal, hupd, hchk, hext, hidx1, hevalp, hfold_branch, ?_⟩
                    -- Strengthen `hrec_trace` postcondition to include coordinate `i = round.val`
                    -- using coordinate preservation of `pt2.val[round.val]!` in later rounds
                    have hpt2_at : pt2.val[round.val]! = chal := by
                      have hcu := u32_cast_usize_small round (by omega)
                      have hupd_spec := array_update_preserves_and_sets point1 pt2
                        (UScalar.cast .Usize round) chal (by change _ < 10; omega) hupd
                      rw [hcu] at hupd_spec
                      exact hupd_spec.1
                    have hrec_pres := folded_loop_trace_preserves_prefix fnInst H x payload columns
                      m _ out1 compose1' tables1 pt2 q2_e (U32.wrapping_add round 1#u32) _ (by omega)
                      hrec_trace
                    refine folded_loop_trace_weaken fnInst H x payload columns m _ out1 compose1'
                      tables1 pt2 q2_e (U32.wrapping_add round 1#u32) _ _ ?_ hrec_pres
                    intro alpha run bytesF compF ⟨⟨ha, hrun, hb, hc, hhi⟩, hpres⟩
                    refine ⟨ha, hrun, hb, hc, fun i hi1 hi2 => ?_⟩
                    by_cases hir : i = round.val
                    · subst hir
                      have hat : alpha.val[round.val]! = chal := by
                        rw [hpres round.val (by omega), hpt2_at]
                      rw [hat, Nat.sub_self]
                      simpa [Semantic.rows, hrowv] using hchal_eq
                    · have hi_ge : (U32.wrapping_add round 1#u32).val ≤ i := by omega
                      have hsub : i - round.val = (i - (round.val + 1)) + 1 := by omega
                      have hrow_step :
                          (Semantic.rows x H payload (15 + round.val) (i - round.val) s).state =
                            (Semantic.rows x H payload (15 + (U32.wrapping_add round 1#u32).val)
                              (i - (U32.wrapping_add round 1#u32).val)
                              (rowAnswers4 x H s
                                (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val
                                (payload (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val).1
                                (payload (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val).2).advanced).state := by
                        rw [hsub]
                        simp only [Semantic.rows, hnextr, hrowv]
                        have hadv : (rowAnswers4 x H s (15 + round.val)
                            (payload (15 + round.val)).1 (payload (15 + round.val)).2).advanced =
                            (Semantic.step x H s (15 + round.val)
                              (payload (15 + round.val)).1 (payload (15 + round.val)).2).state := rfl
                        rw [hadv, show 15 + round.val + 1 = 15 + (round.val + 1) by omega]
                      rw [hrow_step]
                      exact hhi i hi_ge hi2

/-! ## 3. Discharging `FoldedLoopModelTrace` from `prove_sumcheck_folded` (Round 0 → 10) -/

/-- Connects any successful `host_sumcheck.prove_sumcheck_folded` (specifically
`R2LS57Sumcheck.stage7_prove_sumcheck_folded_complete` / `Pin3Con.prove_sumcheck_folded_complete_host`)
directly into `FoldedLoopModelTrace` with exact `pointF`, `runningF`, `outputF` AND
componentwise `qm31EqQ4 pointF.val[i]! (Semantic.sample z_i.squeezed)` for all `i : Fin 10`. -/
theorem folded_loop_trace_of_prove_sumcheck_folded_ok {F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (H : Hash) (x : Public) (payload : Nat → Fin 256 × Bytes)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (s : State) (bytes15 : alloc.vec.Vec U8) (initial_claim : aspis_core.field.QM31)
    (compose : F)
    (pointF : Array aspis_core.field.QM31 10#usize) (runningF : aspis_core.field.QM31)
    (transcriptF : r1_wire.SemanticTranscript Hash) (outputF : alloc.vec.Vec U8)
    (hpay_match : ∀ (r : U32) (enc rec : alloc.vec.Vec U8),
      r.val < 10 →
      r1_wire.record (U8.wrapping_add 15#u8 (UScalar.cast .U8 r)) (alloc.vec.Vec.deref enc) = ok (.Ok rec) →
      (alloc.vec.Vec.deref rec).val.map sourceByte =
        framed4 (payload (15 + r.val)).1 (payload (15 + r.val)).2)
    (hprove : host_sumcheck.prove_sumcheck_folded oracleDigest fnInst
      { state := sourceState s, hash := H, next_row := 15#u8 }
      bytes15 initial_claim columns compose =
      ok (.Ok (pointF, runningF), transcriptF, outputF)) :
    ∃ (tables0 : host_sumcheck.Folded),
      host_sumcheck.Folded.new columns = ok tables0 ∧
      FoldedLoopModelTrace fnInst H x payload columns 10 s bytes15 compose tables0
        (Array.repeat 10#usize aspis_core.field.QM31.ZERO) initial_claim 0#u32
        (fun alpha run bytesF _ =>
          alpha = pointF ∧ run = runningF ∧ bytesF = outputF ∧
          ∀ i : Fin 10,
            qm31EqQ4 alpha.val[i.val]!
              (Semantic.sample (rowAnswers4 x H
                (Semantic.rows x H payload 15 i.val s).state
                (15 + i.val) (payload (15 + i.val)).1 (payload (15 + i.val)).2).squeezed)) := by
  unfold host_sumcheck.prove_sumcheck_folded at hprove
  obtain ⟨b, hb, hprove⟩ := I1.bind_returns _ _ _ hprove
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hprove
    exact absurd (congrArg Prod.fst (Result.ok_injective hprove)) (by simp)
  | true =>
    simp only [↓reduceIte] at hprove
    obtain ⟨⟨rfull, trF, outF, compF⟩, hfull, hprove⟩ := I1.bind_returns _ _ _ hprove
    have hinj := Result.ok_injective hprove
    have hrfull : rfull = .Ok (pointF, runningF) := congrArg Prod.fst hinj
    have htrF : trF = transcriptF := congrArg (fun p => p.2.1) hinj
    have houtF : outF = outputF := congrArg (fun p => p.2.2) hinj
    subst hrfull htrF houtF
    unfold host_sumcheck.prove_sumcheck_folded_full at hfull
    obtain ⟨tables0, htables0, hloop⟩ := I1.bind_returns _ _ _ hfull
    have hrow15 : U8.wrapping_add 15#u8 (UScalar.cast .U8 0#u32) = 15#u8 := by decide
    have hloop' :
        host_sumcheck.prove_sumcheck_folded_full_loop oracleDigest fnInst
          { state := sourceState s, hash := H,
            next_row := U8.wrapping_add 15#u8 (UScalar.cast .U8 0#u32) }
          bytes15 columns compose tables0
          (Array.repeat 10#usize aspis_core.field.QM31.ZERO) initial_claim 0#u32 =
          ok (.Ok (pointF, runningF), trF, outF, compF) := by
      rw [hrow15]; exact hloop
    have htr := folded_loop_trace_of_loop_ok fnInst H x payload columns hpay_match
      10 s bytes15 compose tables0 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)
      initial_claim 0#u32 pointF runningF trF outF compF (by decide) hloop'
    refine ⟨tables0, htables0, ?_⟩
    refine folded_loop_trace_weaken fnInst H x payload columns 10 s bytes15 compose tables0
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) initial_claim 0#u32 _ _ ?_ htr
    intro alpha run bytesF compF ⟨ha, hrun, hb, _, hall⟩
    have h0v : (0#u32).val = 0 := rfl
    exact ⟨ha, hrun, hb, fun i => by simpa [h0v] using hall i.val (by rw [h0v]; omega) i.isLt⟩

/-! ## 4. Complement of `Pin3Con.NoActivePole` at Round 9 -/

/-- Whenever the three round-9 guard checks return booleans `b1, b2, b3` and
`¬ Pin3Con.NoActivePole alpha`, `prover.check_extra_mask_challenges 9#u32 alpha`
returns `ok (.Err r1_wire.Error.ActivePole)`. -/
theorem check_extra_mask_challenges_active_pole_of_not_noActivePole
    (alpha : Array aspis_core.field.QM31 10#usize)
    (hnp : ¬ Pin3Con.NoActivePole alpha)
    (b1 b2 b3 : Bool)
    (h1 : prover.extra_mask_full_rank alpha.val[8]! alpha.val[9]! = ok b1)
    (h2 : prover.trace_guard_early16 alpha = ok b2)
    (h3 : prover.guard3.round_guard3 alpha = ok b3) :
    prover.check_extra_mask_challenges 9#u32 alpha = ok (.Err r1_wire.Error.ActivePole) := by
  have h8 : Array.index_usize alpha 8#usize = ok alpha.val[8]! := by
    have hlen : 8 < alpha.val.length := by rw [alpha.property]; decide
    simp [Array.index_usize, List.getElem?_eq_getElem hlen, List.getElem!_eq_getElem?_getD]
  have h9 : Array.index_usize alpha 9#usize = ok alpha.val[9]! := by
    have hlen : 9 < alpha.val.length := by rw [alpha.property]; decide
    simp [Array.index_usize, List.getElem?_eq_getElem hlen, List.getElem!_eq_getElem?_getD]
  unfold prover.check_extra_mask_challenges
  simp only [↓reduceIte, h8, h9, h1, bind_ok]
  cases b1 with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h2, bind_ok]
    cases b2 with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h3, bind_ok]
      cases b3 with
      | false => simp
      | true => exact absurd ⟨h1, h2, h3⟩ hnp

#print axioms semantic_transcript_semantic_ok_inv
#print axioms folded_round_values_preserves_prefix
#print axioms folded_loop_trace_of_loop_ok
#print axioms folded_loop_trace_of_prove_sumcheck_folded_ok
#print axioms check_extra_mask_challenges_active_pole_of_not_noActivePole

end PTOP.R2L.S57
end
