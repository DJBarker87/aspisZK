import R2LS7CircleHelpers
import PlatformWord

/-!
# Stage 7 Step 3b: Circle Rows 25–26, `EqualCirclePoints` Split & Stage 8 Handoff (`R2LS7CircleTail`)

Consumes `R2LS7CircleHelpers` and the `accepted` branch of `Stage7SumcheckSplit` (`pointF`,
`runningF`, `tr25`, `bytes16`, `encs`), executes `buildHelperTail` / `buildHelperTailProgram`
through rows 25 and 26 for THIS run's concrete `pointF`, `v25`, `scp25`, `v26`, `scp26`, and
splits unconditionally on `circ.2.z0 = circ.2.z1`:
1. `equalCirclePoints`: `circ.2.z0 = circ.2.z1` (`circ.2.equalPoints = true`), where
   `buildHelperTail` returns `ok (.Err .EqualCirclePoints, backend2)` and `buildHelperTailProgram`
   emits the exact 6 oracle reads `circ.1` (`u.reads x ++ v.reads x`); or
2. `accepted`: `circ.2.z0 ≠ circ.2.z1` (`circ.2.equalPoints = false`), where `buildHelperTail`
   returns `ok (.Ok built, backend2)` with exact CPS oracle read/outcome equality and ALL 12 fields
   of `Stage5To7HandoffValues` (= fields 6 to 17 of `PTOP.R2L.S8.Stage7To8Values`) for THIS run.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

noncomputable section
namespace PTOP.R2L.S7

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.ConsumerBridge
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Facts
open PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.X8 PTOP.R2L.S57

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 1024#usize) :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited aspis_core.circle.SecureCirclePoint :=
  ⟨{ x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }⟩

/-! ## 1. Full CPS Pair Equality for `challengeReferenceCirclePointProgram` (Rows 25 & 26) -/

theorem stage7_circle_row25_cps {A : Type} (H : Hash) (x : Public)
    (s : State) (tag : Fin 256) (p : Bytes) (framed : Slice U8)
    (hparse : ∃ parsed, r1_wire.parse_record 25#u8 framed = ok (.Ok parsed))
    (hframed : framed.val.map sourceByte = framed4 tag p)
    (scp : aspis_core.circle.SecureCirclePoint)
    (hsample : sampler.circle_sample
      (sourceState (rowAnswers4 x H s 25 tag p).squeezed)
      aspis_core.r0_transcript.CircleRow.First = ok scp)
    (next : (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    let z := rowAnswers4 x H s 25 tag p
    eval H (challengeReferenceCirclePointProgram
      { state := sourceState s, hash := H, next_row := 25#u8 } 25#u8 framed next) =
      (z.reads x ++ (eval H (next (.Ok scp,
        { state := sourceState z.advanced, hash := H, next_row := 26#u8 }))).1,
       (eval H (next (.Ok scp,
        { state := sourceState z.advanced, hash := H, next_row := 26#u8 }))).2) := by
  intro z
  apply Prod.ext
  · have h1 := stage7_circle_row25_queries_eq H x s tag p framed hparse hframed scp hsample next
    dsimp only at h1
    rw [h1, rowCode4_eval]
  · obtain ⟨parsed, hp⟩ := hparse
    have habs : H (digestAddress (semanticAbsorbParts (sourceState s) 25#u8 framed)) = z.absorbed := by
      have hrow : sourceByte (U8.wrapping_add 160#u8 25#u8) = ⟨(0xa0 + 25) % 256, by omega⟩ := by
        apply Fin.ext; decide
      congr 1
      simp only [digestAddress, semanticAbsorbParts, Array.to_slice, Array.make_val, Slice.from_val,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
        sourceState_bytes, hframed, List.append_assoc]
      change bytes s ++ ([sourceByte 0#u8, sourceByte (U8.wrapping_add 160#u8 25#u8)] ++ framed4 tag p) =
        frameAddress x (.semantic s 25 tag p)
      rw [hrow]; rfl
    have hsq : H (duplexSqueezeAddr (sourceState z.absorbed)) = z.squeezed := by
      congr 1; simp only [duplexSqueezeAddr, sourceState_bytes]; rfl
    have hadv : H (duplexAdvanceAddr (sourceState z.absorbed)) = z.advanced := by
      congr 1; simp only [duplexAdvanceAddr, sourceState_bytes]; rfl
    have h25_succ : U8.wrapping_add 25#u8 1#u8 = 26#u8 := by decide
    have hsample' : sampler.circle_sample (sourceState z.squeezed)
        aspis_core.r0_transcript.CircleRow.First = ok scp := hsample
    unfold challengeReferenceCirclePointProgram semanticSampleBlockProgram
      semanticSampleBlockValidatedProgram
    simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true, hp, result_program_ok, eval,
      habs, hsq, hadv, hsample', h25_succ]

theorem stage7_circle_row26_cps {A : Type} (H : Hash) (x : Public)
    (s : State) (tag : Fin 256) (p : Bytes) (framed : Slice U8)
    (hparse : ∃ parsed, r1_wire.parse_record 26#u8 framed = ok (.Ok parsed))
    (hframed : framed.val.map sourceByte = framed4 tag p)
    (scp : aspis_core.circle.SecureCirclePoint)
    (hsample : sampler.circle_sample
      (sourceState (rowAnswers4 x H s 26 tag p).squeezed)
      aspis_core.r0_transcript.CircleRow.Second = ok scp)
    (next : (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    let z := rowAnswers4 x H s 26 tag p
    eval H (challengeReferenceCirclePointProgram
      { state := sourceState s, hash := H, next_row := 26#u8 } 26#u8 framed next) =
      (z.reads x ++ (eval H (next (.Ok scp,
        { state := sourceState z.advanced, hash := H, next_row := 27#u8 }))).1,
       (eval H (next (.Ok scp,
        { state := sourceState z.advanced, hash := H, next_row := 27#u8 }))).2) := by
  intro z
  apply Prod.ext
  · have h1 := stage7_circle_row26_queries_eq H x s tag p framed hparse hframed scp hsample next
    dsimp only at h1
    rw [h1, rowCode4_eval]
  · obtain ⟨parsed, hp⟩ := hparse
    have hne : (26#u8 = 25#u8) = False := by decide
    have habs : H (digestAddress (semanticAbsorbParts (sourceState s) 26#u8 framed)) = z.absorbed := by
      have hrow : sourceByte (U8.wrapping_add 160#u8 26#u8) = ⟨(0xa0 + 26) % 256, by omega⟩ := by
        apply Fin.ext; decide
      congr 1
      simp only [digestAddress, semanticAbsorbParts, Array.to_slice, Array.make_val, Slice.from_val,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
        sourceState_bytes, hframed, List.append_assoc]
      change bytes s ++ ([sourceByte 0#u8, sourceByte (U8.wrapping_add 160#u8 26#u8)] ++ framed4 tag p) =
        frameAddress x (.semantic s 26 tag p)
      rw [hrow]; rfl
    have hsq : H (duplexSqueezeAddr (sourceState z.absorbed)) = z.squeezed := by
      congr 1; simp only [duplexSqueezeAddr, sourceState_bytes]; rfl
    have hadv : H (duplexAdvanceAddr (sourceState z.absorbed)) = z.advanced := by
      congr 1; simp only [duplexAdvanceAddr, sourceState_bytes]; rfl
    have h26_succ : U8.wrapping_add 26#u8 1#u8 = 27#u8 := by decide
    have hsample' : sampler.circle_sample (sourceState z.squeezed)
        aspis_core.r0_transcript.CircleRow.Second = ok scp := hsample
    unfold challengeReferenceCirclePointProgram semanticSampleBlockProgram
      semanticSampleBlockValidatedProgram
    simp only [hne, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, hp, result_program_ok, eval,
      habs, hsq, hadv, hsample', h26_succ]

/-! ## 2. Sequential Row Lookup & 27-Row `semantic_bytes_eq` Assembly -/

private theorem find_published_record_seq :
    ∀ (rows : List Row4) (base : Nat),
      (∀ j (hj : j < rows.length), (rows[j]'hj).row = base + j) →
      ∀ k (hk : k < rows.length),
        (rows.map fun z => PublishedRecord8.mk z.row z.payload).find?
          (fun rec => rec.row == base + k) =
          some (PublishedRecord8.mk (base + k) (rows[k]'hk).payload)
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | r0 :: tl, base, hrows, 0, _ => by
      have hr0 : r0.row = base := by simpa using hrows 0 (by simp)
      simp [List.find?, hr0]
  | r0 :: tl, base, hrows, k + 1, hk => by
      have hr0 : r0.row = base := by simpa using hrows 0 (by simp)
      have hneq : (r0.row == base + (k + 1)) = false := by
        rw [hr0]; exact beq_eq_false_iff_ne.mpr (by omega)
      have htl : ∀ j (hj : j < tl.length), (tl[j]'hj).row = (base + 1) + j := by
        intro j hj
        have h := hrows (j + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h
      have hih := find_published_record_seq tl (base + 1) htl k (by simp at hk; omega)
      have hadd : (base + 1) + k = base + (k + 1) := by omega
      rw [hadd] at hih
      simpa [List.find?, hneq] using hih

private lemma flatMap_finRange_eq {α β : Type} :
    ∀ (l : List α) (n : Nat) (hn : l.length = n) (g : α → List β),
      (List.finRange n).flatMap (fun i => g (l[i.val]'(by rw [hn]; exact i.isLt))) = l.flatMap g
  | [], 0, _, _ => rfl
  | x :: xs, n + 1, hn, g => by
      have hn' : xs.length = n := by simp at hn; exact hn
      have hfr : List.finRange (n + 1) = 0 :: (List.finRange n).map Fin.succ := List.finRange_succ
      rw [hfr, List.flatMap_cons, List.flatMap_map]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [flatMap_finRange_eq xs n hn' g]
      rfl

private theorem stage7_semantic_bytes_27_eq
    (c1Root : State) (payload : Nat → Fin 256 × Bytes)
    (bytes15 bytes16 bytes18 : alloc.vec.Vec U8)
    (scRows : List Row4) (z25 z26 : Row4)
    (hsc_len : scRows.length = 10)
    (hsc_row : ∀ i : Fin 10, (scRows[i.val]'(by rw [hsc_len]; exact i.isLt)).row = 15 + i.val)
    (hz25_row : z25.row = 25) (hz26_row : z26.row = 26)
    (hb15 : bytes15.val.map sourceByte =
      bytes c1Root ++ ((List.range 15).flatMap fun r => framed4 (payload r).1 (payload r).2))
    (hb16 : bytes16.val.map sourceByte =
      bytes15.val.map sourceByte ++ scRows.flatMap (fun r => framed4 2 r.payload))
    (hb18 : bytes18.val.map sourceByte =
      bytes16.val.map sourceByte ++ framed4 4 z25.payload ++ framed4 5 z26.payload)
    (hpay15_26 : ∀ r, 15 ≤ r → r ≤ 26 →
      payload r =
        (s57WireTag r,
          match ((scRows ++ [z25, z26]).map fun z => PublishedRecord8.mk z.row z.payload).find?
            (fun rec => rec.row == r) with
          | some rec => rec.payload
          | none => [])) :
    bytes18.val.map sourceByte =
      bytes c1Root ++ ((List.range 27).flatMap fun r => framed4 (payload r).1 (payload r).2) := by
  let allRows := scRows ++ [z25, z26]
  have hall_len : allRows.length = 12 := by simp [allRows, hsc_len]
  have hall_row : ∀ j (hj : j < allRows.length), (allRows[j]'hj).row = 15 + j := by
    intro j hj
    by_cases hj10 : j < 10
    · have hj_sc : j < scRows.length := by omega
      have hget : allRows[j]'hj = scRows[j]'hj_sc := List.getElem_append_left hj_sc
      rw [hget]
      exact hsc_row ⟨j, hj10⟩
    · have hcases : j = 10 ∨ j = 11 := by omega
      rcases hcases with rfl | rfl
      · have hget : allRows[10]'hj = ([z25, z26])[10 - scRows.length]'(by simp [hsc_len]) :=
          List.getElem_append_right (by omega)
        rw [hget]; simp [hsc_len, hz25_row]
      · have hget : allRows[11]'hj = ([z25, z26])[11 - scRows.length]'(by simp [hsc_len]) :=
          List.getElem_append_right (by omega)
        rw [hget]; simp [hsc_len, hz26_row]
  have hpay_sc : ∀ i : Fin 10,
      payload (15 + i.val) = (2, (scRows[i.val]'(by rw [hsc_len]; exact i.isLt)).payload) := by
    intro i
    have hp := hpay15_26 (15 + i.val) (by omega) (by omega)
    have hf := find_published_record_seq allRows 15 hall_row i.val (by omega)
    have htag : s57WireTag (15 + i.val) = 2 := by
      unfold s57WireTag; split_ifs <;> omega
    have hget : allRows[i.val]'(by omega) = scRows[i.val]'(by rw [hsc_len]; exact i.isLt) :=
      List.getElem_append_left _
    rw [hp, htag, hf, hget]
  have hpay_25 : payload 25 = (4, z25.payload) := by
    have hp := hpay15_26 25 (by omega) (by omega)
    have hf0 := find_published_record_seq allRows 15 hall_row 10 (by omega)
    have hget : allRows[10]'(by omega) = z25 := by
      rw [List.getElem_append_right (by omega)]; simp [hsc_len]
    have hf : (allRows.map fun z => PublishedRecord8.mk z.row z.payload).find?
        (fun rec => rec.row == 25) = some (PublishedRecord8.mk 25 z25.payload) := by
      simpa only [Nat.reduceAdd, hget] using hf0
    have htag : s57WireTag 25 = 4 := by decide
    rw [hp, htag, hf]
  have hpay_26 : payload 26 = (5, z26.payload) := by
    have hp := hpay15_26 26 (by omega) (by omega)
    have hf0 := find_published_record_seq allRows 15 hall_row 11 (by omega)
    have hget : allRows[11]'(by omega) = z26 := by
      rw [List.getElem_append_right (by omega)]; simp [hsc_len]
    have hf : (allRows.map fun z => PublishedRecord8.mk z.row z.payload).find?
        (fun rec => rec.row == 26) = some (PublishedRecord8.mk 26 z26.payload) := by
      simpa only [Nat.reduceAdd, hget] using hf0
    have htag : s57WireTag 26 = 5 := by decide
    rw [hp, htag, hf]
  have hsc_flat : ((List.finRange 10).map (fun i : Fin 10 => 15 + i.val)).flatMap
      (fun r => framed4 (payload r).1 (payload r).2) =
      scRows.flatMap (fun r => framed4 2 r.payload) := by
    rw [List.flatMap_map]
    have hcongr : (List.finRange 10).flatMap
        (fun i : Fin 10 => framed4 (payload (15 + i.val)).1 (payload (15 + i.val)).2) =
        (List.finRange 10).flatMap
          (fun i : Fin 10 => framed4 2 (scRows[i.val]'(by rw [hsc_len]; exact i.isLt)).payload) := by
      apply List.flatMap_congr
      intro i _
      rw [hpay_sc i]
    rw [hcongr]
    exact flatMap_finRange_eq scRows 10 hsc_len (fun r => framed4 2 r.payload)
  have hr27 : List.range 27 =
      List.range 15 ++ (List.finRange 10).map (fun i : Fin 10 => 15 + i.val) ++ [25, 26] := by
    decide
  rw [hr27, List.flatMap_append, List.flatMap_append, hsc_flat]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hpay_25, hpay_26]
  rw [hb18, hb16, hb15]
  simp only [List.append_assoc]

/-! ## 3. Circle Tail Two-Way Outcome (`EqualCirclePoints` vs `Accepted` + `Stage5To7HandoffValues`) -/

def Stage7CircleTailSplit
    (H : Hash)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (backend2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (tr25 : r1_wire.SemanticTranscript Hash)
    (bytes16 : alloc.vec.Vec U8)
    (pointF : Array aspis_core.field.QM31 10#usize)
    (runningF : aspis_core.field.QM31)
    (jcall : JointCall SRun)
    (semSucc : Semantic.Success)
    (m4 : Material4) : Prop :=
  let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
  let c := mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28
    val30 val32 val34 eta
  let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
  let cols4 := (columns, dc, c, eta)
  let sc := eval H (sumcheckCode a4 cols4 semSucc x 10 0 (initialCursor4 a4 cols4 semSucc))
  let circ := eval H (circleCode a4 cols4 x sc.2.cursor)
  let r4 := finishCircle4 jcall sc.2 circ.2
  let m5 : Material5 := ⟨m4, sc.2.cursor.alpha, circ.2.z0, circ.2.z1⟩
  let columnsModel : Fin 29 → Fin 1024 → E5 :=
    s57ColumnsModel noised_c1 mask_only d_arr g_arr semSucc.helper
  (buildHelperTail columns .S2 backend2
      val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
      val val10 tr25 bytes16 (pointF, runningF) =
      ok (.Err r1_wire.Error.EqualCirclePoints, backend2) ∧
    (∀ {A : Type} (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
        prover.Backend Hash → Program Bytes State (Result A)),
      eval H (buildHelperTailProgram columns .S2 backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        val val10 tr25 bytes16 (pointF, runningF) next) =
        (circ.1 ++ (eval H (next (.Err r1_wire.Error.EqualCirclePoints, backend2))).1,
         (eval H (next (.Err r1_wire.Error.EqualCirclePoints, backend2))).2)) ∧
    circ.2.equalPoints = true ∧
    m5.z0 = m5.z1 ∧
    r4.cut = .equalCirclePoints) ∨
  (∃ (built : host_semantic.BuiltSemantics Hash),
    buildHelperTail columns .S2 backend2
      val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
      val val10 tr25 bytes16 (pointF, runningF) =
      ok (.Ok built, backend2) ∧
    (∀ {A : Type} (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
        prover.Backend Hash → Program Bytes State (Result A)),
      eval H (buildHelperTailProgram columns .S2 backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        val val10 tr25 bytes16 (pointF, runningF) next) =
        (circ.1 ++ (eval H (next (.Ok built, backend2))).1,
         (eval H (next (.Ok built, backend2))).2)) ∧
    circ.2.equalPoints = false ∧
    m5.z0 ≠ m5.z1 ∧
    r4.cut = .success ∧
    (∀ opOpt : Option OpeningResult6,
      let o : Result6 := ⟨r4, opOpt⟩
      let c2Root := rootData8 o.priorResult.priorCall.privateRun.events .C2
      let payload := s57SemanticPayloadOf c2Root (s57PriorRecords o)
      Stage5To7HandoffValues built backend2 m5 circ.2.state o columnsModel payload))

theorem stage7_circle_tail_split
    (R : GuardLibraryRows2)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (H : Hash)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hst : I2.CompilationStorage compiled)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (a : Nat) (c0 : Coins) (store0 : Store) (hist0 : History) (witness0 : Witness)
    (ready : Ready) (pad : Semantic.Padding)
    (prior : List EEvent) (H_call : Hash) (n_pre : Nat) (helper : Semantic.Helper)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta :
      aspis_core.field.QM31)
    (bytes15 bytes16 : alloc.vec.Vec U8)
    (backend2 : prover.Backend Hash)
    (tr15 tr25 : r1_wire.SemanticTranscript Hash)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (initial_claim : aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (semSucc : Semantic.Success)
    (pointF : Array aspis_core.field.QM31 10#usize)
    (runningF : aspis_core.field.QM31)
    (encs : Fin 10 → alloc.vec.Vec U8)
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (h7 : Stage7Entry H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 a c0 store0 hist0 ready pad prior H_call n_pre helper
      (mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30
        val32 val34 eta)
      eta bytes15 backend2 tr15 columns dc initial_claim val val10 semSucc)
    (hsc_rows_len :
      let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let c := mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28
        val30 val32 val34 eta
      let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
      let cols4 := (columns, dc, c, eta)
      (eval H (sumcheckCode a4 cols4 semSucc x 10 0 (initialCursor4 a4 cols4 semSucc))).2.rows.length = 10)
    (hsc_rows_spec :
      let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let c := mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28
        val30 val32 val34 eta
      let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
      let cols4 := (columns, dc, c, eta)
      let sc := eval H (sumcheckCode a4 cols4 semSucc x 10 0 (initialCursor4 a4 cols4 semSucc))
      ∀ i : Fin 10, ∃ rk : Row4,
        sc.2.rows[i.val]? = some rk ∧
        rk.row = 15 + i.val ∧
        rk.tag = 2 ∧
        rk.payload = (encs i).val.map sourceByte ∧
        (encs i).val.length = 896)
    (halpha_len :
      let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let c := mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28
        val30 val32 val34 eta
      let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
      let cols4 := (columns, dc, c, eta)
      (eval H (sumcheckCode a4 cols4 semSucc x 10 0 (initialCursor4 a4 cols4 semSucc))).2.cursor.alpha.length = 10)
    (hq4_arr10 :
      let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let c := mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28
        val30 val32 val34 eta
      let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
      let cols4 := (columns, dc, c, eta)
      q4ListToArray10
        (eval H (sumcheckCode a4 cols4 semSucc x 10 0 (initialCursor4 a4 cols4 semSucc))).2.cursor.alpha =
        pointF)
    (cpF : ∀ i < 10, Pin3Fold.CanonQM31 pointF.val[i]!)
    (hptF_q4 :
      let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let c := mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28
        val30 val32 val34 eta
      let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
      let cols4 := (columns, dc, c, eta)
      ∀ i : Fin 10, qm31EqQ4 pointF.val[i.val]!
        ((eval H (sumcheckCode a4 cols4 semSucc x 10 0 (initialCursor4 a4 cols4 semSucc))).2.cursor.alpha[i.val]!))
    (htr25 :
      let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let c := mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28
        val30 val32 val34 eta
      let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
      let cols4 := (columns, dc, c, eta)
      tr25 = { state := sourceState
                 (eval H (sumcheckCode a4 cols4 semSucc x 10 0 (initialCursor4 a4 cols4 semSucc))).2.cursor.state,
               hash := H, next_row := 25#u8 })
    (hb16_len : bytes16.val.length = 9181)
    (hb16_bytes :
      let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let c := mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28
        val30 val32 val34 eta
      let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
      let cols4 := (columns, dc, c, eta)
      bytes16.val.map sourceByte =
        bytes15.val.map sourceByte ++
          (eval H (sumcheckCode a4 cols4 semSucc x 10 0 (initialCursor4 a4 cols4 semSucc))).2.rows.flatMap
            (fun r => framed4 2 r.payload)) :
    let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let d1 := PVSim.PreludeJoin.input a ready
    let tree1 := (eval H (treeCode x d1 18)).2
    let semStart := lastState3 tree1
    let semRun := (eval H (semanticCode x a c0 store0 ready semStart prior
        helper (Semantic.applyPadding pad)
        (s57EncodeC2 domain messages0 g_arr)
        (s57MaskSum noised_c1 mask_only d_arr g_arr))).2
    let jcall := call3 x hist0 H_call n_pre semRun
    let m4 : Material4 := ⟨x, 2, witness0, ready, semSucc⟩
    Stage7CircleTailSplit H payment compiled noised_c1 mask_only d_arr g_arr columns dc backend2
      val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
      val val10 tr25 bytes16 pointF runningF jcall semSucc m4 := by
  intro x d1 tree1 semStart semRun jcall m4
  have platform : I1.PlatformWord64 := R.toPlatform
  let c := mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28
    val30 val32 val34 eta
  let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
  let cols4 := (columns, dc, c, eta)
  let sc := eval H (sumcheckCode a4 cols4 semSucc x 10 0 (initialCursor4 a4 cols4 semSucc))
  let circ := eval H (circleCode a4 cols4 x sc.2.cursor)
  let r4 := finishCircle4 jcall sc.2 circ.2
  let m5 : Material5 := ⟨m4, sc.2.cursor.alpha, circ.2.z0, circ.2.z1⟩
  let columnsModel : Fin 29 → Fin 1024 → E5 :=
    s57ColumnsModel noised_c1 mask_only d_arr g_arr semSucc.helper
  -- Column length & canonicality invariants from `R2LS7PrefixPayloads.stage7_arith4_columns_and_initial_eq`
  obtain ⟨_, _, _, _, _, _, _, _, _, hcols, _, ccols⟩ :=
    stage7_arith4_columns_and_initial_eq platform hst hEntry h7 m4 rfl
  -- Step 1: `point_claims`, `SemanticTranscript.impl.state`, `pointF[8]`, `pointF[9]`, `column_extras`, `before_z0_values`
  obtain ⟨val39, hpc, cclaims, _⟩ :=
    (Pin3Redo.point_claims_spec platform columns hcols ccols).point_claims_ok pointF cpF
  have hstb : r1_wire.SemanticTranscript.impl.state oracleDigest tr25 = ok tr25.state := rfl
  have h10v : (10#usize).val = 10 := rfl
  have h8v : (8#usize).val = 8 := rfl
  have h9v : (9#usize).val = 9 := rfl
  have hlen8 : 8 < pointF.val.length := by rw [pointF.property, h10v]; omega
  have hlen9 : 9 < pointF.val.length := by rw [pointF.property, h10v]; omega
  let q4 := pointF.val[8]!
  let q5 := pointF.val[9]!
  have hq4 : Array.index_usize pointF 8#usize = ok q4 := by
    simp [q4, Array.index_usize, h8v, List.getElem?_eq_getElem hlen8, getElem!_pos pointF.val 8 hlen8]
  have hq5 : Array.index_usize pointF 9#usize = ok q5 := by
    simp [q5, Array.index_usize, h9v, List.getElem?_eq_getElem hlen9, getElem!_pos pointF.val 9 hlen9]
  have cq4 : PVQM31.CanonQM31 q4 := cpF 8 (by omega)
  have cq5 : PVQM31.CanonQM31 q5 := cpF 9 (by omega)
  obtain ⟨extras, hextras, cextras⟩ :=
    column_extras_total_canon platform columns hcols ccols q4 q5 cq4 cq5
  obtain ⟨a1, ha1, ha1_canon⟩ :=
    before_z0_values_total_canon platform val39 cclaims extras cextras
  -- Step 2: Row 25 wire encoding, framing, `s57Arith4` claims payload, and `challenge_reference_circle_point`
  obtain ⟨v25, rec25, hv25, hv25_len, hrec25, hrec25_len, hfr25_raw, hparse25⟩ :=
    encode_and_record_total_25 platform a1 ha1_canon
  have hp0_eq : (a4.encodeClaims (a4.claimsRecord cols4 sc.2.cursor.alpha)).1 =
      v25.val.map sourceByte :=
    s57Arith4_claims_payload_eq platform payment compiled noised_c1 mask_only d_arr g_arr
      columns dc c eta sc.2.cursor.alpha pointF hq4_arr10 val39 q4 q5 extras a1 v25
      hpc hq4 hq5 hextras ha1 ha1_canon hv25 hv25_len
  set p0 := (a4.encodeClaims (a4.claimsRecord cols4 sc.2.cursor.alpha)).1
  set u := rowAnswers4 x H sc.2.cursor.state 25 4 p0
  set z0_m := circleSample4 false u.squeezed
  have hfr25 : (alloc.vec.Vec.deref rec25).val.map sourceByte = framed4 4 p0 := by
    rw [hp0_eq]; exact hfr25_raw
  obtain ⟨scp25, hscp25_samp, hscp25_eq⟩ :=
    circle_sample_eq_model hunwrap u.squeezed aspis_core.r0_transcript.CircleRow.First
  change scpEqCircle4 scp25 z0_m at hscp25_eq
  set tr26 : r1_wire.SemanticTranscript Hash :=
    { state := sourceState u.advanced, hash := H, next_row := 26#u8 }
  have hrow25_cps : ∀ {A : Type} (next :
      (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error) ×
        r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)),
      eval H (challengeReferenceCirclePointProgram tr25 25#u8 (alloc.vec.Vec.deref rec25) next) =
        (u.reads x ++ (eval H (next (.Ok scp25, tr26))).1,
         (eval H (next (.Ok scp25, tr26))).2) := by
    intro A next
    rw [htr25]
    exact stage7_circle_row25_cps H x sc.2.cursor.state 4 p0 (alloc.vec.Vec.deref rec25)
      ⟨_, hparse25⟩ hfr25 scp25 hscp25_samp next
  have hmax_ge : 4294967295 ≤ Usize.max := by
    have := PlatformWord.usize_max_ge
    omega
  obtain ⟨bytes17, hext17, hb17_val⟩ := Pin3Con.vec_extend_u8_total bytes16
    (alloc.vec.Vec.deref rec25)
    (by have hd : (alloc.vec.Vec.deref rec25).val.length = 3717 := by
          simpa [alloc.vec.Vec.deref] using hrec25_len
        omega)
  -- Step 3: Row 26 `endpoint_values`, wire encoding, framing, `s57Arith4` endpoint payload, and `challenge_reference_circle_point`
  obtain ⟨endpoint, hend, hend_canon⟩ :=
    endpoint_values_total_canon platform columns hcols ccols
      { x := scp25.x, y := scp25.y } (canon_of_qm31EqQ4 hscp25_eq.1) (canon_of_qm31EqQ4 hscp25_eq.2)
  obtain ⟨v26, rec26, hv26, hv26_len, hrec26, hrec26_len, hfr26_raw, hparse26⟩ :=
    encode_and_record_total_26 platform endpoint hend_canon
  have hp1_eq : (a4.encodeEndpoint (a4.endpointRecord cols4 z0_m)).1 =
      v26.val.map sourceByte :=
    s57Arith4_endpoint_payload_eq platform payment compiled noised_c1 mask_only d_arr g_arr
      columns dc c eta scp25 z0_m hscp25_eq endpoint v26 hend hend_canon hv26 hv26_len
  set p1 := (a4.encodeEndpoint (a4.endpointRecord cols4 z0_m)).1
  set v := rowAnswers4 x H u.advanced 26 5 p1
  set z1_m := circleSample4 true v.squeezed
  have hfr26 : (alloc.vec.Vec.deref rec26).val.map sourceByte = framed4 5 p1 := by
    rw [hp1_eq]; exact hfr26_raw
  obtain ⟨scp26, hscp26_samp, hscp26_eq⟩ :=
    circle_sample_eq_model hunwrap v.squeezed aspis_core.r0_transcript.CircleRow.Second
  change scpEqCircle4 scp26 z1_m at hscp26_eq
  set tr27 : r1_wire.SemanticTranscript Hash :=
    { state := sourceState v.advanced, hash := H, next_row := 27#u8 }
  have hrow26_cps : ∀ {A : Type} (next :
      (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error) ×
        r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)),
      eval H (challengeReferenceCirclePointProgram tr26 26#u8 (alloc.vec.Vec.deref rec26) next) =
        (v.reads x ++ (eval H (next (.Ok scp26, tr27))).1,
         (eval H (next (.Ok scp26, tr27))).2) :=
    fun next => stage7_circle_row26_cps H x u.advanced 5 p1 (alloc.vec.Vec.deref rec26)
      ⟨_, hparse26⟩ hfr26 scp26 hscp26_samp next
  obtain ⟨bytes18, hext18, hb18_val⟩ := Pin3Con.vec_extend_u8_total bytes17
    (alloc.vec.Vec.deref rec26)
    (by have hd17 : bytes17.val.length = 9181 + 3717 := by
          simp [hb17_val, hb16_len, alloc.vec.Vec.deref, hrec25_len]
        have hd26 : (alloc.vec.Vec.deref rec26).val.length = 933 := by
          simpa [alloc.vec.Vec.deref] using hrec26_len
        omega)
  -- Connect `circ` to `u`, `v`, `z0_m`, `z1_m` via `circleCode_eval`
  have hcirc_eval := circleCode_eval a4 cols4 x H sc.2.cursor
  have hcirc1 : circ.1 = u.reads x ++ v.reads x := congrArg Prod.fst hcirc_eval
  have hcirc2 : circ.2 = ⟨v.advanced, sc.2.cursor.records ++ [framed4 4 p0, framed4 5 p1],
      [u, v], z0_m, z1_m, decide (z0_m = z1_m), 27⟩ := congrArg Prod.snd hcirc_eval
  have hz0_eq : circ.2.z0 = z0_m := by rw [hcirc2]
  have hz1_eq : circ.2.z1 = z1_m := by rw [hcirc2]
  have htr25_hash : tr25.hash = H := by rw [htr25]
  -- Split on `z0_m = z1_m` (`EqualCirclePoints` vs `Accepted`)!
  by_cases hzeq : z0_m = z1_m
  · -- Branch 1: `z0_m = z1_m` (`EqualCirclePoints` refusal)
    have heq_true :
        aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
          scp25 scp26 = ok true := by
      rw [scp_eq_iff_circle4_s7 hscp25_eq hscp26_eq, decide_eq_true hzeq]
    have htail_cps : ∀ {A : Type} (next :
        (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash → Program Bytes State (Result A)),
        eval H (buildHelperTailProgram columns .S2 backend2
          val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
          val val10 tr25 bytes16 (pointF, runningF) next) =
          (circ.1 ++ (eval H (next (.Err r1_wire.Error.EqualCirclePoints, backend2))).1,
           (eval H (next (.Err r1_wire.Error.EqualCirclePoints, backend2))).2) := by
      intro A next
      unfold buildHelperTailProgram
      simp only [hpc, hstb, hq4, hq5, hextras, ha1, hv25, hrec25, result_program_ok]
      rw [hrow25_cps]
      simp only [hext17, hend, hv26, hrec26, result_program_ok]
      rw [congrArg Prod.fst (hrow26_cps _), congrArg Prod.snd (hrow26_cps _)]
      simp only [hext18, heq_true, ↓reduceIte, result_program_ok, hcirc1, List.append_assoc]
    have htail_err : buildHelperTail columns .S2 backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        val val10 tr25 bytes16 (pointF, runningF) =
        ok (.Err r1_wire.Error.EqualCirclePoints, backend2) := by
      have hsrc := build_helper_tail_source_program H columns .S2 backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        val val10 tr25 htr25_hash bytes16 (pointF, runningF) (fun out => .done (ok out))
      have hcps2 := congrArg Prod.snd (htail_cps (fun out => .done (ok out)))
      rw [hcps2] at hsrc
      obtain ⟨v_t, hvt, hrest⟩ := I1.bind_returns _ _ _ hsrc
      rw [hvt]
      change ok v_t = ok (core.result.Result.Err r1_wire.Error.EqualCirclePoints, backend2) at hrest
      exact hrest
    have heqp : circ.2.equalPoints = true := by rw [hcirc2]; simp [hzeq]
    have hm5_eq : m5.z0 = m5.z1 := by dsimp [m5]; rw [hz0_eq, hz1_eq, hzeq]
    have hr4_cut : r4.cut = .equalCirclePoints := by dsimp [r4, finishCircle4]; rw [heqp]; rfl
    exact Or.inl ⟨htail_err, fun next => htail_cps next, heqp, hm5_eq, hr4_cut⟩
  · -- Branch 2: `z0_m ≠ z1_m` (`Accepted` + `Stage5To7HandoffValues`)
    have heq_false :
        aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
          scp25 scp26 = ok false := by
      rw [scp_eq_iff_circle4_s7 hscp25_eq hscp26_eq, decide_eq_false hzeq]
    let built : host_semantic.BuiltSemantics Hash := {
      bytes := bytes18
      transcript := tr27
      challenges := c
      alpha := pointF
      state_before_z0 := tr25.state
      roots := Array.make 2#usize [val, val10]
      columns := columns
      z := Array.make 2#usize [scp25, scp26]
    }
    have htail_cps : ∀ {A : Type} (next :
        (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash → Program Bytes State (Result A)),
        eval H (buildHelperTailProgram columns .S2 backend2
          val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
          val val10 tr25 bytes16 (pointF, runningF) next) =
          (circ.1 ++ (eval H (next (.Ok built, backend2))).1,
           (eval H (next (.Ok built, backend2))).2) := by
      intro A next
      unfold buildHelperTailProgram
      simp only [hpc, hstb, hq4, hq5, hextras, ha1, hv25, hrec25, result_program_ok]
      rw [hrow25_cps]
      simp only [hext17, hend, hv26, hrec26, result_program_ok]
      rw [congrArg Prod.fst (hrow26_cps _), congrArg Prod.snd (hrow26_cps _)]
      simp only [hext18, heq_false, Bool.false_eq_true, ↓reduceIte, result_program_ok,
        hcirc1, List.append_assoc]
      rfl
    have htail_ok : buildHelperTail columns .S2 backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        val val10 tr25 bytes16 (pointF, runningF) =
        ok (.Ok built, backend2) := by
      have hsrc := build_helper_tail_source_program H columns .S2 backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        val val10 tr25 htr25_hash bytes16 (pointF, runningF) (fun out => .done (ok out))
      have hcps2 := congrArg Prod.snd (htail_cps (fun out => .done (ok out)))
      rw [hcps2] at hsrc
      obtain ⟨v_t, hvt, hrest⟩ := I1.bind_returns _ _ _ hsrc
      rw [hvt]
      change ok v_t = ok (core.result.Result.Ok built, backend2) at hrest
      exact hrest
    have heqp : circ.2.equalPoints = false := by rw [hcirc2]; simp [hzeq]
    have hm5_ne : m5.z0 ≠ m5.z1 := by dsimp [m5]; rw [hz0_eq, hz1_eq]; exact hzeq
    have hr4_cut : r4.cut = .success := by dsimp [r4, finishCircle4]; rw [heqp]; rfl
    refine Or.inr ⟨built, htail_ok, fun next => htail_cps next, heqp, hm5_ne, hr4_cut, ?_⟩
    intro opOpt
    let o : Result6 := ⟨r4, opOpt⟩
    have ho_prior : o.priorResult = r4 := rfl
    have hr4_prior : r4.priorCall = jcall := rfl
    obtain ⟨hb15_eq, hpay15_26⟩ := stage7_prior_records_and_bytes15_eq h7 r4 o ho_prior hr4_prior
    have hr4_rows : r4.rows = sc.2.rows ++ [u, v] := by
      simp [r4, finishCircle4, Result4.rows, hcirc2]
    have hsc_row_idx : ∀ i : Fin 10,
        (sc.2.rows[i.val]'(by rw [hsc_rows_len]; exact i.isLt)).row = 15 + i.val := by
      intro i
      obtain ⟨rk, hrk, hrow_rk, _, _, _⟩ := hsc_rows_spec i
      have hlen_i : i.val < sc.2.rows.length := by rw [hsc_rows_len]; exact i.isLt
      rw [List.getElem?_eq_getElem hlen_i] at hrk
      injection hrk with hrk_eq
      rw [hrk_eq, hrow_rk]
    have hb18_bytes : bytes18.val.map sourceByte =
        bytes16.val.map sourceByte ++ framed4 4 u.payload ++ framed4 5 v.payload := by
      have hm18 : bytes18.val.map sourceByte =
          bytes17.val.map sourceByte ++ (alloc.vec.Vec.deref rec26).val.map sourceByte := by
        rw [hb18_val, List.map_append]
      have hm17 : bytes17.val.map sourceByte =
          bytes16.val.map sourceByte ++ (alloc.vec.Vec.deref rec25).val.map sourceByte := by
        rw [hb17_val, List.map_append]
      rw [hm18, hm17, hfr25, hfr26]
      rfl
    have hsem_bytes : built.bytes.val.map sourceByte =
        bytes (rootData8 o.priorResult.priorCall.privateRun.events .C1) ++
        ((List.range 27).flatMap fun r =>
          framed4 (s57SemanticPayloadOf (rootData8 o.priorResult.priorCall.privateRun.events .C2)
            (s57PriorRecords o) r).1
          (s57SemanticPayloadOf (rootData8 o.priorResult.priorCall.privateRun.events .C2)
            (s57PriorRecords o) r).2) := by
      rw [hr4_rows] at hpay15_26
      exact stage7_semantic_bytes_27_eq
        (rootData8 o.priorResult.priorCall.privateRun.events .C1)
        (s57SemanticPayloadOf (rootData8 o.priorResult.priorCall.privateRun.events .C2)
          (s57PriorRecords o))
        bytes15 bytes16 bytes18 sc.2.rows u v hsc_rows_len hsc_row_idx rfl rfl
        hb15_eq hb16_bytes hb18_bytes hpay15_26
    have hz_val0 : built.z.val[0]! = scp25 := by simp [built]
    have hz_val1 : built.z.val[1]! = scp26 := by simp [built]
    have hr_val0 : built.roots.val[0]! = val := by simp [built]
    have hr_val1 : built.roots.val[1]! = val10 := by simp [built]
    have hroots := h7.roots_eq
    exact {
      messages_len := h7.backend2_messages.1
      messages_eq := h7.backend2_messages.2
      domain_ok := by rw [h7.backend2_domain]; exact hEntry.domain_ok
      c1_values := h7.c1_values
      c2_values := h7.c2_values
      transcript_state_eq := by change sourceState v.advanced = sourceState circ.2.state; rw [hcirc2]
      alpha_len := halpha_len
      alpha_eq := fun i => hptF_q4 i
      z0_eq := by rw [hz_val0]; change scpEqCircle4 scp25 circ.2.z0; rw [hz0_eq]; exact hscp25_eq
      z1_eq := by rw [hz_val1]; change scpEqCircle4 scp26 circ.2.z1; rw [hz1_eq]; exact hscp26_eq
      roots_eq := ⟨by rw [hr_val0]; exact hroots.1, by rw [hr_val1]; exact hroots.2.1⟩
      semantic_bytes_eq := hsem_bytes
    }

#print axioms stage7_circle_tail_split

end PTOP.R2L.S7
end
