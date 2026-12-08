import R2LS57Stage6Accepted

/-!
# Stage 7 Value Extraction & Stages 5–7 → Stage 8 Handoff (`R2LS57Stage7Values`)

Extends `R2LGlueStages567.stage7_whole_cps_eq` / `R2LS57Sumcheck.stage7_accepted_reads_and_outcome_eq`
to extract EVERY Stage 7 `BuiltSemantics` field value required by partner `gm-r2ls8`'s
`R2LS8Interface.lean` (`PTOP.R2L.S8.Stage7To8Values`):
- `built.transcript = { state := sourceState (eval H (circleCode ...)).2.state, hash := H, next_row := 27#u8 }`
- `built.roots.val[0]! = val` (`sourceState c1Root`) and `built.roots.val[1]! = val10` (`sourceState c2Root`)
- `built.z.val[0]! = scp25` and `built.z.val[1]! = scp26` (exact `sampler.circle_sample` outputs for
  rows 25–26, matching `CircleRow.First` and `CircleRow.Second`)
- `built.bytes.val.map sourceByte = bytes15.val.map sourceByte ++
    ((List.range 12).flatMap fun i => framed4 (payload (15 + i)).1 (payload (15 + i)).2)`
  (exact `framed4` wire bytes across all 12 Stage 7 rows 15..26, proved via `folded_loop_trace_bytes`)
- `Stage5To7HandoffValues`: collects all `[gm-r2ls57]` value fields of `Stage7To8Values` (with the
  exact `framed4`-tagged `semantic_bytes_eq` matching `r1_wire.record`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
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

local instance : Inhabited aspis_core.circle.SecureCirclePoint :=
  ⟨{ x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }⟩
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 1024#usize) :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩

/-! ## 1. `Vec.extend_from_slice` Value Law & `FoldedLoopModelTrace` Byte Accumulation -/

/-- Pure value law: whenever `Vec.extend_from_slice CloneU8 v s = ok v1`, `v1.val = v.val ++ s.val`. -/
theorem vec_extend_u8_val {v v1 : alloc.vec.Vec U8} {s : Slice U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok v1) :
    v1.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  by_cases hlt : v.length + s.length ≤ Usize.max
  · simp only [hlt, ↓reduceDIte] at h
    obtain ⟨l, hl, hv, _⟩ := I2.spec_to_ok29
      (List.clone_spec (l := s.val) (clone := core.clone.CloneU8.clone) (by intro x _; rfl))
    simp only [hl, bind_ok, bind_tc_ok, ok.injEq] at h
    subst h
    simp [hv]
  · simp only [hlt, ↓reduceDIte] at h
    simp at h

private theorem stage7_row_val' (round : U32) (hr : round.val < 10) :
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

private theorem u32_succ_val' (round : U32) (hr : round.val < 10) :
    (U32.wrapping_add round 1#u32).val = round.val + 1 := by
  simp only [U32.wrapping_add, UScalar.val, BitVec.toNat_add, UScalarTy.numBits]
  have h1 : (1#u32).val = 1 := rfl
  change (round.val + (1#u32).val) % 2 ^ 32 = round.val + 1
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

/-- Strengthening of `FoldedLoopModelTrace`: tracks the exact accumulated `framed4` wire bytes
across all `n` remaining sumcheck rounds (`round + n = 10`) into the postcondition. -/
theorem folded_loop_trace_strengthen_bytes {F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (H : Hash) (x : Public) (payload : Nat → Fin 256 × Bytes)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) :
    ∀ (n : Nat) (s : State) (output : alloc.vec.Vec U8) (compose : F)
      (tables : host_sumcheck.Folded) (point : Array aspis_core.field.QM31 10#usize)
      (running : aspis_core.field.QM31) (round : U32)
      (post : Array aspis_core.field.QM31 10#usize → aspis_core.field.QM31 →
        alloc.vec.Vec U8 → F → Prop),
      round.val + n = 10 →
      FoldedLoopModelTrace fnInst H x payload columns n s output compose tables point running round post →
      FoldedLoopModelTrace fnInst H x payload columns n s output compose tables point running round
        (fun alpha run bytesF compF =>
          post alpha run bytesF compF ∧
          bytesF.val.map sourceByte =
            output.val.map sourceByte ++
              ((List.range n).flatMap fun i =>
                framed4 (payload (15 + round.val + i)).1 (payload (15 + round.val + i)).2)) := by
  intro n
  induction n with
  | zero =>
    intro s output compose tables point running round post _ htr
    rcases htr with ⟨val, val1, compose1, hpc, hcall, hne, hpost⟩
    exact ⟨val, val1, compose1, hpc, hcall, hne, hpost, by simp⟩
  | succ m ih =>
    intro s output compose tables point running round post hrm htr
    rcases htr with ⟨vals, point1, compose1, poly, q, wide, enc, rec, chal, point2, output1,
      q1, q2, tables1, hfrv, hint, hbd, hne, hwide, henc, hrec, hparse, hframed, hchal, hupd,
      hchk, hext, hidx1, hevalp, hfold, htail⟩
    have hrowv : (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val = 15 + round.val :=
      stage7_row_val' round (by omega)
    have hnextr : (U32.wrapping_add round 1#u32).val = round.val + 1 :=
      u32_succ_val' round (by omega)
    have hout1 : output1.val = output.val ++ (alloc.vec.Vec.deref rec).val :=
      vec_extend_u8_val hext
    have hout1_bytes : output1.val.map sourceByte =
        output.val.map sourceByte ++
          framed4 (payload (15 + round.val)).1 (payload (15 + round.val)).2 := by
      rw [hout1, List.map_append, hframed, hrowv]
    have htail' := ih _ output1 compose1 tables1 point2 q2 (U32.wrapping_add round 1#u32) post
      (by omega) htail
    refine ⟨vals, point1, compose1, poly, q, wide, enc, rec, chal, point2, output1,
      q1, q2, tables1, hfrv, hint, hbd, hne, hwide, henc, hrec, hparse, hframed, hchal, hupd,
      hchk, hext, hidx1, hevalp, hfold, ?_⟩
    -- Weaken the postcondition of htail' to prepend the current round's framed4 bytes
    clear hfrv hint hbd hne hwide henc hrec hparse hframed hchal hupd hchk hext hidx1 hevalp hfold htail
    have hweak : ∀ (n' : Nat) (s' : State) (o' : alloc.vec.Vec U8) (c' : F)
        (t' : host_sumcheck.Folded) (p' : Array aspis_core.field.QM31 10#usize)
        (r' : aspis_core.field.QM31) (rd' : U32)
        (P Q : Array aspis_core.field.QM31 10#usize → aspis_core.field.QM31 →
          alloc.vec.Vec U8 → F → Prop),
        (∀ a b c d, P a b c d → Q a b c d) →
        FoldedLoopModelTrace fnInst H x payload columns n' s' o' c' t' p' r' rd' P →
        FoldedLoopModelTrace fnInst H x payload columns n' s' o' c' t' p' r' rd' Q := by
      intro n'
      induction n' with
      | zero =>
        intro s' o' c' t' p' r' rd' P Q hPQ h
        rcases h with ⟨v1, v2, c1, h1, h2, h3, hp⟩
        exact ⟨v1, v2, c1, h1, h2, h3, hPQ _ _ _ _ hp⟩
      | succ k ihk =>
        intro s' o' c' t' p' r' rd' P Q hPQ h
        rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
          ihk _ _ _ _ _ _ _ P Q hPQ h17⟩
    refine hweak m _ output1 compose1 tables1 point2 q2 (U32.wrapping_add round 1#u32) _ _ ?_ htail'
    intro alpha run bytesF compF ⟨hp, hb⟩
    refine ⟨hp, ?_⟩
    rw [hb, hout1_bytes, hnextr, List.append_assoc, List.range_succ_eq_map,
        List.flatMap_cons, List.flatMap_map, Nat.add_zero]
    congr 2
    congr 1
    funext i
    simp [Function.comp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-! ## 2. Full Stage 7 Value-Preserving CPS Theorem (`stage7_built_values_cps_eq`) -/

/-- Full Stage 7 value-preserving CPS theorem: for EVERY oracle `H`, produces `built` with:
1. Exact `.1` reads = `(eval H (rowsCode3 x payload 15 12 s)).1 ++ (eval H (next (.Ok built, commitments2))).1`
   (= `(eval H (sumcheckCode ...)).1 ++ (eval H (circleCode ...)).1 ++ ...` via `phase7_accepted_reads_eq_rowsCode3`);
2. Exact `.2` outcome = `(eval H (next (.Ok built, commitments2))).2`;
3. Exact `built.transcript = { state := sourceState (Semantic.rows x H payload 15 12 s).state, hash := H, next_row := 27#u8 }`;
4. Exact `built.roots.val[0]! = val` and `built.roots.val[1]! = val10`;
5. Exact `built.z.val[0]!` = `sampler.circle_sample (sourceState z25.squeezed) CircleRow.First` and
   `built.z.val[1]!` = `sampler.circle_sample (sourceState z26.squeezed) CircleRow.Second`;
6. Exact `built.bytes.val.map sourceByte = bytes15.val.map sourceByte ++
     ((List.range 12).flatMap fun i => framed4 (payload (15 + i)).1 (payload (15 + i)).2)`. -/
theorem stage7_built_values_cps_eq {F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (H : Hash) (x : Public) (payload : Nat → Fin 256 × Bytes)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : Pin3Fold.ColumnShape columns)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val36 :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (s : State) (bytes15 : alloc.vec.Vec U8) (initial_claim : aspis_core.field.QM31)
    (compose : F) (tables0 : host_sumcheck.Folded)
    (htables : host_sumcheck.Folded.new columns = ok tables0)
    (htrace :
      let s25 := (Semantic.rows x H payload 15 10 s).state
      let z25 := rowAnswers4 x H s25 25 (payload 25).1 (payload 25).2
      let z26 := rowAnswers4 x H z25.advanced 26 (payload 26).1 (payload 26).2
      FoldedLoopModelTrace fnInst H x payload columns 10 s bytes15 compose tables0
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) initial_claim 0#u32
      (fun alpha _ bytes16 _ =>
        ∃ (val39 : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
          (st_b : Array U8 32#usize) (q4 q5 : aspis_core.field.QM31)
          (extras : Array aspis_core.field.QM31 29#usize)
          (a1 : Array aspis_core.field.wide_exact.WideExact 116#usize)
          (v25 rec25 bytes17 : alloc.vec.Vec U8)
          (scp25 : aspis_core.circle.SecureCirclePoint)
          (endpoint : Array aspis_core.field.wide_exact.WideExact 29#usize)
          (v26 rec26 bytes18 : alloc.vec.Vec U8)
          (scp26 : aspis_core.circle.SecureCirclePoint),
          host_semantic.point_claims columns alpha = ok (.Ok val39) ∧
          r1_wire.SemanticTranscript.impl.state oracleDigest
            { state := sourceState s25, hash := H, next_row := 25#u8 } = ok st_b ∧
          Array.index_usize alpha 8#usize = ok q4 ∧
          Array.index_usize alpha 9#usize = ok q5 ∧
          host_semantic.column_extras columns variant q4 q5 = ok extras ∧
          host_semantic.before_z0_values val39 extras = ok a1 ∧
          r1_wire.encode_value_slice (Array.to_slice a1) = ok v25 ∧
          r1_wire.record 25#u8 (alloc.vec.Vec.deref v25) = ok (.Ok rec25) ∧
          (∃ parsed, r1_wire.parse_record 25#u8 (alloc.vec.Vec.deref rec25) = ok (.Ok parsed)) ∧
          (alloc.vec.Vec.deref rec25).val.map sourceByte = framed4 (payload 25).1 (payload 25).2 ∧
          sampler.circle_sample (sourceState z25.squeezed)
            aspis_core.r0_transcript.CircleRow.First = ok scp25 ∧
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes16 (alloc.vec.Vec.deref rec25) =
            ok bytes17 ∧
          host_semantic.endpoint_values columns variant { x := scp25.x, y := scp25.y } =
            ok endpoint ∧
          r1_wire.encode_value_slice (Array.to_slice endpoint) = ok v26 ∧
          r1_wire.record 26#u8 (alloc.vec.Vec.deref v26) = ok (.Ok rec26) ∧
          (∃ parsed, r1_wire.parse_record 26#u8 (alloc.vec.Vec.deref rec26) = ok (.Ok parsed)) ∧
          (alloc.vec.Vec.deref rec26).val.map sourceByte = framed4 (payload 26).1 (payload 26).2 ∧
          sampler.circle_sample (sourceState z26.squeezed)
            aspis_core.r0_transcript.CircleRow.Second = ok scp26 ∧
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes17 (alloc.vec.Vec.deref rec26) =
            ok bytes18 ∧
          aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
            scp25 scp26 = ok false)) :
    let s25 := (Semantic.rows x H payload 15 10 s).state
    let z25 := rowAnswers4 x H s25 25 (payload 25).1 (payload 25).2
    let z26 := rowAnswers4 x H z25.advanced 26 (payload 26).1 (payload 26).2
    ∃ (built : host_semantic.BuiltSemantics Hash),
      built.transcript =
        { state := sourceState (Semantic.rows x H payload 15 12 s).state,
          hash := H, next_row := 27#u8 } ∧
      built.roots.val[0]! = val ∧
      built.roots.val[1]! = val10 ∧
      sampler.circle_sample (sourceState z25.squeezed)
        aspis_core.r0_transcript.CircleRow.First = ok built.z.val[0]! ∧
      sampler.circle_sample (sourceState z26.squeezed)
        aspis_core.r0_transcript.CircleRow.Second = ok built.z.val[1]! ∧
      built.bytes.val.map sourceByte =
        bytes15.val.map sourceByte ++
          ((List.range 12).flatMap fun i =>
            framed4 (payload (15 + i)).1 (payload (15 + i)).2) ∧
      ∀ {A : Type} (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash → Program Bytes State (Result A)),
        (eval H (proveSumcheckProgram fnInst
          { state := sourceState s, hash := H, next_row := 15#u8 }
          bytes15 initial_claim columns compose
          (fun p => match p.1 with
            | .Err e => next (.Err e, commitments2)
            | .Ok val38 =>
              buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16 val18
                val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 p.2.1 p.2.2 val38
                next))).1 =
          (eval H (rowsCode3 x payload 15 12 s)).1 ++
            (eval H (next (.Ok built, commitments2))).1 ∧
        (eval H (proveSumcheckProgram fnInst
          { state := sourceState s, hash := H, next_row := 15#u8 }
          bytes15 initial_claim columns compose
          (fun p => match p.1 with
            | .Err e => next (.Err e, commitments2)
            | .Ok val38 =>
              buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16 val18
                val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 p.2.1 p.2.2 val38
                next))).2 =
          (eval H (next (.Ok built, commitments2))).2 := by
  dsimp only
  have hfc : host_sumcheck.full_columns columns = ok true :=
    Pin3Fold.full_columns_true columns hcols
  have htraceB := folded_loop_trace_strengthen_bytes fnInst H x payload columns 10 s bytes15
    compose tables0 (Array.repeat 10#usize aspis_core.field.QM31.ZERO) initial_claim 0#u32 _
    (by decide) htrace
  have hbind := prove_sumcheck_tail_bind_law H fnInst
    { state := sourceState s, hash := H, next_row := 15#u8 } bytes15 initial_claim columns compose
    variant commitments2 val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30
    val32 val34 val36 val val10
  let s25 := (Semantic.rows x H payload 15 10 s).state
  let z25 := rowAnswers4 x H s25 25 (payload 25).1 (payload 25).2
  let z26 := rowAnswers4 x H z25.advanced 26 (payload 26).1 (payload 26).2
  have hreads : ∀ (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result Unit)),
      ∃ out : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash,
        (∃ built : host_semantic.BuiltSemantics Hash,
          out = (.Ok built, commitments2) ∧
          built.transcript =
            { state := sourceState (Semantic.rows x H payload 15 12 s).state,
              hash := H, next_row := 27#u8 } ∧
          built.roots.val[0]! = val ∧
          built.roots.val[1]! = val10 ∧
          sampler.circle_sample (sourceState z25.squeezed)
            aspis_core.r0_transcript.CircleRow.First = ok built.z.val[0]! ∧
          sampler.circle_sample (sourceState z26.squeezed)
            aspis_core.r0_transcript.CircleRow.Second = ok built.z.val[1]! ∧
          built.bytes.val.map sourceByte =
            bytes15.val.map sourceByte ++
              ((List.range 12).flatMap fun i =>
                framed4 (payload (15 + i)).1 (payload (15 + i)).2)) ∧
        (eval H (proveSumcheckProgram fnInst
          { state := sourceState s, hash := H, next_row := 15#u8 }
          bytes15 initial_claim columns compose
          (fun p => match p.1 with
            | .Err e => next (.Err e, commitments2)
            | .Ok val38 =>
              buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16 val18
                val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 p.2.1 p.2.2 val38
                next))).1 =
          (eval H (rowsCode3 x payload 15 12 s)).1 ++ (eval H (next out)).1 := by
    intro next
    obtain ⟨alpha, runningF, bytes16, composeF, ⟨hpost, hbytes16⟩, hloop⟩ :=
      stage7_folded_loop_whole_eq fnInst H x payload columns 10 s bytes15 compose tables0
        (Array.repeat 10#usize aspis_core.field.QM31.ZERO) initial_claim 0#u32 _
        (fun out => match out.1 with
          | .Err e => next (.Err e, commitments2)
          | .Ok val38 =>
            buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16 val18
              val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 out.2.1 out.2.2.1
              val38 next)
        (by decide) htraceB
    obtain ⟨val39, st_b, q4, q5, extras, a1, v25, rec25, bytes17, scp25, endpoint, v26, rec26,
      bytes18, scp26, hpc, hstb, hq4, hq5, hextras, ha1, hv25, hrec25, hp25, hfr25, hscp25, hext17,
      hend, hv26, hrec26, hp26, hfr26, hscp26, hext18, hneq⟩ := hpost
    have hq12_both : (eval H (rowsCode3 x payload 15 12 s)).1 =
        (eval H (rowsCode3 x payload 15 10 s)).1 ++
        (eval H (rowCode4 x s25 25 (payload 25).1 (payload 25).2)).1 ++
        (eval H (rowCode4 x z25.advanced 26 (payload 26).1 (payload 26).2)).1 ∧
        (Semantic.rows x H payload 15 12 s).state = z26.advanced := by
      have hadd : ∀ (a b : Nat) (st : State) (start : Nat),
          (eval H (rowsCode3 x payload start (a + b) st)).1 =
            (eval H (rowsCode3 x payload start a st)).1 ++
            (eval H (rowsCode3 x payload (start + a) b (Semantic.rows x H payload start a st).state)).1 ∧
          (Semantic.rows x H payload start (a + b) st).state =
            (Semantic.rows x H payload (start + a) b (Semantic.rows x H payload start a st).state).state := by
        intro a
        induction a with
        | zero => intro b st start; simp [rowsCode3, Semantic.rows, eval]
        | succ a' iha =>
          intro b st start
          have hstep := iha b (Semantic.step x H st start (payload start).1 (payload start).2).state (start + 1)
          have hnat : a' + 1 + b = (a' + b) + 1 := by omega
          constructor
          · rw [show a' + 1 + b = (a' + b) + 1 from hnat]
            simp only [rowsCode3, eval_bind, stepCode3_eval, eval, List.append_assoc,
              Semantic.rows]
            rw [hstep.1, show start + 1 + a' = start + (a' + 1) from by omega]
            simp only [List.append_assoc, List.append_nil, List.nil_append]
          · rw [show a' + 1 + b = (a' + b) + 1 from hnat]
            simp only [Semantic.rows]
            rw [hstep.2, show start + 1 + a' = start + (a' + 1) from by omega]
      have h102 := hadd 10 2 s 15
      have h25 : (eval H (rowCode4 x s25 25 (payload 25).1 (payload 25).2)).1 =
          (eval H (stepCode3 x s25 25 (payload 25).1 (payload 25).2)).1 := by
        simp [rowCode4, stepCode3, eval_bind, eval]
      have h26 : (eval H (rowCode4 x z25.advanced 26 (payload 26).1 (payload 26).2)).1 =
          (eval H (stepCode3 x z25.advanced 26 (payload 26).1 (payload 26).2)).1 := by
        simp [rowCode4, stepCode3, eval_bind, eval]
      have hadv25 : z25.advanced = (Semantic.step x H s25 25 (payload 25).1 (payload 25).2).state := rfl
      have hadv26 : z26.advanced = (Semantic.step x H z25.advanced 26 (payload 26).1 (payload 26).2).state := rfl
      refine ⟨?_, ?_⟩
      · rw [show (12 : Nat) = 10 + 2 from rfl, h102.1, h25, h26]
        simp only [rowsCode3, eval_bind, stepCode3_eval, eval, List.append_nil, List.append_assoc,
          s25, hadv25]
      · rw [show (12 : Nat) = 10 + 2 from rfl, h102.2]
        simp only [Semantic.rows, s25, hadv25, hadv26]
    have hbytes18 : bytes18.val.map sourceByte =
        bytes15.val.map sourceByte ++
          ((List.range 12).flatMap fun i =>
            framed4 (payload (15 + i)).1 (payload (15 + i)).2) := by
      have hb17 : bytes17.val = bytes16.val ++ (alloc.vec.Vec.deref rec25).val :=
        vec_extend_u8_val hext17
      have hb18 : bytes18.val = bytes17.val ++ (alloc.vec.Vec.deref rec26).val :=
        vec_extend_u8_val hext18
      rw [hb18, hb17, List.map_append, List.map_append, hbytes16, hfr25, hfr26]
      have h0u : (0#u32).val = 0 := rfl
      simp only [h0u, Nat.add_zero]
      have hr12 : List.range 12 = List.range 10 ++ [10, 11] := by decide
      rw [hr12, List.flatMap_append]
      simp [List.append_assoc]
    let built : host_semantic.BuiltSemantics Hash := {
      bytes := bytes18,
      transcript := { state := sourceState z26.advanced, hash := H, next_row := 27#u8 },
      challenges :=
        { lambda := val4, chi := val6, theta := val12,
          zc := Array.make 10#usize
            [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32],
          mu := val34, eta := val36 },
      alpha := alpha,
      state_before_z0 := st_b,
      roots := Array.make 2#usize [val, val10],
      columns := columns,
      z := Array.make 2#usize [scp25, scp26]
    }
    refine ⟨(.Ok built, commitments2), ⟨built, rfl, ?_, rfl, rfl, hscp25, hscp26, hbytes18⟩, ?_⟩
    · dsimp only [built]; rw [hq12_both.2]
    · unfold proveSumcheckProgram
      simp only [hfc, result_program_ok, ↓reduceIte, htables]
      have hrow15 : U8.wrapping_add 15#u8 (UScalar.cast .U8 (0#u32)) = 15#u8 := by decide
      rw [← hrow15, hloop, show 15 + (0#u32).val = 15 from rfl]
      unfold buildHelperTailProgram
      simp only [hpc, result_program_ok, hstb, hq4, hq5, hextras, ha1, hv25, hrec25]
      rw [stage7_circle_row25_queries_eq H x s25 (payload 25).1 (payload 25).2
        (alloc.vec.Vec.deref rec25) hp25 hfr25 scp25 hscp25]
      simp only [hext17, hend, hv26, hrec26, result_program_ok]
      rw [stage7_circle_row26_queries_eq H x z25.advanced (payload 26).1 (payload 26).2
        (alloc.vec.Vec.deref rec26) hp26 hfr26 scp26 hscp26]
      simp only [hext18, hneq, Bool.false_eq_true, ↓reduceIte, result_program_ok]
      rw [hq12_both.1]
      simp only [List.append_assoc]
      rfl
  obtain ⟨out0, ⟨built, rfl, htr, hr0, hr1, hz0, hz1, hbytes⟩, hall⟩ :=
    cps_exists_reads_to_eval_eq H _ hbind _ (eval H (rowsCode3 x payload 15 12 s)).1 hreads
  exact ⟨built, htr, hr0, hr1, hz0, hz1, hbytes, hall⟩

/-! ## 3. Complete Stages 5–7 → Stage 8 Value Handoff Structure -/

/-- All `[gm-r2ls57]` value fields required at the Stage 7 → Stage 8 boundary
(aligned to `PTOP.R2L.S8.Stage7To8Values`, with exact `framed4`-tagged `semantic_bytes_eq`
matching `r1_wire.record`). -/
structure Stage5To7HandoffValues
    (built : host_semantic.BuiltSemantics Hash)
    (backend : prover.Backend Hash)
    (m5 : Material5)
    (semState : State)
    (o : Result6)
    (columnsModel : Fin 29 → Fin 1024 → E5)
    (payload : Nat → Fin 256 × Bytes) : Prop where
  messages_len : backend.messages.val.length = 29
  messages_eq : ∀ (l : Fin 29) (j : Fin 1024),
    wideExactEqE5 ((backend.messages.val[l.val]!).val[j.val]!) (columnsModel l j)
  domain_ok : DomainLevelsOk backend.domain
  c1_values : ∃ cc1, backend.c1 = some cc1 ∧
    CommitmentValuesMatch cc1 o.priorResult.priorCall.privateRun.events .C1 c1Lanes
  c2_values : ∃ cc2, backend.c2 = some cc2 ∧
    CommitmentValuesMatch cc2 o.priorResult.priorCall.privateRun.events .C2 c2Lanes
  transcript_state_eq : built.transcript.state = sourceState semState
  alpha_len : m5.alpha.length = 10
  alpha_eq : ∀ i : Fin 10, qm31EqQ4 (built.alpha.val[i.val]!) (m5.alpha[i.val]!)
  z0_eq : scpEqCircle4 (built.z.val[0]!) m5.z0
  z1_eq : scpEqCircle4 (built.z.val[1]!) m5.z1
  roots_eq :
    built.roots.val[0]! = sourceState (rootData8 o.priorResult.priorCall.privateRun.events .C1) ∧
    built.roots.val[1]! = sourceState (rootData8 o.priorResult.priorCall.privateRun.events .C2)
  semantic_bytes_eq :
    built.bytes.val.map sourceByte =
      bytes (rootData8 o.priorResult.priorCall.privateRun.events .C1) ++
      ((List.range 27).flatMap fun r => framed4 (payload r).1 (payload r).2)

#print axioms vec_extend_u8_val
#print axioms folded_loop_trace_strengthen_bytes
#print axioms stage7_built_values_cps_eq

end PTOP.R2L.S57
end
