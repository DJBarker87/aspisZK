import R2LS8Queries
import R2LS8Payload
import R2LGlueStdRows

/-!
# Stage 8 Outcome Equality from `Stage7To8Values` (`R2LS8Outcome`)

Proves that for EVERY oracle `H : Hash`, the REAL emitted function
`ProverAspis.prover.prove_from_semantics oracleDigest AttemptCheckInst pub .S2 H backend built (reserved, context) chk`
returns the exact Stage 8 outcome of the privacy model's `closedOpening6` / `postQuery21` across
all five Stage 8 branches:
1. Query exhaustion (`op.cut = .queryExhausted` → `ok (.Err .Rejected, chk)`)
2. Trace guard refusal (`traceGuard = false` → `ok (.Err .Rejected, chk)`)
3. Guard 4 refusal (`guard4 = false` → `ok (.Err .Rejected, chk)`)
4. Post-query check refusal (`dec c = false` → `ok (.Err .Rejected, chk)`)
5. Publication (`dec c = true` → `ok (.Ok (compactPayload modelPub).1, chk)`)

Parameterized by `(C : Type) (AttemptCheckInst : prover.AttemptCheck C) (chk : C)
(dec : PublicChallenges7 → Bool)`, with concrete instantiations for:
- `CoreCheck` (`prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck`, `chk = ()`, `dec = s.publicCheck`)
- `NonDegenerateCheck` (`nonDegenerateCheckInst`, `chk = ()`, `dec = nonDegenerateModelCheck`).

Every Stage 8 prefix helper (24/24) is discharged via `stage8_exits_settled` (`R2LX8Settled`);
`validate_pool_v1_context`, `Package3SemanticInputsCanonical`, `t0..t5`, `Transcript.scalar`/
`Transcript.queries`, `hrho`, `built.z[0]`, `built.roots[0]`, and `queries.to_vec` are all
discharged automatically from `Stage7To8Values`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Stages PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.X8

attribute [local instance] Classical.propDecidable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local instance : Inhabited aspis_core.circle.SecureCirclePoint :=
  ⟨{ x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }⟩
local instance : Inhabited (Array U8 32#usize) := ⟨Array.repeat 32#usize 0#u8⟩

/-! ## 1. Pure Post-Row-32 Array/Slice Accessor Totalities (Discharged Unconditionally) -/

private theorem array2_index0_ok {α : Type} [Inhabited α] (a : Array α 2#usize) :
    Array.index_usize a 0#usize = ok a.val[0]! := by
  have hlen : a.val.length = 2 := by simpa using a.property
  have h0 : (0#usize).val < a.val.length := by rw [hlen]; decide
  have h0' : (0#usize).val < a.length := by simpa [Array.length] using h0
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Array.index_usize_spec a 0#usize h0')
  rw [hx, hval]
  exact congrArg ok (getElem!_pos a.val (0#usize).val h0).symm

private theorem queries_to_vec_ok (queries : Array U32 22#usize) :
    ∃ qv : alloc.vec.Vec U32,
      alloc.slice.Slice.to_vec core.clone.CloneU32 (Array.to_slice queries) = ok qv ∧
      qv.val = queries.val := by
  have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 (Array.to_slice queries)
    (fun _ _ => rfl)
  obtain ⟨qv, hqv, hval⟩ := I2.spec_to_ok29 hsp
  exact ⟨qv, hqv, by simpa [Array.to_slice, alloc.vec.Vec.val] using congrArg Slice.val hval.symm⟩

/-! ## 2. Concrete `NonDegenerateCheck` `AttemptCheck` Instance -/

/-- Concrete `AttemptCheck` instance testing `PTOP.GuardModel.NonDegenerateValues`
on `(absWide ch.kappa, absWide ch.alpha0)`. -/
def nonDegenerateCheckInst : prover.AttemptCheck Unit where
  accepted := fun () ch =>
    ok (decide (PTOP.GuardModel.NonDegenerateValues (absWide ch.kappa) (absWide ch.alpha0)), ())

/-! ## 3. Stage 8 Transcript Payload Value Agreement (Pure Value Equalities) -/

/-- Pure VALUE equalities between the 5 opening transcript payloads produced by `w8`
(`y1`, `a1`, `c0bytes`, `payload1`, `fbytes`) and the model's `closedOpening6` payloads
`(p27, p28, p29, p30, p31)` (with lengths `< 2^32`).
NOTE: Discharging these from `Stage7To8Values.messages_eq` against `arithmetic523` is the
remaining Stage 8 arithmetic value-level link (no read equality, outcome, or helper-success). -/
structure Stage8TranscriptPayloadsEq
    {H : Hash} {backend : prover.Backend Hash}
    {built : host_semantic.BuiltSemantics Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    (w8 : Stage8PrefixWitness H backend built reserved context)
    (p27 p28 p29 p30 p31 : Bytes) : Prop where
  p27_eq : w8.y1.val.map sourceByte = p27
  p28_eq : w8.a1.val.map sourceByte = p28
  p29_eq : w8.c0bytes.val.map sourceByte = p29
  p30_eq : w8.payload1.val.map sourceByte = p30
  p31_eq : w8.fbytes.val.map sourceByte = p31
  p27_len : w8.y1.val.length < 2 ^ 32
  p28_len : w8.a1.val.length < 2 ^ 32
  p29_len : w8.c0bytes.val.length < 2 ^ 32
  p30_len : w8.payload1.val.length < 2 ^ 32
  p31_len : w8.fbytes.val.length < 2 ^ 32

/-- Chained transcript state and `Transcript.scalar`/`Transcript.queries` equalities from
`Stage7To8Values` + `Stage8TranscriptPayloadsEq`. -/
theorem stage8_transcript_chain_eq
    (platform : I1.PlatformWord64) (hmap : ArrayMapQueryWords8)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (H : Hash)
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (w8 : Stage8PrefixWitness H backend built reserved context)
    (p27 p28 p29 p30 p31 : Bytes)
    (hp : Stage8TranscriptPayloadsEq w8 p27 p28 p29 p30 p31) :
    let s0 := H (OpeningFrame5.start 2 semState).address
    let g := blockAnswers5 H s0 27 p27
    let k := blockAnswers5 H g.advanced 28 p28
    let b0 := blockAnswers5 H k.advanced 29 p29
    let b1 := blockAnswers5 H b0.advanced 30 p30
    let qr := queryAnswers5 H b1.advanced p31
    w8.t0 = { state := sourceState s0, hash := H } ∧
    w8.t1 = { state := sourceState g.advanced, hash := H } ∧
    w8.t2 = { state := sourceState k.advanced, hash := H } ∧
    w8.t3 = { state := sourceState b0.advanced, hash := H } ∧
    w8.t4 = { state := sourceState b1.advanced, hash := H } ∧
    transcript.Transcript.scalar oracleDigest w8.t0 27#u8 (alloc.vec.Vec.deref w8.y1) true =
      ok (w8.gamma, w8.t1) ∧
    transcript.Transcript.scalar oracleDigest w8.t1 28#u8 (Array.to_slice w8.a1) false =
      ok (w8.kappa, w8.t2) ∧
    transcript.Transcript.scalar oracleDigest w8.t2 29#u8 (alloc.vec.Vec.deref w8.c0bytes) false =
      ok (w8.alpha0, w8.t3) ∧
    transcript.Transcript.scalar oracleDigest w8.t3 30#u8 (alloc.vec.Vec.deref w8.payload1) false =
      ok (w8.alpha1, w8.t4) ∧
    transcript.Transcript.queries oracleDigest w8.t4 31#u8 (alloc.vec.Vec.deref w8.fbytes) =
      ok (w8.qres, w8.t5) ∧
    (match qr.outcome with
     | .exhausted _ => w8.qres = .Err verifier.Error.Transcript
     | .accepted _ sel => (∃ qs, w8.qres = .Ok qs) ∧ w8.t5 = { state := sourceState sel, hash := H }) := by
  have h27 : (27#u8).val = 27 := rfl
  have h28 : (28#u8).val = 28 := rfl
  have h29 : (29#u8).val = 29 := rfl
  have h30 : (30#u8).val = 30 := rfl
  have hsem : w8.semStateBytes = sourceState semState := by
    have h1 := semantic_transcript_state_eq_of_interface hI
    rw [w8.hsemState] at h1
    exact Result.ok_injective h1
  have ht0_eval : (eval H (transcriptNewProgram H (sourceState semState) .S2
      (fun out => .done (ok out)))).2 = ok w8.t0 := by
    rw [← hsem]; exact (w8.ht0 (fun out => .done (ok out))).2
  have ht0_eq : w8.t0 = { state := sourceState (H (OpeningFrame5.start 2 semState).address), hash := H } :=
    transcript_new_eq_model H semState w8.t0 ht0_eval
  have ht1_eval : (eval H (transcriptScalarProgram
      { state := sourceState (H (OpeningFrame5.start 2 semState).address), hash := H }
      27#u8 (alloc.vec.Vec.deref w8.y1) true (fun out => .done (ok out)))).2 =
      ok (w8.gamma, w8.t1) := by
    rw [← ht0_eq]; exact (w8.ht1 (fun out => .done (ok out))).2
  obtain ⟨ht1_eq, hgamma, _⟩ := transcript_scalar_eq_model platform H _ 27#u8
    (alloc.vec.Vec.deref w8.y1) true (by simpa [alloc.vec.Vec.deref] using hp.p27_len)
    (by decide) w8.gamma w8.t1 ht1_eval
  have hp27_s : (alloc.vec.Vec.deref w8.y1).val.map sourceByte = p27 := by
    simpa [alloc.vec.Vec.deref] using hp.p27_eq
  rw [hp27_s, h27] at ht1_eq
  have ht2_eval : (eval H (transcriptScalarProgram
      { state := sourceState (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27 p27).advanced, hash := H }
      28#u8 (Array.to_slice w8.a1) false (fun out => .done (ok out)))).2 =
      ok (w8.kappa, w8.t2) := by
    rw [← ht1_eq]; exact (w8.ht2 (fun out => .done (ok out))).2
  obtain ⟨ht2_eq, hkappa, _⟩ := transcript_scalar_eq_model platform H _ 28#u8
    (Array.to_slice w8.a1) false (by simpa [Array.to_slice] using hp.p28_len)
    (by decide) w8.kappa w8.t2 ht2_eval
  have hp28_s : (Array.to_slice w8.a1).val.map sourceByte = p28 := by
    simpa [Array.to_slice] using hp.p28_eq
  rw [hp28_s, h28] at ht2_eq
  have ht3_eval : (eval H (transcriptScalarProgram
      { state := sourceState (blockAnswers5 H (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27 p27).advanced 28 p28).advanced, hash := H }
      29#u8 (alloc.vec.Vec.deref w8.c0bytes) false (fun out => .done (ok out)))).2 =
      ok (w8.alpha0, w8.t3) := by
    rw [← ht2_eq]; exact (w8.ht3 (fun out => .done (ok out))).2
  obtain ⟨ht3_eq, halpha0, _⟩ := transcript_scalar_eq_model platform H _ 29#u8
    (alloc.vec.Vec.deref w8.c0bytes) false (by simpa [alloc.vec.Vec.deref] using hp.p29_len)
    (by decide) w8.alpha0 w8.t3 ht3_eval
  have hp29_s : (alloc.vec.Vec.deref w8.c0bytes).val.map sourceByte = p29 := by
    simpa [alloc.vec.Vec.deref] using hp.p29_eq
  rw [hp29_s, h29] at ht3_eq
  have ht4_eval : (eval H (transcriptScalarProgram
      { state := sourceState (blockAnswers5 H (blockAnswers5 H (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27 p27).advanced 28 p28).advanced 29 p29).advanced, hash := H }
      30#u8 (alloc.vec.Vec.deref w8.payload1) false (fun out => .done (ok out)))).2 =
      ok (w8.alpha1, w8.t4) := by
    rw [← ht3_eq]; exact (w8.ht4 (fun out => .done (ok out))).2
  obtain ⟨ht4_eq, halpha1, _⟩ := transcript_scalar_eq_model platform H _ 30#u8
    (alloc.vec.Vec.deref w8.payload1) false (by simpa [alloc.vec.Vec.deref] using hp.p30_len)
    (by decide) w8.alpha1 w8.t4 ht4_eval
  have hp30_s : (alloc.vec.Vec.deref w8.payload1).val.map sourceByte = p30 := by
    simpa [alloc.vec.Vec.deref] using hp.p30_eq
  rw [hp30_s, h30] at ht4_eq
  have ht5_eval : (eval H (transcriptQueriesProgram
      { state := sourceState (blockAnswers5 H (blockAnswers5 H (blockAnswers5 H (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27 p27).advanced 28 p28).advanced 29 p29).advanced 30 p30).advanced, hash := H }
      31#u8 (alloc.vec.Vec.deref w8.fbytes) (fun out => .done (ok out)))).2 =
      ok (w8.qres, w8.t5) := by
    rw [← ht4_eq]; exact (w8.ht5 (fun out => .done (ok out))).2
  have hqueries_src := transcript_queries_eq_source H w8.t4 (by rw [ht4_eq])
    (alloc.vec.Vec.deref w8.fbytes) w8.qres w8.t5 (by rw [ht4_eq]; exact ht5_eval)
  have hqout := transcript_queries_outcome_eq_model platform hmap H _
    (alloc.vec.Vec.deref w8.fbytes) (by simpa [alloc.vec.Vec.deref] using hp.p31_len) w8.qres w8.t5 ht5_eval
  have hp31_s : (alloc.vec.Vec.deref w8.fbytes).val.map sourceByte = p31 := by
    simpa [alloc.vec.Vec.deref] using hp.p31_eq
  rw [hp31_s] at hqout
  refine ⟨ht0_eq, ht1_eq, ht2_eq, ht3_eq, ht4_eq, ?_, ?_, ?_, ?_, hqueries_src, hqout⟩
  · rw [ht0_eq]; exact hgamma
  · rw [ht1_eq]; exact hkappa
  · rw [ht2_eq]; exact halpha0
  · rw [ht3_eq]; exact halpha1

/-! ## 4. Main Stage 8 Outcome Equality Theorem (All 5 Branches, Parameterized Check) -/

/-- Exact Stage 8 outcome equality for the REAL emitted `ProverAspis.prover.prove_from_semantics`
against the privacy model's `closedOpening6` / `postQuery21` across all 5 Stage 8 branches
(`queryExhausted`, `traceGuard`, `guard4`, `dec` post-query check, and `published` with
concrete attempt-independent `compactPayload`). -/
theorem prove_from_semantics_outcome_eq {CheckT Ch : Type}
    (AttemptCheckInst : prover.AttemptCheck CheckT)
    (chk : CheckT)
    -- Adopted library rows (all satisfied by 64-bit Rust stdlib + zeroize):
    (platform : I1.PlatformWord64)
    (hmap : ArrayMapQueryWords8)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (R : GuardLibraryRows2)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (hres : StdTryReserveExactContents)
    -- Stage 8 allocation success & active row masks:
    (havail : NativeAllocationSuccess Stage8AllocationRequirements)
    (hactive_masks : ActiveRowMasksReturned)
    -- Concrete payment & Stage 7 → Stage 8 value interface:
    (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (built : host_semantic.BuiltSemantics Hash)
    (backend : prover.Backend Hash)
    (reserved : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext)
    (m5 : Material5) (semState : State) (ctx : Context) (saltSeed : State)
    (o : Result6) (columnsModel : Fin 29 → Fin 1024 → E5)
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    -- Model Stage 8 payloads (`closedOpening6`), guard record, check, and publication:
    (p27 p28 p29 p30 p31 : Bytes)
    (guardPayload : PTOP.GuardModel.Public Ch)
    (traceGuardModel guard4Model decModel : Bool)
    (modelPub : Publication)
    -- Value-level links inside Stage 8:
    (hpay_vals : ∀ w8 : Stage8PrefixWitness H backend built reserved context,
      Stage8TranscriptPayloadsEq w8 p27 p28 p29 p30 p31)
    (hguards_eq : ∀ (w8 : Stage8PrefixWitness H backend built reserved context)
      (queries : Array U32 22#usize),
      w8.qres = .Ok queries →
      let grec := issuedGuardRecord2 R guardPayload built.alpha built.z
        w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries
      traceGuardModel = decide (PTOP.GuardModel.traceGuard grec) ∧
      guard4Model = decide (PTOP.GuardModel.guard4Fixed grec))
    (hcheck_eq : ∀ (w8 : Stage8PrefixWitness H backend built reserved context)
      (queries : Array U32 22#usize) (qv : alloc.vec.Vec U32),
      w8.qres = .Ok queries → qv.val = queries.val →
      AttemptCheckInst.accepted chk
        { alpha := built.alpha,
          z := Array.make 2#usize [
            Array.make 2#usize [(built.z.val[0]!).x, (built.z.val[0]!).y],
            Array.make 2#usize [w8.scp.x, w8.scp.y]
          ],
          gamma := w8.gamma, kappa := w8.kappa,
          alpha0 := w8.alpha0, alpha1 := w8.alpha1, queries := qv } =
        ok (decModel, chk))
    (hpub_bytes : ∀ (w8 : Stage8PrefixWitness H backend built reserved context)
      (queries : Array U32 22#usize),
      w8.qres = .Ok queries →
      traceGuardModel = true → guard4Model = true → decModel = true →
      ∃ wire : alloc.vec.Vec U8,
        prover.publish_compact
          { variant := .S2, semantic := alloc.vec.Vec.deref built.bytes,
            y1 := alloc.vec.Vec.deref w8.y1, inactive := w8.inactive,
            c0bytes := alloc.vec.Vec.deref w8.c0bytes, root := w8.root,
            c1bytes := alloc.vec.Vec.deref w8.c1bytes,
            fbytes := alloc.vec.Vec.deref w8.fbytes, queries := queries,
            c1 := backend.c1, c2 := backend.c2,
            folded_word := alloc.vec.Vec.deref w8.val2,
            folded_salts := w8.val3, tree := w8.val4 } = ok (.Ok wire) ∧
        wire.val.map sourceByte = compactProofBytesOfPublication modelPub) :
    let s0 := H (OpeningFrame5.start 2 semState).address
    let g := blockAnswers5 H s0 27 p27
    let k := blockAnswers5 H g.advanced 28 p28
    let b0 := blockAnswers5 H k.advanced 29 p29
    let b1 := blockAnswers5 H b0.advanced 30 p30
    let qr := queryAnswers5 H b1.advanced p31
    prover.prove_from_semantics oracleDigest AttemptCheckInst pub .S2 H backend built
      (reserved, context) chk =
      match qr.outcome with
      | .exhausted _ => ok (.Err verifier.Error.Rejected, chk)
      | .accepted _ _ =>
          if !traceGuardModel then ok (.Err verifier.Error.Rejected, chk)
          else if !guard4Model then ok (.Err verifier.Error.Rejected, chk)
          else if decModel then ok (.Ok (compactPayload modelPub).1, chk)
          else ok (.Err verifier.Error.Rejected, chk) := by
  -- 1. Build Stage8PrefixWitness from Stage7To8Values + stage8_exits_settled (24/24 helpers)
  obtain ⟨w8⟩ := stage8_prefix_witness_of_interface platform hmap hasref havail hres H hI
  rw [prove_from_semantics_reduces_to_suffix platform AttemptCheckInst H pub backend built
    reserved context chk w8]
  -- 2. Chain all 5 transcript steps against blockAnswers5 / queryAnswers5
  have hchain := stage8_transcript_chain_eq platform hmap H hI w8 p27 p28 p29 p30 p31 (hpay_vals w8)
  dsimp only at hchain ⊢
  obtain ⟨ht0_eq, ht1_eq, ht2_eq, ht3_eq, ht4_eq,
    hgamma, hkappa, halpha0, halpha1, hqueries_src, hqout⟩ := hchain
  have hP3 : Package3SemanticInputsCanonical built := package3_canonical_of_interface hI
  have hAny : StdIteratorAnyRangeUsize := stdIteratorAnyRangeUsize_of_adopted anyR
  have hPair : StdPairEqUsize := stdPairEqUsize_of_adopted pairEq
  -- 3. Case split on row-31 query outcome (.exhausted vs .accepted)
  cases hout : (queryAnswers5 H
      (blockAnswers5 H
        (blockAnswers5 H
          (blockAnswers5 H
            (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27 p27).advanced
            28 p28).advanced
          29 p29).advanced
        30 p30).advanced
      p31).outcome with
  | exhausted pos =>
    rw [hout] at hqout
    rw [hqout]
    have hsuf := suffix_query_exhausted AttemptCheckInst H backend built chk
      w8.scp w8.y1 w8.w w8.inactive w8.val1 w8.gamma w8.kappa w8.alpha0 w8.alpha1
      w8.c0bytes w8.c1bytes w8.fbytes w8.root w8.val2 w8.val3 w8.val4
      verifier.Error.Transcript w8.t5 query_error_transcript (fun out => .done (ok out))
    exact (congrArg Prod.snd hsuf).trans rfl
  | accepted pos sel =>
    rw [hout] at hqout
    obtain ⟨⟨queries, hqres⟩, _ht5⟩ := hqout
    rw [hqres] at hqueries_src ⊢
    obtain ⟨htg_eq, hg4_eq⟩ := hguards_eq w8 queries hqres
    have hrho := fun k res hk =>
      @transcript_scalar_k_row32_const
        ((core.result.Result (alloc.vec.Vec U8) verifier.Error) × CheckT)
        H w8.t5 k res hk
    cases htg : traceGuardModel with
    | false =>
      have htg_false : ¬ PTOP.GuardModel.traceGuard (issuedGuardRecord2 R guardPayload
          built.alpha built.z w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries) := by
        rw [htg] at htg_eq
        exact of_decide_eq_false htg_eq.symm
      have hsuf := suffix_trace_guard_refused AttemptCheckInst R hAny hPair guardPayload
        H backend built hP3 chk w8.scp w8.y1 w8.w w8.inactive w8.val1
        w8.gamma w8.kappa w8.alpha0 w8.alpha1 w8.c0bytes w8.c1bytes w8.fbytes
        w8.root w8.val2 w8.val3 w8.val4 queries w8.t4 w8.t5 (alloc.vec.Vec.deref w8.fbytes)
        w8.hw hqueries_src htg_false (fun out => .done (ok out)) (fun _ => rfl) hrho
      simpa [eval] using hsuf.2
    | true =>
      have htg_true : PTOP.GuardModel.traceGuard (issuedGuardRecord2 R guardPayload
          built.alpha built.z w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries) := by
        rw [htg] at htg_eq
        exact of_decide_eq_true htg_eq.symm
      cases hg4 : guard4Model with
      | false =>
        have hg4_false : ¬ PTOP.GuardModel.guard4Fixed (issuedGuardRecord2 R guardPayload
            built.alpha built.z w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries) := by
          rw [hg4] at hg4_eq
          exact of_decide_eq_false hg4_eq.symm
        have hsuf := suffix_guard4_refused AttemptCheckInst R hAny hPair hactive_masks guardPayload
          H backend built hP3 chk w8.scp w8.y1 w8.w w8.inactive w8.val1
          w8.gamma w8.kappa w8.alpha0 w8.alpha1 w8.c0bytes w8.c1bytes w8.fbytes
          w8.root w8.val2 w8.val3 w8.val4 queries w8.t0 w8.t1 w8.t2 w8.t3 w8.t4 w8.t5
          (alloc.vec.Vec.deref w8.y1) (Array.to_slice w8.a1) (alloc.vec.Vec.deref w8.c0bytes)
          (alloc.vec.Vec.deref w8.payload1) (alloc.vec.Vec.deref w8.fbytes)
          hgamma w8.hw hkappa w8.hval1 halpha0 halpha1 hqueries_src htg_true hg4_false
          (fun out => .done (ok out)) (fun _ => rfl) hrho
        simpa [eval] using hsuf.2
      | true =>
        have hg4_true : PTOP.GuardModel.guard4Fixed (issuedGuardRecord2 R guardPayload
            built.alpha built.z w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries) := by
          rw [hg4] at hg4_eq
          exact of_decide_eq_true hg4_eq.symm
        have hscp1 := array2_index0_ok built.z
        have ha2 := array2_index0_ok built.roots
        obtain ⟨qv, hqv, hqv_val⟩ := queries_to_vec_ok queries
        have hacc := hcheck_eq w8 queries qv hqres hqv_val
        cases hdec : decModel with
        | false =>
          rw [hdec] at hacc
          have hsuf := suffix_public_check_rejected AttemptCheckInst R hAny hPair hactive_masks
            guardPayload H backend built hP3 chk chk w8.scp (built.z.val[0]!) w8.y1 w8.w
            w8.inactive w8.val1 w8.gamma w8.kappa w8.alpha0 w8.alpha1 w8.c0bytes w8.c1bytes
            w8.fbytes w8.root (built.roots.val[0]!) w8.val2 w8.val3 w8.val4 queries qv
            w8.t0 w8.t1 w8.t2 w8.t3 w8.t4 w8.t5
            (alloc.vec.Vec.deref w8.y1) (Array.to_slice w8.a1) (alloc.vec.Vec.deref w8.c0bytes)
            (alloc.vec.Vec.deref w8.payload1) (alloc.vec.Vec.deref w8.fbytes)
            hgamma w8.hw hkappa w8.hval1 halpha0 halpha1 hqueries_src htg_true hg4_true
            hscp1 hqv ha2 hacc (fun out => .done (ok out)) (fun _ => rfl) hrho
          simpa [eval] using hsuf.2
        | true =>
          rw [hdec] at hacc
          obtain ⟨wire, hpub_ok, hwire_bytes⟩ := hpub_bytes w8 queries hqres htg hg4 hdec
          have hwire_eq := (publish_compact_eq_compactPayload_of_bytes modelPub wire hwire_bytes).1
          have hsuf := suffix_published AttemptCheckInst R hAny hPair hactive_masks
            guardPayload H backend built hP3 chk chk w8.scp (built.z.val[0]!) w8.y1 w8.w
            w8.inactive w8.val1 w8.gamma w8.kappa w8.alpha0 w8.alpha1 w8.c0bytes w8.c1bytes
            w8.fbytes w8.root (built.roots.val[0]!) w8.val2 w8.val3 w8.val4 queries qv wire
            w8.t0 w8.t1 w8.t2 w8.t3 w8.t4 w8.t5
            (alloc.vec.Vec.deref w8.y1) (Array.to_slice w8.a1) (alloc.vec.Vec.deref w8.c0bytes)
            (alloc.vec.Vec.deref w8.payload1) (alloc.vec.Vec.deref w8.fbytes)
            hgamma w8.hw hkappa w8.hval1 halpha0 halpha1 hqueries_src htg_true hg4_true
            hscp1 hqv ha2 hacc hpub_ok (fun out => .done (ok out)) (fun _ => rfl) hrho
          simpa [eval, compactPayload, hwire_eq] using hsuf.2

/-! ## 5. Concrete Instantiations: `CoreCheck` and `NonDegenerateCheck` -/

/-- Instantiation of `prove_from_semantics_outcome_eq` to `prover.CoreCheck` with `publicCheckModel`. -/
theorem prove_from_semantics_outcome_eq_coreCheck {Ch : Type}
    (platform : I1.PlatformWord64)
    (hmap : ArrayMapQueryWords8)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (R : GuardLibraryRows2)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (hres : StdTryReserveExactContents)
    (havail : NativeAllocationSuccess Stage8AllocationRequirements)
    (hactive_masks : ActiveRowMasksReturned)
    (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (built : host_semantic.BuiltSemantics Hash)
    (backend : prover.Backend Hash)
    (reserved : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext)
    (m5 : Material5) (semState : State) (ctx : Context) (saltSeed : State)
    (o : Result6) (columnsModel : Fin 29 → Fin 1024 → E5)
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (p27 p28 p29 p30 p31 : Bytes)
    (guardPayload : PTOP.GuardModel.Public Ch)
    (traceGuardModel guard4Model publicCheckModel : Bool)
    (modelPub : Publication)
    (hpay_vals : ∀ w8 : Stage8PrefixWitness H backend built reserved context,
      Stage8TranscriptPayloadsEq w8 p27 p28 p29 p30 p31)
    (hguards_eq : ∀ (w8 : Stage8PrefixWitness H backend built reserved context)
      (queries : Array U32 22#usize),
      w8.qres = .Ok queries →
      let grec := issuedGuardRecord2 R guardPayload built.alpha built.z
        w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries
      traceGuardModel = decide (PTOP.GuardModel.traceGuard grec) ∧
      guard4Model = decide (PTOP.GuardModel.guard4Fixed grec))
    (hcore_eq : ∀ (w8 : Stage8PrefixWitness H backend built reserved context)
      (queries : Array U32 22#usize) (qv : alloc.vec.Vec U32),
      w8.qres = .Ok queries → qv.val = queries.val →
      prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck.accepted ()
        { alpha := built.alpha,
          z := Array.make 2#usize [
            Array.make 2#usize [(built.z.val[0]!).x, (built.z.val[0]!).y],
            Array.make 2#usize [w8.scp.x, w8.scp.y]
          ],
          gamma := w8.gamma, kappa := w8.kappa,
          alpha0 := w8.alpha0, alpha1 := w8.alpha1, queries := qv } =
        ok (publicCheckModel, ()))
    (hpub_bytes : ∀ (w8 : Stage8PrefixWitness H backend built reserved context)
      (queries : Array U32 22#usize),
      w8.qres = .Ok queries →
      traceGuardModel = true → guard4Model = true → publicCheckModel = true →
      ∃ wire : alloc.vec.Vec U8,
        prover.publish_compact
          { variant := .S2, semantic := alloc.vec.Vec.deref built.bytes,
            y1 := alloc.vec.Vec.deref w8.y1, inactive := w8.inactive,
            c0bytes := alloc.vec.Vec.deref w8.c0bytes, root := w8.root,
            c1bytes := alloc.vec.Vec.deref w8.c1bytes,
            fbytes := alloc.vec.Vec.deref w8.fbytes, queries := queries,
            c1 := backend.c1, c2 := backend.c2,
            folded_word := alloc.vec.Vec.deref w8.val2,
            folded_salts := w8.val3, tree := w8.val4 } = ok (.Ok wire) ∧
        wire.val.map sourceByte = compactProofBytesOfPublication modelPub) :
    let s0 := H (OpeningFrame5.start 2 semState).address
    let g := blockAnswers5 H s0 27 p27
    let k := blockAnswers5 H g.advanced 28 p28
    let b0 := blockAnswers5 H k.advanced 29 p29
    let b1 := blockAnswers5 H b0.advanced 30 p30
    let qr := queryAnswers5 H b1.advanced p31
    prover.prove_from_semantics oracleDigest
      prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck pub .S2 H backend built
      (reserved, context) () =
      match qr.outcome with
      | .exhausted _ => ok (.Err verifier.Error.Rejected, ())
      | .accepted _ _ =>
          if !traceGuardModel then ok (.Err verifier.Error.Rejected, ())
          else if !guard4Model then ok (.Err verifier.Error.Rejected, ())
          else if publicCheckModel then ok (.Ok (compactPayload modelPub).1, ())
          else ok (.Err verifier.Error.Rejected, ()) :=
  prove_from_semantics_outcome_eq
    prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck ()
    platform hmap hasref R anyR pairEq hres havail hactive_masks H pub built backend
    reserved context m5 semState ctx saltSeed o columnsModel hI p27 p28 p29 p30 p31
    guardPayload traceGuardModel guard4Model publicCheckModel modelPub
    hpay_vals hguards_eq hcore_eq hpub_bytes

/-- Instantiation of `prove_from_semantics_outcome_eq` to `nonDegenerateCheckInst`
(zero check-agreement hypothesis needed beyond `nonDegModel = decide (NonDegenerateValues ...)`). -/
theorem prove_from_semantics_outcome_eq_nonDegenerateCheck {Ch : Type}
    (platform : I1.PlatformWord64)
    (hmap : ArrayMapQueryWords8)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (R : GuardLibraryRows2)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (hres : StdTryReserveExactContents)
    (havail : NativeAllocationSuccess Stage8AllocationRequirements)
    (hactive_masks : ActiveRowMasksReturned)
    (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (built : host_semantic.BuiltSemantics Hash)
    (backend : prover.Backend Hash)
    (reserved : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext)
    (m5 : Material5) (semState : State) (ctx : Context) (saltSeed : State)
    (o : Result6) (columnsModel : Fin 29 → Fin 1024 → E5)
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (p27 p28 p29 p30 p31 : Bytes)
    (guardPayload : PTOP.GuardModel.Public Ch)
    (traceGuardModel guard4Model nonDegModel : Bool)
    (modelPub : Publication)
    (hpay_vals : ∀ w8 : Stage8PrefixWitness H backend built reserved context,
      Stage8TranscriptPayloadsEq w8 p27 p28 p29 p30 p31)
    (hguards_eq : ∀ (w8 : Stage8PrefixWitness H backend built reserved context)
      (queries : Array U32 22#usize),
      w8.qres = .Ok queries →
      let grec := issuedGuardRecord2 R guardPayload built.alpha built.z
        w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries
      traceGuardModel = decide (PTOP.GuardModel.traceGuard grec) ∧
      guard4Model = decide (PTOP.GuardModel.guard4Fixed grec))
    (hnondeg_eq : ∀ (w8 : Stage8PrefixWitness H backend built reserved context),
      nonDegModel = decide (PTOP.GuardModel.NonDegenerateValues (absWide w8.kappa) (absWide w8.alpha0)))
    (hpub_bytes : ∀ (w8 : Stage8PrefixWitness H backend built reserved context)
      (queries : Array U32 22#usize),
      w8.qres = .Ok queries →
      traceGuardModel = true → guard4Model = true → nonDegModel = true →
      ∃ wire : alloc.vec.Vec U8,
        prover.publish_compact
          { variant := .S2, semantic := alloc.vec.Vec.deref built.bytes,
            y1 := alloc.vec.Vec.deref w8.y1, inactive := w8.inactive,
            c0bytes := alloc.vec.Vec.deref w8.c0bytes, root := w8.root,
            c1bytes := alloc.vec.Vec.deref w8.c1bytes,
            fbytes := alloc.vec.Vec.deref w8.fbytes, queries := queries,
            c1 := backend.c1, c2 := backend.c2,
            folded_word := alloc.vec.Vec.deref w8.val2,
            folded_salts := w8.val3, tree := w8.val4 } = ok (.Ok wire) ∧
        wire.val.map sourceByte = compactProofBytesOfPublication modelPub) :
    let s0 := H (OpeningFrame5.start 2 semState).address
    let g := blockAnswers5 H s0 27 p27
    let k := blockAnswers5 H g.advanced 28 p28
    let b0 := blockAnswers5 H k.advanced 29 p29
    let b1 := blockAnswers5 H b0.advanced 30 p30
    let qr := queryAnswers5 H b1.advanced p31
    prover.prove_from_semantics oracleDigest nonDegenerateCheckInst pub .S2 H backend built
      (reserved, context) () =
      match qr.outcome with
      | .exhausted _ => ok (.Err verifier.Error.Rejected, ())
      | .accepted _ _ =>
          if !traceGuardModel then ok (.Err verifier.Error.Rejected, ())
          else if !guard4Model then ok (.Err verifier.Error.Rejected, ())
          else if nonDegModel then ok (.Ok (compactPayload modelPub).1, ())
          else ok (.Err verifier.Error.Rejected, ()) :=
  prove_from_semantics_outcome_eq
    nonDegenerateCheckInst ()
    platform hmap hasref R anyR pairEq hres havail hactive_masks H pub built backend
    reserved context m5 semState ctx saltSeed o columnsModel hI p27 p28 p29 p30 p31
    guardPayload traceGuardModel guard4Model nonDegModel modelPub
    hpay_vals hguards_eq
    (fun w8 _ _ _ _ => by simp [nonDegenerateCheckInst, hnondeg_eq w8])
    hpub_bytes

#print axioms stage8_transcript_chain_eq
#print axioms prove_from_semantics_outcome_eq
#print axioms prove_from_semantics_outcome_eq_coreCheck
#print axioms prove_from_semantics_outcome_eq_nonDegenerateCheck

end PTOP.R2L.S8
end
