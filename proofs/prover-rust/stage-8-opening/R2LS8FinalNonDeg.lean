import R2LS8FinalHelpers
import R2LS8QueriesPos
import R2LS8GuardsBridge

/-!
# Stage 8 Final Outcome Equality (`R2LS8FinalNonDeg`)

Assembles the complete, gap-free Stage 8 outcome-equality theorem
`prove_from_semantics_outcome_eq_nonDegenerateCheck_final` for the REAL emitted
`ProverAspis.prover.prove_from_semantics` with `NonDegenerateCheck` (the public-page prover):

- Zero open `hpay_vals` (discharged by `R2LS8PayloadsProof.stage8_transcript_payloads_eq`)
- Zero open `hguards_eq` (discharged by `R2LS8GuardsBridge.guards_and_nondeg_eq_of_callSiteMatch` + `R2LS8QueriesPos`)
- Zero open `hcheck_eq` (discharged by `R2LS8GuardsBridge.guards_and_nondeg_eq_of_callSiteMatch` for `nonDegenerateCheckInst`)
- Zero open `hpub_bytes` (discharged by `R2LS8PublishCompact.publish_compact_eq_model_bytes` + `R2LS8CompactValues.y1_high_zero_of_columnsLowOnly`)
- Zero `∀ w8` quantifiers, zero read-equality/outcome/helper-success hypotheses.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_core.state_only_private_merkle
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Stages PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.X8 PTOP.R2L.S57 PTOP.QuickPin3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

/-- Complete Stage 8 outcome-equality theorem for `ProverAspis.prover.prove_from_semantics`
with `nonDegenerateCheckInst` (`NonDegenerateCheck`, the public-page prover), all 5 branches,
concrete attempt-independent `compactPayload modelPub` wire bytes, and zero open Stage 8 links. -/
theorem prove_from_semantics_outcome_eq_nonDegenerateCheck_final
    -- [Class: Adopted library rows]
    (platform : I1.PlatformWord64)
    (hmap : ArrayMapQueryWords8)
    (R : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (hRev : ReverseBitsTotal)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    -- [Class: New library rows (listed explicitly, never adopted as axioms)]
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (hres : StdTryReserveExactContents)
    -- [Class: Allocation / runtime facts]
    (havail : NativeAllocationSuccess Stage8AllocationRequirements)
    (hactive_masks : ActiveRowMasksReturned)
    -- [Class: Partner-supplied Stage 7 -> Stage 8 value interface & real-payment invariants]
    (H : Hash) (x : Public)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (built : host_semantic.BuiltSemantics Hash)
    (backend : prover.Backend Hash)
    (reserved : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext)
    (m5 : Material5) (semState : State) (ctx : Context) (saltSeed : State)
    (o : Result6) (columnsModel : Fin 29 → Fin 1024 → E5)
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (domainNode : Nat → FieldInstance54.WideE)
    (hdom : DomainLevelsValues backend.domain domainNode)
    (hhigh : SemanticRowsHighZero (priorRecords o))
    (hlow : ColumnsLowOnly columnsModel)
    (hc1_ok : ∀ c, backend.c1 = some c → CommitmentWordsLenOk c)
    (hc2_ok : ∀ c, backend.c2 = some c → CommitmentWordsLenOk c)
    -- [Class: Concrete pin3 guard public parameters (`QuickPin3RecordBridge`)]
    (g : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
    (hg_inactive : g.inactive =
      (R0P.copyInactiveRows.image PTOP.GuardModel.physicalRow).erase
        (PTOP.GuardModel.physicalRow 0))
    (hg_shift : g.shift = nativeShiftPin3)
    (hg_node : ∀ idx, g.node idx =
      algebraMap FieldInstance54.QM31 FieldInstance54.WideE
        ((2 : FieldInstance54.QM31) *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (PTOP.Satisfier.Native.circlePower idx).re *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (PTOP.Satisfier.Native.circlePower idx).re - 1))
    (foldPoint : Nat → FieldInstance54.WideE × FieldInstance54.WideE)
    -- [Class: Model Stage 8 challenge record (`PublicChallenges7` from `closedOpening6`)]
    (ch : PublicChallenges7)
    (hch_alpha : ch.alpha = m5.alpha)
    (hch_z0 : ch.z0 = m5.z0)
    (hch_z1 : ch.z1 = m5.z1)
    (hch_gamma :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      ch.gamma = mv.gammaModel)
    (hch_kappa :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      ch.kappa = mv.kappaModel)
    (hch_alpha0 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      ch.alpha0 = mv.alpha0Model)
    (hch_alpha1 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      ch.alpha1 = mv.alpha1Model)
    (hch_queries :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      let s0 := H (OpeningFrame5.start 2 semState).address
      let g0 := blockAnswers5 H s0 27 mv.p27
      let k0 := blockAnswers5 H g0.advanced 28 mv.p28
      let b0 := blockAnswers5 H k0.advanced 29 mv.p29
      let b1 := blockAnswers5 H b0.advanced 30 mv.p30
      let qr := queryAnswers5 H b1.advanced mv.p31
      ch.queries = qr.outcome.positions)
    -- [Class: Model Stage 8 event stream & assembled `Publication`]
    (es : List SEvent)
    (hes_c1_leaf : ∀ idx, leafData8 es .C1 idx = leafData8 o.priorResult.priorCall.privateRun.events .C1 idx)
    (hes_c1_node : ∀ d p, nodeData8 es .C1 d p = nodeData8 o.priorResult.priorCall.privateRun.events .C1 d p)
    (hes_c2_leaf : ∀ idx, leafData8 es .C2 idx = leafData8 o.priorResult.priorCall.privateRun.events .C2 idx)
    (hes_c2_node : ∀ d p, nodeData8 es .C2 d p = nodeData8 o.priorResult.priorCall.privateRun.events .C2 d p)
    (hes_fold_pay : ∀ v (hv : v < 2 ^ 16),
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      (PTOP.ComposeArithmetic23P.encodeE23 (fun j : Fin 4 => mv.wordModel ⟨4 * v + j.val, by have := j.isLt; omega⟩)).1 =
      ((leafData8 es .folded v).map OpenedLeaf8.payload).getD [])
    (hes_fold_salt : ∀ v, v < 2 ^ 16 →
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      mv.foldedInput.salt v = ((leafData8 es .folded v).map OpenedLeaf8.salt).getD zero)
    (hes_fold_node : ∀ d < 19, ∀ p < 2 ^ (18 - d),
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      PModel.foldRow x (foldedHash6 H) mv.foldedInput d p = (nodeData8 es .folded d p).getD zero)
    (modelPub : Publication)
    (hpub_roots :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      modelPub.roots = (rootData8 o.priorResult.priorCall.privateRun.events .C1,
        rootData8 o.priorResult.priorCall.privateRun.events .C2, mv.foldedRoot))
    (hpub_recs : ∀ r, r < 27 → recordPayload modelPub.records r = recordPayload (priorRecords o) r)
    (hpub_r27 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 27 = mv.p27)
    (hpub_r28 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 28 = mv.p28)
    (hpub_r29 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 29 = mv.p29)
    (hpub_r30 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 30 = mv.p30)
    (hpub_r31 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 31 = mv.p31)
    (hpub_qs :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      let s0 := H (OpeningFrame5.start 2 semState).address
      let g0 := blockAnswers5 H s0 27 mv.p27
      let k0 := blockAnswers5 H g0.advanced 28 mv.p28
      let b0 := blockAnswers5 H k0.advanced 29 mv.p29
      let b1 := blockAnswers5 H b0.advanced 30 mv.p30
      let qr := queryAnswers5 H b1.advanced mv.p31
      modelPub.queries = qr.outcome.positions)
    (hpub_ops :
      modelPub.openings = modelPub.queries.map fun q =>
        ⟨q, openingData8 es .C1 q, openingData8 es .C2 q, openingData8 es .folded (q / 4)⟩) :
    let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
      (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
    let s0 := H (OpeningFrame5.start 2 semState).address
    let g0 := blockAnswers5 H s0 27 mv.p27
    let k0 := blockAnswers5 H g0.advanced 28 mv.p28
    let b0 := blockAnswers5 H k0.advanced 29 mv.p29
    let b1 := blockAnswers5 H b0.advanced 30 mv.p30
    let qr := queryAnswers5 H b1.advanced mv.p31
    let s := PTOP.GuardModel.sourceIssued g s8Rep54 FieldInstanceVb.ext54
      PTOP.Satisfier.Native.queryPoint foldPoint ch
    prover.prove_from_semantics oracleDigest nonDegenerateCheckInst pub .S2 H backend built
      (reserved, context) () =
      match qr.outcome with
      | .exhausted _ => ok (.Err verifier.Error.Rejected, ())
      | .accepted _ _ =>
          if !(decide (PTOP.GuardModel.traceGuard s)) then ok (.Err verifier.Error.Rejected, ())
          else if !(decide (PTOP.GuardModel.guard4Fixed s)) then ok (.Err verifier.Error.Rejected, ())
          else if decide (PTOP.GuardModel.NonDegenerate s) then ok (.Ok (compactPayload modelPub).1, ())
          else ok (.Err verifier.Error.Rejected, ()) := by
  dsimp only
  let c0 := issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev
  let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c0
  let s0 := H (OpeningFrame5.start 2 semState).address
  let g0 := blockAnswers5 H s0 27 mv.p27
  let k0 := blockAnswers5 H g0.advanced 28 mv.p28
  let b0 := blockAnswers5 H k0.advanced 29 mv.p29
  let b1 := blockAnswers5 H b0.advanced 30 mv.p30
  let qr := queryAnswers5 H b1.advanced mv.p31
  let s := PTOP.GuardModel.sourceIssued g s8Rep54 FieldInstanceVb.ext54
    PTOP.Satisfier.Native.queryPoint foldPoint ch
  have hpay_all := fun (w8 : Stage8PrefixWitness H backend built reserved context) =>
    stage8_transcript_payloads_eq platform hasref hres havail hRev H x hI domainNode hdom g w8
  apply prove_from_semantics_outcome_eq nonDegenerateCheckInst () platform hmap hasref R anyR pairEq hres
    havail hactive_masks H pub built backend reserved context m5 semState ctx saltSeed o columnsModel hI
    mv.p27 mv.p28 mv.p29 mv.p30 mv.p31 s
    (decide (PTOP.GuardModel.traceGuard s))
    (decide (PTOP.GuardModel.guard4Fixed s))
    (decide (PTOP.GuardModel.NonDegenerate s))
    modelPub
  · -- 1. `hpay_vals` discharged by `stage8_transcript_payloads_eq`
    intro w8
    exact (hpay_all w8).1
  · -- 2. `hguards_eq` discharged by `callSiteChallengesMatch_of_interface` + `guards_and_nondeg_eq_of_callSiteMatch`
    intro w8 queries hqres
    obtain ⟨hp, hgam, hkap, ha0, ha1, _⟩ := hpay_all w8
    have hchain := stage8_transcript_chain_eq platform hmap H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31 hp
    dsimp only at hchain
    obtain ⟨_, _, _, _, ht4_eq, _, _, _, _, hq_src, _⟩ := hchain
    rw [hqres] at hq_src
    have hq_eval : (eval H (transcriptQueriesProgram { state := sourceState b1.advanced, hash := H }
        31#u8 (alloc.vec.Vec.deref w8.fbytes) (fun out => .done (ok out)))).2 =
        ok (.Ok queries, w8.t5) := by
      have h5 := (w8.ht5 (fun out => .done (ok out))).2
      rw [ht4_eq, hqres] at h5
      exact h5
    have hq_pos : queries.val.map UScalar.val = qr.outcome.positions := by
      have h := transcript_queries_positions_eq_model platform hmap H b1.advanced
        (alloc.vec.Vec.deref w8.fbytes) (by simpa [alloc.vec.Vec.deref] using hp.p31_len)
        queries w8.t5 hq_eval
      have hfmap : (alloc.vec.Vec.deref w8.fbytes).val.map sourceByte = mv.p31 := by
        simpa [alloc.vec.Vec.deref] using hp.p31_eq
      rwa [hfmap] at h
    have hmatch := callSiteChallengesMatch_of_interface platform H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31
      queries ch hch_alpha hch_z0 hch_z1 (hch_gamma ▸ hgam) (hch_kappa ▸ hkap)
      (hch_alpha0 ▸ ha0) (hch_alpha1 ▸ ha1) hch_queries hq_pos
    have hg := guards_and_nondeg_eq_of_callSiteMatch R hRevSpec g hg_inactive hg_shift hg_node
      foldPoint H built w8.t4 w8.t5 (alloc.vec.Vec.deref w8.fbytes)
      w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries hq_src ch hmatch
    exact ⟨hg.1, hg.2.1⟩
  · -- 3. `hcheck_eq` (`NonDegenerateCheck`) discharged by `guards_and_nondeg_eq_of_callSiteMatch`
    intro w8 queries qv hqres _
    obtain ⟨hp, hgam, hkap, ha0, ha1, _⟩ := hpay_all w8
    have hchain := stage8_transcript_chain_eq platform hmap H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31 hp
    dsimp only at hchain
    obtain ⟨_, _, _, _, ht4_eq, _, _, _, _, hq_src, _⟩ := hchain
    rw [hqres] at hq_src
    have hq_eval : (eval H (transcriptQueriesProgram { state := sourceState b1.advanced, hash := H }
        31#u8 (alloc.vec.Vec.deref w8.fbytes) (fun out => .done (ok out)))).2 =
        ok (.Ok queries, w8.t5) := by
      have h5 := (w8.ht5 (fun out => .done (ok out))).2
      rw [ht4_eq, hqres] at h5
      exact h5
    have hq_pos : queries.val.map UScalar.val = qr.outcome.positions := by
      have h := transcript_queries_positions_eq_model platform hmap H b1.advanced
        (alloc.vec.Vec.deref w8.fbytes) (by simpa [alloc.vec.Vec.deref] using hp.p31_len)
        queries w8.t5 hq_eval
      have hfmap : (alloc.vec.Vec.deref w8.fbytes).val.map sourceByte = mv.p31 := by
        simpa [alloc.vec.Vec.deref] using hp.p31_eq
      rwa [hfmap] at h
    have hmatch := callSiteChallengesMatch_of_interface platform H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31
      queries ch hch_alpha hch_z0 hch_z1 (hch_gamma ▸ hgam) (hch_kappa ▸ hkap)
      (hch_alpha0 ▸ ha0) (hch_alpha1 ▸ ha1) hch_queries hq_pos
    have hg := guards_and_nondeg_eq_of_callSiteMatch R hRevSpec g hg_inactive hg_shift hg_node
      foldPoint H built w8.t4 w8.t5 (alloc.vec.Vec.deref w8.fbytes)
      w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries hq_src ch hmatch
    dsimp [nonDegenerateCheckInst]
    rw [hg.2.2]
  · -- 4. `hpub_bytes` discharged by `publish_compact_eq_model_bytes` + `y1_high_zero_of_columnsLowOnly`
    intro w8 queries hqres _ _ _
    obtain ⟨hp, hgam, hkap, ha0, ha1, hinact, hc1b, hroot, hval2_len, hval2_at, hval3, hval4_len, hval4_lv, hval4_at⟩ := hpay_all w8
    have hchain := stage8_transcript_chain_eq platform hmap H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31 hp
    dsimp only at hchain
    obtain ⟨_, _, _, _, ht4_eq, _, _, _, _, hq_src, _⟩ := hchain
    rw [hqres] at hq_src
    have hq_eval : (eval H (transcriptQueriesProgram { state := sourceState b1.advanced, hash := H }
        31#u8 (alloc.vec.Vec.deref w8.fbytes) (fun out => .done (ok out)))).2 =
        ok (.Ok queries, w8.t5) := by
      have h5 := (w8.ht5 (fun out => .done (ok out))).2
      rw [ht4_eq, hqres] at h5
      exact h5
    have hq_pos : queries.val.map UScalar.val = qr.outcome.positions := by
      have h := transcript_queries_positions_eq_model platform hmap H b1.advanced
        (alloc.vec.Vec.deref w8.fbytes) (by simpa [alloc.vec.Vec.deref] using hp.p31_len)
        queries w8.t5 hq_eval
      have hfmap : (alloc.vec.Vec.deref w8.fbytes).val.map sourceByte = mv.p31 := by
        simpa [alloc.vec.Vec.deref] using hp.p31_eq
      rwa [hfmap] at h
    have hqr : QueriesInRange queries :=
      transcript_queries_in_range2 R oracleDigest w8.t4 w8.t5 31#u8 (alloc.vec.Vec.deref w8.fbytes) queries hq_src
    obtain ⟨cc1, hcc1, hcv1⟩ := hI.c1_values
    obtain ⟨cc2, hcc2, hcv2⟩ := hI.c2_values
    obtain ⟨hy1_len, _⟩ := w8_y1_eq_model platform H hI w8
    have hy1_hi := y1_high_zero_of_columnsLowOnly platform H hI hlow w8
    have hc0_len : (alloc.vec.Vec.deref w8.c0bytes).val.length = 224 := by
      have h1 : (w8.c0bytes.val.map sourceByte).length = mv.p29.length := congrArg List.length hp.p29_eq
      rw [List.length_map] at h1
      have h2 : mv.p29.length = 32 * 7 := encodeE23_len_eq _
      simpa [alloc.vec.Vec.deref] using h1.trans (by omega)
    have hc1b_len : (alloc.vec.Vec.deref w8.c1bytes).val.length = 224 := by
      have h1 : (w8.c1bytes.val.map sourceByte).length = mv.c1bytesVal.length := congrArg List.length hc1b
      rw [List.length_map] at h1
      have h2 : mv.c1bytesVal.length = 32 * 7 := encodeE23_len_eq _
      simpa [alloc.vec.Vec.deref] using h1.trans (by omega)
    have hfb_len : (alloc.vec.Vec.deref w8.fbytes).val.length = 2048 := by
      have h1 : (w8.fbytes.val.map sourceByte).length = mv.p31.length := congrArg List.length hp.p31_eq
      rw [List.length_map] at h1
      have h2 : mv.p31.length = 32 * 64 := encodeE23_len_eq _
      simpa [alloc.vec.Vec.deref] using h1.trans (by omega)
    have hp30_drop : mv.p30.drop 32 = mv.c1bytesVal := by
      change (bytes mv.foldedRoot ++ mv.c1bytesVal).drop 32 = mv.c1bytesVal
      rw [List.drop_left' (bytes_state_len_eq mv.foldedRoot)]
    obtain ⟨hfs_len, hfs_at⟩ := (privateSalts_len_ge_and_at) platform w8.val3 mv.foldedInput hval3
    apply publish_compact_eq_model_bytes platform es
      (rootData8 o.priorResult.priorCall.privateRun.events .C1)
      (rootData8 o.priorResult.priorCall.privateRun.events .C2)
      mv.foldedRoot (priorRecords o) hhigh
      { variant := .S2, semantic := alloc.vec.Vec.deref built.bytes,
        y1 := alloc.vec.Vec.deref w8.y1, inactive := w8.inactive,
        c0bytes := alloc.vec.Vec.deref w8.c0bytes, root := w8.root,
        c1bytes := alloc.vec.Vec.deref w8.c1bytes,
        fbytes := alloc.vec.Vec.deref w8.fbytes, queries := queries,
        c1 := backend.c1, c2 := backend.c2,
        folded_word := alloc.vec.Vec.deref w8.val2,
        folded_salts := w8.val3, tree := w8.val4 }
      rfl
      (by simpa [alloc.vec.Vec.deref] using hI.semantic_bytes_eq)
      mv.p27 mv.p28 mv.p29 mv.p30 mv.p31
      (by simpa [alloc.vec.Vec.deref] using hp.p27_eq)
      (by simpa [alloc.vec.Vec.deref] using hy1_len)
      (fun i hi k hk1 hk2 => by
        have h := hy1_hi i (by simp [alloc.vec.Vec.deref, hy1_len]; omega) k hk1 hk2
        have hv := congrArg UScalar.val h
        simpa using hv)
      ⟨w8.a1, w8.ha1, hp.p28_eq⟩
      (by simpa [alloc.vec.Vec.deref] using hp.p29_eq)
      hc0_len
      hroot
      (by rw [hp30_drop]; simpa [alloc.vec.Vec.deref] using hc1b)
      hc1b_len
      (by rw [hp30_drop]; rfl)
      (by simpa [alloc.vec.Vec.deref] using hp.p31_eq)
      hfb_len
      cc1 cc2 hcc1 hcc2
      (commitmentValuesMatch_transport cc1 _ es .C1 c1Lanes hcv1 hes_c1_leaf hes_c1_node)
      (commitmentValuesMatch_transport cc2 _ es .C2 c2Lanes hcv2 hes_c2_leaf hes_c2_node)
      (hc1_ok cc1 hcc1) (hc2_ok cc2 hcc2)
      (fun i hi => hqr i hi)
      (by simpa [alloc.vec.Vec.deref] using hval2_len)
      (fun idx hidx => by
        simpa [alloc.vec.Vec.deref] using canonWide_of_wideExactEqE5 (hval2_at ⟨idx, hidx⟩))
      (fun v hv => by
        have hfp := hes_fold_pay v hv
        dsimp only at hfp
        rw [← hfp]
        refine congrArg (fun f => (PTOP.ComposeArithmetic23P.encodeE23 f).1) (funext fun j => ?_)
        have hj : 4 * v + j.val < 2 ^ 18 := by have := j.isLt; omega
        have hw := absWide_eq_ext54_of_wideExactEqE5 (hval2_at ⟨4 * v + j.val, hj⟩)
        dsimp only at hw
        dsimp only [alloc.vec.Vec.deref]
        rw [Slice.from_val, hw, FieldInstanceVb.ext54.symm_apply_apply])
      hfs_len
      (fun v hv => by
        have hfs := hes_fold_salt v hv
        dsimp only at hfs
        rw [hfs_at v hv, hfs])
      hval4_len hval4_lv
      (fun d hd p hp_lt => by
        have hfn := hes_fold_node d hd p hp_lt
        dsimp only at hfn
        rw [hval4_at d hd p hp_lt, hfn])
      modelPub hpub_roots hpub_recs hpub_r27 hpub_r28 hpub_r29 hpub_r30 hpub_r31
      (hpub_qs.trans hq_pos.symm)
      (by rw [hpub_ops, hpub_qs, hq_pos])

#print axioms prove_from_semantics_outcome_eq_nonDegenerateCheck_final

end PTOP.R2L.S8
end
