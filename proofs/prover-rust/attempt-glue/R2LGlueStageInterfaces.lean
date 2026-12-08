import R2LGlueGuards
import R2LExitsPostOracle

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PTOP.AspisPrivacyCertificate50P
open PVSim.Causal PVSim.Prelude
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Exits PVQM31 PVSim.SourceGuard

attribute [local instance] Classical.propDecidable
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

/-! ## Stage-to-stage handoff interfaces (Stages 1 through 8)

Each `StageKHandoff` records the exact values passed from Stage `k` to Stage `k+1`:
transcript state, roots, salts, sampled values, accumulated payloads, and store. -/

/-- Values handed from Stage 1 (prelude: 2 queries `statement`, `precommit`) to Stage 2. -/
structure Stage1Handoff where
  pub : AspisRR.Public
  nonce : State
  digest : State
  binding : State

def Stage1Handoff.ctx (s1 : Stage1Handoff) : PVSim.Prelude.Context :=
  { binding := s1.binding, digest := s1.digest, nonce := s1.nonce }

def Stage1Handoff.sourceCtx (s1 : Stage1Handoff) : StateOnlyHidingContext :=
  timedSourceContext (sourceState s1.digest) (sourceState s1.nonce)

/-- Values handed from Stage 2 (mask stream: 1 seed + 21375 M31 samples) to Stage 3. -/
structure Stage2Handoff extends Stage1Handoff where
  reserved : ReservedStateOnlyAttemptSecrets
  noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation
  store1 : Store

/-- Values handed from Stage 3 (d-factor stream: 2 seeds + 4096 M31 samples) to Stage 4. -/
structure Stage3Handoff extends Stage2Handoff where
  d_vec : Array aspis_core.field.QM31 1024#usize
  g : Array aspis_core.field.QM31 1024#usize
  h1_padding : Array aspis_core.field.QM31 1024#usize

/-- Values handed from Stage 4 (C1 & C2 private salts: 2 × 2^19 queries) to Stage 5. -/
structure Stage4Handoff extends Stage3Handoff where
  c1_salts : host_commitment.PrivateSalts
  c2_salts : host_commitment.PrivateSalts
  domain : host_commitment.EncodingDomain

/-- Values handed from Stage 5 (C1 Merkle tree + semantic transcript init) to Stage 6. -/
structure Stage5Handoff extends Stage4Handoff where
  c1_root : State
  sem_start : State

/-- Values handed from Stage 6 (rows 0–1, C2 Merkle tree, rows 2–14) to Stage 7. -/
structure Stage6Handoff extends Stage5Handoff where
  c2_root : State
  mask_sum : PVSim.Semantic.Q
  s15 : State
  bytes15 : alloc.vec.Vec U8
  columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize
  initial_claim : aspis_core.field.QM31

/-- Values handed from Stage 7 (folded sumcheck rows 15–24 + tail rows 25–26) to Stage 8. -/
structure Stage7Handoff extends Stage6Handoff where
  s25 : State
  s27 : State
  built : host_semantic.BuiltSemantics Hash
  backend : prover.Backend Hash

/-- Values at Stage 8 (opening rows 27–32, folded salts/tree, late guards, public check). -/
structure Stage8Handoff extends Stage7Handoff where
  t0 : transcript.Transcript Hash
  t1 : transcript.Transcript Hash
  t2 : transcript.Transcript Hash
  t3 : transcript.Transcript Hash
  t4 : transcript.Transcript Hash
  t5 : transcript.Transcript Hash
  s2 : Slice U8
  s5 : Slice U8
  s9 : Slice U8
  s19 : Slice U8
  s22 : Slice U8
  gamma : aspis_core.field.wide_exact.WideExact
  kappa : aspis_core.field.wide_exact.WideExact
  alpha0 : aspis_core.field.wide_exact.WideExact
  alpha1 : aspis_core.field.wide_exact.WideExact
  w : weights.Weights
  val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  queries : Array U32 22#usize
  y1 : alloc.vec.Vec U8
  c0bytes : alloc.vec.Vec U8
  c1bytes : alloc.vec.Vec U8
  fbytes : alloc.vec.Vec U8
  scp : aspis_core.circle.SecureCirclePoint
  inactive : aspis_core.field.wide_exact.WideExact
  root : Array U8 32#usize
  val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  val3 : host_commitment.PrivateSalts
  val4 : multiproof.BinaryTree

/-! ## Post-row-32 suffix branch lemmas (proved from `all_five_guards_decision2` + `public_check_s2`) -/

theorem semantic_error_active_pole :
    prover.semantic_error r1_wire.Error.ActivePole = ok verifier.Error.Rejected := by
  unfold prover.semantic_error r1_wire.Error.Insts.CoreCmpPartialEqError.eq
  simp [read_discriminant]

theorem semantic_error_equal_circle_points :
    prover.semantic_error r1_wire.Error.EqualCirclePoints = ok verifier.Error.Rejected := by
  unfold prover.semantic_error r1_wire.Error.Insts.CoreCmpPartialEqError.eq
  simp [r1_wire.Error.read_discriminant, bind_tc_eq, bind_ok]

/-- Branch: row-31 query exhaustion stops strictly BEFORE row 32 and returns `.Err .Rejected`. -/
theorem suffix_query_exhausted {A C : Type}
    (AttemptCheckInst : prover.AttemptCheck C)
    (H : Hash) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash) (check : C)
    (scp : aspis_core.circle.SecureCirclePoint)
    (y1 : alloc.vec.Vec U8) (val : weights.Weights)
    (inactive : aspis_core.field.wide_exact.WideExact)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (c0bytes c1bytes fbytes : alloc.vec.Vec U8)
    (root : Array U8 32#usize)
    (val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (val3 : host_commitment.PrivateSalts) (val4 : multiproof.BinaryTree)
    (err : verifier.Error) (t5 : transcript.Transcript Hash)
    (hqerr : prover.query_error err = ok verifier.Error.Rejected)
    (next : (core.result.Result (alloc.vec.Vec U8) verifier.Error) × C →
      Program Bytes State (Result A)) :
    eval H (proveSemanticsSuffixProgram AttemptCheckInst .S2 backend sem check scp
      y1 val inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4
      (.Err err) t5 next) =
      eval H (next (.Err verifier.Error.Rejected, check)) := by
  unfold proveSemanticsSuffixProgram
  dsimp only
  rw [hqerr, result_program_ok]

/-- Branch: late guard 1 (`trace_guard`) refused AFTER row 32, BEFORE `guard4` and `public_check`. -/
theorem suffix_trace_guard_refused {A Ch C : Type}
    (AttemptCheckInst : prover.AttemptCheck C)
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (payload : PTOP.GuardModel.Public Ch)
    (H : Hash) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash) (hP3 : Package3SemanticInputsCanonical sem)
    (check : C)
    (scp : aspis_core.circle.SecureCirclePoint)
    (y1 : alloc.vec.Vec U8) (w : weights.Weights)
    (inactive : aspis_core.field.wide_exact.WideExact)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (c0bytes c1bytes fbytes : alloc.vec.Vec U8)
    (root : Array U8 32#usize)
    (val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (val3 : host_commitment.PrivateSalts) (val4 : multiproof.BinaryTree)
    (queries : Array U32 22#usize) (t4 t5 : transcript.Transcript Hash) (s22 : Slice U8)
    (hw_new : weights.Weights.new .S2 sem.alpha sem.z = ok (.Ok w))
    (hqueries : transcript.Transcript.queries oracleDigest t4 31#u8 s22 = ok (.Ok queries, t5))
    (htrace_false : ¬ PTOP.GuardModel.traceGuard
      (issuedGuardRecord2 R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries))
    (next : (core.result.Result (alloc.vec.Vec U8) verifier.Error) × C →
      Program Bytes State (Result A))
    (hnext : ∀ out, (eval H (next out)).1 = [])
    (hrho : ∀ (k : aspis_core.field.QM31 × transcript.Transcript Hash → Program Bytes State (Result A))
      (res : Result A), (∀ x, (eval H (k x)).2 = res) →
      (eval H (transcriptScalarKProgram t5 32#u8 (Array.to_slice (Std.Array.empty U8)) k)).2 = res) :
    (eval H (proveSemanticsSuffixProgram AttemptCheckInst .S2 backend sem check scp
      y1 w inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4
      (.Ok queries) t5 next)).1 =
      (eval H (transcriptScalarKProgram t5 32#u8 (Array.to_slice (Std.Array.empty U8))
        (fun _ => .done (ok ())))).1 ∧
    (eval H (proveSemanticsSuffixProgram AttemptCheckInst .S2 backend sem check scp
      y1 w inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4
      (.Ok queries) t5 next)).2 =
      (eval H (next (.Err verifier.Error.Rejected, check))).2 := by
  constructor
  · exact prove_semantics_suffix_queries_after_row32 AttemptCheckInst H .S2 backend sem check scp
      y1 w inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4
      queries t5 next hnext
  · have htr := B_trace_at_call_site2 R hAny hPair payload oracleDigest sem hP3 t4 t5 s22
      gamma kappa alpha0 alpha1 w queries hw_new hqueries
    rw [decide_eq_false htrace_false, if_neg Bool.false_ne_true] at htr
    unfold proveSemanticsSuffixProgram
    dsimp only
    apply hrho
    intro _
    simp only [result_program_eval, htr, bind_ok]

/-- Branch: late guard 2 (`guard4`) refused AFTER row 32, BEFORE `public_check`. -/
theorem suffix_guard4_refused {A Ch C : Type}
    (AttemptCheckInst : prover.AttemptCheck C)
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (payload : PTOP.GuardModel.Public Ch)
    (H : Hash) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash) (hP3 : Package3SemanticInputsCanonical sem)
    (check : C)
    (scp : aspis_core.circle.SecureCirclePoint)
    (y1 : alloc.vec.Vec U8) (w : weights.Weights)
    (inactive : aspis_core.field.wide_exact.WideExact)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (c0bytes c1bytes fbytes : alloc.vec.Vec U8)
    (root : Array U8 32#usize)
    (val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (val3 : host_commitment.PrivateSalts) (val4 : multiproof.BinaryTree)
    (queries : Array U32 22#usize)
    (t t1 t2 t3 t4 t5 : transcript.Transcript Hash) (s2 s5 s9 s19 s22 : Slice U8)
    (hgamma : transcript.Transcript.scalar oracleDigest t 27#u8 s2 true = ok (gamma, t1))
    (hw_new : weights.Weights.new .S2 sem.alpha sem.z = ok (.Ok w))
    (hkappa : transcript.Transcript.scalar oracleDigest t1 28#u8 s5 false = ok (kappa, t2))
    (hmat : weights.Weights.materialize w kappa = ok (.Ok val1))
    (halpha0 : transcript.Transcript.scalar oracleDigest t2 29#u8 s9 false = ok (alpha0, t3))
    (halpha1 : transcript.Transcript.scalar oracleDigest t3 30#u8 s19 false = ok (alpha1, t4))
    (hqueries : transcript.Transcript.queries oracleDigest t4 31#u8 s22 = ok (.Ok queries, t5))
    (htrace_true : PTOP.GuardModel.traceGuard
      (issuedGuardRecord2 R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries))
    (hg4_false : ¬ PTOP.GuardModel.guard4Fixed
      (issuedGuardRecord2 R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries))
    (next : (core.result.Result (alloc.vec.Vec U8) verifier.Error) × C →
      Program Bytes State (Result A))
    (hnext : ∀ out, (eval H (next out)).1 = [])
    (hrho : ∀ (k : aspis_core.field.QM31 × transcript.Transcript Hash → Program Bytes State (Result A))
      (res : Result A), (∀ x, (eval H (k x)).2 = res) →
      (eval H (transcriptScalarKProgram t5 32#u8 (Array.to_slice (Std.Array.empty U8)) k)).2 = res) :
    (eval H (proveSemanticsSuffixProgram AttemptCheckInst .S2 backend sem check scp
      y1 w inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4
      (.Ok queries) t5 next)).1 =
      (eval H (transcriptScalarKProgram t5 32#u8 (Array.to_slice (Std.Array.empty U8))
        (fun _ => .done (ok ())))).1 ∧
    (eval H (proveSemanticsSuffixProgram AttemptCheckInst .S2 backend sem check scp
      y1 w inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4
      (.Ok queries) t5 next)).2 =
      (eval H (next (.Err verifier.Error.Rejected, check))).2 := by
  constructor
  · exact prove_semantics_suffix_queries_after_row32 AttemptCheckInst H .S2 backend sem check scp
      y1 w inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4
      queries t5 next hnext
  · have htr := B_trace_at_call_site2 R hAny hPair payload oracleDigest sem hP3 t4 t5 s22
      gamma kappa alpha0 alpha1 w queries hw_new hqueries
    rw [decide_eq_true htrace_true] at htr; simp only [↓reduceIte] at htr
    have hg4 := B_guard4_at_call_site2 R hactive_masks payload oracleDigest sem hP3
      t t1 t2 t3 t4 t5 s2 s5 s9 s19 s22 gamma kappa alpha0 alpha1 w val1 queries
      hgamma hw_new hkappa hmat halpha0 halpha1 hqueries
    rw [decide_eq_false hg4_false] at hg4
    unfold proveSemanticsSuffixProgram
    dsimp only
    apply hrho
    intro _
    simp only [result_program_eval, htr, hg4, semantic_error_active_pole,
      Bool.false_eq_true, ↓reduceIte, bind_ok]

/-- Branch: `public_check` rejected AFTER row 32 (both late guards passed). -/
theorem suffix_public_check_rejected {A Ch C : Type}
    (AttemptCheckInst : prover.AttemptCheck C)
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (payload : PTOP.GuardModel.Public Ch)
    (H : Hash) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash) (hP3 : Package3SemanticInputsCanonical sem)
    (check check1 : C)
    (scp scp1 : aspis_core.circle.SecureCirclePoint)
    (y1 : alloc.vec.Vec U8) (w : weights.Weights)
    (inactive : aspis_core.field.wide_exact.WideExact)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (c0bytes c1bytes fbytes : alloc.vec.Vec U8)
    (root a2 : Array U8 32#usize)
    (val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (val3 : host_commitment.PrivateSalts) (val4 : multiproof.BinaryTree)
    (queries : Array U32 22#usize) (qv : alloc.vec.Vec U32)
    (t t1 t2 t3 t4 t5 : transcript.Transcript Hash) (s2 s5 s9 s19 s22 : Slice U8)
    (hgamma : transcript.Transcript.scalar oracleDigest t 27#u8 s2 true = ok (gamma, t1))
    (hw_new : weights.Weights.new .S2 sem.alpha sem.z = ok (.Ok w))
    (hkappa : transcript.Transcript.scalar oracleDigest t1 28#u8 s5 false = ok (kappa, t2))
    (hmat : weights.Weights.materialize w kappa = ok (.Ok val1))
    (halpha0 : transcript.Transcript.scalar oracleDigest t2 29#u8 s9 false = ok (alpha0, t3))
    (halpha1 : transcript.Transcript.scalar oracleDigest t3 30#u8 s19 false = ok (alpha1, t4))
    (hqueries : transcript.Transcript.queries oracleDigest t4 31#u8 s22 = ok (.Ok queries, t5))
    (htrace_true : PTOP.GuardModel.traceGuard
      (issuedGuardRecord2 R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries))
    (hg4_true : PTOP.GuardModel.guard4Fixed
      (issuedGuardRecord2 R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries))
    (hz0 : Array.index_usize sem.z 0#usize = ok scp1)
    (hqv : alloc.slice.Slice.to_vec core.clone.CloneU32 (Array.to_slice queries) = ok qv)
    (hr0 : Array.index_usize sem.roots 0#usize = ok a2)
    (hrej : AttemptCheckInst.accepted check
      { alpha := sem.alpha,
        z := Array.make 2#usize [
          Array.make 2#usize [scp1.x, scp1.y],
          Array.make 2#usize [scp.x, scp.y]
        ],
        gamma, kappa, alpha0, alpha1, queries := qv } = ok (false, check1))
    (next : (core.result.Result (alloc.vec.Vec U8) verifier.Error) × C →
      Program Bytes State (Result A))
    (hnext : ∀ out, (eval H (next out)).1 = [])
    (hrho : ∀ (k : aspis_core.field.QM31 × transcript.Transcript Hash → Program Bytes State (Result A))
      (res : Result A), (∀ x, (eval H (k x)).2 = res) →
      (eval H (transcriptScalarKProgram t5 32#u8 (Array.to_slice (Std.Array.empty U8)) k)).2 = res) :
    (eval H (proveSemanticsSuffixProgram AttemptCheckInst .S2 backend sem check scp
      y1 w inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4
      (.Ok queries) t5 next)).1 =
      (eval H (transcriptScalarKProgram t5 32#u8 (Array.to_slice (Std.Array.empty U8))
        (fun _ => .done (ok ())))).1 ∧
    (eval H (proveSemanticsSuffixProgram AttemptCheckInst .S2 backend sem check scp
      y1 w inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4
      (.Ok queries) t5 next)).2 =
      (eval H (next (.Err verifier.Error.Rejected, check1))).2 := by
  constructor
  · exact prove_semantics_suffix_queries_after_row32 AttemptCheckInst H .S2 backend sem check scp
      y1 w inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4
      queries t5 next hnext
  · have htr := B_trace_at_call_site2 R hAny hPair payload oracleDigest sem hP3 t4 t5 s22
      gamma kappa alpha0 alpha1 w queries hw_new hqueries
    rw [decide_eq_true htrace_true] at htr; simp only [↓reduceIte] at htr
    have hg4 := B_guard4_at_call_site2 R hactive_masks payload oracleDigest sem hP3
      t t1 t2 t3 t4 t5 s2 s5 s9 s19 s22 gamma kappa alpha0 alpha1 w val1 queries
      hgamma hw_new hkappa hmat halpha0 halpha1 hqueries
    rw [decide_eq_true hg4_true] at hg4
    have hpc : prover.public_check AttemptCheckInst .S2
        { alpha := sem.alpha,
          z := Array.make 2#usize [
            Array.make 2#usize [scp1.x, scp1.y],
            Array.make 2#usize [scp.x, scp.y]
          ],
          gamma, kappa, alpha0, alpha1, queries := qv } a2 check =
        ok (.Err verifier.Error.Rejected, check1) := by
      rw [public_check_s2, hrej, bind_ok]; rfl
    unfold proveSemanticsSuffixProgram
    dsimp only
    apply hrho
    intro _
    simp only [result_program_eval, htr, hg4, ↓reduceIte, hz0, hqv, hr0, hpc, bind_ok]

/-- Branch: `published` AFTER row 32 (both late guards passed and `public_check` accepted). -/
theorem suffix_published {A Ch C : Type}
    (AttemptCheckInst : prover.AttemptCheck C)
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (payload : PTOP.GuardModel.Public Ch)
    (H : Hash) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash) (hP3 : Package3SemanticInputsCanonical sem)
    (check check1 : C)
    (scp scp1 : aspis_core.circle.SecureCirclePoint)
    (y1 : alloc.vec.Vec U8) (w : weights.Weights)
    (inactive : aspis_core.field.wide_exact.WideExact)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (c0bytes c1bytes fbytes : alloc.vec.Vec U8)
    (root a2 : Array U8 32#usize)
    (val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (val3 : host_commitment.PrivateSalts) (val4 : multiproof.BinaryTree)
    (queries : Array U32 22#usize) (qv : alloc.vec.Vec U32)
    (wire : alloc.vec.Vec U8)
    (t t1 t2 t3 t4 t5 : transcript.Transcript Hash) (s2 s5 s9 s19 s22 : Slice U8)
    (hgamma : transcript.Transcript.scalar oracleDigest t 27#u8 s2 true = ok (gamma, t1))
    (hw_new : weights.Weights.new .S2 sem.alpha sem.z = ok (.Ok w))
    (hkappa : transcript.Transcript.scalar oracleDigest t1 28#u8 s5 false = ok (kappa, t2))
    (hmat : weights.Weights.materialize w kappa = ok (.Ok val1))
    (halpha0 : transcript.Transcript.scalar oracleDigest t2 29#u8 s9 false = ok (alpha0, t3))
    (halpha1 : transcript.Transcript.scalar oracleDigest t3 30#u8 s19 false = ok (alpha1, t4))
    (hqueries : transcript.Transcript.queries oracleDigest t4 31#u8 s22 = ok (.Ok queries, t5))
    (htrace_true : PTOP.GuardModel.traceGuard
      (issuedGuardRecord2 R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries))
    (hg4_true : PTOP.GuardModel.guard4Fixed
      (issuedGuardRecord2 R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries))
    (hz0 : Array.index_usize sem.z 0#usize = ok scp1)
    (hqv : alloc.slice.Slice.to_vec core.clone.CloneU32 (Array.to_slice queries) = ok qv)
    (hr0 : Array.index_usize sem.roots 0#usize = ok a2)
    (hacc : AttemptCheckInst.accepted check
      { alpha := sem.alpha,
        z := Array.make 2#usize [
          Array.make 2#usize [scp1.x, scp1.y],
          Array.make 2#usize [scp.x, scp.y]
        ],
        gamma, kappa, alpha0, alpha1, queries := qv } = ok (true, check1))
    (hpub : prover.publish_compact
      { variant := .S2, semantic := alloc.vec.Vec.deref sem.bytes,
        y1 := alloc.vec.Vec.deref y1, inactive,
        c0bytes := alloc.vec.Vec.deref c0bytes, root,
        c1bytes := alloc.vec.Vec.deref c1bytes,
        fbytes := alloc.vec.Vec.deref fbytes, queries,
        c1 := backend.c1, c2 := backend.c2,
        folded_word := alloc.vec.Vec.deref val2,
        folded_salts := val3, tree := val4 } = ok (.Ok wire))
    (next : (core.result.Result (alloc.vec.Vec U8) verifier.Error) × C →
      Program Bytes State (Result A))
    (hnext : ∀ out, (eval H (next out)).1 = [])
    (hrho : ∀ (k : aspis_core.field.QM31 × transcript.Transcript Hash → Program Bytes State (Result A))
      (res : Result A), (∀ x, (eval H (k x)).2 = res) →
      (eval H (transcriptScalarKProgram t5 32#u8 (Array.to_slice (Std.Array.empty U8)) k)).2 = res) :
    (eval H (proveSemanticsSuffixProgram AttemptCheckInst .S2 backend sem check scp
      y1 w inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4
      (.Ok queries) t5 next)).1 =
      (eval H (transcriptScalarKProgram t5 32#u8 (Array.to_slice (Std.Array.empty U8))
        (fun _ => .done (ok ())))).1 ∧
    (eval H (proveSemanticsSuffixProgram AttemptCheckInst .S2 backend sem check scp
      y1 w inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4
      (.Ok queries) t5 next)).2 =
      (eval H (next (.Ok wire, check1))).2 := by
  constructor
  · exact prove_semantics_suffix_queries_after_row32 AttemptCheckInst H .S2 backend sem check scp
      y1 w inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4
      queries t5 next hnext
  · have htr := B_trace_at_call_site2 R hAny hPair payload oracleDigest sem hP3 t4 t5 s22
      gamma kappa alpha0 alpha1 w queries hw_new hqueries
    rw [decide_eq_true htrace_true] at htr; simp only [↓reduceIte] at htr
    have hg4 := B_guard4_at_call_site2 R hactive_masks payload oracleDigest sem hP3
      t t1 t2 t3 t4 t5 s2 s5 s9 s19 s22 gamma kappa alpha0 alpha1 w val1 queries
      hgamma hw_new hkappa hmat halpha0 halpha1 hqueries
    rw [decide_eq_true hg4_true] at hg4
    have hpc : prover.public_check AttemptCheckInst .S2
        { alpha := sem.alpha,
          z := Array.make 2#usize [
            Array.make 2#usize [scp1.x, scp1.y],
            Array.make 2#usize [scp.x, scp.y]
          ],
          gamma, kappa, alpha0, alpha1, queries := qv } a2 check =
        ok (.Ok (), check1) := by
      rw [public_check_s2, hacc, bind_ok]; rfl
    unfold proveSemanticsSuffixProgram
    dsimp only
    apply hrho
    intro _
    simp only [result_program_eval, htr, hg4, ↓reduceIte, hz0, hqv, hr0, hpc, hpub, bind_ok]

#print axioms suffix_query_exhausted
#print axioms suffix_trace_guard_refused
#print axioms suffix_guard4_refused
#print axioms suffix_public_check_rejected
#print axioms suffix_published

end PTOP.R2L.Glue
end
