import R2LGluePrelude
import R2LStages7Folded
import R2LFactsStages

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
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Exits PTOP.R2L.Stages

/-! ## Stages 5–7 inter-stage reductions, exits, and real-call-site AUDIT19 sumcheck contracts

Per AUDIT19 (3 December 2026), two of the five sumcheck contracts are NOT yet discharged
(`ComposeSpec` and `FoldedSumcheckHonest`; job `gm-sumcon` is proving them on
`wip/privacy/pv-pin3`). Stage 7 carries these ONLY at the real `build_with_helper_mode`
closure call site (`realComposeInst`, actual capture `(pub, c, eta, dc)`, canonical `columns`,
actual `transcript` and `output`), with the honest trace explicitly split into:
- `allPass`: every round's check passes → `ok (.Ok (pointF, runningF), transcriptF, outputF)`;
- `roundFail`: round `r < 10`'s check fails → `ok (.Err e, transcriptR, outputR)` with reads
  up to round `r`, routing the attempt to `compiled_attempt_stage5_to_7_err_exit`. -/

/-- Exact `Commitments` instance for `prover.Backend Hash` at the `build_with_material` call site. -/
abbrev realBackendCommitments : host_semantic.Commitments (prover.Backend Hash) :=
  prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest

/-- Exact `FnOnce` closure type passed by `build_with_material` to `build_with_helper_mode`. -/
abbrev RealHelperFnOnceType :=
  host_semantic.build_with_material.closure_1 Hash (prover.Backend Hash)

/-- Exact `FnOnce` instance at the `build_with_material` call site. -/
def realHelperFnOnceInst :
    core.ops.function.FnOnce RealHelperFnOnceType
      (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error) :=
  host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
    oracleDigest realBackendCommitments

/-- Exact `closure_3` type at the `build_with_helper_mode` sumcheck call site. -/
abbrev RealComposeClosureType :=
  host_semantic.build_with_helper_mode.closure_3 Hash RealHelperFnOnceType (prover.Backend Hash)

/-- Exact `FnMut` instance at the `build_with_helper_mode` sumcheck call site. -/
def realComposeInst :
    core.ops.function.FnMut RealComposeClosureType
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error) :=
  host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error
    oracleDigest realHelperFnOnceInst realBackendCommitments

/-- Split honest-trace contract at the real `build_with_helper_mode` call site:
- `allPass`: every round's check passes (`FoldedSumcheckHonest`).
  Concrete satisfying case: any valid `.S2` payment and oracle `H` whose 10 sumcheck challenges
  pass the round check.
- `roundFail`: round `r < 10`'s check fails and `prove_sumcheck_folded` returns `ok (.Err e, ...)`.
  Concrete satisfying case: any `.S2` payment and oracle `H` where round `r` fails the check. -/
inductive Stage7FoldedTraceSplit
    (sp : I3.DigestPublic)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (transcript : r1_wire.SemanticTranscript Hash)
    (output : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31)
    (compose : RealComposeClosureType) : Prop where
  | allPass
      (hHonest : Pin3Fold.FoldedSumcheckHonest oracleDigest
        (Pin3Redo.hostRoundPoly sp columns c eta coefficients)
        10 0#u32 transcript output (Array.repeat 10#usize aspis_core.field.QM31.ZERO) (fun _ => 0)) :
      Stage7FoldedTraceSplit sp columns c eta coefficients transcript output initial_claim compose
  | roundFail
      (r : Nat) (hr : r < 10)
      (e : r1_wire.Error)
      (transcriptR : r1_wire.SemanticTranscript Hash)
      (outputR : alloc.vec.Vec U8)
      (hErr : host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst
        transcript output initial_claim columns compose = ok (.Err e, transcriptR, outputR)) :
      Stage7FoldedTraceSplit sp columns c eta coefficients transcript output initial_claim compose

/-- Real-call-site NAMED contract hypotheses for Stage 7's folded sumcheck (AUDIT19 / `gm-sumcon`):
the three other contracts (`poly_ops_spec`, `point_claims_spec`, `round_poly_spec`) are discharged
by `Pin3Redo`. `composeSpec` is specialized to `realComposeInst` (never quantified over arbitrary
`F` or `inst`), and `foldedTrace` splits all-pass vs round-`r` failure.
Concrete satisfying case: the real `.S2` call site `(pub, c, eta, dc)` once `gm-sumcon` discharges
totality. -/
structure Stage7SumcheckContracts
    (sp : I3.DigestPublic)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (transcript : r1_wire.SemanticTranscript Hash)
    (output : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31)
    (compose : RealComposeClosureType) : Prop where
  composeSpec : Pin3Fold.ComposeSpec realComposeInst (Pin3Redo.hostEvalCompose sp c eta coefficients)
  foldedTrace : Stage7FoldedTraceSplit sp columns c eta coefficients
    transcript output initial_claim compose

/-- Split completeness of `host_sumcheck.prove_sumcheck_folded` at the real `build_with_helper_mode`
call site: either all 10 rounds pass (returning canonical `(pointF, runningF)`) or round `r < 10`
fails with semantic error `e`. -/
theorem prove_sumcheck_folded_of_named_contracts
    (platform : I1.PlatformWord64)
    (sp : I3.DigestPublic)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : Pin3Fold.ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, Pin3Fold.CanonQM31 x)
    (transcript : r1_wire.SemanticTranscript Hash)
    (output : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31)
    (cclaim : Pin3Fold.CanonQM31 initial_claim)
    (compose : RealComposeClosureType)
    (eclaim : Pin3Fold.absQM31 initial_claim =
      (Pin3Redo.hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval 0 +
      (Pin3Redo.hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval 1)
    (hcontracts : Stage7SumcheckContracts sp columns c eta coefficients
      transcript output initial_claim compose) :
    (∃ pointF runningF transcriptF outputF,
      host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst transcript output
        initial_claim columns compose = ok (.Ok (pointF, runningF), transcriptF, outputF) ∧
      (∀ q ∈ pointF.val, Pin3Fold.CanonQM31 q) ∧
      Pin3Fold.CanonQM31 runningF) ∨
    (∃ r, r < 10 ∧ ∃ e transcriptR outputR,
      host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst transcript output
        initial_claim columns compose = ok (.Err e, transcriptR, outputR)) := by
  cases hcontracts.foldedTrace with
  | allPass hHonest =>
    obtain ⟨pointF, runningF, transcriptF, outputF, hres, cpts, crun, _⟩ :=
      Pin3Fold.prove_sumcheck_folded_complete oracleDigest realComposeInst
        (Pin3Redo.hostEvalCompose sp c eta coefficients)
        hcontracts.composeSpec
        (Pin3Redo.poly_ops_spec platform)
        columns hcols ccols
        (Pin3Redo.point_claims_spec platform columns hcols ccols)
        (Pin3Redo.hostRoundPoly sp columns c eta coefficients)
        (Pin3Redo.round_poly_spec sp columns c eta coefficients)
        transcript output initial_claim cclaim compose eclaim
        hHonest
    exact Or.inl ⟨pointF, runningF, transcriptF, outputF, hres, cpts, crun⟩
  | roundFail r hr e transcriptR outputR hErr =>
    exact Or.inr ⟨r, hr, e, transcriptR, outputR, hErr⟩

/-- Stages 1–7 → Stage 8 reduction:
when Stages 1–4 succeed (`w`), `buildWithMaterialProgram` returns `(.Ok built, backend1)` after
reads `r57`, and the `h1_total_balanced` check passes, `compiledSingleAttemptProgram` reduces
EXACTLY to `proveFromSemanticsProgram` with reads
`reads H [pf, bf] ++ w.r2 ++ w.r3 ++ w.r4_c1 ++ w.r4_c2 ++ r57 ++ (eval H stage8).1`. -/
theorem compiled_attempt_stage1_to_7_ok_reduce {A S C : Type}
    (storeInst : StateOnlyMaskNonceStore S)
    (checkInst : prover.AttemptCheck C)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (H : Hash) (attempt : StateOnlyAttemptSecrets) (nonce : State)
    (store : S) (check : C)
    (w : Stage1To4SuccessWitness storeInst payment compiled H attempt nonce store)
    (built : host_semantic.BuiltSemantics Hash) (backend1 : prover.Backend Hash)
    (r57 : List (Bytes × State))
    (hbuild :
      let backend0 : prover.Backend Hash :=
        { hash := H, variant := .S2, domain := w.domain, messages := w.messages0,
          c1 := none, c2 := none, c1_salts := some w.c1_salts, c2_salts := some w.c2_salts }
      ∀ (k : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
            prover.Backend Hash → Program Bytes State (Result A)),
        (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
          w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2 k)).1 =
          r57 ++ (eval H (k (.Ok built, backend1))).1 ∧
        (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
          w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2 k)).2 =
          (eval H (k (.Ok built, backend1))).2)
    (v1 : alloc.vec.Vec aspis_core.field.QM31)
    (o : Option aspis_core.field.QM31)
    (hv1 : Array.index_usize built.columns 26#usize = ok v1)
    (ho : aspis_statement.state_only_semantic.state_only_copy_helper_sum
      (alloc.vec.Vec.deref v1) = ok o)
    (hbal : prover.is_some_zero o = ok true)
    (next : (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
      S × C → Program Bytes State (Result A)) :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let pf := ExtraFrame.statement pub.pubBytes
    let digest := answer H pf
    let bf := ExtraFrame.precommit pub.pubBytes 2 digest nonce
    let ctx := timedSourceContext (sourceState digest) (sourceState nonce)
    let stage8 := proveFromSemanticsProgram checkInst H .S2 backend1 built
      (w.reserved, ctx) check fun p16 =>
        match p16.1 with
        | .Err e => next (.Err e, w.store1, p16.2)
        | .Ok val9 =>
          next (.Ok (val9,
            { c1_columns_inactive_balanced := 16#usize,
              mask_only_columns_inactive_balanced := 10#usize,
              d_inactive_balanced := true,
              g_inactive_balanced := true,
              h1_padding_inactive_balanced := true,
              h1_total_balanced := true }), w.store1, p16.2)
    (eval H (compiledSingleAttemptProgram storeInst checkInst payment compiled H
      attempt nonce store check next)).1 =
      reads H [pf, bf] ++ w.r2 ++ w.r3 ++ w.r4_c1 ++ w.r4_c2 ++ r57 ++ (eval H stage8).1 ∧
    (eval H (compiledSingleAttemptProgram storeInst checkInst payment compiled H
      attempt nonce store check next)).2 =
      (eval H stage8).2 := by
  have h14 := compiled_attempt_stage1_to_4_reduce storeInst checkInst payment compiled H
    attempt nonce store check w next
  dsimp only at h14 hbuild ⊢
  rw [h14.1, h14.2]
  rw [(hbuild _).1, (hbuild _).2]
  have hme : core.result.Result.map_err P.Insts.CoreOpsFunctionFnOnceTupleErrorError
      (.Ok built : core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error)
      prover.semantic_error = ok (.Ok built) := rfl
  rw [hme, result_program_ok]
  dsimp only
  rw [hv1, result_program_ok, ho, result_program_ok, hbal, result_program_ok]
  simp only [↓reduceIte, List.append_assoc]
  exact ⟨rfl, rfl⟩

/-- Stages 5–7 semantic error exit (covers helper pole, padding/sum, early guard `ActivePole`
after row 24, and `EqualCirclePoints` after row 26):
when `buildWithMaterialProgram` returns `(.Err e, backend1)` after reads `r57` and
`prover.semantic_error e = ok e'`, `compiledSingleAttemptProgram` stops immediately with
reads `reads H [pf, bf] ++ w.r2 ++ w.r3 ++ w.r4_c1 ++ w.r4_c2 ++ r57` and result
`next (.Err e', w.store1, check)`. -/
theorem compiled_attempt_stage5_to_7_err_exit {A S C : Type}
    (storeInst : StateOnlyMaskNonceStore S)
    (checkInst : prover.AttemptCheck C)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (H : Hash) (attempt : StateOnlyAttemptSecrets) (nonce : State)
    (store : S) (check : C)
    (w : Stage1To4SuccessWitness storeInst payment compiled H attempt nonce store)
    (e : r1_wire.Error) (e' : verifier.Error) (backend1 : prover.Backend Hash)
    (r57 : List (Bytes × State))
    (hbuild :
      let backend0 : prover.Backend Hash :=
        { hash := H, variant := .S2, domain := w.domain, messages := w.messages0,
          c1 := none, c2 := none, c1_salts := some w.c1_salts, c2_salts := some w.c2_salts }
      ∀ (k : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
            prover.Backend Hash → Program Bytes State (Result A)),
        (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
          w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2 k)).1 =
          r57 ++ (eval H (k (.Err e, backend1))).1 ∧
        (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
          w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2 k)).2 =
          (eval H (k (.Err e, backend1))).2)
    (hsem : prover.semantic_error e = ok e')
    (next : (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
      S × C → Program Bytes State (Result A)) :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let pf := ExtraFrame.statement pub.pubBytes
    let digest := answer H pf
    let bf := ExtraFrame.precommit pub.pubBytes 2 digest nonce
    (eval H (compiledSingleAttemptProgram storeInst checkInst payment compiled H
      attempt nonce store check next)).1 =
      reads H [pf, bf] ++ w.r2 ++ w.r3 ++ w.r4_c1 ++ w.r4_c2 ++ r57 ++
        (eval H (next (.Err e', w.store1, check))).1 ∧
    (eval H (compiledSingleAttemptProgram storeInst checkInst payment compiled H
      attempt nonce store check next)).2 =
      (eval H (next (.Err e', w.store1, check))).2 := by
  have h14 := compiled_attempt_stage1_to_4_reduce storeInst checkInst payment compiled H
    attempt nonce store check w next
  dsimp only at h14 hbuild ⊢
  rw [h14.1, h14.2]
  rw [(hbuild _).1, (hbuild _).2]
  have hme : core.result.Result.map_err P.Insts.CoreOpsFunctionFnOnceTupleErrorError
      (.Err e : core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error)
      prover.semantic_error = ok (.Err e') := by
    unfold core.result.Result.map_err
    dsimp only
    rw [show P.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once prover.semantic_error e =
      ok e' from hsem]
    simp
  rw [hme, result_program_ok]
  simp only [List.append_assoc, and_self]

/-- Corollary: Stage 7 round-9 early-guard refusal (`r1_wire.Error.ActivePole` → `verifier.Error.Rejected`). -/
theorem compiled_attempt_early_guard_rejected {A S C : Type}
    (storeInst : StateOnlyMaskNonceStore S)
    (checkInst : prover.AttemptCheck C)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (H : Hash) (attempt : StateOnlyAttemptSecrets) (nonce : State)
    (store : S) (check : C)
    (w : Stage1To4SuccessWitness storeInst payment compiled H attempt nonce store)
    (backend1 : prover.Backend Hash) (r57 : List (Bytes × State))
    (hbuild :
      let backend0 : prover.Backend Hash :=
        { hash := H, variant := .S2, domain := w.domain, messages := w.messages0,
          c1 := none, c2 := none, c1_salts := some w.c1_salts, c2_salts := some w.c2_salts }
      ∀ (k : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
            prover.Backend Hash → Program Bytes State (Result A)),
        (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
          w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2 k)).1 =
          r57 ++ (eval H (k (.Err r1_wire.Error.ActivePole, backend1))).1 ∧
        (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
          w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2 k)).2 =
          (eval H (k (.Err r1_wire.Error.ActivePole, backend1))).2)
    (next : (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
      S × C → Program Bytes State (Result A)) :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let pf := ExtraFrame.statement pub.pubBytes
    let digest := answer H pf
    let bf := ExtraFrame.precommit pub.pubBytes 2 digest nonce
    (eval H (compiledSingleAttemptProgram storeInst checkInst payment compiled H
      attempt nonce store check next)).1 =
      reads H [pf, bf] ++ w.r2 ++ w.r3 ++ w.r4_c1 ++ w.r4_c2 ++ r57 ++
        (eval H (next (.Err verifier.Error.Rejected, w.store1, check))).1 ∧
    (eval H (compiledSingleAttemptProgram storeInst checkInst payment compiled H
      attempt nonce store check next)).2 =
      (eval H (next (.Err verifier.Error.Rejected, w.store1, check))).2 :=
  compiled_attempt_stage5_to_7_err_exit storeInst checkInst payment compiled H attempt nonce store
    check w r1_wire.Error.ActivePole verifier.Error.Rejected backend1 r57 hbuild
    semantic_error_active_pole next

/-- Corollary: Stage 7 tail equal-circle-points refusal (`r1_wire.Error.EqualCirclePoints` → `verifier.Error.Rejected`). -/
theorem compiled_attempt_equal_circle_points_rejected {A S C : Type}
    (storeInst : StateOnlyMaskNonceStore S)
    (checkInst : prover.AttemptCheck C)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (H : Hash) (attempt : StateOnlyAttemptSecrets) (nonce : State)
    (store : S) (check : C)
    (w : Stage1To4SuccessWitness storeInst payment compiled H attempt nonce store)
    (backend1 : prover.Backend Hash) (r57 : List (Bytes × State))
    (hbuild :
      let backend0 : prover.Backend Hash :=
        { hash := H, variant := .S2, domain := w.domain, messages := w.messages0,
          c1 := none, c2 := none, c1_salts := some w.c1_salts, c2_salts := some w.c2_salts }
      ∀ (k : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
            prover.Backend Hash → Program Bytes State (Result A)),
        (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
          w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2 k)).1 =
          r57 ++ (eval H (k (.Err r1_wire.Error.EqualCirclePoints, backend1))).1 ∧
        (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
          w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2 k)).2 =
          (eval H (k (.Err r1_wire.Error.EqualCirclePoints, backend1))).2)
    (next : (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
      S × C → Program Bytes State (Result A)) :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let pf := ExtraFrame.statement pub.pubBytes
    let digest := answer H pf
    let bf := ExtraFrame.precommit pub.pubBytes 2 digest nonce
    (eval H (compiledSingleAttemptProgram storeInst checkInst payment compiled H
      attempt nonce store check next)).1 =
      reads H [pf, bf] ++ w.r2 ++ w.r3 ++ w.r4_c1 ++ w.r4_c2 ++ r57 ++
        (eval H (next (.Err verifier.Error.Rejected, w.store1, check))).1 ∧
    (eval H (compiledSingleAttemptProgram storeInst checkInst payment compiled H
      attempt nonce store check next)).2 =
      (eval H (next (.Err verifier.Error.Rejected, w.store1, check))).2 :=
  compiled_attempt_stage5_to_7_err_exit storeInst checkInst payment compiled H attempt nonce store
    check w r1_wire.Error.EqualCirclePoints verifier.Error.Rejected backend1 r57 hbuild
    semantic_error_equal_circle_points next

#print axioms prove_sumcheck_folded_of_named_contracts
#print axioms compiled_attempt_stage1_to_7_ok_reduce
#print axioms compiled_attempt_stage5_to_7_err_exit
#print axioms compiled_attempt_early_guard_rejected
#print axioms compiled_attempt_equal_circle_points_rejected

end PTOP.R2L.Glue
end
