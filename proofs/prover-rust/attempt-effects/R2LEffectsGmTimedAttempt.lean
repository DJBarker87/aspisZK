import R2LEffectsGmBuildSemantic
import R2LEffectsGmProveSemantics
import R2LEffectsGmReserveMaterial
import R2LEffectsGmSourceD
import R2LEffectsGmPrivateSalts
import R2LEffectsGmEntropyCursor
import R2LEffectsPreludeModel

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.AspisPrivacyCertificate50P PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 600000

/-! ### `derive_pool_v1_pair_forest_zero_factor_d_with_digest` -/

def zeroFactorDWithDigestProgram {A : Type} (oracle : Hash)
    (self : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext)
    (next : core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  resultProgram
    aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1
    fun r =>
  resultProgram
    (core.result.Result.map_err
      (ReservedStateOnlyAttemptSecrets.derive_pool_v1_pair_forest_zero_factor_d_with_digest.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError
        oracleDigest) r ()) fun r1 =>
  match r1 with
  | .Err e => next (.Err e)
  | .Ok val =>
    zeroFactorDProgram oracle self context
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 val next

theorem zero_factor_d_with_digest_source_program {A : Type} (platform : I1.PlatformWord64)
    (oracle : Hash) (self : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext)
    (next : core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (ReservedStateOnlyAttemptSecrets.derive_pool_v1_pair_forest_zero_factor_d_with_digest
        oracleDigest self oracle context)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (zeroFactorDWithDigestProgram oracle self context next)).2 := by
  unfold ReservedStateOnlyAttemptSecrets.derive_pool_v1_pair_forest_zero_factor_d_with_digest
    zeroFactorDWithDigestProgram
  apply bind_result_program; intro r
  apply bind_result_program; intro r1
  refine (Std.bind_assoc _ _ _).trans ?_
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact zero_factor_d_source_program platform oracle self context
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 val next

/-! ### `prover.prove_masked_with_attempt` -/

/-- Complete `Program` for `prover.prove_masked_with_attempt`, preserving every oracle call in
order (with repeats kept):
1. `reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest` (`maskSeed`, field-mask
   expander frames, `attemptBinding`, `sourceSeed`),
2. `derive_pool_v1_pair_forest_zero_factor_d_with_digest` (`attemptBinding` repeated, `dSeed`,
   zero-factor expander frames),
3. `prover.derive_private_salts` for `C1_TAG` (`attemptBinding` + `leafSalt` repeated per leaf),
4. `prover.derive_private_salts` for `C2_TAG` (`attemptBinding` + `leafSalt` repeated per leaf),
5. `host_semantic.build_with_material` (`Backend.c1`, `SemanticTranscript.new`, `semantic_scalar`
   rows 0..1, `Backend.c2`, `semantic_scalar` rows 2..14, opaque `proveSumcheckProgram`,
   `challenge_reference_circle_point` rows 25..26),
6. `prover.prove_from_semantics` (`Transcript.new`, `Transcript.scalar` rows 27..29,
   `derive_private_salts` tag 114, `folded_leaves` tag 114, `BinaryTree.new`, `Transcript.scalar`
   row 30, `Transcript.queries` row 31). -/
def proveMaskedWithAttemptProgram {A C T2 : Type}
    (AttemptCheckInst : prover.AttemptCheck C)
    (storeInst : StateOnlyMaskNonceStore T2)
    («public» : r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant) (oracle : Hash)
    (context : StateOnlyHidingContext) (binding : Array U8 32#usize)
    (attempt : StateOnlyAttemptSecrets) (nonce_store : T2) (check : C)
    (next : (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
      T2 × C → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  reserveAndBuildMaterialProgram storeInst oracle attempt binding context nonce_store fun p0 =>
  resultProgram
    (core.result.Result.map_err
      P.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError p0.1 prover.mask_error)
    fun r1 =>
  match r1 with
  | .Err e => next (.Err e, p0.2, check)
  | .Ok val =>
    let (reserved, material) := val
    resultProgram
      (aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone
        compiled.semantic_c1) fun noised_c1 =>
    resultProgram
      (apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material) fun p2 =>
    resultProgram
      (core.result.Result.map_err
        (prover.prove_masked_with_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
          oracleDigest AttemptCheckInst storeInst) p2.1 ()) fun r3 =>
    match r3 with
    | .Err e => next (.Err e, p0.2, check)
    | .Ok val1 =>
      resultProgram
        aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1
        fun r4 =>
      resultProgram
        (core.result.Result.map_err
          (prover.prove_masked_with_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1Error
            oracleDigest AttemptCheckInst storeInst) r4 ()) fun r5 =>
      match r5 with
      | .Err e => next (.Err e, p0.2, check)
      | .Ok val2 =>
        zeroFactorDWithDigestProgram oracle reserved context fun r6 =>
        resultProgram
          (core.result.Result.map_err
            P.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError r6 prover.mask_error)
          fun r7 =>
        match r7 with
        | .Err e => next (.Err e, p0.2, check)
        | .Ok val3 =>
          if alloc.vec.Vec.len val3 != 1024#usize then
            next (.Err verifier.Error.Semantic, p0.2, check)
          else
            resultProgram
              (core.array.from_fn 1024#usize
                (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                  oracleDigest AttemptCheckInst storeInst) val3) fun val4 =>
            if alloc.vec.Vec.len val1.g != 1024#usize then
              next (.Err verifier.Error.Semantic, p0.2, check)
            else if alloc.vec.Vec.len val1.h1_padding != 1024#usize then
              next (.Err verifier.Error.Semantic, p0.2, check)
            else
              resultProgram
                (core.array.from_fn 1024#usize
                  (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                    oracleDigest AttemptCheckInst storeInst) val1.g) fun g =>
              resultProgram
                (core.array.from_fn 1024#usize
                  (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                    oracleDigest AttemptCheckInst storeInst) val1.h1_padding) fun h1_padding =>
              resultProgram
                (prover.count_inactive_balanced (Array.to_slice p2.2.c1) val2)
                fun c1_columns_inactive_balanced =>
              resultProgram
                (prover.count_inactive_balanced (Array.to_slice val1.mask_only_c1) val2)
                fun mask_only_columns_inactive_balanced =>
              resultProgram (prover.inactive_sum_k (Array.to_slice val4) val2) fun q =>
              resultProgram
                (aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq q aspis_core.field.QM31.ZERO)
                fun b =>
              resultProgram (prover.inactive_sum_k (Array.to_slice g) val2) fun q1 =>
              resultProgram
                (aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq q1 aspis_core.field.QM31.ZERO)
                fun b1 =>
              resultProgram (prover.inactive_sum_k (Array.to_slice h1_padding) val2) fun q2 =>
              resultProgram
                (aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq q2 aspis_core.field.QM31.ZERO)
                fun b2 =>
              if c1_columns_inactive_balanced != 16#usize then
                next (.Err verifier.Error.Semantic, p0.2, check)
              else if mask_only_columns_inactive_balanced != 10#usize then
                next (.Err verifier.Error.Semantic, p0.2, check)
              else if b then
                if b1 then
                  if b2 then
                    derivePrivateSaltsProgram reserved context aspis_core.r0.merkle.C1_TAG
                      fun r10 =>
                    match r10 with
                    | .Err e => next (.Err e, p0.2, check)
                    | .Ok val5 =>
                      derivePrivateSaltsProgram reserved context aspis_core.r0.merkle.C2_TAG
                        fun r11 =>
                      match r11 with
                      | .Err e => next (.Err e, p0.2, check)
                      | .Ok val6 =>
                        resultProgram host_commitment.EncodingDomain.new fun r12 =>
                        resultProgram
                          (core.result.Result.map_err
                            (prover.prove_masked_with_attempt.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorError
                              oracleDigest AttemptCheckInst storeInst) r12 ()) fun r13 =>
                        match r13 with
                        | .Err e => next (.Err e, p0.2, check)
                        | .Ok val7 =>
                          resultProgram
                            (alloc.vec.from_elem
                              (core.clone.CloneArray 1024#usize
                                aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone)
                              (Array.repeat 1024#usize
                                aspis_core.field.wide_exact.WideExact.ZERO) 29#usize) fun v =>
                          buildWithMaterialProgram «public» compiled p2.2 val1.mask_only_c1 val4 g
                            h1_padding
                            {
                              hash := oracle,
                              variant,
                              domain := val7,
                              messages := v,
                              c1 := none,
                              c2 := none,
                              c1_salts := some val5,
                              c2_salts := some val6
                            } oracle variant fun p14 =>
                          resultProgram
                            (core.result.Result.map_err
                              P.Insts.CoreOpsFunctionFnOnceTupleErrorError p14.1
                              prover.semantic_error) fun r15 =>
                          match r15 with
                          | .Err e => next (.Err e, p0.2, check)
                          | .Ok val8 =>
                            resultProgram (Array.index_usize val8.columns 26#usize) fun v1 =>
                            resultProgram
                              (aspis_statement.state_only_semantic.state_only_copy_helper_sum
                                (alloc.vec.Vec.deref v1)) fun o =>
                            resultProgram (prover.is_some_zero o) fun h1_total_balanced =>
                            if h1_total_balanced then
                              proveFromSemanticsProgram AttemptCheckInst oracle variant p14.2 val8
                                (reserved, context) check fun p16 =>
                              match p16.1 with
                              | .Err e => next (.Err e, p0.2, p16.2)
                              | .Ok val9 =>
                                next (.Ok (val9,
                                  {
                                    c1_columns_inactive_balanced,
                                    mask_only_columns_inactive_balanced,
                                    d_inactive_balanced := b,
                                    g_inactive_balanced := b1,
                                    h1_padding_inactive_balanced := b2,
                                    h1_total_balanced
                                  }), p0.2, p16.2)
                            else
                              next (.Err verifier.Error.Semantic, p0.2, check)
                  else
                    next (.Err verifier.Error.Semantic, p0.2, check)
                else
                  next (.Err verifier.Error.Semantic, p0.2, check)
              else
                next (.Err verifier.Error.Semantic, p0.2, check)

theorem prove_masked_with_attempt_source_program {A C T2 : Type}
    (platform : I1.PlatformWord64)
    (AttemptCheckInst : prover.AttemptCheck C)
    (storeInst : StateOnlyMaskNonceStore T2)
    («public» : r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant) (oracle : Hash)
    (context : StateOnlyHidingContext) (binding : Array U8 32#usize)
    (attempt : StateOnlyAttemptSecrets) (nonce_store : T2) (check : C)
    (next : (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
      T2 × C → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (prover.prove_masked_with_attempt oracleDigest AttemptCheckInst storeInst «public» compiled
        variant oracle context binding attempt nonce_store check)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (proveMaskedWithAttemptProgram AttemptCheckInst storeInst «public» compiled
        variant oracle context binding attempt nonce_store check next)).2 := by
  unfold prover.prove_masked_with_attempt proveMaskedWithAttemptProgram
  rw [Std.bind_assoc, ← reserve_and_build_material_source_program platform storeInst oracle attempt
    binding context nonce_store]
  apply effect_bind_congr; rintro ⟨r, nonce_store1⟩
  apply bind_result_program; intro r1
  refine (Std.bind_assoc _ _ _).trans ?_
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rcases val with ⟨reserved, material⟩
    apply bind_result_program; intro noised_c1
    apply bind_result_program; rintro ⟨r2, noised_c11⟩
    apply bind_result_program; intro r3
    refine (Std.bind_assoc _ _ _).trans ?_
    cases r3 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok val1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply bind_result_program; intro r4
      apply bind_result_program; intro r5
      refine (Std.bind_assoc _ _ _).trans ?_
      cases r5 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok val2 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        rw [Std.bind_assoc, ← zero_factor_d_with_digest_source_program platform oracle reserved
          context]
        apply effect_bind_congr; intro r6
        apply bind_result_program; intro r7
        refine (Std.bind_assoc _ _ _).trans ?_
        cases r7 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
            bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        | Ok val3 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          cases hd : (alloc.vec.Vec.len val3 != 1024#usize) with
          | true => simp only [ite_true, bind_ok]
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            apply bind_result_program; intro val4
            cases hg : (alloc.vec.Vec.len val1.g != 1024#usize) with
            | true => simp only [ite_true, bind_ok]
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              cases hh : (alloc.vec.Vec.len val1.h1_padding != 1024#usize) with
              | true => simp only [ite_true, bind_ok]
              | false =>
                simp only [Bool.false_eq_true, ite_false]
                apply bind_result_program; intro g
                apply bind_result_program; intro h1_padding
                simp only [lift, bind_ok]
                apply bind_result_program; intro c1_columns_inactive_balanced
                apply bind_result_program; intro mask_only_columns_inactive_balanced
                apply bind_result_program; intro q
                apply bind_result_program; intro b
                apply bind_result_program; intro q1
                apply bind_result_program; intro b1
                apply bind_result_program; intro q2
                apply bind_result_program; intro b2
                cases hc1 : (c1_columns_inactive_balanced != 16#usize) with
                | true => simp only [ite_true, bind_ok]
                | false =>
                  simp only [Bool.false_eq_true, ite_false]
                  cases hmo : (mask_only_columns_inactive_balanced != 10#usize) with
                  | true => simp only [ite_true, bind_ok]
                  | false =>
                    simp only [Bool.false_eq_true, ite_false]
                    cases b with
                    | false => simp only [Bool.false_eq_true, ite_false, bind_ok]
                    | true =>
                      simp only [ite_true]
                      cases b1 with
                      | false => simp only [Bool.false_eq_true, ite_false, bind_ok]
                      | true =>
                        simp only [ite_true]
                        cases b2 with
                        | false => simp only [Bool.false_eq_true, ite_false, bind_ok]
                        | true =>
                          simp only [ite_true]
                          rw [Std.bind_assoc, ← derive_private_salts_source_program oracle reserved
                            context aspis_core.r0.merkle.C1_TAG]
                          apply effect_bind_congr; intro r10
                          refine (Std.bind_assoc _ _ _).trans ?_
                          cases r10 with
                          | Err e =>
                            simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc,
                              bind_tc_eq, bind_ok,
                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                              core.convert.FromSame.from]
                          | Ok val5 =>
                            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                            rw [Std.bind_assoc, ← derive_private_salts_source_program oracle
                              reserved context aspis_core.r0.merkle.C2_TAG]
                            apply effect_bind_congr; intro r11
                            refine (Std.bind_assoc _ _ _).trans ?_
                            cases r11 with
                            | Err e =>
                              simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc,
                                bind_tc_eq, bind_ok,
                                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                core.convert.FromSame.from]
                            | Ok val6 =>
                              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                              apply bind_result_program; intro r12
                              apply bind_result_program; intro r13
                              refine (Std.bind_assoc _ _ _).trans ?_
                              cases r13 with
                              | Err e =>
                                simp only [core.result.Result.Insts.CoreOpsTry.branch,
                                  Std.bind_assoc, bind_tc_eq, bind_ok,
                                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                  core.convert.FromSame.from]
                              | Ok val7 =>
                                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                                apply bind_result_program; intro v
                                rw [Std.bind_assoc, ← build_with_material_source_program platform
                                  oracle «public» compiled noised_c11 val1.mask_only_c1 val4 g
                                  h1_padding
                                  {
                                    hash := oracle,
                                    variant,
                                    domain := val7,
                                    messages := v,
                                    c1 := none,
                                    c2 := none,
                                    c1_salts := some val5,
                                    c2_salts := some val6
                                  } rfl variant]
                                apply effect_bind_congr; rintro ⟨r14, backend⟩
                                apply bind_result_program; intro r15
                                refine (Std.bind_assoc _ _ _).trans ?_
                                cases r15 with
                                | Err e =>
                                  simp only [core.result.Result.Insts.CoreOpsTry.branch,
                                    Std.bind_assoc, bind_tc_eq, bind_ok,
                                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                    core.convert.FromSame.from]
                                | Ok val8 =>
                                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                                  apply bind_result_program; intro v1
                                  apply bind_result_program; intro o
                                  apply bind_result_program; intro h1_total_balanced
                                  cases h1_total_balanced with
                                  | false => simp only [Bool.false_eq_true, ite_false, bind_ok]
                                  | true =>
                                    simp only [ite_true]
                                    rw [Std.bind_assoc, ← prove_from_semantics_source_program
                                      platform AttemptCheckInst oracle «public» variant backend val8
                                      (reserved, context) check]
                                    apply effect_bind_congr; rintro ⟨r16, check1⟩
                                    refine (Std.bind_assoc _ _ _).trans ?_
                                    cases r16 with
                                    | Err e =>
                                      simp only [core.result.Result.Insts.CoreOpsTry.branch,
                                        Std.bind_assoc, bind_tc_eq, bind_ok,
                                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                        core.convert.FromSame.from]
                                    | Ok val9 =>
                                      simp only [core.result.Result.Insts.CoreOpsTry.branch,
                                        bind_ok]

/-! ### `prover.prove_masked_attempt_timed_with_digest` and end-to-end single attempt -/

/-- Complete `Program` for `prover.prove_masked_attempt_timed_with_digest` on arbitrary inputs:
`timedPreludeProgram` (`ExtraFrame.statement` + `ExtraFrame.precommit`) followed by
`proveMaskedWithAttemptProgram`. -/
def proveMaskedAttemptTimedProgram {A S C : Type}
    (storeInst : StateOnlyMaskNonceStore S)
    (checkInst : prover.AttemptCheck C)
    (pub : r0.Public) (compiled : I1.Compilation) (variant : transport.Variant)
    (oracle : Hash) (attempt : StateOnlyAttemptSecrets) (store : S) (check : C)
    (next : (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
      S × C → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  timedPreludeProgram pub variant attempt.mask_nonce
    (eval oracle (next (.Err verifier.Error.Semantic, store, check))).2
    (fun context binding =>
      proveMaskedWithAttemptProgram checkInst storeInst pub compiled variant oracle context binding
        attempt store check next)

/-- Complete `Program` for a compiled `.S2` single attempt, with the anchor address bound to
`(Compile.sourceModel i payment compiled).s.publicInput` (`ExtraFrame.statement` and
`ExtraFrame.precommit`), followed by `proveMaskedWithAttemptProgram` (which keeps
`prove_sumcheck` opaque behind `proveSumcheckProgram`). -/
def compiledSingleAttemptProgram {A S C : Type}
    (storeInst : StateOnlyMaskNonceStore S)
    (checkInst : prover.AttemptCheck C)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (oracle : Hash) (attempt : StateOnlyAttemptSecrets) (nonce : State)
    (store : S) (check : C)
    (next : (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
      S × C → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  modelPreludeProgram (Compile.sourcePublic (I3.publicOf32 payment compiled)) nonce
    (fun context binding =>
      proveMaskedWithAttemptProgram checkInst storeInst (I3.publicOf32 payment compiled) compiled .S2
        oracle context binding attempt store check next)

private theorem eval_timed_prelude_bind {A B : Type} (oracle : Hash)
    (pub : r0.Public) (variant : transport.Variant) (nonce : Array U8 32#usize)
    (bad : Result A) (f : StateOnlyHidingContext → Array U8 32#usize → Result A)
    (k : A → Result B) :
    Aeneas.Std.bind
      (eval oracle (timedPreludeProgram pub variant nonce bad (fun c b => .done (f c b)))).2 k =
      (eval oracle (timedPreludeProgram pub variant nonce (Aeneas.Std.bind bad k)
        (fun c b => .done (Aeneas.Std.bind (f c b) k)))).2 := by
  unfold timedPreludeProgram
  rw [result_program_eval, result_program_eval, Std.bind_assoc]
  apply effect_bind_congr; intro r
  cases r with
  | Err e => rfl
  | Ok bytes =>
    simp only [eval, result_program_eval, Std.bind_assoc]

theorem prove_masked_attempt_timed_source_program {A S C : Type}
    (platform : I1.PlatformWord64)
    (storeInst : StateOnlyMaskNonceStore S)
    (checkInst : prover.AttemptCheck C)
    (pub : r0.Public) (compiled : I1.Compilation) (variant : transport.Variant)
    (oracle : Hash) (attempt : StateOnlyAttemptSecrets) (store : S) (check : C)
    (next : (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
      S × C → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (prover.prove_masked_attempt_timed_with_digest oracleDigest storeInst checkInst
        pub compiled variant oracle attempt store check)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (proveMaskedAttemptTimedProgram storeInst checkInst pub compiled variant oracle
        attempt store check next)).2 := by
  rw [timed_prelude_source]
  rw [eval_timed_prelude_bind]
  unfold proveMaskedAttemptTimedProgram
  simp only [bind_ok]
  unfold timedPreludeProgram
  rw [result_program_eval, result_program_eval]
  apply effect_bind_congr; intro r
  cases r with
  | Err e => rfl
  | Ok bytes =>
    simp only [eval, result_program_eval]
    apply effect_bind_congr; intro tag
    apply effect_bind_congr; intro a
    exact prove_masked_with_attempt_source_program platform checkInst storeInst pub compiled
      variant oracle _ _ attempt store check next

/-- End-to-end single-attempt theorem for a compiled `.S2` payment:
1. The emitted `prover.prove_masked_attempt_timed_with_digest` run on `oracleDigest` equals
   `eval oracle` of `compiledSingleAttemptProgram` (with anchor address bound to
   `(Compile.sourceModel i payment compiled).s.publicInput`, every oracle call in order with
   repeats preserved, and `prove_sumcheck` kept opaque behind `proveSumcheckProgram`).
2. `CompileReturn32 payment compiled` remains an explicit OPEN hypothesis. -/
theorem compiled_single_attempt_source_program {A S C : Type}
    (storeInst : StateOnlyMaskNonceStore S)
    (checkInst : prover.AttemptCheck C)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (returned : I3.CompileReturn32 payment compiled)
    (oracle : Hash) (attempt : StateOnlyAttemptSecrets) (nonce : State)
    (nonceEq : attempt.mask_nonce = sourceState nonce)
    (store : S) (check : C)
    (next : (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
      S × C → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (prover.prove_masked_attempt_timed_with_digest oracleDigest storeInst checkInst
        (I3.publicOf32 payment compiled) compiled .S2 oracle attempt store check)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (compiledSingleAttemptProgram storeInst checkInst payment compiled oracle
        attempt nonce store check next)).2 := by
  rw [prove_masked_attempt_timed_source_program platform]
  unfold proveMaskedAttemptTimedProgram compiledSingleAttemptProgram
  rw [nonceEq, compiled_prelude_model_program payment compiled platform returned]

/-- End-to-end single-attempt theorem attaching BOTH:
(a) the OS entropy tape draw for attempt `k` via `PublicationSecrets` (`coinsOf50 pc k`: the
    nonce coordinate `(coinsOf50 pc k).1` and the 16 mask-draw pairs `(coinsOf50 pc k).2`, with
    strict cursor advance and `ProviderReady` for attempt `k + 1`; distribution governed by
    `OSJointLaw264`), and
(b) the complete oracle `Program` for `prover.prove_masked_attempt_timed_with_digest` on the
    resulting `StateOnlyAttemptSecrets`, with anchor address bound to
    `(Compile.sourceModel i payment compiled).s.publicInput`, every oracle call in order with
    repeats preserved, and `prove_sumcheck` kept opaque behind `proveSumcheckProgram`.
`CompileReturn32 payment compiled` remains an explicit OPEN hypothesis. -/
theorem compiled_single_attempt_with_entropy {A S C : Type}
    (storeInst : StateOnlyMaskNonceStore S)
    (checkInst : prover.AttemptCheck C)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (returned : I3.CompileReturn32 payment compiled)
    (self : RealR1_client.publication.PublicationSecrets CallEntropyState)
    (pc : PC50) (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (k : Fin 8) (ki : Usize) (n : Nat)
    (order : ki = self.entered)
    (keysEq : self.keys = sourceCallerKeys pc)
    (enteredEq : self.entered.val = k.val)
    (cursorEq : self.entropy = (pc, ⟨k.val, 0, n⟩))
    (secret : Secrets)
    (hdetailed : (getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)).1 = .ok secret)
    (oracle : Hash) (store : S) (check : C)
    (next : (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
      S × C → Program Bytes State (Result A)) :
    let attempt := wrappedSecrets wrap32 (sourceState secret.nonce) secret.root secret.saltSeed
    let nextSelf := { self with
      entered := Usize.wrapping_add self.entered 1#usize
      entropy := (pc, sharedFinish ⟨k.val, 0, n⟩ (.ok secret)
        (getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)).2.length) }
    RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets
      (callEntropy available failure) self ki =
      ok (.Ok attempt, nextSelf) ∧
    ProviderReady nextSelf pc (k.val + 1) ∧
    cursorRank ⟨k.val, 0, n⟩ < cursorRank nextSelf.entropy.2 ∧
    Aeneas.Std.bind
      (prover.prove_masked_attempt_timed_with_digest oracleDigest storeInst checkInst
        (I3.publicOf32 payment compiled) compiled .S2 oracle attempt store check)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (compiledSingleAttemptProgram storeInst checkInst payment compiled oracle
        attempt secret.nonce store check next)).2 := by
  have hbook := provider_attempt_cursor_bookkeeping platform self pc available failure
    wrap32 wrap64 row32 row64 k ki n order keysEq enteredEq cursorEq
  rcases hbook with ⟨hprov, _, _, hsucc⟩
  have ⟨hready, hrank⟩ := hsucc secret hdetailed
  dsimp only
  rw [hdetailed] at hprov hready hrank
  refine ⟨?_, hready, hrank, ?_⟩
  · simpa only [encodeEntropy, providerEntropyResult] using hprov
  · exact compiled_single_attempt_source_program storeInst checkInst payment compiled
      platform returned oracle
      (wrappedSecrets wrap32 (sourceState secret.nonce) secret.root secret.saltSeed)
      secret.nonce rfl store check next

#print axioms zero_factor_d_with_digest_source_program
#print axioms prove_masked_with_attempt_source_program
#print axioms prove_masked_attempt_timed_source_program
#print axioms compiled_single_attempt_source_program
#print axioms compiled_single_attempt_with_entropy

end PTOP.R2L.Gm
end
