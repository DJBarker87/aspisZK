import R2LSingleAttemptInterface
import R2LGuards2CallSites
import R2LExitsPostOracle
import R2LStages23
import R2LStages8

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
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Exits PTOP.R2L.Stages PVSim.SourceGuard

/-! ## Explicit per-stage read lists as total functions of `(pc, H, store, k)`

This module defines the emitted prover's per-stage oracle read lists
`r1Of`, `r2Of`, `r3Of`, `r4C1Of`, `r4C2Of`, `r57Of`, and `w8ReadsOf`
as explicit, total functions of `(pc : PC50) (H : Hash) (store : Store) (k : Nat)`
(given the fixed attempt parameters `st`, `payment`, `compiled`, `secret`, `nonceOf`),
with zero hypotheses.

Every stage's read list is the `.1` trace of evaluating that stage's exact emitted
`Program Bytes State (Result _)` at the trivial continuation `fun out => .done (ok out)`,
threading concrete `.2` outputs forward via `resultToOption`. -/

/-- Extract the value of an `Aeneas.Std.Result` when it is `ok a`, or `none` otherwise. -/
def resultToOption {α : Type} (r : Result α) : Option α :=
  if h : ∃ a, r = ok a then some (Classical.choose h) else none

theorem resultToOption_ok {α : Type} (a : α) : resultToOption (ok a) = some a := by
  have h : ∃ x, (ok a : Result α) = ok x := ⟨a, rfl⟩
  simp only [resultToOption, dif_pos h]
  exact congrArg some (Result.ok_injective (Classical.choose_spec h)).symm

/-- Source public data for the compiled 32-byte payment. -/
def attemptPub (payment : I3.Payment32) (compiled : I1.Compilation) : AspisRR.Public :=
  Compile.sourcePublic (I3.publicOf32 payment compiled)

/-- Stage 1 statement frame. -/
def stage1StmtFrame (payment : I3.Payment32) (compiled : I1.Compilation) : ExtraFrame :=
  ExtraFrame.statement (attemptPub payment compiled).pubBytes

/-- Stage 1 statement digest `answer H pf`. -/
def stage1Digest (payment : I3.Payment32) (compiled : I1.Compilation) (H : Hash) : State :=
  answer H (stage1StmtFrame payment compiled)

/-- Stage 1 precommit frame `bf`. -/
def stage1PrecommitFrame (payment : I3.Payment32) (compiled : I1.Compilation)
    (nonceOf : PC50 → Nat → State) (pc : PC50) (H : Hash) (k : Nat) : ExtraFrame :=
  ExtraFrame.precommit (attemptPub payment compiled).pubBytes 2
    (stage1Digest payment compiled H) (nonceOf pc k)

/-- Stage 1 precommit binding `answer H bf`. -/
def stage1Binding (payment : I3.Payment32) (compiled : I1.Compilation)
    (nonceOf : PC50 → Nat → State) (pc : PC50) (H : Hash) (k : Nat) : State :=
  answer H (stage1PrecommitFrame payment compiled nonceOf pc H k)

/-- Stage 1 hiding context passed to Stages 2–4 and Stage 8. -/
def stage1Ctx (payment : I3.Payment32) (compiled : I1.Compilation)
    (nonceOf : PC50 → Nat → State) (pc : PC50) (H : Hash) (k : Nat) : StateOnlyHidingContext :=
  timedSourceContext (sourceState (stage1Digest payment compiled H)) (sourceState (nonceOf pc k))

/-- Stage 1 oracle reads `[pf, bf]`. -/
def r1Of (payment : I3.Payment32) (compiled : I1.Compilation)
    (nonceOf : PC50 → Nat → State) (pc : PC50) (H : Hash) (k : Nat) : List (Bytes × State) :=
  reads H [stage1StmtFrame payment compiled, stage1PrecommitFrame payment compiled nonceOf pc H k]

/-- Stage 2 evaluation (`reserveAndBuildMaterialProgram`). -/
def stage2EvalOf (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) :
    List (Bytes × State) ×
      Result (core.result.Result (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial)
        StateOnlyMaskBuildError × Store) :=
  eval H (reserveAndBuildMaterialProgram st H (secret pc k)
    (sourceState (stage1Binding payment compiled nonceOf pc H k))
    (stage1Ctx payment compiled nonceOf pc H k) store (fun out => .done (ok out)))

/-- Explicit Stage 2 read list `r2` as a function of `(pc, H, store, k)`. -/
def r2Of (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) : List (Bytes × State) :=
  (stage2EvalOf st payment compiled secret nonceOf pc H store k).1

/-- Stage 3 evaluation (`zeroFactorDWithDigestProgram`), defined when Stage 2 returns `.Ok`. -/
def stage3EvalOf (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) :
    Option (List (Bytes × State) ×
      Result (core.result.Result (alloc.vec.Vec aspis_core.field.QM31)
        StateOnlyMaskBuildError)) :=
  match resultToOption (stage2EvalOf st payment compiled secret nonceOf pc H store k).2 with
  | some (.Ok (reserved, _), _) =>
    some (eval H (zeroFactorDWithDigestProgram H reserved
      (stage1Ctx payment compiled nonceOf pc H k) (fun out => .done (ok out))))
  | _ => none

/-- Explicit Stage 3 read list `r3` as a function of `(pc, H, store, k)`. -/
def r3Of (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) : List (Bytes × State) :=
  match stage3EvalOf st payment compiled secret nonceOf pc H store k with
  | some p => p.1
  | none => []

/-- Stage 4 C1-salts evaluation (`derivePrivateSaltsProgram` at `C1_TAG`). -/
def stage4C1EvalOf (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) :
    Option (List (Bytes × State) ×
      Result (core.result.Result host_commitment.PrivateSalts verifier.Error)) :=
  match resultToOption (stage2EvalOf st payment compiled secret nonceOf pc H store k).2 with
  | some (.Ok (reserved, _), _) =>
    some (eval H (derivePrivateSaltsProgram reserved
      (stage1Ctx payment compiled nonceOf pc H k) aspis_core.r0.merkle.C1_TAG
      (fun out => .done (ok out))))
  | _ => none

/-- Explicit Stage 4 C1-salts read list `r4_c1` as a function of `(pc, H, store, k)`. -/
def r4C1Of (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) : List (Bytes × State) :=
  match stage4C1EvalOf st payment compiled secret nonceOf pc H store k with
  | some p => p.1
  | none => []

/-- Stage 4 C2-salts evaluation (`derivePrivateSaltsProgram` at `C2_TAG`). -/
def stage4C2EvalOf (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) :
    Option (List (Bytes × State) ×
      Result (core.result.Result host_commitment.PrivateSalts verifier.Error)) :=
  match resultToOption (stage2EvalOf st payment compiled secret nonceOf pc H store k).2 with
  | some (.Ok (reserved, _), _) =>
    some (eval H (derivePrivateSaltsProgram reserved
      (stage1Ctx payment compiled nonceOf pc H k) aspis_core.r0.merkle.C2_TAG
      (fun out => .done (ok out))))
  | _ => none

/-- Explicit Stage 4 C2-salts read list `r4_c2` as a function of `(pc, H, store, k)`. -/
def r4C2Of (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) : List (Bytes × State) :=
  match stage4C2EvalOf st payment compiled secret nonceOf pc H store k with
  | some p => p.1
  | none => []

/-- Concrete Stage 1–4 outputs handed into Stage 5 (`buildWithMaterialProgram`). -/
structure Stage1To4ConcreteData (H : Hash) where
  store1 : Store
  reserved : ReservedStateOnlyAttemptSecrets
  material : StateOnlyMaskMaterial
  noised_c1' : aspis_statement.state_only_trace.StateOnlyTraceFoundation
  val1 : AppliedStateOnlyMasks
  d_arr : Array aspis_core.field.QM31 1024#usize
  g_arr : Array aspis_core.field.QM31 1024#usize
  h1_pad_arr : Array aspis_core.field.QM31 1024#usize
  c1_salts : host_commitment.PrivateSalts
  c2_salts : host_commitment.PrivateSalts
  domain : host_commitment.EncodingDomain
  messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)

/-- Initial backend constructed at the end of Stage 4. -/
def Stage1To4ConcreteData.backend0 {H : Hash} (d : Stage1To4ConcreteData H) : prover.Backend Hash :=
  { hash := H, variant := .S2, domain := d.domain, messages := d.messages0,
    c1 := none, c2 := none, c1_salts := some d.c1_salts, c2_salts := some d.c2_salts }

/-- Assemble concrete Stage 1–4 outputs for `(pc, H, store, k)` when every Stage 2–4 step succeeds. -/
def stage1To4DataOf (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) : Option (Stage1To4ConcreteData H) :=
  match resultToOption (stage2EvalOf st payment compiled secret nonceOf pc H store k).2 with
  | some (.Ok (reserved, material), store1) =>
    match resultToOption
        (aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone
          compiled.semantic_c1) with
    | some noised_c1 =>
      match resultToOption (apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material) with
      | some (.Ok val1, noised_c1') =>
        match stage3EvalOf st payment compiled secret nonceOf pc H store k with
        | some (_, r_d) =>
          match resultToOption r_d with
          | some (.Ok d_vec) =>
            match resultToOption (core.array.from_fn 1024#usize
                (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                  oracleDigest prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck st)
                d_vec) with
            | some d_arr =>
              match resultToOption (core.array.from_fn 1024#usize
                  (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                    oracleDigest prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck st)
                  val1.g),
                resultToOption (core.array.from_fn 1024#usize
                  (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                    oracleDigest prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck st)
                  val1.h1_padding) with
              | some g_arr, some h1_pad_arr =>
                match stage4C1EvalOf st payment compiled secret nonceOf pc H store k,
                  stage4C2EvalOf st payment compiled secret nonceOf pc H store k with
                | some (_, r_c1), some (_, r_c2) =>
                  match resultToOption r_c1, resultToOption r_c2 with
                  | some (.Ok c1_salts), some (.Ok c2_salts) =>
                    match resultToOption host_commitment.EncodingDomain.new,
                      resultToOption (alloc.vec.from_elem
                        (core.clone.CloneArray 1024#usize
                          aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone)
                        (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO)
                        29#usize) with
                    | some (.Ok domain), some messages0 =>
                      some {
                        store1 := store1
                        reserved := reserved
                        material := material
                        noised_c1' := noised_c1'
                        val1 := val1
                        d_arr := d_arr
                        g_arr := g_arr
                        h1_pad_arr := h1_pad_arr
                        c1_salts := c1_salts
                        c2_salts := c2_salts
                        domain := domain
                        messages0 := messages0
                      }
                    | _, _ => none
                  | _, _ => none
                | _, _ => none
              | _, _ => none
            | _ => none
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- Stages 5–7 evaluation (`buildWithMaterialProgram`). -/
def stage57EvalOf (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) :
    Option (List (Bytes × State) ×
      Result (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error ×
        prover.Backend Hash)) :=
  match stage1To4DataOf st payment compiled secret nonceOf pc H store k with
  | some d =>
    some (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
      d.noised_c1' d.val1.mask_only_c1 d.d_arr d.g_arr d.h1_pad_arr d.backend0 H .S2
      (fun out => .done (ok out))))
  | none => none

/-- Explicit Stages 5–7 read list `r57` as a function of `(pc, H, store, k)`. -/
def r57Of (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) : List (Bytes × State) :=
  match stage57EvalOf st payment compiled secret nonceOf pc H store k with
  | some p => p.1
  | none => []

/-- Explicit Stage 8 prefix reads (`r_new ++ r_27 ++ r_28 ++ r_29 ++ r_salts72 ++ r_leaves ++
`r_tree ++ r_30 ++ r_31`) from `(H, backend, sem, reserved, ctx)` up through row 31. -/
def stage8PrefixReadsOf (H : Hash) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (ctx : StateOnlyHidingContext) :
    List (Bytes × State) :=
  match resultToOption (prover.opening_coefficients .S2 (alloc.vec.Vec.deref backend.messages)),
    resultToOption (Array.index_usize sem.z 1#usize),
    resultToOption (r1_wire.SemanticTranscript.impl.state oracleDigest sem.transcript) with
  | some coefficients, some scp, some semStateBytes =>
    match resultToOption (aspis_core.field.wide_exact.WideExact.from_qm31 scp.x),
      resultToOption (aspis_core.field.wide_exact.WideExact.from_qm31 scp.y) with
    | some we, some we1 =>
      match resultToOption
          (prover.opening_claim_bytes (alloc.vec.Vec.deref coefficients) { x := we, y := we1 }) with
      | some y1 =>
        let p_new := eval H (transcriptNewProgram H semStateBytes .S2 (fun out => .done (ok out)))
        match resultToOption p_new.2 with
        | some t0 =>
          let p_27 := eval H (transcriptScalarProgram t0 27#u8 (alloc.vec.Vec.deref y1) true
            (fun out => .done (ok out)))
          match resultToOption p_27.2 with
          | some (gamma, t1) =>
            match resultToOption (weights.powers 29#usize gamma) with
            | some gp =>
              match resultToOption (prover.opening_batch (alloc.vec.Vec.deref coefficients) gp),
                resultToOption (weights.Weights.new .S2 sem.alpha sem.z) with
              | some q, some (.Ok w) =>
                match resultToOption (prover.opening_inactive (alloc.vec.Vec.deref q) w) with
                | some inactive =>
                  match resultToOption (aspis_core.field.wide_exact.WideExact.to_le_bytes inactive) with
                  | some a1 =>
                    let p_28 := eval H (transcriptScalarProgram t1 28#u8 (Array.to_slice a1) false
                      (fun out => .done (ok out)))
                    match resultToOption p_28.2 with
                    | some (kappa, t2) =>
                      match resultToOption (weights.Weights.materialize w kappa) with
                      | some (.Ok val1) =>
                        match resultToOption (prover.round (alloc.vec.Vec.deref q)
                            (alloc.vec.Vec.deref val1)) with
                        | some c0 =>
                          match resultToOption (prover.encoded_slice (Array.to_slice c0)) with
                          | some c0bytes =>
                            let p_29 := eval H (transcriptScalarProgram t2 29#u8
                              (alloc.vec.Vec.deref c0bytes) false (fun out => .done (ok out)))
                            match resultToOption p_29.2 with
                            | some (alpha0, t3) =>
                              match resultToOption (prover.fold (alloc.vec.Vec.deref q) alpha0 false),
                                resultToOption (prover.fold (alloc.vec.Vec.deref val1) alpha0 true) with
                              | some q1, some w1 =>
                                match resultToOption (host_commitment.EncodingDomain.evaluate
                                    aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
                                    backend.domain (alloc.vec.Vec.deref q1) 0#usize) with
                                | some (.Ok val2) =>
                                  let p_s72 := eval H (derivePrivateSaltsProgram reserved ctx 114#u8
                                    (fun out => .done (ok out)))
                                  match resultToOption p_s72.2 with
                                  | some (.Ok val3) =>
                                    let p_leaves := eval H (foldedLeavesProgram
                                      (alloc.vec.Vec.deref val2) val3 (fun out => .done (ok out)))
                                    match resultToOption p_leaves.2 with
                                    | some leaves =>
                                      let p_tree := eval H (binaryTreeNewProgram leaves
                                        (fun out => .done (ok out)))
                                      match resultToOption p_tree.2 with
                                      | some (some val4) =>
                                        match resultToOption (multiproof.BinaryTree.root val4),
                                          resultToOption (prover.round (alloc.vec.Vec.deref q1)
                                            (alloc.vec.Vec.deref w1)) with
                                        | some root, some c1 =>
                                          match resultToOption (prover.encoded_slice (Array.to_slice c1)),
                                            resultToOption (alloc.slice.Slice.to_vec core.clone.CloneU8
                                              (Array.to_slice root)) with
                                          | some c1bytes, some payload =>
                                            match resultToOption (alloc.vec.Vec.extend_from_slice
                                                core.clone.CloneU8 payload
                                                (alloc.vec.Vec.deref c1bytes)) with
                                            | some payload1 =>
                                              let p_30 := eval H (transcriptScalarProgram t3 30#u8
                                                (alloc.vec.Vec.deref payload1) false
                                                (fun out => .done (ok out)))
                                              match resultToOption p_30.2 with
                                              | some (alpha1, t4) =>
                                                match resultToOption (prover.fold
                                                    (alloc.vec.Vec.deref q1) alpha1 false) with
                                                | some final_message =>
                                                  match resultToOption (prover.encoded_slice
                                                      (alloc.vec.Vec.deref final_message)) with
                                                  | some fbytes =>
                                                    let p_31 := eval H (transcriptQueriesProgram t4
                                                      31#u8 (alloc.vec.Vec.deref fbytes)
                                                      (fun out => .done (ok out)))
                                                    p_new.1 ++ p_27.1 ++ p_28.1 ++ p_29.1 ++
                                                      p_s72.1 ++ p_leaves.1 ++ p_tree.1 ++
                                                      p_30.1 ++ p_31.1
                                                  | none =>
                                                    p_new.1 ++ p_27.1 ++ p_28.1 ++ p_29.1 ++
                                                      p_s72.1 ++ p_leaves.1 ++ p_tree.1 ++ p_30.1
                                                | none =>
                                                  p_new.1 ++ p_27.1 ++ p_28.1 ++ p_29.1 ++
                                                    p_s72.1 ++ p_leaves.1 ++ p_tree.1 ++ p_30.1
                                              | none =>
                                                p_new.1 ++ p_27.1 ++ p_28.1 ++ p_29.1 ++
                                                  p_s72.1 ++ p_leaves.1 ++ p_tree.1 ++ p_30.1
                                            | none =>
                                              p_new.1 ++ p_27.1 ++ p_28.1 ++ p_29.1 ++
                                                p_s72.1 ++ p_leaves.1 ++ p_tree.1
                                          | _, _ =>
                                            p_new.1 ++ p_27.1 ++ p_28.1 ++ p_29.1 ++
                                              p_s72.1 ++ p_leaves.1 ++ p_tree.1
                                        | _, _ =>
                                          p_new.1 ++ p_27.1 ++ p_28.1 ++ p_29.1 ++
                                            p_s72.1 ++ p_leaves.1 ++ p_tree.1
                                      | _ =>
                                        p_new.1 ++ p_27.1 ++ p_28.1 ++ p_29.1 ++
                                          p_s72.1 ++ p_leaves.1 ++ p_tree.1
                                    | none =>
                                      p_new.1 ++ p_27.1 ++ p_28.1 ++ p_29.1 ++
                                        p_s72.1 ++ p_leaves.1
                                  | _ => p_new.1 ++ p_27.1 ++ p_28.1 ++ p_29.1 ++ p_s72.1
                                | _ => p_new.1 ++ p_27.1 ++ p_28.1 ++ p_29.1
                              | _, _ => p_new.1 ++ p_27.1 ++ p_28.1 ++ p_29.1
                            | none => p_new.1 ++ p_27.1 ++ p_28.1 ++ p_29.1
                          | none => p_new.1 ++ p_27.1 ++ p_28.1
                        | none => p_new.1 ++ p_27.1 ++ p_28.1
                      | _ => p_new.1 ++ p_27.1 ++ p_28.1
                    | none => p_new.1 ++ p_27.1 ++ p_28.1
                  | none => p_new.1 ++ p_27.1
                | none => p_new.1 ++ p_27.1
              | _, _ => p_new.1 ++ p_27.1
            | none => p_new.1 ++ p_27.1
          | none => p_new.1 ++ p_27.1
        | none => p_new.1
      | none => []
    | _, _ => []
  | _, _, _ => []

/-- Explicit Stage 8 prefix read list `w8.reads` as a function of `(pc, H, store, k)`. -/
def w8ReadsOf (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) : List (Bytes × State) :=
  match stage1To4DataOf st payment compiled secret nonceOf pc H store k,
    stage57EvalOf st payment compiled secret nonceOf pc H store k with
  | some d, some (_, r57) =>
    match resultToOption r57 with
    | some (.Ok built, backend1) =>
      stage8PrefixReadsOf H backend1 built d.reserved (stage1Ctx payment compiled nonceOf pc H k)
    | _ => []
  | _, _ => []

/-- Combined reads through Stage 2 (`r1 ++ r2`). -/
def readsThroughStage2Of (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) : List (Bytes × State) :=
  r1Of payment compiled nonceOf pc H k ++
    r2Of st payment compiled secret nonceOf pc H store k

/-- Combined reads through Stage 4 (`r1 ++ r2 ++ r3 ++ r4_c1 ++ r4_c2`). -/
def readsThroughStage4Of (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) : List (Bytes × State) :=
  readsThroughStage2Of st payment compiled secret nonceOf pc H store k ++
    r3Of st payment compiled secret nonceOf pc H store k ++
    r4C1Of st payment compiled secret nonceOf pc H store k ++
    r4C2Of st payment compiled secret nonceOf pc H store k

/-- Combined reads through Stages 5–7 (`r1 ++ r2 ++ r3 ++ r4_c1 ++ r4_c2 ++ r57`). -/
def readsThroughStage7Of (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) : List (Bytes × State) :=
  readsThroughStage4Of st payment compiled secret nonceOf pc H store k ++
    r57Of st payment compiled secret nonceOf pc H store k

/-- Combined reads through Stage 8 prefix (`r1 ++ r2 ++ r3 ++ r4_c1 ++ r4_c2 ++ r57 ++ w8.reads`). -/
def readsThroughStage8PrefixOf (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) : List (Bytes × State) :=
  readsThroughStage7Of st payment compiled secret nonceOf pc H store k ++
    w8ReadsOf st payment compiled secret nonceOf pc H store k

end PTOP.R2L.Glue
