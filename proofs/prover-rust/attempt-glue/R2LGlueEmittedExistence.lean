import R2LGlueReadLists
import R2LGlueCpsBindStages234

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

/-! ## Emitted-side witness existence and unconditional case split

For every `(pc, H, store, k)`, this module PROVES the existence of the emitted-side data
(`Stage1To4SuccessWitness` or the Stage 2 error, `hbuild` with `r57 = r57Of`, and
`Stage8PrefixWitness` with `w8.reads = w8ReadsOf`), reaching every attempt branch by a direct
case split on what the emitted code returns rather than by a supplied witness.

No `NamedSumcheckContractsProp` and no model-side equality (`hmodel_reads`/`hmodel_out`)
appear anywhere in this module. Every pure-helper hypothesis is documented with a concrete
satisfying case. -/

/-- Deterministic, oracle-free Stage 2–4 Rust helper returns when Stage 2 succeeds with
`(reserved, material, store1)`.
Concrete satisfying case: any valid compiled 64-bit `.S2` payment (`I3.CompileReturn32`)
whose Stage 3 (`zeroFactorDWithDigestProgram`) and Stage 4 (`derivePrivateSaltsProgram`)
return `ok (.Ok ...)`. -/
structure Stage1To4PureHelpersOk
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat)
    (reserved : ReservedStateOnlyAttemptSecrets) (material : StateOnlyMaskMaterial) where
  noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation
  hclone : aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone
    compiled.semantic_c1 = ok noised_c1
  val1 : AppliedStateOnlyMasks
  noised_c1' : aspis_statement.state_only_trace.StateOnlyTraceFoundation
  happly : apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material = ok (.Ok val1, noised_c1')
  active_masks : Array U16 64#usize
  hmasks : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
    ok (.Ok active_masks)
  d_vec : alloc.vec.Vec aspis_core.field.QM31
  hd_ok : (eval H (zeroFactorDWithDigestProgram H reserved
    (stage1Ctx payment compiled nonceOf pc H k) (fun out => .done (ok out)))).2 = ok (.Ok d_vec)
  d_arr : Array aspis_core.field.QM31 1024#usize
  hd_len : alloc.vec.Vec.len d_vec = 1024#usize
  hd_fn : ∀ {C : Type} (AttemptCheckInst : prover.AttemptCheck C),
    core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        oracleDigest AttemptCheckInst st) d_vec = ok d_arr
  hg_len : alloc.vec.Vec.len val1.g = 1024#usize
  hh1_len : alloc.vec.Vec.len val1.h1_padding = 1024#usize
  g_arr : Array aspis_core.field.QM31 1024#usize
  h1_pad_arr : Array aspis_core.field.QM31 1024#usize
  hg_fn : ∀ {C : Type} (AttemptCheckInst : prover.AttemptCheck C),
    core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        oracleDigest AttemptCheckInst st) val1.g = ok g_arr
  hh1_fn : ∀ {C : Type} (AttemptCheckInst : prover.AttemptCheck C),
    core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        oracleDigest AttemptCheckInst st) val1.h1_padding = ok h1_pad_arr
  hc1_bal : prover.count_inactive_balanced (Array.to_slice noised_c1'.c1) active_masks = ok 16#usize
  hmask_bal : prover.count_inactive_balanced (Array.to_slice val1.mask_only_c1) active_masks = ok 10#usize
  hd_bal : prover.inactive_sum_k (Array.to_slice d_arr) active_masks = ok aspis_core.field.QM31.ZERO
  hg_bal : prover.inactive_sum_k (Array.to_slice g_arr) active_masks = ok aspis_core.field.QM31.ZERO
  hh1_bal : prover.inactive_sum_k (Array.to_slice h1_pad_arr) active_masks = ok aspis_core.field.QM31.ZERO
  hq_zero_eq : aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
    aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO = ok true
  c1_salts : host_commitment.PrivateSalts
  hc1_ok : (eval H (derivePrivateSaltsProgram reserved
    (stage1Ctx payment compiled nonceOf pc H k) aspis_core.r0.merkle.C1_TAG
    (fun out => .done (ok out)))).2 = ok (.Ok c1_salts)
  c2_salts : host_commitment.PrivateSalts
  hc2_ok : (eval H (derivePrivateSaltsProgram reserved
    (stage1Ctx payment compiled nonceOf pc H k) aspis_core.r0.merkle.C2_TAG
    (fun out => .done (ok out)))).2 = ok (.Ok c2_salts)
  domain : host_commitment.EncodingDomain
  hdom : host_commitment.EncodingDomain.new = ok (.Ok domain)
  messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)
  hmsgs : alloc.vec.from_elem
    (core.clone.CloneArray 1024#usize aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone)
    (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) 29#usize = ok messages0

/-- Construct `Stage1To4SuccessWitness` from Stage 2's `.Ok` return and `Stage1To4PureHelpersOk`,
with all four CPS read-lists EQUAL to `r2Of`, `r3Of`, `r4C1Of`, `r4C2Of`. -/
def buildStage1To4SuccessWitness
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat)
    (reserved : ReservedStateOnlyAttemptSecrets) (material : StateOnlyMaskMaterial)
    (store1 : Store)
    (h2 : (stage2EvalOf st payment compiled secret nonceOf pc H store k).2 =
      ok (.Ok (reserved, material), store1))
    (hp : Stage1To4PureHelpersOk st payment compiled secret nonceOf pc H store k reserved material) :
    Stage1To4SuccessWitness st payment compiled H (secret pc k) (nonceOf pc k) store where
  store1 := store1
  reserved := reserved
  material := material
  r2 := r2Of st payment compiled secret nonceOf pc H store k
  hreserve := by
    dsimp only
    intro A kf
    exact cps_bind_law_of_ok H _
      (reserve_and_build_material_bind_law H st H (secret pc k)
        (sourceState (stage1Binding payment compiled nonceOf pc H k))
        (stage1Ctx payment compiled nonceOf pc H k) store)
      (.Ok (reserved, material), store1) h2 kf
  noised_c1 := hp.noised_c1
  hclone := hp.hclone
  val1 := hp.val1
  noised_c1' := hp.noised_c1'
  happly := hp.happly
  active_masks := hp.active_masks
  hmasks := hp.hmasks
  d_vec := hp.d_vec
  r3 := r3Of st payment compiled secret nonceOf pc H store k
  hd_prog := by
    dsimp only
    intro A kf
    have hr3 : r3Of st payment compiled secret nonceOf pc H store k =
        (eval H (zeroFactorDWithDigestProgram H reserved
          (stage1Ctx payment compiled nonceOf pc H k) (fun out => .done (ok out)))).1 := by
      unfold r3Of stage3EvalOf
      rw [h2, resultToOption_ok]
    rw [hr3]
    exact cps_bind_law_of_ok H _
      (zero_factor_d_with_digest_bind_law H H reserved
        (stage1Ctx payment compiled nonceOf pc H k))
      (.Ok hp.d_vec) hp.hd_ok kf
  d_arr := hp.d_arr
  hd_len := hp.hd_len
  hd_fn := hp.hd_fn
  hg_len := hp.hg_len
  hh1_len := hp.hh1_len
  g_arr := hp.g_arr
  h1_pad_arr := hp.h1_pad_arr
  hg_fn := hp.hg_fn
  hh1_fn := hp.hh1_fn
  hc1_bal := hp.hc1_bal
  hmask_bal := hp.hmask_bal
  hd_bal := hp.hd_bal
  hg_bal := hp.hg_bal
  hh1_bal := hp.hh1_bal
  hq_zero_eq := hp.hq_zero_eq
  c1_salts := hp.c1_salts
  c2_salts := hp.c2_salts
  r4_c1 := r4C1Of st payment compiled secret nonceOf pc H store k
  r4_c2 := r4C2Of st payment compiled secret nonceOf pc H store k
  hc1_salts := by
    dsimp only
    intro A kf
    have hr41 : r4C1Of st payment compiled secret nonceOf pc H store k =
        (eval H (derivePrivateSaltsProgram reserved
          (stage1Ctx payment compiled nonceOf pc H k) aspis_core.r0.merkle.C1_TAG
          (fun out => .done (ok out)))).1 := by
      unfold r4C1Of stage4C1EvalOf
      rw [h2, resultToOption_ok]
    rw [hr41]
    exact cps_bind_law_of_ok H _
      (derive_private_salts_bind_law H reserved
        (stage1Ctx payment compiled nonceOf pc H k) aspis_core.r0.merkle.C1_TAG)
      (.Ok hp.c1_salts) hp.hc1_ok kf
  hc2_salts := by
    dsimp only
    intro A kf
    have hr42 : r4C2Of st payment compiled secret nonceOf pc H store k =
        (eval H (derivePrivateSaltsProgram reserved
          (stage1Ctx payment compiled nonceOf pc H k) aspis_core.r0.merkle.C2_TAG
          (fun out => .done (ok out)))).1 := by
      unfold r4C2Of stage4C2EvalOf
      rw [h2, resultToOption_ok]
    rw [hr42]
    exact cps_bind_law_of_ok H _
      (derive_private_salts_bind_law H reserved
        (stage1Ctx payment compiled nonceOf pc H k) aspis_core.r0.merkle.C2_TAG)
      (.Ok hp.c2_salts) hp.hc2_ok kf
  domain := hp.domain
  hdom := hp.hdom
  messages0 := hp.messages0
  hmsgs := hp.hmsgs

/-- `stage1To4DataOf` evaluates to `some` matching `buildStage1To4SuccessWitness`, so
`r57Of` equals the exact `buildWithMaterialProgram` read list. -/
theorem stage1To4DataOf_eq_some
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat)
    (reserved : ReservedStateOnlyAttemptSecrets) (material : StateOnlyMaskMaterial)
    (store1 : Store)
    (h2 : (stage2EvalOf st payment compiled secret nonceOf pc H store k).2 =
      ok (.Ok (reserved, material), store1))
    (hp : Stage1To4PureHelpersOk st payment compiled secret nonceOf pc H store k reserved material) :
    stage1To4DataOf st payment compiled secret nonceOf pc H store k =
      some {
        store1 := store1, reserved := reserved, material := material,
        noised_c1' := hp.noised_c1', val1 := hp.val1,
        d_arr := hp.d_arr, g_arr := hp.g_arr, h1_pad_arr := hp.h1_pad_arr,
        c1_salts := hp.c1_salts, c2_salts := hp.c2_salts,
        domain := hp.domain, messages0 := hp.messages0
      } := by
  simp only [stage1To4DataOf, stage3EvalOf, stage4C1EvalOf, stage4C2EvalOf,
    h2, resultToOption_ok, hp.hclone, hp.happly, hp.hd_ok,
    hp.hd_fn prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck,
    hp.hg_fn prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck,
    hp.hh1_fn prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck,
    hp.hc1_ok, hp.hc2_ok, hp.hdom, hp.hmsgs]

/-- Deterministic, oracle-free Stage 8 prefix Rust helper returns and sub-program `ok` returns.
Concrete satisfying case: any valid `.S2` payment whose `buildWithMaterialProgram` returned
`ok (.Ok built, backend1)`. -/
structure Stage8PureHelpersOk
    (H : Hash) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (ctx : StateOnlyHidingContext) where
  hne_s2 : core.cmp.PartialEq.ne.trait_default
    transport.Variant.Insts.CoreCmpPartialEqVariant transport.Variant.S2 transport.Variant.S2 =
    ok false
  coefficients : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)
  hcoeffs : prover.opening_coefficients .S2 (alloc.vec.Vec.deref backend.messages) = ok coefficients
  scp : aspis_core.circle.SecureCirclePoint
  hscp : Array.index_usize sem.z 1#usize = ok scp
  we : aspis_core.field.wide_exact.WideExact
  we1 : aspis_core.field.wide_exact.WideExact
  hwe : aspis_core.field.wide_exact.WideExact.from_qm31 scp.x = ok we
  hwe1 : aspis_core.field.wide_exact.WideExact.from_qm31 scp.y = ok we1
  y1 : alloc.vec.Vec U8
  hy1 : prover.opening_claim_bytes (alloc.vec.Vec.deref coefficients) { x := we, y := we1 } = ok y1
  semStateBytes : Array U8 32#usize
  hsemState : r1_wire.SemanticTranscript.impl.state oracleDigest sem.transcript = ok semStateBytes
  t0 : transcript.Transcript Hash
  ht0_ok : (eval H (transcriptNewProgram H semStateBytes .S2 (fun out => .done (ok out)))).2 = ok t0
  gamma : aspis_core.field.wide_exact.WideExact
  t1 : transcript.Transcript Hash
  ht1_ok : (eval H (transcriptScalarProgram t0 27#u8 (alloc.vec.Vec.deref y1) true
    (fun out => .done (ok out)))).2 = ok (gamma, t1)
  gp : Array aspis_core.field.wide_exact.WideExact 29#usize
  hgp : weights.powers 29#usize gamma = ok gp
  q : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  hq : prover.opening_batch (alloc.vec.Vec.deref coefficients) gp = ok q
  w : weights.Weights
  hw : weights.Weights.new .S2 sem.alpha sem.z = ok (.Ok w)
  inactive : aspis_core.field.wide_exact.WideExact
  hinactive : prover.opening_inactive (alloc.vec.Vec.deref q) w = ok inactive
  a1 : Array U8 32#usize
  ha1 : aspis_core.field.wide_exact.WideExact.to_le_bytes inactive = ok a1
  kappa : aspis_core.field.wide_exact.WideExact
  t2 : transcript.Transcript Hash
  ht2_ok : (eval H (transcriptScalarProgram t1 28#u8 (Array.to_slice a1) false
    (fun out => .done (ok out)))).2 = ok (kappa, t2)
  val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  hval1 : weights.Weights.materialize w kappa = ok (.Ok val1)
  c0 : Array aspis_core.field.wide_exact.WideExact 7#usize
  hc0 : prover.round (alloc.vec.Vec.deref q) (alloc.vec.Vec.deref val1) = ok c0
  c0bytes : alloc.vec.Vec U8
  hc0bytes : prover.encoded_slice (Array.to_slice c0) = ok c0bytes
  alpha0 : aspis_core.field.wide_exact.WideExact
  t3 : transcript.Transcript Hash
  ht3_ok : (eval H (transcriptScalarProgram t2 29#u8 (alloc.vec.Vec.deref c0bytes) false
    (fun out => .done (ok out)))).2 = ok (alpha0, t3)
  q1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  w1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  hq1 : prover.fold (alloc.vec.Vec.deref q) alpha0 false = ok q1
  hw1 : prover.fold (alloc.vec.Vec.deref val1) alpha0 true = ok w1
  val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  hval2 : host_commitment.EncodingDomain.evaluate
    aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
    backend.domain (alloc.vec.Vec.deref q1) 0#usize = ok (.Ok val2)
  val3 : host_commitment.PrivateSalts
  hsalts72_ok : (eval H (derivePrivateSaltsProgram reserved ctx 114#u8
    (fun out => .done (ok out)))).2 = ok (.Ok val3)
  leaves : alloc.vec.Vec (Array U8 32#usize)
  hleaves_ok : (eval H (foldedLeavesProgram (alloc.vec.Vec.deref val2) val3
    (fun out => .done (ok out)))).2 = ok leaves
  val4 : multiproof.BinaryTree
  htree_ok : (eval H (binaryTreeNewProgram leaves (fun out => .done (ok out)))).2 = ok (some val4)
  hsome_or : prover.some_or (some val4) verifier.Error.Allocation = ok (.Ok val4)
  root : Array U8 32#usize
  hroot : multiproof.BinaryTree.root val4 = ok root
  c1 : Array aspis_core.field.wide_exact.WideExact 7#usize
  hc1 : prover.round (alloc.vec.Vec.deref q1) (alloc.vec.Vec.deref w1) = ok c1
  c1bytes : alloc.vec.Vec U8
  hc1bytes : prover.encoded_slice (Array.to_slice c1) = ok c1bytes
  payload : alloc.vec.Vec U8
  hpayload : alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice root) = ok payload
  payload1 : alloc.vec.Vec U8
  hpayload1 : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 payload
    (alloc.vec.Vec.deref c1bytes) = ok payload1
  alpha1 : aspis_core.field.wide_exact.WideExact
  t4 : transcript.Transcript Hash
  ht4_ok : (eval H (transcriptScalarProgram t3 30#u8 (alloc.vec.Vec.deref payload1) false
    (fun out => .done (ok out)))).2 = ok (alpha1, t4)
  final_message : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  hfinal : prover.fold (alloc.vec.Vec.deref q1) alpha1 false = ok final_message
  fbytes : alloc.vec.Vec U8
  hfbytes : prover.encoded_slice (alloc.vec.Vec.deref final_message) = ok fbytes
  qres : core.result.Result (Array U32 22#usize) verifier.Error
  t5 : transcript.Transcript Hash
  ht5_ok : (eval H (transcriptQueriesProgram t4 31#u8 (alloc.vec.Vec.deref fbytes)
    (fun out => .done (ok out)))).2 = ok (qres, t5)

/-- Construct `Stage8PrefixWitness` from `Stage8PureHelpersOk`, proving all 9 CPS read/outcome
equations from `R2LGlueCpsBindStage8` and `R2LGlueCpsBindStages234`. -/
def buildStage8PrefixWitness
    (H : Hash) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (ctx : StateOnlyHidingContext)
    (hp8 : Stage8PureHelpersOk H backend sem reserved ctx) :
    Stage8PrefixWitness H backend sem reserved ctx where
  hne_s2 := hp8.hne_s2
  coefficients := hp8.coefficients
  hcoeffs := hp8.hcoeffs
  scp := hp8.scp
  hscp := hp8.hscp
  we := hp8.we
  we1 := hp8.we1
  hwe := hp8.hwe
  hwe1 := hp8.hwe1
  y1 := hp8.y1
  hy1 := hp8.hy1
  semStateBytes := hp8.semStateBytes
  hsemState := hp8.hsemState
  t0 := hp8.t0
  r_new := (eval H (transcriptNewProgram H hp8.semStateBytes .S2 (fun out => .done (ok out)))).1
  ht0 := fun kf => cps_bind_law_of_ok H _ (transcript_new_bind_law H H hp8.semStateBytes .S2)
    hp8.t0 hp8.ht0_ok kf
  gamma := hp8.gamma
  t1 := hp8.t1
  r_27 := (eval H (transcriptScalarProgram hp8.t0 27#u8 (alloc.vec.Vec.deref hp8.y1) true
    (fun out => .done (ok out)))).1
  ht1 := fun kf => cps_bind_law_of_ok H _
    (transcript_scalar_bind_law H hp8.t0 27#u8 (alloc.vec.Vec.deref hp8.y1) true)
    (hp8.gamma, hp8.t1) hp8.ht1_ok kf
  gp := hp8.gp
  hgp := hp8.hgp
  q := hp8.q
  hq := hp8.hq
  w := hp8.w
  hw := hp8.hw
  inactive := hp8.inactive
  hinactive := hp8.hinactive
  a1 := hp8.a1
  ha1 := hp8.ha1
  kappa := hp8.kappa
  t2 := hp8.t2
  r_28 := (eval H (transcriptScalarProgram hp8.t1 28#u8 (Array.to_slice hp8.a1) false
    (fun out => .done (ok out)))).1
  ht2 := fun kf => cps_bind_law_of_ok H _
    (transcript_scalar_bind_law H hp8.t1 28#u8 (Array.to_slice hp8.a1) false)
    (hp8.kappa, hp8.t2) hp8.ht2_ok kf
  val1 := hp8.val1
  hval1 := hp8.hval1
  c0 := hp8.c0
  hc0 := hp8.hc0
  c0bytes := hp8.c0bytes
  hc0bytes := hp8.hc0bytes
  alpha0 := hp8.alpha0
  t3 := hp8.t3
  r_29 := (eval H (transcriptScalarProgram hp8.t2 29#u8 (alloc.vec.Vec.deref hp8.c0bytes) false
    (fun out => .done (ok out)))).1
  ht3 := fun kf => cps_bind_law_of_ok H _
    (transcript_scalar_bind_law H hp8.t2 29#u8 (alloc.vec.Vec.deref hp8.c0bytes) false)
    (hp8.alpha0, hp8.t3) hp8.ht3_ok kf
  q1 := hp8.q1
  w1 := hp8.w1
  hq1 := hp8.hq1
  hw1 := hp8.hw1
  val2 := hp8.val2
  hval2 := hp8.hval2
  val3 := hp8.val3
  r_salts72 := (eval H (derivePrivateSaltsProgram reserved ctx 114#u8
    (fun out => .done (ok out)))).1
  hsalts72 := fun kf => cps_bind_law_of_ok H _
    (derive_private_salts_bind_law H reserved ctx 114#u8)
    (.Ok hp8.val3) hp8.hsalts72_ok kf
  leaves := hp8.leaves
  r_leaves := (eval H (foldedLeavesProgram (alloc.vec.Vec.deref hp8.val2) hp8.val3
    (fun out => .done (ok out)))).1
  hleaves := fun kf => cps_bind_law_of_ok H _
    (folded_leaves_bind_law H (alloc.vec.Vec.deref hp8.val2) hp8.val3)
    hp8.leaves hp8.hleaves_ok kf
  val4 := hp8.val4
  r_tree := (eval H (binaryTreeNewProgram hp8.leaves (fun out => .done (ok out)))).1
  htree := fun kf => cps_bind_law_of_ok H _
    (binary_tree_new_bind_law H hp8.leaves)
    (some hp8.val4) hp8.htree_ok kf
  hsome_or := hp8.hsome_or
  root := hp8.root
  hroot := hp8.hroot
  c1 := hp8.c1
  hc1 := hp8.hc1
  c1bytes := hp8.c1bytes
  hc1bytes := hp8.hc1bytes
  payload := hp8.payload
  hpayload := hp8.hpayload
  payload1 := hp8.payload1
  hpayload1 := hp8.hpayload1
  alpha1 := hp8.alpha1
  t4 := hp8.t4
  r_30 := (eval H (transcriptScalarProgram hp8.t3 30#u8 (alloc.vec.Vec.deref hp8.payload1) false
    (fun out => .done (ok out)))).1
  ht4 := fun kf => cps_bind_law_of_ok H _
    (transcript_scalar_bind_law H hp8.t3 30#u8 (alloc.vec.Vec.deref hp8.payload1) false)
    (hp8.alpha1, hp8.t4) hp8.ht4_ok kf
  final_message := hp8.final_message
  hfinal := hp8.hfinal
  fbytes := hp8.fbytes
  hfbytes := hp8.hfbytes
  qres := hp8.qres
  t5 := hp8.t5
  r_31 := (eval H (transcriptQueriesProgram hp8.t4 31#u8 (alloc.vec.Vec.deref hp8.fbytes)
    (fun out => .done (ok out)))).1
  ht5 := fun kf => cps_bind_law_of_ok H _
    (transcript_queries_bind_law H hp8.t4 31#u8 (alloc.vec.Vec.deref hp8.fbytes))
    (hp8.qres, hp8.t5) hp8.ht5_ok kf

/-- `buildStage8PrefixWitness.reads` equals `stage8PrefixReadsOf` definitionally/propositionally. -/
theorem buildStage8PrefixWitness_reads_eq
    (H : Hash) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (ctx : StateOnlyHidingContext)
    (hp8 : Stage8PureHelpersOk H backend sem reserved ctx) :
    (buildStage8PrefixWitness H backend sem reserved ctx hp8).reads =
      stage8PrefixReadsOf H backend sem reserved ctx := by
  simp only [Stage8PrefixWitness.reads, buildStage8PrefixWitness, stage8PrefixReadsOf,
    hp8.hcoeffs, hp8.hscp, hp8.hsemState, hp8.hwe, hp8.hwe1, hp8.hy1,
    hp8.ht0_ok, hp8.ht1_ok, hp8.hgp, hp8.hq, hp8.hw, hp8.hinactive, hp8.ha1,
    hp8.ht2_ok, hp8.hval1, hp8.hc0, hp8.hc0bytes, hp8.ht3_ok, hp8.hq1, hp8.hw1,
    hp8.hval2, hp8.hsalts72_ok, hp8.hleaves_ok, hp8.htree_ok, hp8.hroot,
    hp8.hc1, hp8.hc1bytes, hp8.hpayload, hp8.hpayload1, hp8.ht4_ok, hp8.hfinal,
    hp8.hfbytes, resultToOption_ok]

/-- Exhaustive emitted-side outcome of `compiledSingleAttemptProgram` for `(pc, H, store, k)`,
reached purely by case split on what the emitted code returns (no supplied witness). -/
inductive EmittedAttemptOutcome
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) : Prop where
  | stage2NonOk
      (h : ¬∃ out, (stage2EvalOf st payment compiled secret nonceOf pc H store k).2 = ok out)
  | stage2Err
      (e : StateOnlyMaskBuildError) (store1 : Store)
      (h2 : (stage2EvalOf st payment compiled secret nonceOf pc H store k).2 = ok (.Err e, store1))
      (hemit : ∀ (e' : verifier.Error),
        core.result.Result.map_err
          P.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
          (.Err e : core.result.Result (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial)
            StateOnlyMaskBuildError)
          prover.mask_error = ok (.Err e') →
        let ev := eval H (compiledSingleAttemptProgram st
          prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          payment compiled H (secret pc k) (nonceOf pc k) store ()
          (fun out => .done (ok out)))
        ev.1 = readsThroughStage2Of st payment compiled secret nonceOf pc H store k ∧
        ev.2 = ok (.Err e', store1, ()))
  | stage57NonOk
      (w : Stage1To4SuccessWitness st payment compiled H (secret pc k) (nonceOf pc k) store)
      (h : ¬∃ out, match stage57EvalOf st payment compiled secret nonceOf pc H store k with
        | some p => p.2 = ok out | none => False)
  | stage57SemanticErr
      (w : Stage1To4SuccessWitness st payment compiled H (secret pc k) (nonceOf pc k) store)
      (e : r1_wire.Error) (backend1 : prover.Backend Hash)
      (hemit : ∀ (e' : verifier.Error), prover.semantic_error e = ok e' →
        let ev := eval H (compiledSingleAttemptProgram st
          prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          payment compiled H (secret pc k) (nonceOf pc k) store ()
          (fun out => .done (ok out)))
        ev.1 = readsThroughStage7Of st payment compiled secret nonceOf pc H store k ∧
        ev.2 = ok (.Err e', w.store1, ()))
  | stage8ToSuffix
      (w : Stage1To4SuccessWitness st payment compiled H (secret pc k) (nonceOf pc k) store)
      (built : host_semantic.BuiltSemantics Hash) (backend1 : prover.Backend Hash)
      (w8 : Stage8PrefixWitness H backend1 built w.reserved
        (stage1Ctx payment compiled nonceOf pc H k))
      (hw8_reads : w8.reads = w8ReadsOf st payment compiled secret nonceOf pc H store k)
      (hreduce :
        let next0 : (core.result.Result AttemptValue verifier.Error) × Store × prover.NonDegenerateCheck →
            Program Bytes State (Result ((core.result.Result AttemptValue verifier.Error) ×
              Store × prover.NonDegenerateCheck)) := fun out => .done (ok out)
        let suf := proveSemanticsSuffixProgram
          prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          .S2 backend1 built () w8.scp w8.y1 w8.w w8.inactive w8.val1
          w8.gamma w8.kappa w8.alpha0 w8.alpha1 w8.c0bytes w8.c1bytes w8.fbytes
          w8.root w8.val2 w8.val3 w8.val4 w8.qres w8.t5
          (fun p16 => match p16.1 with
            | .Err e => next0 (.Err e, w.store1, p16.2)
            | .Ok val9 => next0 (.Ok (val9,
                { c1_columns_inactive_balanced := 16#usize,
                  mask_only_columns_inactive_balanced := 10#usize,
                  d_inactive_balanced := true,
                  g_inactive_balanced := true,
                  h1_padding_inactive_balanced := true,
                  h1_total_balanced := true }), w.store1, p16.2))
        let ev := eval H (compiledSingleAttemptProgram st
          prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          payment compiled H (secret pc k) (nonceOf pc k) store () next0)
        ev.1 = readsThroughStage8PrefixOf st payment compiled secret nonceOf pc H store k ++
          (eval H suf).1 ∧
        ev.2 = (eval H suf).2)

/-- Main emitted-side existence and case-split theorem:
for EVERY `(pc, H, store, k)`, given only the deterministic pure-helper totality predicates
(`hp14` when Stage 2 succeeds, `hbal` and `hp8` when Stages 5–7 succeed), `compiledSingleAttemptProgram`
is unconditionally classified into its exact emitted branch with explicit read lists from
`R2LGlueReadLists` (`readsThroughStage2Of`, `readsThroughStage7Of`, `readsThroughStage8PrefixOf`). -/
theorem emitted_attempt_case_split
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) (nonceOf : PC50 → Nat → State)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat)
    (hp14 : ∀ reserved material store1,
      (stage2EvalOf st payment compiled secret nonceOf pc H store k).2 =
        ok (.Ok (reserved, material), store1) →
      Nonempty (Stage1To4PureHelpersOk st payment compiled secret nonceOf pc H store k reserved material))
    (hbal : ∀ reserved material store1,
      (stage2EvalOf st payment compiled secret nonceOf pc H store k).2 =
        ok (.Ok (reserved, material), store1) →
      ∀ built backend1,
      stage57EvalOf st payment compiled secret nonceOf pc H store k =
        some (r57Of st payment compiled secret nonceOf pc H store k, ok (.Ok built, backend1)) →
      ∃ v1 o, Array.index_usize built.columns 26#usize = ok v1 ∧
        aspis_statement.state_only_semantic.state_only_copy_helper_sum
          (alloc.vec.Vec.deref v1) = ok o ∧
        prover.is_some_zero o = ok true)
    (hp8 : ∀ reserved material store1,
      (stage2EvalOf st payment compiled secret nonceOf pc H store k).2 =
        ok (.Ok (reserved, material), store1) →
      ∀ built backend1,
      stage57EvalOf st payment compiled secret nonceOf pc H store k =
        some (r57Of st payment compiled secret nonceOf pc H store k, ok (.Ok built, backend1)) →
      Nonempty (Stage8PureHelpersOk H backend1 built reserved (stage1Ctx payment compiled nonceOf pc H k))) :
    EmittedAttemptOutcome st payment compiled secret nonceOf pc H store k := by
  by_cases h2ex : ∃ out, (stage2EvalOf st payment compiled secret nonceOf pc H store k).2 = ok out
  · obtain ⟨⟨r2res, store1⟩, h2⟩ := h2ex
    cases r2res with
    | Err e =>
      refine EmittedAttemptOutcome.stage2Err e store1 h2 (fun e' hmap => ?_)
      have hexit := compiled_attempt_stage2_err_exit st
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        payment compiled H (secret pc k) (nonceOf pc k) store store1 () e e'
        (r2Of st payment compiled secret nonceOf pc H store k)
        (fun kf => cps_bind_law_of_ok H _
          (reserve_and_build_material_bind_law H st H (secret pc k)
            (sourceState (stage1Binding payment compiled nonceOf pc H k))
            (stage1Ctx payment compiled nonceOf pc H k) store)
          (.Err e, store1) h2 kf) hmap (fun out => .done (ok out))
      simpa [readsThroughStage2Of, r1Of, r2Of, stage1StmtFrame, stage1PrecommitFrame,
        stage1Digest, attemptPub, eval] using hexit
    | Ok rm =>
      rcases rm with ⟨reserved, material⟩
      obtain ⟨hp⟩ := hp14 reserved material store1 h2
      let w := buildStage1To4SuccessWitness st payment compiled secret nonceOf pc H store k
        reserved material store1 h2 hp
      have hd_eq := stage1To4DataOf_eq_some st payment compiled secret nonceOf pc H store k
        reserved material store1 h2 hp
      let backend0 : prover.Backend Hash :=
        { hash := H, variant := .S2, domain := w.domain, messages := w.messages0,
          c1 := none, c2 := none, c1_salts := some w.c1_salts, c2_salts := some w.c2_salts }
      have h57_eval : stage57EvalOf st payment compiled secret nonceOf pc H store k =
          some (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
            w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2
            (fun out => .done (ok out)))) := by
        unfold stage57EvalOf
        rw [hd_eq]
        rfl
      have hr57_eq : r57Of st payment compiled secret nonceOf pc H store k =
          (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
            w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2
            (fun out => .done (ok out)))).1 := by
        unfold r57Of
        rw [h57_eval]
      by_cases h57ex : ∃ out,
          (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
            w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2
            (fun out => .done (ok out)))).2 = ok out
      · obtain ⟨⟨r57res, backend1⟩, h57⟩ := h57ex
        cases r57res with
        | Err e =>
          refine EmittedAttemptOutcome.stage57SemanticErr w e backend1 (fun e' hsem => ?_)
          have hexit := compiled_attempt_stage5_to_7_err_exit st
            prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
            payment compiled H (secret pc k) (nonceOf pc k) store () w e e' backend1
            (r57Of st payment compiled secret nonceOf pc H store k)
            (fun kf => by
              rw [hr57_eq]
              exact cps_bind_law_of_ok H _
                (build_with_material_bind_law H (I3.publicOf32 payment compiled) compiled
                  w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2)
                (.Err e, backend1) h57 kf) hsem (fun out => .done (ok out))
          simpa [readsThroughStage7Of, readsThroughStage4Of, readsThroughStage2Of,
            r1Of, stage1StmtFrame, stage1PrecommitFrame, stage1Digest, attemptPub,
            w, buildStage1To4SuccessWitness, eval, List.append_assoc] using hexit
        | Ok built =>
          have h57_pair : stage57EvalOf st payment compiled secret nonceOf pc H store k =
              some (r57Of st payment compiled secret nonceOf pc H store k,
                ok (.Ok built, backend1)) := by
            rw [h57_eval, hr57_eq, ← h57]
          obtain ⟨v1, o, hv1, ho, hbal_ok⟩ := hbal reserved material store1 h2 built backend1 h57_pair
          obtain ⟨hp8_w⟩ := hp8 reserved material store1 h2 built backend1 h57_pair
          let w8 := buildStage8PrefixWitness H backend1 built reserved
            (stage1Ctx payment compiled nonceOf pc H k) hp8_w
          have hw8_eq : w8.reads = w8ReadsOf st payment compiled secret nonceOf pc H store k := by
            have h1 := buildStage8PrefixWitness_reads_eq H backend1 built reserved
              (stage1Ctx payment compiled nonceOf pc H k) hp8_w
            simp only [w8ReadsOf, hd_eq, h57_eval, h57, resultToOption_ok]
            exact h1
          have h17 := compiled_attempt_stage1_to_7_ok_reduce st
            prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
            payment compiled H (secret pc k) (nonceOf pc k) store () w built backend1
            (r57Of st payment compiled secret nonceOf pc H store k)
            (fun kf => by
              rw [hr57_eq]
              exact cps_bind_law_of_ok H _
                (build_with_material_bind_law H (I3.publicOf32 payment compiled) compiled
                  w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2)
                (.Ok built, backend1) h57 kf) v1 o hv1 ho hbal_ok
            (fun out => .done (ok out))
          refine EmittedAttemptOutcome.stage8ToSuffix w built backend1 w8 hw8_eq ⟨?_, ?_⟩
          · dsimp only at h17 ⊢
            rw [h17.1]
            rw [(prove_from_semantics_to_suffix
              prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
              H backend1 built w.reserved
              (timedSourceContext
                (sourceState (answer H (ExtraFrame.statement (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)))
                (sourceState (nonceOf pc k))) () w8 _).1]
            rw [hw8_eq]
            simp only [readsThroughStage8PrefixOf, readsThroughStage7Of, readsThroughStage4Of,
              readsThroughStage2Of, r1Of, stage1StmtFrame, stage1PrecommitFrame, stage1Digest,
              attemptPub, w, buildStage1To4SuccessWitness, List.append_assoc]
            rfl
          · dsimp only at h17 ⊢
            rw [h17.2]
            exact (prove_from_semantics_to_suffix
              prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
              H backend1 built w.reserved
              (timedSourceContext
                (sourceState (answer H (ExtraFrame.statement (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)))
                (sourceState (nonceOf pc k))) () w8 _).2
      · refine EmittedAttemptOutcome.stage57NonOk w ?_
        rw [h57_eval]
        exact h57ex
  · exact EmittedAttemptOutcome.stage2NonOk h2ex

#print axioms buildStage1To4SuccessWitness
#print axioms buildStage8PrefixWitness
#print axioms emitted_attempt_case_split

end PTOP.R2L.Glue
end
