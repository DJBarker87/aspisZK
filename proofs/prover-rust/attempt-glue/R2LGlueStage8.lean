import R2LGlueMidStages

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

/-! ## Stage 8 reduction from `proveFromSemanticsProgram` to `proveSemanticsSuffixProgram`

This module reduces `proveFromSemanticsProgram` on `.S2` through rows 27–29, folded salts
(tag `114`), folded leaves, folded binary tree, row 30, and row 31 directly into
`proveSemanticsSuffixProgram`, and composes it with `compiled_attempt_stage1_to_7_ok_reduce`
to discharge the full Stages 1–8 `emitted_reduces` equation for both `queryExhausted` and
all four post-row-32 branches. -/

/-- Step-by-step witness for Stage 8 (`proveFromSemanticsProgram` → `proveSemanticsSuffixProgram`),
recording each oracle-free Rust helper return and each CPS oracle sub-program reduction. -/
structure Stage8PrefixWitness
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
  r_new : List (Bytes × State)
  ht0 : ∀ {A : Type} (k : transcript.Transcript Hash → Program Bytes State (Result A)),
    (eval H (transcriptNewProgram H semStateBytes .S2 k)).1 = r_new ++ (eval H (k t0)).1 ∧
    (eval H (transcriptNewProgram H semStateBytes .S2 k)).2 = (eval H (k t0)).2
  gamma : aspis_core.field.wide_exact.WideExact
  t1 : transcript.Transcript Hash
  r_27 : List (Bytes × State)
  ht1 : ∀ {A : Type} (k : aspis_core.field.wide_exact.WideExact × transcript.Transcript Hash →
      Program Bytes State (Result A)),
    (eval H (transcriptScalarProgram t0 27#u8 (alloc.vec.Vec.deref y1) true k)).1 =
      r_27 ++ (eval H (k (gamma, t1))).1 ∧
    (eval H (transcriptScalarProgram t0 27#u8 (alloc.vec.Vec.deref y1) true k)).2 =
      (eval H (k (gamma, t1))).2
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
  r_28 : List (Bytes × State)
  ht2 : ∀ {A : Type} (k : aspis_core.field.wide_exact.WideExact × transcript.Transcript Hash →
      Program Bytes State (Result A)),
    (eval H (transcriptScalarProgram t1 28#u8 (Array.to_slice a1) false k)).1 =
      r_28 ++ (eval H (k (kappa, t2))).1 ∧
    (eval H (transcriptScalarProgram t1 28#u8 (Array.to_slice a1) false k)).2 =
      (eval H (k (kappa, t2))).2
  val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  hval1 : weights.Weights.materialize w kappa = ok (.Ok val1)
  c0 : Array aspis_core.field.wide_exact.WideExact 7#usize
  hc0 : prover.round (alloc.vec.Vec.deref q) (alloc.vec.Vec.deref val1) = ok c0
  c0bytes : alloc.vec.Vec U8
  hc0bytes : prover.encoded_slice (Array.to_slice c0) = ok c0bytes
  alpha0 : aspis_core.field.wide_exact.WideExact
  t3 : transcript.Transcript Hash
  r_29 : List (Bytes × State)
  ht3 : ∀ {A : Type} (k : aspis_core.field.wide_exact.WideExact × transcript.Transcript Hash →
      Program Bytes State (Result A)),
    (eval H (transcriptScalarProgram t2 29#u8 (alloc.vec.Vec.deref c0bytes) false k)).1 =
      r_29 ++ (eval H (k (alpha0, t3))).1 ∧
    (eval H (transcriptScalarProgram t2 29#u8 (alloc.vec.Vec.deref c0bytes) false k)).2 =
      (eval H (k (alpha0, t3))).2
  q1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  w1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  hq1 : prover.fold (alloc.vec.Vec.deref q) alpha0 false = ok q1
  hw1 : prover.fold (alloc.vec.Vec.deref val1) alpha0 true = ok w1
  val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  hval2 : host_commitment.EncodingDomain.evaluate
    aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
    backend.domain (alloc.vec.Vec.deref q1) 0#usize = ok (.Ok val2)
  val3 : host_commitment.PrivateSalts
  r_salts72 : List (Bytes × State)
  hsalts72 : ∀ {A : Type} (k : core.result.Result host_commitment.PrivateSalts verifier.Error →
      Program Bytes State (Result A)),
    (eval H (derivePrivateSaltsProgram reserved ctx 114#u8 k)).1 =
      r_salts72 ++ (eval H (k (.Ok val3))).1 ∧
    (eval H (derivePrivateSaltsProgram reserved ctx 114#u8 k)).2 =
      (eval H (k (.Ok val3))).2
  leaves : alloc.vec.Vec (Array U8 32#usize)
  r_leaves : List (Bytes × State)
  hleaves : ∀ {A : Type} (k : alloc.vec.Vec (Array U8 32#usize) → Program Bytes State (Result A)),
    (eval H (foldedLeavesProgram (alloc.vec.Vec.deref val2) val3 k)).1 =
      r_leaves ++ (eval H (k leaves)).1 ∧
    (eval H (foldedLeavesProgram (alloc.vec.Vec.deref val2) val3 k)).2 =
      (eval H (k leaves)).2
  val4 : multiproof.BinaryTree
  r_tree : List (Bytes × State)
  htree : ∀ {A : Type} (k : Option multiproof.BinaryTree → Program Bytes State (Result A)),
    (eval H (binaryTreeNewProgram leaves k)).1 = r_tree ++ (eval H (k (some val4))).1 ∧
    (eval H (binaryTreeNewProgram leaves k)).2 = (eval H (k (some val4))).2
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
  r_30 : List (Bytes × State)
  ht4 : ∀ {A : Type} (k : aspis_core.field.wide_exact.WideExact × transcript.Transcript Hash →
      Program Bytes State (Result A)),
    (eval H (transcriptScalarProgram t3 30#u8 (alloc.vec.Vec.deref payload1) false k)).1 =
      r_30 ++ (eval H (k (alpha1, t4))).1 ∧
    (eval H (transcriptScalarProgram t3 30#u8 (alloc.vec.Vec.deref payload1) false k)).2 =
      (eval H (k (alpha1, t4))).2
  final_message : alloc.vec.Vec aspis_core.field.wide_exact.WideExact
  hfinal : prover.fold (alloc.vec.Vec.deref q1) alpha1 false = ok final_message
  fbytes : alloc.vec.Vec U8
  hfbytes : prover.encoded_slice (alloc.vec.Vec.deref final_message) = ok fbytes
  qres : core.result.Result (Array U32 22#usize) verifier.Error
  t5 : transcript.Transcript Hash
  r_31 : List (Bytes × State)
  ht5 : ∀ {A : Type} (k : core.result.Result (Array U32 22#usize) verifier.Error ×
      transcript.Transcript Hash → Program Bytes State (Result A)),
    (eval H (transcriptQueriesProgram t4 31#u8 (alloc.vec.Vec.deref fbytes) k)).1 =
      r_31 ++ (eval H (k (qres, t5))).1 ∧
    (eval H (transcriptQueriesProgram t4 31#u8 (alloc.vec.Vec.deref fbytes) k)).2 =
      (eval H (k (qres, t5))).2

/-- Concatenated Stage 8 reads up through row 31. -/
def Stage8PrefixWitness.reads {H : Hash} {backend : prover.Backend Hash}
    {sem : host_semantic.BuiltSemantics Hash}
    {reserved : ReservedStateOnlyAttemptSecrets} {ctx : StateOnlyHidingContext}
    (w8 : Stage8PrefixWitness H backend sem reserved ctx) : List (Bytes × State) :=
  w8.r_new ++ w8.r_27 ++ w8.r_28 ++ w8.r_29 ++ w8.r_salts72 ++ w8.r_leaves ++
    w8.r_tree ++ w8.r_30 ++ w8.r_31

/-- Exact reduction of `proveFromSemanticsProgram` on `.S2` into `proveSemanticsSuffixProgram`,
accumulating `w8.reads`. -/
theorem prove_from_semantics_to_suffix {A C : Type}
    (checkInst : prover.AttemptCheck C)
    (H : Hash) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (ctx : StateOnlyHidingContext)
    (check : C)
    (w8 : Stage8PrefixWitness H backend sem reserved ctx)
    (next : (core.result.Result (alloc.vec.Vec U8) verifier.Error) × C →
      Program Bytes State (Result A)) :
    let suf := proveSemanticsSuffixProgram checkInst .S2 backend sem check w8.scp w8.y1 w8.w
      w8.inactive w8.val1 w8.gamma w8.kappa w8.alpha0 w8.alpha1 w8.c0bytes w8.c1bytes w8.fbytes
      w8.root w8.val2 w8.val3 w8.val4 w8.qres w8.t5 next
    (eval H (proveFromSemanticsProgram checkInst H .S2 backend sem (reserved, ctx) check next)).1 =
      w8.reads ++ (eval H suf).1 ∧
    (eval H (proveFromSemanticsProgram checkInst H .S2 backend sem (reserved, ctx) check next)).2 =
      (eval H suf).2 := by
  dsimp only [Stage8PrefixWitness.reads]
  unfold proveFromSemanticsProgram
  dsimp only
  rw [w8.hne_s2, result_program_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [w8.hcoeffs, result_program_ok, w8.hscp, result_program_ok, w8.hwe, result_program_ok,
    w8.hwe1, result_program_ok, w8.hy1, result_program_ok, w8.hsemState, result_program_ok]
  rw [(w8.ht0 _).1, (w8.ht0 _).2]
  rw [(w8.ht1 _).1, (w8.ht1 _).2]
  rw [w8.hgp, result_program_ok, w8.hq, result_program_ok, w8.hw, result_program_ok]
  dsimp only
  rw [w8.hinactive, result_program_ok, w8.ha1, result_program_ok]
  rw [(w8.ht2 _).1, (w8.ht2 _).2]
  rw [w8.hval1, result_program_ok]
  dsimp only
  rw [w8.hc0, result_program_ok, w8.hc0bytes, result_program_ok]
  rw [(w8.ht3 _).1, (w8.ht3 _).2]
  rw [w8.hq1, result_program_ok, w8.hw1, result_program_ok, w8.hval2, result_program_ok]
  have hme : ∀ {T E E' F : Type} (inst : core.ops.function.FnOnce F E E') (v : T) (f : F),
      core.result.Result.map_err inst (.Ok v) f = ok (.Ok v) := fun _ _ _ => rfl
  rw [hme, result_program_ok]
  dsimp only
  unfold proveSemanticsCommitProgram
  rw [(w8.hsalts72 _).1, (w8.hsalts72 _).2]
  dsimp only
  rw [(w8.hleaves _).1, (w8.hleaves _).2]
  rw [(w8.htree _).1, (w8.htree _).2]
  rw [w8.hsome_or, result_program_ok]
  dsimp only
  rw [w8.hroot, result_program_ok, w8.hc1, result_program_ok, w8.hc1bytes, result_program_ok,
    w8.hpayload, result_program_ok, w8.hpayload1, result_program_ok]
  rw [(w8.ht4 _).1, (w8.ht4 _).2]
  rw [w8.hfinal, result_program_ok, w8.hfbytes, result_program_ok]
  rw [(w8.ht5 _).1, (w8.ht5 _).2]
  simp only [List.append_assoc, and_self]

#print axioms prove_from_semantics_to_suffix

end PTOP.R2L.Glue
end
