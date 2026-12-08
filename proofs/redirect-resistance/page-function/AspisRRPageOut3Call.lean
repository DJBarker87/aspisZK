import WrapDCore
import RSupWrapDPostDistinct
import RSupQCoinMain
import AspisRRPageOut2Call
import AspisRRPageOut2SqDead
import AspisRRPageOut2LeafDead

/-!
# AspisRRPageOut3Call — Real Wallet Object (`emittedWrapDCall`) & Fresh-Read Bound (`kLive ≤ 42`)

1. `Fwallet`: honest call using the UNMODIFIED emitted wallet function
   `PTOP.R2L.WrapDCore.emittedWrapDCall` at the oracle digest provider
   (ZERO `AtomicCounter*`, ZERO `ProgressSink*`, ZERO `WrapAspis`).
2. `walletPostProg`: parameterized by `prepProg` (for `preparePackedFromView`), using
   `Fix32Core.finalSumcheckRoundsProg`, `Fix32Core.finalSumcheckChecksProg`, and
   `mergedMerkleProgDead` (from `AspisRRPageOut2LeafDead.merged_merkle_obic_nonDead_zero`).
   Relates to `emittedWrapDCall` ONLY through `WrapDCore.wrapD_eq_clientQuick_retry_then_post`
   and `evalProgram` equalities (never `WrapDCore.wrapDPostProg` or `wrapDPostProgClass` reads).
3. `Fwallet_fresh_nz_step` & `fnLog_wallet_redirect_iff_allSlots_of_keysFresh_nz`:
   full redirect equivalence for `Fwallet` under `WalletStoreContractLive` and `rngCap`.
4. `walletPostProg35_freshNonDead_le_42`: via `Fix32QCoin` (`preparePackedParse_eq_of_slice8`,
   `final_sumcheck_checks_coincidence`, `pack_nodes_layout`), `AspisRRPageOut2SqDead`
   (`prepare_packed ≤ 35` non-dead, `Sq+Adv` dead), and `AspisRRPageOut2LeafDead`
   (`merged_merkle = 0` non-dead), every `verify` non-Merkle read repeats a `pack` read and
   every `verify` Merkle read is dead, giving `≤ 42` fresh non-dead reads per call
   (`35` prepare + `7` Class-D) unconditionally for ALL oracles `H`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut3Call

open Classical
open scoped BigOperators
open V1Close
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Prelude PVSim.Causal
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure
open PTOP.R2L.FixWrap PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.R2L.WrapDCore PTOP.R2L.WrapDPostEq
open PTOP.Satisfier PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.QuickObligations
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.TableRoot AspisRR.TableGlue AspisRR.TableEnv AspisRREnv
open AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealNativeDead
open AspisRR.RealKSBridge (verifyI)
open AspisRR.RoundKSW4
open AspisRR.BlitzBoundary AspisRR.RustGame
open AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage
open AspisRRPageOut
open AspisRRPageOut2QClass (isNonDead)
open AspisRRPageOut2SqDead (qChallengeInput_dead qAdvanceInput_dead
  r1_semantic_verify_unobserved_obic_nonDead prepared_new_obic_nonDead)
open AspisRRPageOut2LeafDead (OpeningLabelDead canonical_scan_ok_openings merged_merkle_obic_nonDead_zero)
open AspisRRPageOut2Call (pageOutMaskWrap2)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication

private abbrev RplWire := ManySpend2.AspisPublication.Publication
private abbrev AnyQ : Bytes → Prop := fun _ => True

private theorem bind_tc_eq {α β : Type} (m : Result α) (f : α → Result β) :
    (m >>= f) = Aeneas.Std.bind m f := rfl

private theorem extractOk_ok_local {α β : Type} (a : α) (f : α → β) (d : β) :
    extractOk (ok a) f d = f a := by
  unfold extractOk
  rw [dif_pos ⟨a, rfl⟩]
  have h : Classical.choose (⟨a, rfl⟩ : ∃ x, ok a = ok x) = a :=
    res_ok_inj (Classical.choose_spec (⟨a, rfl⟩ : ∃ x, ok a = ok x)).symm
  rw [h]

private theorem extractOk_fail_local {α β : Type} (e : Aeneas.Std.Error) (f : α → β) (d : β) :
    extractOk (fail e) f d = d := by
  unfold extractOk
  rw [dif_neg (by rintro ⟨x, h⟩; have hm := congrArg Result.match h; simp at hm)]

private theorem extractOk_div_local {α β : Type} (f : α → β) (d : β) :
    extractOk (Result.div : Result α) f d = d := by
  unfold extractOk
  rw [dif_neg (by rintro ⟨x, h⟩; have hm := congrArg Result.match h; simp at hm)]

/-! ## 1. Real Wallet Honest Call `Fwallet` (`PTOP.R2L.WrapDCore.emittedWrapDCall`) -/

/-- `(Reply WireI, nextStore)` extracted directly from the unmodified emitted wallet function
`PTOP.R2L.WrapDCore.emittedWrapDCall` (no `AtomicCounter*`, no `ProgressSink*`). -/
def emittedWrapDReplyAndStore {S : Type}
    (stStore : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : S) :
    Reply WireI × S :=
  extractOk
    (PTOP.R2L.WrapDCore.emittedWrapDCall
      (Asm.callEntropy available failure) stStore payment compiled
      store (Asm.initialCallEntropy pc) H (Asm.sourceCallerKeys pc))
    (fun (res, nextStore) =>
      (match res with
       | .Ok pubOut =>
           let k := pubOut.selected_account_index.val
           some (⟨x, vecToBytes pubOut.proof, (publicCoins pc k).1⟩, k)
       | .Err _ => none,
       nextStore))
    (none, store)

/-- Post-retry store committed by `WrapD`'s `prove_masked_retrying_from_timed_with_digest`
before post-retry framing (matching Rust `&mut store` semantics even if framing panics). -/
def emittedWrapDPostRetryStore {S : Type}
    (stStore : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (H : Hash) (pc : PC50) (store : S) : S :=
  extractOk
    (do
      let «public» ← WrapD.spend.browser_prover.public_of
        (WrapDCore.fromProverPayment payment) (WrapDCore.fromProverCompiled compiled)
      let (_, store1, _, _) ←
        WrapD.aspis_r1_cost_probe.prover.prove_masked_retrying_from_timed_with_digest
          WrapDCore.oracleWrapDDigest
          (WrapD.spend.browser_prover.BrowserSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
            (WrapDCore.fromProverEntropy (Asm.callEntropy available failure)))
          (WrapDCore.fromProverStore stStore)
          WrapD.aspis_r1_cost_probe.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          «public» (WrapDCore.fromProverCompiled compiled) WrapD.aspis_r1_cost_probe.transport.Variant.S2
          H store { keys := Asm.sourceCallerKeys pc, entered := 0#usize, entropy := Asm.initialCallEntropy pc } ()
      ok store1)
    id store

/-- Per-call wallet step matching Rust `&mut store`: framed reply of `emittedWrapDCall`
paired with the post-retry store. -/
def emittedWrapDCallStep {S : Type}
    (stStore : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : S) :
    Reply WireI × S :=
  ((emittedWrapDReplyAndStore stStore payment compiled available failure x H pc store).1,
   emittedWrapDPostRetryStore stStore payment compiled available failure H pc store)

/-- Real wallet honest call over an arbitrary store `(S, stStore)` paired with the
allowed-call ordinal `idx : Nat`, using `PTOP.R2L.WrapDCore.emittedWrapDCall`
and `upload.rs:66` intra-call duplicate-key abort (`dupAbort`). -/
def Fwallet {S : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (stStore : StateOnlyMaskNonceStore S)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool) :
    ManySpend.Request → (Bytes → State) → PC50 → (Nat × S) → Reply WireI × (Nat × S) :=
  fun r H pc st =>
    let idx := st.1
    let s := st.2
    if dupAbort && decide (¬ keysDistinct pc) then
      (none, (idx + 1, s))
    else
      let j := Multi.lookup (compiledRows schedule) fallback r.publicInput
      let c := schedule[j.val]'j.isLt
      let res := emittedWrapDCallStep stStore c.payment c.compiled
        (avail idx) (failure idx) r.publicInput H pc s
      (res.1, (idx + 1, res.2))

/-! ## 2. Explicit Post-Retry Program `walletPostProg` (Parameterized by `prepProg`) -/

/-- Type of a `preparePackedFromView` oracle program. -/
abbrev PrepProgFn :=
  ∀ (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize),
    HonestCall.Program Bytes State
      (Result ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize))

/-- Unconditional `≤ 115` queries and `≤ 35` non-dead queries for `preparePackedFromView`. -/
theorem preparePackedFromView_obic_nonDead_35
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    OracleBoundedInCountRes
      (idLift ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize))
      (fun H => preparePackedFromView pub v H hook g)
      115 AnyQ isNonDead 35 := by
  unfold preparePackedFromView
  refine obicRes_mono (obicRes_bind (B2 := 33) (c2 := 7)
    (r1_semantic_verify_unobserved_obic_nonDead pub v.semantic)
    fun r5 => ?_) (by decide) (fun _ h => h) (fun _ h => h) (by decide)
  cases r5 with
  | Err e =>
    simp only [liftVerRes, core.result.Result.map_err,
      verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_tc_eq, bind_ok]
    exact obicRes_mono (obicRes_const _ AnyQ isNonDead)
      (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
  | Ok val2 =>
    simp only [liftVerRes, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    simp only [← bind_tc_eq]
    refine obicRes_mono (obicRes_bind (lift1 := idLift _) (B2 := 33) (c2 := 7)
      (obicRes_const _ AnyQ isNonDead) fun _ =>
      prepared_new_obic_nonDead platformWord_holds val2 v g)
      (by decide) (fun _ h => h) (fun _ h => h) (by decide)

/-- `preparePackedFromView` program with `≤ 115` queries and `≤ 35` non-dead queries. -/
def prepareViewProg35 : PrepProgFn := fun pub v hook g =>
  Classical.choose ((obicRes_iff_obic _ _ _ _ _).mp (preparePackedFromView_obic_nonDead_35 pub v hook g))

theorem evalProgram_prepareViewProg35 (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) :
    ManySpend.TraceFold.evalProgram H (prepareViewProg35 pub v hook g) =
      preparePackedFromView pub v H hook g :=
  (Classical.choose_spec ((obicRes_iff_obic _ _ _ _ _).mp (preparePackedFromView_obic_nonDead_35 pub v hook g))).1 H

theorem queries_prepareViewProg35_le (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) :
    ManySpend.FiniteTree.queries H (prepareViewProg35 pub v hook g) ≤ 115 :=
  (Classical.choose_spec ((obicRes_iff_obic _ _ _ _ _).mp (preparePackedFromView_obic_nonDead_35 pub v hook g))).2.1 H

theorem progCountQueries_prepareViewProg35_nonDead_le
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) :
    progCountQueries H isNonDead (prepareViewProg35 pub v hook g) ≤ 35 :=
  (Classical.choose_spec ((obicRes_iff_obic _ _ _ _ _).mp (preparePackedFromView_obic_nonDead_35 pub v hook g))).2.2.2 H

/-- Dead-leaf-aware `merged_merkle` program: when `canonical_scan proof = ok (Ok ())`,
uses `merged_merkle_obic_nonDead_zero` (`≤ 1,254` queries, `0` non-dead queries);
otherwise falls back to `Fix32Core.mergedMerkleProg` (unreachable after `canonical_scan`). -/
def mergedMerkleProgDead (proof : Slice U8) (p : verifier.Prepared)
    (folded_root : Array U8 32#usize) :
    HonestCall.Program Bytes State (Result (core.result.Result Unit verifier.Error)) :=
  if h : verifier.candidate.canonical_scan proof = ok (core.result.Result.Ok ()) then
    Classical.choose ((obicRes_iff_obic _ _ _ _ _).mp
      (merged_merkle_obic_nonDead_zero platformWord_holds proof p folded_root
        (canonical_scan_ok_openings platformWord_holds proof h)))
  else
    Fix32Core.mergedMerkleProg proof p folded_root

theorem evalProgram_mergedMerkleProgDead (proof : Slice U8) (p : verifier.Prepared)
    (folded_root : Array U8 32#usize) (H : Hash) :
    ManySpend.TraceFold.evalProgram H (mergedMerkleProgDead proof p folded_root) =
      verifier.candidate.one_tx.merged_merkle Asm.oracleDigest proof p folded_root H := by
  unfold mergedMerkleProgDead
  split_ifs with h
  · exact (Classical.choose_spec ((obicRes_iff_obic _ _ _ _ _).mp
      (merged_merkle_obic_nonDead_zero platformWord_holds proof p folded_root
        (canonical_scan_ok_openings platformWord_holds proof h)))).1 H
  · exact evalProgram_mergedMerkleProg proof p folded_root H

theorem queries_mergedMerkleProgDead_le (proof : Slice U8) (p : verifier.Prepared)
    (folded_root : Array U8 32#usize) (H : Hash) :
    ManySpend.FiniteTree.queries H (mergedMerkleProgDead proof p folded_root) ≤ 1254 := by
  unfold mergedMerkleProgDead
  split_ifs with h
  · exact (Classical.choose_spec ((obicRes_iff_obic _ _ _ _ _).mp
      (merged_merkle_obic_nonDead_zero platformWord_holds proof p folded_root
        (canonical_scan_ok_openings platformWord_holds proof h)))).2.1 H
  · exact queries_mergedMerkleProg_le proof p folded_root H

theorem progCountQueries_mergedMerkleProgDead_zero (proof : Slice U8) (p : verifier.Prepared)
    (folded_root : Array U8 32#usize)
    (hscan : verifier.candidate.canonical_scan proof = ok (core.result.Result.Ok ()))
    (H : Hash) :
    progCountQueries H isNonDead (mergedMerkleProgDead proof p folded_root) = 0 := by
  unfold mergedMerkleProgDead
  rw [dif_pos hscan]
  exact Nat.eq_zero_of_le_zero
    ((Classical.choose_spec ((obicRes_iff_obic _ _ _ _ _).mp
      (merged_merkle_obic_nonDead_zero platformWord_holds proof p folded_root
        (canonical_scan_ok_openings platformWord_holds proof hscan)))).2.2.2 H)

/-- Parameterized `prepare_packed` program using `prepProg`. -/
def walletPreparePackedProg (prepProg : PrepProgFn)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    HonestCall.Program Bytes State
      (Result ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize)) :=
  progBindConstRes (preparePackedParse proof) fun rv =>
    match rv with
    | core.result.Result.Ok v => prepProg pub v hook g
    | core.result.Result.Err e => .done (ok (core.result.Result.Err e, g))

/-- Parameterized `one_tx.pack` program (exact same structure as `Fix32Core.packProg`). -/
def walletPackProg (prepProg : PrepProgFn)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    HonestCall.Program Bytes State (Result (core.result.Result (alloc.vec.Vec U8) verifier.Error)) :=
  progBindConstRes (verifier.candidate.parse_shape proof) fun r =>
  progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r) fun cf =>
  match cf with
  | core.ops.control_flow.ControlFlow.Break residual =>
    .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual)
  | core.ops.control_flow.ControlFlow.Continue _ =>
    progBindConstRes (verifier.candidate.canonical_scan proof) fun r1 =>
    progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r1) fun cf1 =>
    match cf1 with
    | core.ops.control_flow.ControlFlow.Break residual =>
      .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual)
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let g := Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO
      progBindRes (walletPreparePackedProg prepProg pub proof verifier.candidate.one_tx.Hook.NONE g) fun pr2 =>
      progBindConstRes (finalSumcheckVectorsPost proof pr2.1 pr2.2) fun rvec =>
      progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch rvec) fun cfvec =>
      match cfvec with
      | core.ops.control_flow.ControlFlow.Break residual =>
        .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual)
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (p, claim, rhs2, f, relation, query) := val
        progBindRes (finalSumcheckRoundsProg p claim rhs2 f
          (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query)) fun cert =>
        .done (verifier.candidate.one_tx.pack_nodes proof p.queries (alloc.vec.Vec.deref cert))

/-- Shared post-`prepare_packed` tail of `walletVerifyProg` and `Fix32Core.verifyProg`,
parameterized by the `merged_merkle` program `mm`. -/
def walletVerifyTail (proof : Slice U8) (val : verifier.Prepared)
    (g1 : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (mm : Array U8 32#usize → HonestCall.Program Bytes State (Result (core.result.Result Unit verifier.Error))) :
    HonestCall.Program Bytes State (Result (core.result.Result Unit verifier.Error)) :=
  let hook := verifier.candidate.one_tx.Hook.NONE
  progBindConstRes (verifier.candidate.one_tx.Hook.note hook verifier.Phase.Prepare) fun _ =>
  progBindConstRes (verifier.QueryGeometry.for_range val.queries 0#usize compact.QUERIES) fun r3 =>
  progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r3) fun cf3 =>
  match cf3 with
  | core.ops.control_flow.ControlFlow.Break residual =>
    .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame verifier.Error) residual)
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    progBindConstRes compact.OFF_OPENINGS fun i =>
    progBindConstRes compact.OFF_NODES fun i1 =>
    progBindConstRes (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      proof { start := i, «end» := i1 }) fun openings =>
    progBindConstRes (verifier.candidate.one_tx.fold_sums openings val.queries
      val.rho val.alpha g1 val1 hook) fun r4 =>
    progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r4) fun cf4 =>
    match cf4 with
    | core.ops.control_flow.ControlFlow.Break residual =>
      .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame verifier.Error) residual)
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      progBindConstRes (core.cmp.PartialEq.ne.trait_default
        aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
        val2.lhs1 val2.rhs1) fun b =>
      if b then .done (ok (core.result.Result.Err verifier.Error.Query))
      else
        progBindConstRes (verifier.candidate.one_tx.relation_view proof) fun r5 =>
        progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r5) fun cf5 =>
        match cf5 with
        | core.ops.control_flow.ControlFlow.Break residual =>
          .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame verifier.Error) residual)
        | core.ops.control_flow.ControlFlow.Continue v =>
          progBindConstRes (Array.index_usize val.alpha 0#usize) fun we =>
          progBindConstRes (verifier.finish_relation_round v.round0 we val.claim 0#usize) fun r6 =>
          progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r6) fun cf6 =>
          match cf6 with
          | core.ops.control_flow.ControlFlow.Break residual =>
            .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame verifier.Error) residual)
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            progBindConstRes (Array.index_usize val.alpha 1#usize) fun we1 =>
            progBindConstRes (verifier.finish_relation_round v.round1 we1 val3 1#usize) fun r7 =>
            progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r7) fun cf7 =>
            match cf7 with
            | core.ops.control_flow.ControlFlow.Break residual =>
              .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame verifier.Error) residual)
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              progBindConstRes (verifier.candidate.one_tx.Hook.note hook
                (verifier.Phase.QueryPart 5#usize 0#u8)) fun _ =>
              progBindConstRes verifier.candidate.one_tx.format.OFF_CERTIFICATE fun i2 =>
              progBindConstRes (core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice U8) proof { start := i2 }) fun s =>
              progBindRes (finalSumcheckChecksProg val v.final_message val4 val2.rhs2 val1 s hook) fun r8 =>
              progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r8) fun cf8 =>
              match cf8 with
              | core.ops.control_flow.ControlFlow.Break residual =>
                .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame verifier.Error) residual)
              | core.ops.control_flow.ControlFlow.Continue _ =>
                progBindConstRes (verifier.candidate.one_tx.Hook.note hook verifier.Phase.Final) fun _ =>
                progBindConstRes compact.OFF_FOLDED_ROOT fun i3 =>
                progBindConstRes compact.OFF_ROUND1 fun i4 =>
                progBindConstRes (core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice U8) proof
                  { start := i3, «end» := i4 }) fun s1 =>
                progBindConstRes (core.array.TryFromArrayCopySlice.try_from 32#usize
                  core.marker.CopyU8 s1) fun r9 =>
                progBindConstRes (core.result.Result.unwrap core.fmt.DebugTryFromSliceError r9) fun folded_root =>
                progBindRes (mm folded_root) fun r10 =>
                progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r10) fun cf9 =>
                match cf9 with
                | core.ops.control_flow.ControlFlow.Break residual =>
                  .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame verifier.Error) residual)
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  .done (do
                    verifier.candidate.one_tx.Hook.note hook (verifier.Phase.Merkle 0#usize)
                    ok (core.result.Result.Ok ()))

/-- Parameterized `one_tx.verify_unobserved` program (exact same structure as `Fix32Core.verifyProg`,
using `prepProg` and `mergedMerkleProgDead`). -/
def walletVerifyProg (prepProg : PrepProgFn)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    HonestCall.Program Bytes State (Result (core.result.Result Unit verifier.Error)) :=
  let hook := verifier.candidate.one_tx.Hook.NONE
  progBindConstRes (verifier.candidate.one_tx.parse_packed_shape proof) fun r =>
  progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r) fun cf =>
  match cf with
  | core.ops.control_flow.ControlFlow.Break residual =>
    .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame verifier.Error) residual)
  | core.ops.control_flow.ControlFlow.Continue _ =>
    progBindConstRes (verifier.candidate.canonical_scan proof) fun r1 =>
    progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r1) fun cf1 =>
    match cf1 with
    | core.ops.control_flow.ControlFlow.Break residual =>
      .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame verifier.Error) residual)
    | core.ops.control_flow.ControlFlow.Continue _ =>
      progBindConstRes (verifier.candidate.one_tx.Hook.note hook verifier.Phase.Parsed) fun _ =>
      let g := Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO
      progBindRes (walletPreparePackedProg prepProg pub proof hook g) fun pr2 =>
      progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch pr2.1) fun cf2 =>
      match cf2 with
      | core.ops.control_flow.ControlFlow.Break residual =>
        .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame verifier.Error) residual)
      | core.ops.control_flow.ControlFlow.Continue val =>
        walletVerifyTail proof val pr2.2 (mergedMerkleProgDead proof val)

/-- Post-retry framing tail of `clientQuickPostFinish` (0 oracle queries). -/
def walletFrameTail
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (body : alloc.vec.Vec U8) : Result (Option (alloc.vec.Vec U8)) := do
  let i := alloc.vec.Vec.len body
  let i1 ← ProverAspis.verifier.candidate.one_tx.format.PROOF_BYTES
  if i != i1 then
    ok none
  else
    let r2 ←
      ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
        compiled.public_statement.candidate_afterstate
    match r2 with
    | core.result.Result.Ok «prefix» =>
      let s2 ← lift (Array.to_slice «prefix»)
      let proof ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
      let s3 := alloc.vec.Vec.deref body
      let proof1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 proof s3
      ok (some proof1)
    | core.result.Result.Err _ =>
      ok none

/-- Explicit post-retry program for `emittedWrapDCall` (`Reply WireI`, parameterized by `prepProg`). -/
def walletPostProg (prepProg : PrepProgFn)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (w : WireI) : HonestCall.Program Bytes State (Reply WireI) :=
  match bytesToSlice w.1.proofBytes with
  | none => .done none
  | some rawSlice =>
    let pub := WrapDCore.publicOfPayment payment compiled
    progBind (walletPackProg prepProg pub rawSlice) fun rRes =>
    match rRes.match with
    | .ok (core.result.Result.Ok body) =>
      let s1 := alloc.vec.Vec.deref body
      progBind (walletVerifyProg prepProg pub s1) fun r1Res =>
      match r1Res.match with
      | .ok (core.result.Result.Ok _) =>
        .done (extractOk (walletFrameTail compiled body)
          (fun opt =>
            match opt with
            | some framed =>
                some ((⟨w.1.statement, vecToBytes framed, w.1.usedKey⟩ : RplWire), w.2)
            | none => none)
          none)
      | _ => .done none
    | _ => .done none

/-- Pure functional post-retry reply computed by `walletPostProg` (independent of `prepProg`). -/
def walletPostReply
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (w : WireI) (H : Hash) : Reply WireI :=
  match bytesToSlice w.1.proofBytes with
  | none => none
  | some rawSlice =>
    let pub := WrapDCore.publicOfPayment payment compiled
    extractOk
      (do
        let r ← ProverAspis.verifier.candidate.one_tx.pack Asm.oracleDigest pub rawSlice H
        match r with
        | core.result.Result.Ok body =>
          let s1 := alloc.vec.Vec.deref body
          let r1 ← ProverAspis.verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub s1 H
          match r1 with
          | core.result.Result.Ok _ => walletFrameTail compiled body
          | core.result.Result.Err _ => ok none
        | core.result.Result.Err _ => ok none)
      (fun opt =>
        match opt with
        | some framed =>
            some ((⟨w.1.statement, vecToBytes framed, w.1.usedKey⟩ : RplWire), w.2)
        | none => none)
      none

/-! ## 3. Exact `evalProgram` & Query-Count Properties of `walletPostProg` -/

theorem evalProgram_walletPreparePackedProg (prepProg : PrepProgFn)
    (hprep : ∀ pub v hook g H, ManySpend.TraceFold.evalProgram H (prepProg pub v hook g) =
      preparePackedFromView pub v H hook g)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) :
    ManySpend.TraceFold.evalProgram H (walletPreparePackedProg prepProg pub proof hook g) =
      ManySpend.TraceFold.evalProgram H (preparePackedProg pub proof hook g) := by
  unfold walletPreparePackedProg preparePackedProg
  simp only [evalProgram_progBindConstRes]
  congr 1; funext rv
  cases rv with
  | Err e => rfl
  | Ok v => rw [hprep, evalProgram_prepareViewProg]

theorem evalProgram_walletPackProg (prepProg : PrepProgFn)
    (hprep : ∀ pub v hook g H, ManySpend.TraceFold.evalProgram H (prepProg pub v hook g) =
      preparePackedFromView pub v H hook g)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (H : Hash) :
    ManySpend.TraceFold.evalProgram H (walletPackProg prepProg pub proof) =
      ProverAspis.verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H := by
  rw [← evalProgram_packProg pub proof H]
  unfold walletPackProg packProg
  simp only [evalProgram_progBindConstRes, evalProgram_progBindRes]
  congr 1; funext r; congr 1; funext cf
  cases cf with
  | Break _ => rfl
  | Continue _ =>
    simp only [evalProgram_progBindConstRes, evalProgram_progBindRes]
    congr 1; funext r1; congr 1; funext cf1
    cases cf1 with
    | Break _ => rfl
    | Continue _ =>
      simp only [evalProgram_progBindConstRes, evalProgram_progBindRes]
      rw [evalProgram_walletPreparePackedProg prepProg hprep]
      rfl

private theorem evalProgram_walletVerifyTail
    (proof : Slice U8) (val : verifier.Prepared)
    (g1 : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (mm1 mm2 : Array U8 32#usize → HonestCall.Program Bytes State (Result (core.result.Result Unit verifier.Error)))
    (H : Hash)
    (hmm : ∀ fr, ManySpend.TraceFold.evalProgram H (mm1 fr) = ManySpend.TraceFold.evalProgram H (mm2 fr)) :
    ManySpend.TraceFold.evalProgram H (walletVerifyTail proof val g1 mm1) =
      ManySpend.TraceFold.evalProgram H (walletVerifyTail proof val g1 mm2) := by
  have hstep : ∀ {α : Type} (m : Result α)
      (f1 f2 : α → HonestCall.Program Bytes State (Result (core.result.Result Unit verifier.Error))),
      (∀ a, ManySpend.TraceFold.evalProgram H (f1 a) = ManySpend.TraceFold.evalProgram H (f2 a)) →
      ManySpend.TraceFold.evalProgram H (progBindConstRes m f1) =
        ManySpend.TraceFold.evalProgram H (progBindConstRes m f2) := fun m f1 f2 hf => by
    rw [evalProgram_progBindConstRes, evalProgram_progBindConstRes]
    congr 1; funext a; exact hf a
  have hbind : ∀ {α : Type} (p : HonestCall.Program Bytes State (Result α))
      (f1 f2 : α → HonestCall.Program Bytes State (Result (core.result.Result Unit verifier.Error))),
      (∀ a, ManySpend.TraceFold.evalProgram H (f1 a) = ManySpend.TraceFold.evalProgram H (f2 a)) →
      ManySpend.TraceFold.evalProgram H (progBindRes p f1) =
        ManySpend.TraceFold.evalProgram H (progBindRes p f2) := fun p f1 f2 hf => by
    rw [evalProgram_progBindRes, evalProgram_progBindRes]
    congr 1; funext a; exact hf a
  unfold walletVerifyTail
  refine hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun cf3 => ?_
  cases cf3 with
  | Break _ => rfl
  | Continue val1 =>
    refine hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun _ =>
      hstep _ _ _ fun _ => hstep _ _ _ fun cf4 => ?_
    cases cf4 with
    | Break _ => rfl
    | Continue val2 =>
      refine hstep _ _ _ fun b => ?_
      split
      · rfl
      · refine hstep _ _ _ fun _ => hstep _ _ _ fun cf5 => ?_
        cases cf5 with
        | Break _ => rfl
        | Continue v =>
          refine hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun cf6 => ?_
          cases cf6 with
          | Break _ => rfl
          | Continue val3 =>
            refine hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun cf7 => ?_
            cases cf7 with
            | Break _ => rfl
            | Continue val4 =>
              refine hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun s =>
                hbind _ _ _ fun _ => hstep _ _ _ fun cf8 => ?_
              cases cf8 with
              | Break _ => rfl
              | Continue _ =>
                refine hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun _ =>
                  hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun folded_root => ?_
                rw [evalProgram_progBindRes, evalProgram_progBindRes, hmm folded_root]

theorem evalProgram_walletVerifyProg (prepProg : PrepProgFn)
    (hprep : ∀ pub v hook g H, ManySpend.TraceFold.evalProgram H (prepProg pub v hook g) =
      preparePackedFromView pub v H hook g)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (H : Hash) :
    ManySpend.TraceFold.evalProgram H (walletVerifyProg prepProg pub proof) =
      ProverAspis.verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub proof H := by
  have hstep : ∀ {α : Type} (m : Result α)
      (f1 f2 : α → HonestCall.Program Bytes State (Result (core.result.Result Unit verifier.Error))),
      (∀ a, ManySpend.TraceFold.evalProgram H (f1 a) = ManySpend.TraceFold.evalProgram H (f2 a)) →
      ManySpend.TraceFold.evalProgram H (progBindConstRes m f1) =
        ManySpend.TraceFold.evalProgram H (progBindConstRes m f2) := fun m f1 f2 hf => by
    rw [evalProgram_progBindConstRes, evalProgram_progBindConstRes]
    congr 1; funext a; exact hf a
  have hbind : ∀ {α : Type} (p1 p2 : HonestCall.Program Bytes State (Result α))
      (f1 f2 : α → HonestCall.Program Bytes State (Result (core.result.Result Unit verifier.Error))),
      ManySpend.TraceFold.evalProgram H p1 = ManySpend.TraceFold.evalProgram H p2 →
      (∀ a, ManySpend.TraceFold.evalProgram H (f1 a) = ManySpend.TraceFold.evalProgram H (f2 a)) →
      ManySpend.TraceFold.evalProgram H (progBindRes p1 f1) =
        ManySpend.TraceFold.evalProgram H (progBindRes p2 f2) := fun p1 p2 f1 f2 hp hf => by
    rw [evalProgram_progBindRes, evalProgram_progBindRes, hp]
    congr 1; funext a; exact hf a
  rw [← evalProgram_verifyProg pub proof H]
  unfold walletVerifyProg verifyProg
  refine hstep _ _ _ fun _ => hstep _ _ _ fun cf => ?_
  cases cf with
  | Break _ => rfl
  | Continue _ =>
    refine hstep _ _ _ fun _ => hstep _ _ _ fun cf1 => ?_
    cases cf1 with
    | Break _ => rfl
    | Continue _ =>
      refine hstep _ _ _ fun _ =>
        hbind _ _ _ _ (evalProgram_walletPreparePackedProg prepProg hprep _ _ _ _ H) fun pr2 =>
        hstep _ _ _ fun cf2 => ?_
      cases cf2 with
      | Break _ => rfl
      | Continue val =>
        unfold walletVerifyTail
        refine hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun cf3 => ?_
        cases cf3 with
        | Break _ => rfl
        | Continue val1 =>
          refine hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun _ =>
            hstep _ _ _ fun _ => hstep _ _ _ fun cf4 => ?_
          cases cf4 with
          | Break _ => rfl
          | Continue val2 =>
            refine hstep _ _ _ fun b => ?_
            split
            · rfl
            · refine hstep _ _ _ fun _ => hstep _ _ _ fun cf5 => ?_
              cases cf5 with
              | Break _ => rfl
              | Continue v =>
                refine hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun cf6 => ?_
                cases cf6 with
                | Break _ => rfl
                | Continue val3 =>
                  refine hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun cf7 => ?_
                  cases cf7 with
                  | Break _ => rfl
                  | Continue val4 =>
                    refine hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun s =>
                      hbind _ _ _ _ rfl fun _ => hstep _ _ _ fun cf8 => ?_
                    cases cf8 with
                    | Break _ => rfl
                    | Continue _ =>
                      refine hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun _ =>
                        hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun folded_root =>
                        hbind _ _ _ _ (by rw [evalProgram_mergedMerkleProgDead, evalProgram_mergedMerkleProg]) fun _ => rfl

theorem evalProgram_walletPostProg (prepProg : PrepProgFn)
    (hprep : ∀ pub v hook g H, ManySpend.TraceFold.evalProgram H (prepProg pub v hook g) =
      preparePackedFromView pub v H hook g)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (w : WireI) (H : Hash) :
    ManySpend.TraceFold.evalProgram H (walletPostProg prepProg payment compiled w) =
      walletPostReply payment compiled w H := by
  unfold walletPostProg walletPostReply
  cases hbs : bytesToSlice w.1.proofBytes with
  | none => rfl
  | some rawSlice =>
    dsimp only
    rw [evalProgram_progBind, evalProgram_walletPackProg prepProg hprep]
    cases hpack : ProverAspis.verifier.candidate.one_tx.pack Asm.oracleDigest
        (WrapDCore.publicOfPayment payment compiled) rawSlice H with
    | vis i k =>
      obtain ⟨e, he⟩ := result_vis_eq_fail i k
      rw [he]
      simp only [Result.match.fail, bind_tc_eq, bind_fail, extractOk_fail_local,
        ManySpend.TraceFold.evalProgram]
    | div =>
      simp only [Result.match.div, bind_tc_eq, bind_div, extractOk_div_local,
        ManySpend.TraceFold.evalProgram]
    | ret r =>
      simp only [Result.match.ok, bind_tc_eq, bind_ok]
      cases r with
      | Err _ => simp only [extractOk_ok_local, ManySpend.TraceFold.evalProgram]
      | Ok body =>
        dsimp only
        rw [evalProgram_progBind, evalProgram_walletVerifyProg prepProg hprep]
        cases hver : ProverAspis.verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest
            (WrapDCore.publicOfPayment payment compiled) (alloc.vec.Vec.deref body) H with
        | vis i k =>
          obtain ⟨e, he⟩ := result_vis_eq_fail i k
          rw [he]
          simp only [Result.match.fail, bind_fail, extractOk_fail_local,
            ManySpend.TraceFold.evalProgram]
        | div =>
          simp only [Result.match.div, bind_div, extractOk_div_local,
            ManySpend.TraceFold.evalProgram]
        | ret r1 =>
          simp only [Result.match.ok, bind_ok]
          cases r1 with
          | Err _ => simp only [extractOk_ok_local, ManySpend.TraceFold.evalProgram]
          | Ok _ => rfl

theorem queries_walletPreparePackedProg_le (prepProg : PrepProgFn)
    (hprepQ : ∀ pub v hook g H, ManySpend.FiniteTree.queries H (prepProg pub v hook g) ≤ 115)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) :
    ManySpend.FiniteTree.queries H (walletPreparePackedProg prepProg pub proof hook g) ≤ 115 := by
  unfold walletPreparePackedProg
  refine queries_progBindConstRes_le H _ _ fun rv _ => ?_
  cases rv with
  | Err _ => simp [ManySpend.FiniteTree.queries]
  | Ok v => exact hprepQ pub v hook g H

theorem queries_walletPackProg_le (prepProg : PrepProgFn)
    (hprepQ : ∀ pub v hook g H, ManySpend.FiniteTree.queries H (prepProg pub v hook g) ≤ 115)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (H : Hash) :
    ManySpend.FiniteTree.queries H (walletPackProg prepProg pub proof) ≤ 136 := by
  unfold walletPackProg
  refine queries_progBindConstRes_le H _ _ fun _ _ =>
    queries_progBindConstRes_le H _ _ fun cf _ => ?_
  cases cf with
  | Break _ => simp [ManySpend.FiniteTree.queries]
  | Continue _ =>
    refine queries_progBindConstRes_le H _ _ fun _ _ =>
      queries_progBindConstRes_le H _ _ fun cf1 _ => ?_
    cases cf1 with
    | Break _ => simp [ManySpend.FiniteTree.queries]
    | Continue _ =>
      refine queries_progBindRes_le_of H _ _ (B1 := 115) (B2 := 21) (by omega)
        (queries_walletPreparePackedProg_le prepProg hprepQ _ _ _ _ H) fun pr2 _ =>
        queries_progBindConstRes_le H _ _ fun _ _ =>
        queries_progBindConstRes_le H _ _ fun cfvec _ => ?_
      cases cfvec with
      | Break _ => simp [ManySpend.FiniteTree.queries]
      | Continue val =>
        rcases val with ⟨p, claim, rhs2, f, relation, query⟩
        exact queries_progBindRes_le_of H _ _ (B1 := 21) (B2 := 0) (by omega)
          (queries_finalSumcheckRoundsProg_le p claim rhs2 f
            (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query) H)
          fun _ _ => by simp [ManySpend.FiniteTree.queries]

theorem queries_walletVerifyProg_le (prepProg : PrepProgFn)
    (hprepQ : ∀ pub v hook g H, ManySpend.FiniteTree.queries H (prepProg pub v hook g) ≤ 115)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (H : Hash) :
    ManySpend.FiniteTree.queries H (walletVerifyProg prepProg pub proof) ≤ 1390 := by
  unfold walletVerifyProg walletVerifyTail
  refine queries_progBindConstRes_le H _ _ fun _ _ =>
    queries_progBindConstRes_le H _ _ fun cf _ => ?_
  cases cf with
  | Break _ => simp [ManySpend.FiniteTree.queries]
  | Continue _ =>
    refine queries_progBindConstRes_le H _ _ fun _ _ =>
      queries_progBindConstRes_le H _ _ fun cf1 _ => ?_
    cases cf1 with
    | Break _ => simp [ManySpend.FiniteTree.queries]
    | Continue _ =>
      refine queries_progBindConstRes_le H _ _ fun _ _ =>
        queries_progBindRes_le_of H _ _ (B1 := 115) (B2 := 1275) (by omega)
          (queries_walletPreparePackedProg_le prepProg hprepQ _ _ _ _ H) fun pr2 _ =>
        queries_progBindConstRes_le H _ _ fun cf2 _ => ?_
      cases cf2 with
      | Break _ => simp [ManySpend.FiniteTree.queries]
      | Continue val =>
        refine queries_progBindConstRes_le H _ _ fun _ _ =>
          queries_progBindConstRes_le H _ _ fun _ _ =>
          queries_progBindConstRes_le H _ _ fun cf3 _ => ?_
        cases cf3 with
        | Break _ => simp [ManySpend.FiniteTree.queries]
        | Continue val1 =>
          refine queries_progBindConstRes_le H _ _ fun _ _ =>
            queries_progBindConstRes_le H _ _ fun _ _ =>
            queries_progBindConstRes_le H _ _ fun _ _ =>
            queries_progBindConstRes_le H _ _ fun _ _ =>
            queries_progBindConstRes_le H _ _ fun cf4 _ => ?_
          cases cf4 with
          | Break _ => simp [ManySpend.FiniteTree.queries]
          | Continue val2 =>
            refine queries_progBindConstRes_le H _ _ fun b _ => ?_
            split
            · simp [ManySpend.FiniteTree.queries]
            · refine queries_progBindConstRes_le H _ _ fun _ _ =>
                queries_progBindConstRes_le H _ _ fun cf5 _ => ?_
              cases cf5 with
              | Break _ => simp [ManySpend.FiniteTree.queries]
              | Continue v =>
                refine queries_progBindConstRes_le H _ _ fun _ _ =>
                  queries_progBindConstRes_le H _ _ fun _ _ =>
                  queries_progBindConstRes_le H _ _ fun cf6 _ => ?_
                cases cf6 with
                | Break _ => simp [ManySpend.FiniteTree.queries]
                | Continue val3 =>
                  refine queries_progBindConstRes_le H _ _ fun _ _ =>
                    queries_progBindConstRes_le H _ _ fun _ _ =>
                    queries_progBindConstRes_le H _ _ fun cf7 _ => ?_
                  cases cf7 with
                  | Break _ => simp [ManySpend.FiniteTree.queries]
                  | Continue val4 =>
                    refine queries_progBindConstRes_le H _ _ fun _ _ =>
                      queries_progBindConstRes_le H _ _ fun _ _ =>
                      queries_progBindConstRes_le H _ _ fun s _ =>
                      queries_progBindRes_le_of H _ _ (B1 := 21) (B2 := 1254) (by omega)
                        (queries_finalSumcheckChecksProg_le val v.final_message val4 val2.rhs2 val1 s _ H)
                        fun _ _ =>
                      queries_progBindConstRes_le H _ _ fun cf8 _ => ?_
                    cases cf8 with
                    | Break _ => simp [ManySpend.FiniteTree.queries]
                    | Continue _ =>
                      refine queries_progBindConstRes_le H _ _ fun _ _ =>
                        queries_progBindConstRes_le H _ _ fun _ _ =>
                        queries_progBindConstRes_le H _ _ fun _ _ =>
                        queries_progBindConstRes_le H _ _ fun _ _ =>
                        queries_progBindConstRes_le H _ _ fun _ _ =>
                        queries_progBindConstRes_le H _ _ fun folded_root _ =>
                        queries_progBindRes_le_of H _ _ (B1 := 1254) (B2 := 0) (by omega)
                          (queries_mergedMerkleProgDead_le proof val folded_root H) fun _ _ =>
                        queries_progBindConstRes_le H _ _ fun cf9 _ => ?_
                      cases cf9 <;> simp [ManySpend.FiniteTree.queries]

theorem queries_walletPostProg_le (prepProg : PrepProgFn)
    (hprepQ : ∀ pub v hook g H, ManySpend.FiniteTree.queries H (prepProg pub v hook g) ≤ 115)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (w : WireI) (H : Hash) :
    ManySpend.FiniteTree.queries H (walletPostProg prepProg payment compiled w) ≤ pubFinishQueriesCore := by
  unfold walletPostProg
  cases bytesToSlice w.1.proofBytes with
  | none => simp [ManySpend.FiniteTree.queries]
  | some rawSlice =>
    dsimp only
    rw [queries_progBind]
    have h1 := queries_walletPackProg_le prepProg hprepQ (WrapDCore.publicOfPayment payment compiled) rawSlice H
    have h2 : ManySpend.FiniteTree.queries H
        (match (ManySpend.TraceFold.evalProgram H (walletPackProg prepProg
            (WrapDCore.publicOfPayment payment compiled) rawSlice)).match with
         | .ok (core.result.Result.Ok body) =>
           progBind (walletVerifyProg prepProg (WrapDCore.publicOfPayment payment compiled)
             (alloc.vec.Vec.deref body)) fun r1Res =>
           match r1Res.match with
           | .ok (core.result.Result.Ok _) =>
             .done (extractOk (walletFrameTail compiled body)
               (fun opt => match opt with
                 | some framed => some ((⟨w.1.statement, vecToBytes framed, w.1.usedKey⟩ : RplWire), w.2)
                 | none => none) none)
           | _ => .done none
         | _ => .done none) ≤ 1390 := by
      cases (ManySpend.TraceFold.evalProgram H (walletPackProg prepProg
          (WrapDCore.publicOfPayment payment compiled) rawSlice)).match with
      | ok r =>
        cases r with
        | Err _ => simp [ManySpend.FiniteTree.queries]
        | Ok body =>
          rw [queries_progBind]
          have hv := queries_walletVerifyProg_le prepProg hprepQ
            (WrapDCore.publicOfPayment payment compiled) (alloc.vec.Vec.deref body) H
          have htail : ∀ res : Result (core.result.Result Unit verifier.Error),
              ManySpend.FiniteTree.queries H
                (match res.match with
                 | .ok (core.result.Result.Ok _) =>
                   .done (extractOk (walletFrameTail compiled body)
                     (fun opt => match opt with
                       | some framed => some ((⟨w.1.statement, vecToBytes framed, w.1.usedKey⟩ : RplWire), w.2)
                       | none => none) none)
                 | _ => .done none) = 0 := by
            intro res; cases res.match with
            | ok r1 => cases r1 <;> rfl
            | vis _ _ => rfl
            | div => rfl
          rw [htail]; omega
      | vis _ _ => simp [ManySpend.FiniteTree.queries]
      | div => simp [ManySpend.FiniteTree.queries]
    rw [pubFinishQueriesCore_eq]
    exact (Nat.add_le_add h1 h2).trans (by decide)

/-! ## 4. Exact Factorization of `emittedWrapDCall` Through Core Retry + `walletPostReply` -/

theorem emittedWrapDPostRetryStore_eq_core {S : Type}
    (stStore : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : S) :
    emittedWrapDPostRetryStore stStore payment compiled available failure H pc store =
    (emittedRetryReplyAndStoreGen stStore
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      (I3.publicOf32 payment compiled) compiled available failure x H pc store).2 := by
  obtain ⟨wpub, hwpub, hto⟩ := wrapD_public_of_eq_publicOfPayment payment compiled
  have hpubEq : WrapDCore.publicOfPayment payment compiled = I3.publicOf32 payment compiled := by
    cases payment <;> rfl
  unfold emittedWrapDPostRetryStore emittedRetryReplyAndStoreGen Asm.initPublicationSecrets
  simp only [hwpub, bind_tc_eq, bind_ok]
  rw [wrapD_retry_eq_clientQuick (Asm.callEntropy available failure) stStore
    (WrapDCore.publicOfPayment payment compiled) compiled H store (Asm.sourceCallerKeys pc)
    (Asm.initialCallEntropy pc) wpub hto, hpubEq]
  cases hcore :
      prover.prove_masked_retrying_from_timed_with_digest
        Asm.oracleDigest
        (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          (Asm.callEntropy available failure))
        stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 payment compiled) compiled ProverAspis.transport.Variant.S2
        H store { keys := Asm.sourceCallerKeys pc, entered := 0#usize, entropy := Asm.initialCallEntropy pc } () with
  | vis i k =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k
    rw [he]
    simp only [mapRes, bind_fail, extractOk_fail_local]
  | div =>
    simp only [mapRes, bind_div, extractOk_div_local]
  | ret quad =>
    rcases quad with ⟨res, store1, prov, chk1⟩
    simp only [mapRes, bind_ok, Aeneas.Std.uncurry_apply_pair, extractOk_ok_local, id]

theorem emittedWrapDReply_eq_walletPostReply {S : Type}
    (stStore : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : S) :
    (emittedWrapDReplyAndStore stStore payment compiled available failure x H pc store).1 =
      match (emittedRetryReplyAndStoreGen stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 payment compiled) compiled available failure x H pc store).1 with
      | none => none
      | some w => walletPostReply payment compiled w H := by
  have hpubEq : WrapDCore.publicOfPayment payment compiled = I3.publicOf32 payment compiled := by
    cases payment <;> rfl
  unfold emittedWrapDReplyAndStore emittedRetryReplyAndStoreGen Asm.initPublicationSecrets
  rw [wrapD_eq_clientQuick_retry_then_post (Asm.callEntropy available failure) stStore
    payment compiled store (Asm.initialCallEntropy pc) H (Asm.sourceCallerKeys pc), hpubEq]
  cases hcore :
      prover.prove_masked_retrying_from_timed_with_digest
        Asm.oracleDigest
        (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          (Asm.callEntropy available failure))
        stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 payment compiled) compiled ProverAspis.transport.Variant.S2
        H store { keys := Asm.sourceCallerKeys pc, entered := 0#usize, entropy := Asm.initialCallEntropy pc } () with
  | vis i k =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k
    rw [he]
    simp only [bind_fail, extractOk_fail_local]
  | div =>
    simp only [bind_div, extractOk_div_local]
  | ret quad =>
    rcases quad with ⟨res, store1, prov, chk1⟩
    simp only [bind_ok, Aeneas.Std.uncurry_apply_pair, extractOk_ok_local]
    cases res with
    | Err err =>
      simp only [mapRes_ok, WrapD.Bridge.mapCoreResult, extractOk_ok_local]
    | Ok rp0 =>
      obtain ⟨_, hlo, hhi⟩ := PTOP.R2L.WrapDCore.retrying_pub_entered_and_bounds
        Asm.oracleDigest (Asm.callEntropy available failure) stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 payment compiled) compiled H store
        { keys := Asm.sourceCallerKeys pc, entered := 0#usize, entropy := Asm.initialCallEntropy pc } ()
        rp0 store1 prov chk1 hcore
      have hsel_val : (Std.Usize.wrapping_sub rp0.attempts 1#usize).val = rp0.attempts.val - 1 := by
        have hlt : rp0.attempts.val < 2 ^ System.Platform.numBits := rp0.attempts.hBounds
        have h1 : (1#usize).val = 1 := by decide
        have hbv : (Std.Usize.wrapping_sub rp0.attempts 1#usize).val =
            (2 ^ System.Platform.numBits - (1#usize).val + rp0.attempts.val) %
              2 ^ System.Platform.numBits := by
          unfold Std.Usize.wrapping_sub UScalar.wrapping_sub
          simp only [UScalar.val, BitVec.toNat_sub]; rfl
        rw [hbv, h1]
        have heq : 2 ^ System.Platform.numBits - 1 + rp0.attempts.val =
            (rp0.attempts.val - 1) + 2 ^ System.Platform.numBits := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hbs : bytesToSlice (vecToBytes rp0.proof) = some (alloc.vec.Vec.deref rp0.proof) :=
        AspisRRPageOut.bytesToSlice_vecToBytes rp0.proof
      unfold clientQuickPostFinish walletPostReply
      dsimp only
      rw [hbs, hpubEq]
      simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
      cases hpack : ProverAspis.verifier.candidate.one_tx.pack Asm.oracleDigest
          (I3.publicOf32 payment compiled) (alloc.vec.Vec.deref rp0.proof) H with
      | vis i k =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k
        rw [he]
        simp only [mapRes, bind_fail, extractOk_fail_local]
      | div =>
        simp only [mapRes, bind_div, extractOk_div_local]
      | ret rpack =>
        simp only [bind_tc_eq, bind_ok]
        cases rpack with
        | Err err =>
          simp only [mapRes_ok, WrapD.Bridge.mapCoreResult, extractOk_ok_local]
        | Ok body =>
          dsimp only
          cases hver : ProverAspis.verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest
              (I3.publicOf32 payment compiled) (alloc.vec.Vec.deref body) H with
          | vis i k =>
            obtain ⟨e, he⟩ := result_vis_eq_fail i k
            rw [he]
            simp only [mapRes, bind_fail, extractOk_fail_local]
          | div =>
            simp only [mapRes, bind_div, extractOk_div_local]
          | ret rver =>
            simp only [bind_tc_eq, bind_ok]
            cases rver with
            | Err err =>
              simp only [mapRes_ok, WrapD.Bridge.mapCoreResult, extractOk_ok_local]
            | Ok _ =>
              unfold walletFrameTail
              simp only [bind_tc_eq]
              cases hpb : ProverAspis.verifier.candidate.one_tx.format.PROOF_BYTES with
              | vis i k =>
                obtain ⟨e, he⟩ := result_vis_eq_fail i k
                rw [he]; simp only [mapRes, bind_fail, extractOk_fail_local]
              | div => simp only [mapRes, bind_div, extractOk_div_local]
              | ret i1 =>
                simp only [bind_ok]
                split_ifs with hne
                · simp only [mapRes_ok, WrapD.Bridge.mapCoreResult, extractOk_ok_local]
                · cases henc : ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
                      compiled.public_statement.candidate_afterstate with
                  | vis i k =>
                    obtain ⟨e, he⟩ := result_vis_eq_fail i k
                    rw [he]; simp only [mapRes, bind_fail, extractOk_fail_local]
                  | div => simp only [mapRes, bind_div, extractOk_div_local]
                  | ret r2 =>
                    simp only [bind_ok]
                    cases r2 with
                    | Err err =>
                      simp only [mapRes_ok, WrapD.Bridge.mapCoreResult, extractOk_ok_local]
                    | Ok pref =>
                      simp only [Aeneas.Std.lift, bind_ok]
                      cases htv : alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice pref) with
                      | vis i k =>
                        obtain ⟨e, he⟩ := result_vis_eq_fail i k
                        rw [he]; simp only [mapRes, bind_fail, extractOk_fail_local]
                      | div => simp only [mapRes, bind_div, extractOk_div_local]
                      | ret proof0 =>
                        simp only [bind_ok]
                        cases hext : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 proof0 (alloc.vec.Vec.deref body) with
                        | vis i k =>
                          obtain ⟨e, he⟩ := result_vis_eq_fail i k
                          rw [he]; simp only [mapRes, bind_fail, extractOk_fail_local]
                        | div => simp only [mapRes, bind_div, extractOk_div_local]
                        | ret proof1 =>
                          simp only [bind_tc_eq, bind_ok, mapRes_ok, WrapD.Bridge.mapCoreResult,
                            WrapD.Bridge.fromProverPublication, extractOk_ok_local, hsel_val]

theorem Fwallet_eq_composed {S : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (stStore : StateOnlyMaskNonceStore S)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (r : ManySpend.Request) (H : Bytes → State) (pc : PC50) (st : Nat × S) :
    Fwallet schedule fallback stStore avail failure dupAbort r H pc st =
    (let idx := st.1; let s := st.2
     if dupAbort && decide (¬ keysDistinct pc) then (none, (idx + 1, s))
     else
       let j := Multi.lookup (compiledRows schedule) fallback r.publicInput
       let c := schedule[j.val]'j.isLt
       let coreRes := emittedRetryReplyAndStoreGen stStore
         prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
         (I3.publicOf32 c.payment c.compiled) c.compiled
         (avail idx) (failure idx) r.publicInput H pc s
       let rep : Reply WireI :=
         match coreRes.1 with
         | none => none
         | some w => walletPostReply c.payment c.compiled w H
       (rep, (idx + 1, coreRes.2))) := by
  unfold Fwallet emittedWrapDCallStep
  dsimp only
  split_ifs with h
  · rfl
  · congr 1
    · exact emittedWrapDReply_eq_walletPostReply stStore _ _ (avail st.1) (failure st.1) r.publicInput H pc st.2
    · congr 1
      exact emittedWrapDPostRetryStore_eq_core stStore _ _ (avail st.1) (failure st.1) r.publicInput H pc st.2

/-! ## 5. Single-Step & Full-Campaign Equivalence for `Fwallet` -/

theorem Fwallet_fresh_nz_step {S UA : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    
    
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (idx : Nat)
    (r : ManySpend.Request)
    (hallow : Allowed (Multi.schedulePolicy (compiledRows schedule) entry) r)
    (H : Bytes → State) (pc : PC50) (s : S) (stM : NonceStore)
    (hfresh : BatchFresh (seen s ∪ pairStoreSeen stM) pc)
    (hnz : BatchNonZeroTape0 pc) :
    let rows := compiledRows schedule
    let j := Multi.lookup rows fallback r.publicInput
    let c := schedule[j.val]'j.isLt
    let rC := min (rngCap idx) (aCap A)
    let sC := storeCapFrom ioOk ioNext 8 (availState s)
    let resP := Fwallet schedule fallback stStore avail failure dupAbort r H pc (idx, s)
    let resM := FmodelAllSlots rows fallback entry
      (payloadSerializer compactProofVecOfPublication) r H pc stM
    let visCore := truncateReply (min rC sC) resM.1
    resP.1 = (match visCore with | none => none | some w => walletPostReply c.payment c.compiled w H) ∧
    resP.2.1 = idx + 1 ∧
    availState resP.2.2 = nextAvailState ioNext rC sC resM.1 (availState s) ∧
    seen resP.2.2 ⊆ seen s ∪ batchNonces pc ∧
    pairStoreSeen resM.2 ⊆ pairStoreSeen stM ∪ batchNonces pc := by
  intro rows j c rC sC resP resM visCore
  have mapRow : I3.StdArrayMapPointwise19 := stdArrayMapPointwise19_of_arrayMapProver harrayMap
  have hmap : Pin3Con.StdArrayMapTotal := stdArrayMapTotal_of_arrayMapProver harrayMap
  have hmapQ : ArrayMapQueryWords8 := arrayMapQueryWords8_of_arrayMapProver harrayMap
  have hkd : keysDistinct pc := keysDistinct_of_batchFresh hfresh
  have hdupF : (dupAbort && decide (¬ keysDistinct pc)) = false := by simp [hkd]
  have hj : j = entry r.note := Multi.allowed_lookup rows fallback entry distinct r hallow
  have hx : r.publicInput = (rows j).publicInput := by rw [hallow.2, hj]
  have hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)) = true := by
    have h1 : sourcePublicCheck (rows j).publicInput = true := hx ▸ hallow.1
    exact h1
  have hvalid : WitnessValid Compile.maskPivot (compiledRow c).protocol.g
      (compiledRow c).protocol.base (protocolLayout (compiledRow c).protocol)
      (compiledRow c).protocol.words (compiledRow c).protocol.tower
      (compiledRow c).protocol.terminal (compiledRow c).publicInput (compiledRow c).witness := by
    have hv := side.familyValid r hallow
    dsimp only [Multi.scheduleFamily] at hv
    rw [← hj] at hv
    change WitnessValid Compile.maskPivot (rows j).protocol.g (rows j).protocol.base
      (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
      (rows j).protocol.terminal r.publicInput (rows j).witness at hv
    rw [hx] at hv
    exact hv
  have hcex := weakReserve_of_i2 (i2_tryReserveContents_of_c contents_exact)
  have hGlueAlloc : PTOP.R2L.Glue.Stage4AllocSuccess :=
    halloc.toGlue platformWord_holds hrev hcex
  have hlive := PTOP.R2L.Fix32.oneCall_live_step_general c stStore seen availState ioOk ioNext wc
    platformWord_holds   mapRow  hcex reserve72 
    hco htz    hrange hpair  sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr
     hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec 
    wrap32 wrap64 row32 row64 hasref32 hAlloc57 hGlueAlloc havail8
    A (haw j) (hae j) (returned j) (htg j) (hA j) hwf hvalid
    (rngCap idx) (avail idx) (havBelow idx) (havFail idx) (failure idx)
    r.publicInput H pc s stM hfresh hnz
  have hfem := Femitted_eq_FmodelAllSlots schedule fallback entry distinct modelNonceStore
    platformWord_holds   mapRow  (i2_tryReserveContents_of_c contents_exact) reserve72 
    hco htz    hrange hpair  sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr
     hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec 
    wrap32 wrap64 row32 row64 hasref32 modelNonceStore_res_agree
    hAlloc57 hGlueAlloc havail8 haw hae returned htg hg4 (fun _ => failure idx) r hallow H pc stM
  have hmod := emittedRetryReplyAndStore_eq_model_quick_allSlots c modelNonceStore
    platformWord_holds   mapRow  hcex reserve72 
    hco htz    hrange hpair  sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr
     hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec 
    wrap32 wrap64 row32 row64 hasref32 modelNonceStore_res_agree
    hAlloc57 hGlueAlloc havail8 (haw j) (hae j) (returned j) (htg j) (failure idx)
    r.publicInput H pc stM
  have hresM_eq : resM =
      (let z := AspisV8R19.MemoizedProgramLaw.eval H
        (honestCallGuarded21
          (withCoins50 { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc) stM)
       (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) r.publicInput pc z.2, z.2.store)) := by
    change FmodelAllSlots rows fallback entry (payloadSerializer compactProofVecOfPublication) r H pc stM = _
    rw [← hfem]
    exact hmod
  have hcomp := Fwallet_eq_composed schedule fallback stStore avail failure dupAbort r H pc (idx, s)
  have hresP_eq : resP =
      (let coreRes := emittedRetryReplyAndStoreGen stStore
         prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
         (I3.publicOf32 c.payment c.compiled) c.compiled
         (avail idx) (failure idx) r.publicInput H pc s
       (match coreRes.1 with
        | none => none
        | some w => walletPostReply c.payment c.compiled w H,
        (idx + 1, coreRes.2))) := by
    dsimp only [resP]
    rw [hcomp]
    simp only [hdupF, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hchk :
      emittedRetryReplyAndStoreGen stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 c.payment c.compiled) c.compiled (avail idx) (failure idx) r.publicInput H pc s =
      emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
        (I3.publicOf32 c.payment c.compiled) c.compiled (avail idx) (failure idx) r.publicInput H pc s := by
    unfold emittedRetryReplyAndStoreGen
    rw [emitted_nonDegenerateCheck_eq_nonDegenerateCheckInst]
  rw [hresP_eq, hchk, hresM_eq]
  rcases hlive with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, rfl, h2, h3, h4⟩
  dsimp only [visCore]
  rw [hresM_eq, h1]
  rfl

private theorem trace_bind_run_local {Public Request Publication Q A Ctx α β : Type}
    (t : Trace Public Request Publication Q A Ctx α)
    (k : α → Trace Public Request Publication Q A Ctx β) (H : Q → A) :
    (t.bind k).run H =
      let r1 := t.run H
      let r2 := (k r1.1).run H
      (r2.1, r1.2 ++ r2.2) := by
  induction t with
  | done a => rfl
  | read o q next ih => simp only [Trace.bind, Trace.run, ih]; rfl
  | mark e next ih => simp only [Trace.bind, Trace.run, ih]; rfl

theorem fnLog_wallet_logsMatch_allSlots_of_keysFresh_nz {S UA W : Type}
    (postProg : CompiledPayment → WireI → HonestCall.Program Bytes State (Reply WireI))
    (hpostEval : ∀ (c : CompiledPayment) (w : WireI) (H : Bytes → State),
      ManySpend.TraceFold.evalProgram H (postProg c w) = walletPostReply c.payment c.compiled w H)
    (hpostQ : ∀ (c : CompiledPayment) (w : WireI) (H : Bytes → State),
      ManySpend.FiniteTree.queries H (postProg c w) ≤ pubFinishQueriesCore)
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    
    
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ (i : Fin schedule.length) (k : Fin 8), ((schedule[i.val]'i.isLt).effects.data k.val).available = A k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (d0 : Input)
    (verdict : (Bytes → State) → EntryContext → Bool)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (dom : Finset Bytes)
    (b : HonestCall.Budget)
    (s0 : S)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hC : OwnInClass own b C)
    (H : Bytes → State) (K : Fin b.calls → Fin 8 → State) (rc : Fin b.calls → PC50)
    (hfresh : KeysFresh (seen s0) K)
    (hnz : AllBatchNonZeroTape0 K rc) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let C' := pageOutMaskWrap2 postProg schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A) ioOk ioNext C 0 (availState s0)
    let d := drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc
    LogsMatch
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fwallet schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) verdict own (0, s0) () C d)
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (FmodelAllSlots rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) verdict own initial.nonces () C' d) := by
  intro rows serialize RP C' d
  have hgen : ∀ (C0 : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
      (q k n i j o idx : Nat) (s : S) (stM : NonceStore),
      OwnCampBounded own q k n C0 →
      i + n ≤ b.calls →
      seen s ∪ pairStoreSeen stM ⊆ seen s0 ∪ prevBatchNonces K i →
      LogsMatch
        ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fwallet schedule fallback stStore avail failure dupAbort)
          (fun _ _ => ()) (pubOfIdx d0) verdict own d C0 () (idx, s) i j o).run d.oracle).2
        ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (FmodelAllSlots rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) verdict own d
          (pageOutMaskWrap2 postProg schedule fallback RP.base.allowed RP.base.allowedDecidable
            rngCap (aCap A) ioOk ioNext C0 idx (availState s)) () stM i j o).run d.oracle).2 := by
    intro C0
    induction C0 with
    | stop bOut =>
      intro _ _ _ _ _ _ _ _ _ _ _ _
      simp only [pageOutMaskWrap2, fnGame, Trace.run]
      exact logsMatch_refl _
    | ask qry next ih =>
      intro q k n i j o idx s stM hB hin hsub
      cases q with
      | zero => exact False.elim hB
      | succ q' =>
        simp only [pageOutMaskWrap2, fnGame, Trace.run]
        exact logsMatch_cons_same _ (ih (d.oracle qry) q' k n i j o idx s stM (hB _) hin hsub)
    | advance proposed next ih =>
      intro q k n i j o idx s stM hB hin hsub
      simp only [pageOutMaskWrap2, fnGame, Trace.run]
      exact logsMatch_cons_same _ (ih q k n i j o idx s stM hB hin hsub)
    | prove x w next ih =>
      intro q k n i j o idx s stM hB hin hsub
      rcases hB with ⟨q1, q2, _, _, hnext⟩
      simp only [pageOutMaskWrap2, fnGame]
      rw [trace_bind_run_local, trace_bind_run_local]
      dsimp only
      apply logsMatch_append_left
      simp only [Trace.run]
      exact logsMatch_cons_same _ (ih _ q2 k n i j (o + 1) idx s stM (hnext _) hin hsub)
    | submit code next ih =>
      intro q k n i j o idx s stM hB hin hsub
      cases k with
      | zero => exact False.elim hB
      | succ k' =>
        rcases hB with ⟨q1, q2, _, _, hnext⟩
        simp only [pageOutMaskWrap2, fnGame]
        rw [trace_bind_run_local, trace_bind_run_local]
        dsimp only
        apply logsMatch_append_left
        simp only [Trace.run]
        exact logsMatch_cons_same _ (ih _ q2 k' n i (j + 1) o idx s stM (hnext _) hin hsub)
    | call r deliver next ih =>
      intro q k n i j o idx s stM hB hin hsub
      cases n with
      | zero => exact False.elim hB
      | succ n' =>
        have hi : i < b.calls := by omega
        have hpc : (d.samplerCoins i).realCoins = setNonces (rc ⟨i, hi⟩) (K ⟨i, hi⟩) :=
          drawWithUploadKeys_samplerCoins_realCoins (MultiTable.protocols rows) dom b.calls rest H K rc i hi
        have hbf : BatchFresh (seen s ∪ pairStoreSeen stM) (d.samplerCoins i).realCoins := by
          rw [hpc]
          exact batchFresh_of_keysFresh hi hfresh hsub
        have hnz_i : BatchNonZeroTape0 (d.samplerCoins i).realCoins := by
          rw [hpc]
          exact hnz ⟨i, hi⟩
        have hbn : batchNonces (d.samplerCoins i).realCoins ⊆ prevBatchNonces K (i + 1) := by
          rw [hpc, batchNonces_setNonces]
          exact Finset.Subset.trans Finset.subset_union_right (prevBatchNonces_succ K i hi)
        by_cases hallowD : @decide (RP.base.allowed () r) (RP.base.allowedDecidable () r) = true
        · have hallow : Allowed (Multi.schedulePolicy rows entry) r := of_decide_eq_true hallowD
          have hstep := Fwallet_fresh_nz_step schedule fallback entry
            distinct stStore seen availState ioOk ioNext wc  harrayMap 
            contents_exact reserve72  hco htz    hrange hpair
             sortTotal sortAdopted dedupTotal dedupAdopted intoIter mt1 mt2 mt3 
            zRow hrev  htry_arr  hclone hopt64 hunwrap guard2 hRevSpec 
            wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8 A hA haw hae returned
            htg hg4 side rngCap avail havBelow havFail failure dupAbort idx r hallow
            d.oracle (d.samplerCoins i).realCoins s stM hbf hnz_i
          rcases hstep with ⟨hrepEq, hidxEq, havEq, hseenSub, hstMSub⟩
          have hsub' :
              seen (Fwallet schedule fallback stStore avail failure dupAbort r
                  d.oracle (d.samplerCoins i).realCoins (idx, s)).2.2 ∪
                pairStoreSeen (FmodelAllSlots rows fallback entry serialize r
                  d.oracle (d.samplerCoins i).realCoins stM).2 ⊆
              seen s0 ∪ prevBatchNonces K (i + 1) := by
            intro x hx
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · rcases Finset.mem_union.mp (hseenSub hx1) with hxs | hxbn
              · rcases Finset.mem_union.mp (hsub (Finset.mem_union_left _ hxs)) with h0 | hprev
                · exact Finset.mem_union_left _ h0
                · exact Finset.mem_union_right _ (prevBatchNonces_mono K (Nat.le_succ i) hprev)
              · exact Finset.mem_union_right _ (hbn hxbn)
            · rcases Finset.mem_union.mp (hstMSub hx2) with hxm | hxbn
              · rcases Finset.mem_union.mp (hsub (Finset.mem_union_right _ hxm)) with h0 | hprev
                · exact Finset.mem_union_left _ h0
                · exact Finset.mem_union_right _ (prevBatchNonces_mono K (Nat.le_succ i) hprev)
              · exact Finset.mem_union_right _ (hbn hxbn)
          unfold pageOutMaskWrap2
          simp only [hallowD, ↓reduceIte, fnGame, Trace.run]
          apply logsMatch_cons_same
          apply logsMatch_cons_same
          apply logsMatch_cons_replyReturned
          set zP := Fwallet schedule fallback stStore avail failure dupAbort r
            d.oracle (d.samplerCoins i).realCoins (idx, s)
          set zM := FmodelAllSlots rows fallback entry serialize r
            d.oracle (d.samplerCoins i).realCoins stM
          set rC := min (rngCap idx) (aCap A)
          set sC := storeCapFrom ioOk ioNext 8 (availState s)
          have hpairP : zP.2 = (idx + 1, zP.2.2) := Prod.ext hidxEq rfl
          rw [hpairP]
          cases hvis : truncateReply (min rC sC) zM.1 with
          | none =>
            have hzP1 : zP.1 = none := by rw [hrepEq, hvis]
            rw [hzP1, ← havEq]
            exact ih (if deliver then some none else none) q k n' (i + 1) j o (idx + 1) zP.2.2 zM.2
              (hB _) (by omega) hsub'
          | some w =>
            let jrow := Multi.lookup rows fallback r.publicInput
            let crow := schedule[jrow.val]'jrow.isLt
            have hzP1 : zP.1 = walletPostReply crow.payment crow.compiled w d.oracle := by
              rw [hrepEq, hvis]
            apply fnGame_inlineProgFuel_logsMatch_right RP.base.publicOf RP.base.allowed
              RP.base.allowedDecidable (fun sd : MultiTable.Seed rows => sd.realCoins)
              (FmodelAllSlots rows fallback entry serialize) (fun _ _ => ()) (pubOfIdx d0)
              verdict own d none pubFinishQueriesCore (postProg crow w)
              _ () zM.2 (i + 1) j o _ (hpostQ crow w d.oracle)
            rw [hpostEval crow w d.oracle, ← hzP1, ← havEq]
            exact ih (if deliver then some zP.1 else none) q k n' (i + 1) j o (idx + 1) zP.2.2 zM.2
              (hB _) (by omega) hsub'
        · unfold pageOutMaskWrap2
          simp only [hallowD, Bool.false_eq_true, ↓reduceIte, fnGame, Trace.run]
          apply logsMatch_cons_same
          apply logsMatch_cons_same
          apply logsMatch_cons_replyReturned
          have hsub' : seen s ∪ pairStoreSeen stM ⊆ seen s0 ∪ prevBatchNonces K (i + 1) :=
            Finset.Subset.trans hsub
              (Finset.union_subset_union_right (prevBatchNonces_mono K (Nat.le_succ i)))
          exact ih (if deliver then some none else none) q k n' (i + 1) j o idx s stM
            (hB _) (by omega) hsub'
  have hsub0 : seen s0 ∪ pairStoreSeen initial.nonces ⊆ seen s0 ∪ prevBatchNonces K 0 := by
    rw [hinitEmpty, prevBatchNonces_zero]
    simp [pairStoreSeen]
  exact hgen C b.work b.submissions b.calls 0 0 0 0 s0 initial.nonces hC (by omega) hsub0

theorem fnLog_wallet_redirect_iff_allSlots_of_keysFresh_nz {S UA W : Type}
    (postProg : CompiledPayment → WireI → HonestCall.Program Bytes State (Reply WireI))
    (hpostEval : ∀ (c : CompiledPayment) (w : WireI) (H : Bytes → State),
      ManySpend.TraceFold.evalProgram H (postProg c w) = walletPostReply c.payment c.compiled w H)
    (hpostQ : ∀ (c : CompiledPayment) (w : WireI) (H : Bytes → State),
      ManySpend.FiniteTree.queries H (postProg c w) ≤ pubFinishQueriesCore)
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    
    
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ (i : Fin schedule.length) (k : Fin 8), ((schedule[i.val]'i.isLt).effects.data k.val).available = A k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (d0 : Input)
    (verdict : (Bytes → State) → EntryContext → Bool)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (dom : Finset Bytes)
    (b : HonestCall.Budget)
    (s0 : S)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hC : OwnInClass own b C)
    (H : Bytes → State) (K : Fin b.calls → Fin 8 → State) (rc : Fin b.calls → PC50)
    (hfresh : KeysFresh (seen s0) K)
    (hnz : AllBatchNonZeroTape0 K rc) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let C' := pageOutMaskWrap2 postProg schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A) ioOk ioNext C 0 (availState s0)
    let d := drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc
    IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fwallet schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) verdict own (0, s0) () C d) ↔
    IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (FmodelAllSlots rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) verdict own initial.nonces () C' d) := by
  exact logsMatch_fnRedirectContract_iff wireIStatement realSourceParser
    (fnLog_wallet_logsMatch_allSlots_of_keysFresh_nz postProg hpostEval hpostQ schedule fallback entry
      distinct stStore seen availState ioOk ioNext wc  harrayMap  contents_exact
      reserve72  hco htz    hrange hpair  sortTotal sortAdopted
      dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr 
      hclone hopt64 hunwrap guard2 hRevSpec  wrap32 wrap64 row32 row64 hasref32
      hAlloc57 halloc havail8 A hA haw hae returned htg hg4 rngCap avail havBelow havFail failure
      dupAbort side initial simInitial hinitEmpty cost charges exposed d0 verdict own rest dom
      b s0 C hC H K rc hfresh hnz)

/-! ## 6. Fresh Non-Dead Read Count (`≤ 42`) for `walletPostProg prepareViewProg35` -/

/-- Fresh non-dead read count of a `progReadPairs` list relative to an already-seen set `S`. -/
def freshNonDeadPairs (S : Finset Bytes) : List (Bytes × State) → Nat
  | [] => 0
  | (q, _) :: rest =>
      (if ¬ DeadAddr NodeDec q ∧ q ∉ S then 1 else 0) +
      freshNonDeadPairs (insert q S) rest

/-- Set of all query addresses appearing in a `progReadPairs` list. -/
def pairsAddrSet : List (Bytes × State) → Finset Bytes
  | [] => ∅
  | (q, _) :: rest => insert q (pairsAddrSet rest)

theorem mem_pairsAddrSet_iff (q : Bytes) (L : List (Bytes × State)) :
    q ∈ pairsAddrSet L ↔ ∃ a, (q, a) ∈ L := by
  induction L with
  | nil => simp [pairsAddrSet]
  | cons p xs ih =>
    rcases p with ⟨q0, a0⟩
    simp only [pairsAddrSet, Finset.mem_insert, ih, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (rfl | ⟨a, ha⟩)
      · exact ⟨a0, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨a, Or.inr ha⟩
    · rintro ⟨a, ⟨rfl, rfl⟩ | ha⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ha⟩

theorem freshNonDeadPairs_append (S : Finset Bytes) (L1 L2 : List (Bytes × State)) :
    freshNonDeadPairs S (L1 ++ L2) =
      freshNonDeadPairs S L1 + freshNonDeadPairs (S ∪ pairsAddrSet L1) L2 := by
  induction L1 generalizing S with
  | nil => simp [freshNonDeadPairs, pairsAddrSet]
  | cons p xs ih =>
    rcases p with ⟨q0, a0⟩
    simp only [List.cons_append, freshNonDeadPairs, pairsAddrSet, ih]
    have hU : insert q0 S ∪ pairsAddrSet xs = S ∪ insert q0 (pairsAddrSet xs) := by
      ext x; simp [or_left_comm, or_comm]
    rw [hU]; omega

theorem freshNonDeadPairs_le_count (S : Finset Bytes) (L : List (Bytes × State)) :
    freshNonDeadPairs S L ≤ (L.filter (fun pr => decide (isNonDead pr.1))).length := by
  induction L generalizing S with
  | nil => simp [freshNonDeadPairs]
  | cons p xs ih =>
    rcases p with ⟨q0, a0⟩
    simp only [freshNonDeadPairs, List.filter_cons, isNonDead]
    by_cases hd : DeadAddr NodeDec q0
    · simp only [hd, not_true_eq_false, false_and, ↓reduceIte, decide_false, Nat.zero_add]
      exact ih (insert q0 S)
    · by_cases hmem : q0 ∈ S
      · have h := ih S; simp only [isNonDead] at h; simp [hd, hmem]; omega
      · have h := ih (insert q0 S); simp only [isNonDead] at h; simp [hd, hmem]; omega

theorem freshNonDeadPairs_eq_zero_of_subset (S : Finset Bytes) (L : List (Bytes × State))
    (hsub : ∀ pr ∈ L, pr.1 ∈ S) :
    freshNonDeadPairs S L = 0 := by
  induction L generalizing S with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨q0, a0⟩
    have hq0 : q0 ∈ S := hsub (q0, a0) (by simp)
    simp only [freshNonDeadPairs, hq0, not_true_eq_false, and_false, ↓reduceIte, Nat.zero_add]
    exact ih (insert q0 S) (fun pr hpr => Finset.mem_insert_of_mem (hsub pr (by simp [hpr])))

theorem freshNonDeadPairs_eq_zero_of_dead (S : Finset Bytes) (L : List (Bytes × State))
    (hdead : ∀ pr ∈ L, DeadAddr NodeDec pr.1) :
    freshNonDeadPairs S L = 0 := by
  induction L generalizing S with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨q0, a0⟩
    have hq0 : DeadAddr NodeDec q0 := hdead (q0, a0) (by simp)
    simp only [freshNonDeadPairs, hq0, not_true_eq_false, false_and, ↓reduceIte, Nat.zero_add]
    exact ih (insert q0 S) (fun pr hpr => hdead pr (by simp [hpr]))

theorem progCountQueries_eq_filter_length {α : Type} (H : Hash) (C : Bytes → Prop)
    (p : HonestCall.Program Bytes State α) :
    progCountQueries H C p = ((progReadPairs H p).filter (fun pr => decide (C pr.1))).length := by
  induction p with
  | done _ => rfl
  | ask q k ih =>
    simp only [progCountQueries, progReadPairs, List.filter_cons]
    by_cases hc : C q
    · simp [hc, ih (H q)]; omega
    · simp [hc, ih (H q)]

theorem isFinalSumcheckQuery_nonDead_imp_D {q : Bytes}
    (hf : isFinalSumcheckQuery q) (hnd : isNonDead q) : isClassD q := by
  rcases hf with hd | ⟨st, rfl⟩ | ⟨st, rfl⟩
  · exact hd
  · exfalso; exact hnd (qChallengeInput_dead st)
  · exfalso; exact hnd (qAdvanceInput_dead st)

theorem progCountQueries_finalSumcheckRoundsProg_nonDead_le
    (p : verifier.Prepared) (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (relation : Slice aspis_core.field.wide_exact.WideExact)
    (query : Slice aspis_core.field.QM31) (H : Hash) :
    progCountQueries H isNonDead (finalSumcheckRoundsProg p claim rhs2 f relation query) ≤ 7 := by
  have hall := progAllQueries_finalSumcheckRoundsProg p claim rhs2 f relation query H
  have hD := progCountQueries_finalSumcheckRoundsProg_D_le p claim rhs2 f relation query H
  have hle : progCountQueries H isNonDead (finalSumcheckRoundsProg p claim rhs2 f relation query) ≤
      progCountQueries H isClassD (finalSumcheckRoundsProg p claim rhs2 f relation query) := by
    rw [progCountQueries_eq_filter_length, progCountQueries_eq_filter_length]
    have hallL : ∀ pr ∈ progReadPairs H (finalSumcheckRoundsProg p claim rhs2 f relation query),
        isFinalSumcheckQuery pr.1 := by
      have hiff : ∀ {α : Type} (P : HonestCall.Program Bytes State α) (Q : Bytes → Prop),
          progAllQueries H Q P ↔ ∀ pr ∈ progReadPairs H P, Q pr.1 := by
        intro α P Q; induction P with
        | done _ => simp [progAllQueries, progReadPairs]
        | ask q k ih => simp [progAllQueries, progReadPairs, ih (H q)]
      exact (hiff _ _).mp hall
    clear hall hD
    generalize progReadPairs H (finalSumcheckRoundsProg p claim rhs2 f relation query) = L at hallL ⊢
    induction L with
    | nil => simp
    | cons pr xs ih =>
      simp only [List.filter_cons]
      have hxs := ih (fun x hx => hallL x (by simp [hx]))
      by_cases hnd : isNonDead pr.1
      · have hd := isFinalSumcheckQuery_nonDead_imp_D (hallL pr (by simp)) hnd
        simp only [hnd, hd, decide_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [hnd, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hD0 : isClassD pr.1 <;> simp only [hD0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  exact hle.trans hD

theorem progCountQueries_walletPackProg35_nonDead_le
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (H : Hash) :
    progCountQueries H isNonDead (walletPackProg prepareViewProg35 pub proof) ≤ 42 := by
  unfold walletPackProg
  refine progCountQueries_progBindConstRes_le H _ _ _ fun _ _ =>
    progCountQueries_progBindConstRes_le H _ _ _ fun cf _ => ?_
  cases cf with
  | Break _ => simp [progCountQueries]
  | Continue _ =>
    refine progCountQueries_progBindConstRes_le H _ _ _ fun _ _ =>
      progCountQueries_progBindConstRes_le H _ _ _ fun cf1 _ => ?_
    cases cf1 with
    | Break _ => simp [progCountQueries]
    | Continue _ =>
      have hprep35 : progCountQueries H isNonDead
          (walletPreparePackedProg prepareViewProg35 pub proof verifier.candidate.one_tx.Hook.NONE
            (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO)) ≤ 35 := by
        unfold walletPreparePackedProg
        refine progCountQueries_progBindConstRes_le H _ _ _ fun rv _ => ?_
        cases rv with
        | Err _ => simp [progCountQueries]
        | Ok v => exact progCountQueries_prepareViewProg35_nonDead_le pub v _ _ H
      refine progCountQueries_progBindRes_le_of H _ _ _ (c1 := 35) (c2 := 7) (by omega) hprep35 fun pr2 _ =>
        progCountQueries_progBindConstRes_le H _ _ _ fun _ _ =>
        progCountQueries_progBindConstRes_le H _ _ _ fun cfvec _ => ?_
      cases cfvec with
      | Break _ => simp [progCountQueries]
      | Continue val =>
        rcases val with ⟨p, claim, rhs2, f, relation, query⟩
        exact progCountQueries_progBindRes_le_of H _ _ _ (c1 := 7) (c2 := 0) (by omega)
          (progCountQueries_finalSumcheckRoundsProg_nonDead_le p claim rhs2 f
            (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query) H)
          fun _ _ => by simp [progCountQueries]

private theorem isFinalSumcheckQuery_not_merkle {q : Bytes} (hf : isFinalSumcheckQuery q) :
    ¬ isMerkleQuery q := by
  rcases hf with hd | ⟨st, rfl⟩ | ⟨st, rfl⟩
  · exact isClassD_disjoint_isMerkleQuery hd
  · exact qChallengeInput_not_isMerkleQuery st
  · exact qAdvanceInput_not_isMerkleQuery st

private theorem list_append_eq_of_pred_disjoint {α : Type} (P : α → Prop) :
    ∀ (A1 B1 A2 B2 : List α),
      A1 ++ B1 = A2 ++ B2 →
      (∀ x ∈ A1, ¬ P x) → (∀ x ∈ B1, P x) →
      (∀ x ∈ A2, ¬ P x) → (∀ x ∈ B2, P x) →
      A1 = A2 := by
  intro A1
  induction A1 with
  | nil =>
    intro B1 A2 B2 heq _ hB1 hA2 _
    cases A2 with
    | nil => rfl
    | cons a2 t2 =>
      simp only [List.nil_append, List.cons_append] at heq
      have ha : a2 ∈ B1 := by rw [heq]; simp
      exact False.elim (hA2 a2 (by simp) (hB1 a2 ha))
  | cons a1 t1 ih =>
    intro B1 A2 B2 heq hA1 hB1 hA2 hB2
    cases A2 with
    | nil =>
      simp only [List.cons_append, List.nil_append] at heq
      have ha : a1 ∈ B2 := by rw [← heq]; simp
      exact False.elim (hA1 a1 (by simp) (hB2 a1 ha))
    | cons a2 t2 =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, hrest⟩
      exact congrArg (List.cons a1)
        (ih B1 t2 B2 hrest
          (fun x hx => hA1 x (by simp [hx])) hB1
          (fun x hx => hA2 x (by simp [hx])) hB2)

private theorem progReadPairs_progBindConstRes_cases {α β : Type} (H : Hash)
    (m : Result α) (f : α → HonestCall.Program Bytes State (Result β)) :
    (∃ a, m = ok a ∧ progReadPairs H (progBindConstRes m f) = progReadPairs H (f a)) ∨
    progReadPairs H (progBindConstRes m f) = [] := by
  cases m with
  | ret a => exact Or.inl ⟨a, rfl, progReadPairs_progBindConstRes_ok H _ f rfl⟩
  | vis i k =>
    exact Or.inr (by simp [progBindConstRes, progBindRes, progBind, progReadPairs])
  | div => exact Or.inr (by simp [progBindConstRes, progBindRes, progBind, progReadPairs])

private theorem progReadPairs_walletVerifyTail_split (H : Hash)
    (proof : Slice U8) (val : verifier.Prepared)
    (g1 : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (mm1 mm2 : Array U8 32#usize → HonestCall.Program Bytes State (Result (core.result.Result Unit verifier.Error))) :
    ∃ (Pre : List (Bytes × State)) (optFr : _root_.Option (Array U8 32#usize)),
      progReadPairs H (walletVerifyTail proof val g1 mm1) =
        Pre ++ optFr.elim [] (fun fr => progReadPairs H (mm1 fr)) ∧
      progReadPairs H (walletVerifyTail proof val g1 mm2) =
        Pre ++ optFr.elim [] (fun fr => progReadPairs H (mm2 fr)) ∧
      (∀ pr ∈ Pre, ¬ isMerkleQuery pr.1) := by
  have hstep : ∀ {α : Type} (m : Result α)
      (f1 f2 : α → HonestCall.Program Bytes State (Result (core.result.Result Unit verifier.Error))),
      (∀ a, ∃ (Pre : List (Bytes × State)) (optFr : _root_.Option (Array U8 32#usize)),
        progReadPairs H (f1 a) = Pre ++ optFr.elim [] (fun fr => progReadPairs H (mm1 fr)) ∧
        progReadPairs H (f2 a) = Pre ++ optFr.elim [] (fun fr => progReadPairs H (mm2 fr)) ∧
        (∀ pr ∈ Pre, ¬ isMerkleQuery pr.1)) →
      ∃ (Pre : List (Bytes × State)) (optFr : _root_.Option (Array U8 32#usize)),
        progReadPairs H (progBindConstRes m f1) = Pre ++ optFr.elim [] (fun fr => progReadPairs H (mm1 fr)) ∧
        progReadPairs H (progBindConstRes m f2) = Pre ++ optFr.elim [] (fun fr => progReadPairs H (mm2 fr)) ∧
        (∀ pr ∈ Pre, ¬ isMerkleQuery pr.1) := by
    intro α m f1 f2 h
    cases m with
    | ret a =>
      obtain ⟨Pre, optFr, h1, h2, hP⟩ := h a
      exact ⟨Pre, optFr,
        by rw [progReadPairs_progBindConstRes_ok H _ f1 rfl]; exact h1,
        by rw [progReadPairs_progBindConstRes_ok H _ f2 rfl]; exact h2, hP⟩
    | vis i k =>
      exact ⟨[], _root_.Option.none,
        by simp [progBindConstRes, progBindRes, progBind, progReadPairs],
        by simp [progBindConstRes, progBindRes, progBind, progReadPairs],
        fun _ h => by cases h⟩
    | div =>
      exact ⟨[], _root_.Option.none,
        by simp [progBindConstRes, progBindRes, progBind, progReadPairs],
        by simp [progBindConstRes, progBindRes, progBind, progReadPairs],
        fun _ h => by cases h⟩
  unfold walletVerifyTail
  apply hstep; intro _; apply hstep; intro _; apply hstep; intro cf3
  cases cf3 with
  | Break _ => exact ⟨[], none, by simp [progReadPairs], by simp [progReadPairs], fun _ h => by cases h⟩
  | Continue val1 =>
    apply hstep; intro _; apply hstep; intro _; apply hstep; intro _; apply hstep; intro _; apply hstep; intro cf4
    cases cf4 with
    | Break _ => exact ⟨[], none, by simp [progReadPairs], by simp [progReadPairs], fun _ h => by cases h⟩
    | Continue val2 =>
      apply hstep; intro b
      split_ifs
      · exact ⟨[], none, by simp [progReadPairs], by simp [progReadPairs], fun _ h => by cases h⟩
      · apply hstep; intro _; apply hstep; intro cf5
        cases cf5 with
        | Break _ => exact ⟨[], none, by simp [progReadPairs], by simp [progReadPairs], fun _ h => by cases h⟩
        | Continue v =>
          apply hstep; intro _; apply hstep; intro _; apply hstep; intro cf6
          cases cf6 with
          | Break _ => exact ⟨[], none, by simp [progReadPairs], by simp [progReadPairs], fun _ h => by cases h⟩
          | Continue val3 =>
            apply hstep; intro _; apply hstep; intro _; apply hstep; intro cf7
            cases cf7 with
            | Break _ => exact ⟨[], none, by simp [progReadPairs], by simp [progReadPairs], fun _ h => by cases h⟩
            | Continue val4 =>
              apply hstep; intro _; apply hstep; intro _; apply hstep; intro s
              set fsc := finalSumcheckChecksProg val v.final_message val4 val2.rhs2 val1 s verifier.candidate.one_tx.Hook.NONE
              have hfsc_nm : ∀ pr ∈ progReadPairs H fsc, ¬ isMerkleQuery pr.1 := by
                have hall := progAllQueries_finalSumcheckChecksProg val v.final_message val4 val2.rhs2 val1 s
                  verifier.candidate.one_tx.Hook.NONE H
                have hiff : ∀ {α : Type} (P : HonestCall.Program Bytes State α) (Q : Bytes → Prop),
                    progAllQueries H Q P ↔ ∀ pr ∈ progReadPairs H P, Q pr.1 := by
                  intro α P Q; induction P with
                  | done _ => simp [progAllQueries, progReadPairs]
                  | ask q k ih => simp [progAllQueries, progReadPairs, ih (H q)]
                exact fun pr hpr => isFinalSumcheckQuery_not_merkle ((hiff _ _).mp hall pr hpr)
              cases hfsc_ev : ManySpend.TraceFold.evalProgram H fsc with
              | vis i k =>
                refine ⟨progReadPairs H fsc, _root_.Option.none, ?_, ?_, hfsc_nm⟩ <;>
                · simp [progBindRes, progReadPairs_progBind, hfsc_ev, progReadPairs]
              | div =>
                refine ⟨progReadPairs H fsc, _root_.Option.none, ?_, ?_, hfsc_nm⟩ <;>
                · simp [progBindRes, progReadPairs_progBind, hfsc_ev, progReadPairs]
              | ret r8 =>
                rw [progReadPairs_progBindRes_ok H fsc _ hfsc_ev, progReadPairs_progBindRes_ok H fsc _ hfsc_ev]
                have hsub : ∃ (Pre' : List (Bytes × State)) (optFr : _root_.Option (Array U8 32#usize)),
                    progReadPairs H (progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r8) fun cf8 =>
                      match cf8 with
                      | .Break residual => .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame verifier.Error) residual)
                      | .Continue _ =>
                        progBindConstRes (verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE verifier.Phase.Final) fun _ =>
                        progBindConstRes compact.OFF_FOLDED_ROOT fun i3 =>
                        progBindConstRes compact.OFF_ROUND1 fun i4 =>
                        progBindConstRes (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) proof { start := i3, «end» := i4 }) fun s1 =>
                        progBindConstRes (core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s1) fun r9 =>
                        progBindConstRes (core.result.Result.unwrap core.fmt.DebugTryFromSliceError r9) fun folded_root =>
                        progBindRes (mm1 folded_root) fun r10 =>
                        progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r10) fun cf9 =>
                        match cf9 with
                        | .Break residual => .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame verifier.Error) residual)
                        | .Continue _ => .done (do verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE (verifier.Phase.Merkle 0#usize); ok (core.result.Result.Ok ()))) =
                    Pre' ++ optFr.elim [] (fun fr => progReadPairs H (mm1 fr)) ∧
                    progReadPairs H (progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r8) fun cf8 =>
                      match cf8 with
                      | .Break residual => .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame verifier.Error) residual)
                      | .Continue _ =>
                        progBindConstRes (verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE verifier.Phase.Final) fun _ =>
                        progBindConstRes compact.OFF_FOLDED_ROOT fun i3 =>
                        progBindConstRes compact.OFF_ROUND1 fun i4 =>
                        progBindConstRes (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) proof { start := i3, «end» := i4 }) fun s1 =>
                        progBindConstRes (core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s1) fun r9 =>
                        progBindConstRes (core.result.Result.unwrap core.fmt.DebugTryFromSliceError r9) fun folded_root =>
                        progBindRes (mm2 folded_root) fun r10 =>
                        progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r10) fun cf9 =>
                        match cf9 with
                        | .Break residual => .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame verifier.Error) residual)
                        | .Continue _ => .done (do verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE (verifier.Phase.Merkle 0#usize); ok (core.result.Result.Ok ()))) =
                    Pre' ++ optFr.elim [] (fun fr => progReadPairs H (mm2 fr)) ∧
                    (∀ pr ∈ Pre', ¬ isMerkleQuery pr.1) := by
                  apply hstep; intro cf8
                  cases cf8 with
                  | Break _ => exact ⟨[], none, by simp [progReadPairs], by simp [progReadPairs], fun _ h => by cases h⟩
                  | Continue _ =>
                    apply hstep; intro _; apply hstep; intro _; apply hstep; intro _; apply hstep; intro _; apply hstep; intro _; apply hstep; intro folded_root
                    have htail0 : ∀ (mm : HonestCall.Program Bytes State (Result (core.result.Result Unit verifier.Error))),
                        progReadPairs H (progBindRes mm fun r10 =>
                          progBindConstRes (core.result.Result.Insts.CoreOpsTry.branch r10) fun cf9 =>
                          match cf9 with
                          | .Break residual => .done (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame verifier.Error) residual)
                          | .Continue _ => .done (do verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE (verifier.Phase.Merkle 0#usize); ok (core.result.Result.Ok ()))) =
                        progReadPairs H mm := by
                      intro mm
                      unfold progBindRes
                      rw [progReadPairs_progBind]
                      cases hm : ManySpend.TraceFold.evalProgram H mm with
                      | vis _ _ => simp [progReadPairs]
                      | div => simp [progReadPairs]
                      | ret r10 =>
                        simp only [Result.match.ok]
                        rcases progReadPairs_progBindConstRes_cases H (core.result.Result.Insts.CoreOpsTry.branch r10) _ with ⟨cf9, _, heq⟩ | heq
                        · rw [heq]; cases cf9 <;> simp [progReadPairs]
                        · rw [heq]; simp
                    exact ⟨[], some folded_root,
                      by simp [htail0], by simp [htail0], fun _ h => by cases h⟩
                obtain ⟨Pre', optFr, h1, h2, hP'⟩ := hsub
                refine ⟨progReadPairs H fsc ++ Pre', optFr,
                  by rw [h1, List.append_assoc], by rw [h2, List.append_assoc],
                  fun pr hpr => (List.mem_append.mp hpr).elim (hfsc_nm pr) (hP' pr)⟩

/-- **Verify-Read Coincidence + Dead Merkle for `walletPackProg` / `walletVerifyProg`**:
for ANY `prepProg` evaluating to `preparePackedFromView`, whenever `one_tx.pack` returns
`ok (Ok packed)`, `walletVerifyProg prepProg`'s read list decomposes as `V_nm ++ M` where
`V_nm` is a prefix of `walletPackProg prepProg`'s read list and EVERY query in `M` is
`DeadAddr NodeDec`. -/
theorem walletVerifyProg_reads_prefix_append_dead (prepProg : PrepProgFn)
    (hprep : ∀ pub v hook g H, ManySpend.TraceFold.evalProgram H (prepProg pub v hook g) =
      preparePackedFromView pub v H hook g)
    (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (packed : alloc.vec.Vec U8)
    (hpack : verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H =
      ok (core.result.Result.Ok packed)) :
    ∃ (V_nm M : List (Bytes × State)),
      progReadPairs H (walletVerifyProg prepProg pub (alloc.vec.Vec.deref packed)) = V_nm ++ M ∧
      V_nm <+: progReadPairs H (walletPackProg prepProg pub proof) ∧
      (∀ pr ∈ M, DeadAddr NodeDec pr.1) := by
  have hpackW : ManySpend.TraceFold.evalProgram H (walletPackProg prepProg pub proof) =
      ok (core.result.Result.Ok packed) := by
    rw [evalProgram_walletPackProg prepProg hprep]; exact hpack
  unfold walletPackProg at hpackW
  simp only [evalProgram_progBindConstRes, evalProgram_progBindRes] at hpackW
  obtain ⟨r_ps, hr_ps, hp1⟩ := res_bind_eq_ok hpackW
  obtain ⟨cf_ps, hcf_ps, hp2⟩ := res_bind_eq_ok hp1
  cases cf_ps with
  | Break res =>
    cases res with
    | Ok inv => cases inv
    | Err e =>
      simp only [ManySpend.TraceFold.evalProgram,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_tc_eq, bind_ok] at hp2
      cases res_ok_inj hp2
  | Continue _ =>
    simp only [evalProgram_progBindConstRes, evalProgram_progBindRes] at hp2
    obtain ⟨r_cs, hr_cs, hp3⟩ := res_bind_eq_ok hp2
    obtain ⟨cf_cs, hcf_cs, hp4⟩ := res_bind_eq_ok hp3
    cases cf_cs with
    | Break res =>
      cases res with
      | Ok inv => cases inv
      | Err e =>
        simp only [ManySpend.TraceFold.evalProgram,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_tc_eq, bind_ok] at hp4
        cases res_ok_inj hp4
    | Continue _ =>
      simp only [evalProgram_progBindConstRes, evalProgram_progBindRes] at hp4
      obtain ⟨pr2, hpr2, hp5⟩ := res_bind_eq_ok hp4
      obtain ⟨rvec, hrvec, hp6⟩ := res_bind_eq_ok hp5
      obtain ⟨cfvec, hcfvec, hp7⟩ := res_bind_eq_ok hp6
      cases cfvec with
      | Break res =>
        cases res with
        | Ok inv => cases inv
        | Err e =>
          simp only [ManySpend.TraceFold.evalProgram,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, bind_tc_eq, bind_ok] at hp7
          cases res_ok_inj hp7
      | Continue val =>
        rcases val with ⟨p, claim, rhs2, f, relation, query⟩
        simp only [evalProgram_progBindConstRes, evalProgram_progBindRes] at hp7
        obtain ⟨cert, hcert, hpn⟩ := res_bind_eq_ok hp7
        have hpn_ok : verifier.candidate.one_tx.pack_nodes proof p.queries (alloc.vec.Vec.deref cert) =
            ok (core.result.Result.Ok packed) := hpn
        set Prep := progReadPairs H (walletPreparePackedProg prepProg pub proof verifier.candidate.one_tx.Hook.NONE
          (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO))
        set Final := progReadPairs H (finalSumcheckRoundsProg p claim rhs2 f
          (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query))
        have hP_eq :
            progReadPairs H (walletPackProg prepProg pub proof) = Prep ++ Final := by
          unfold walletPackProg
          rw [progReadPairs_progBindConstRes_ok H _ _ hr_ps,
              progReadPairs_progBindConstRes_ok H _ _ hcf_ps,
              progReadPairs_progBindConstRes_ok H _ _ hr_cs,
              progReadPairs_progBindConstRes_ok H _ _ hcf_cs,
              progReadPairs_progBindRes_ok H _ _ hpr2,
              progReadPairs_progBindConstRes_ok H _ _ hrvec,
              progReadPairs_progBindConstRes_ok H _ _ hcfvec,
              progReadPairs_progBindRes_ok H _ _ hcert]
          simp [progReadPairs, Prep, Final]
        have hlay := pack_nodes_layout proof p.queries (alloc.vec.Vec.deref cert) packed hpn_ok
        have hparse_eq : preparePackedParse (alloc.vec.Vec.deref packed) = preparePackedParse proof :=
          preparePackedParse_eq_of_slice8 (alloc.vec.Vec.deref packed) proof
            (by have := hlay.2.1; simp [alloc.vec.Vec.deref]; omega)
            hlay.1 (by simpa [alloc.vec.Vec.deref] using hlay.2.2.2.1)
        have hprep_eq :
            walletPreparePackedProg prepProg pub (alloc.vec.Vec.deref packed) verifier.candidate.one_tx.Hook.NONE
              (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) =
            walletPreparePackedProg prepProg pub proof verifier.candidate.one_tx.Hook.NONE
              (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) := by
          unfold walletPreparePackedProg; rw [hparse_eq]
        rw [hP_eq]
        unfold walletVerifyProg
        dsimp only
        cases hpps : verifier.candidate.one_tx.parse_packed_shape (alloc.vec.Vec.deref packed) with
        | vis i k =>
          exact ⟨[], [], by simp [progBindConstRes, progBindRes, progBind, progReadPairs],
            List.nil_prefix, fun _ h => by cases h⟩
        | div =>
          exact ⟨[], [], by simp [progBindConstRes, progBindRes, progBind, progReadPairs],
            List.nil_prefix, fun _ h => by cases h⟩
        | ret r0 =>
          rw [progReadPairs_progBindConstRes_ok H _ _ rfl]
          cases hcf0 : core.result.Result.Insts.CoreOpsTry.branch r0 with
          | vis i k =>
            exact ⟨[], [], by simp [progBindConstRes, progBindRes, progBind, progReadPairs],
              List.nil_prefix, fun _ h => by cases h⟩
          | div =>
            exact ⟨[], [], by simp [progBindConstRes, progBindRes, progBind, progReadPairs],
              List.nil_prefix, fun _ h => by cases h⟩
          | ret cf0 =>
            rw [progReadPairs_progBindConstRes_ok H _ _ rfl]
            cases cf0 with
            | Break _ =>
              exact ⟨[], [], by simp [progReadPairs], List.nil_prefix, fun _ h => by cases h⟩
            | Continue _ =>
              cases hcs : verifier.candidate.canonical_scan (alloc.vec.Vec.deref packed) with
              | vis i k =>
                exact ⟨[], [], by simp [progBindConstRes, progBindRes, progBind, progReadPairs],
                  List.nil_prefix, fun _ h => by cases h⟩
              | div =>
                exact ⟨[], [], by simp [progBindConstRes, progBindRes, progBind, progReadPairs],
                  List.nil_prefix, fun _ h => by cases h⟩
              | ret r1 =>
                rw [progReadPairs_progBindConstRes_ok H _ _ rfl]
                cases hcf1 : core.result.Result.Insts.CoreOpsTry.branch r1 with
                | vis i k =>
                  exact ⟨[], [], by simp [progBindConstRes, progBindRes, progBind, progReadPairs],
                    List.nil_prefix, fun _ h => by cases h⟩
                | div =>
                  exact ⟨[], [], by simp [progBindConstRes, progBindRes, progBind, progReadPairs],
                    List.nil_prefix, fun _ h => by cases h⟩
                | ret cf1 =>
                  rw [progReadPairs_progBindConstRes_ok H _ _ rfl]
                  cases cf1 with
                  | Break _ =>
                    exact ⟨[], [], by simp [progReadPairs], List.nil_prefix, fun _ h => by cases h⟩
                  | Continue _ =>
                    have hscan_ok : verifier.candidate.canonical_scan (alloc.vec.Vec.deref packed) =
                        ok (core.result.Result.Ok ()) := by
                      cases r1 with
                      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
                      | Ok u => cases u; exact hcs
                    have hnote0 : verifier.candidate.one_tx.Hook.note verifier.candidate.one_tx.Hook.NONE
                        verifier.Phase.Parsed = ok () := by rfl
                    rw [progReadPairs_progBindConstRes_ok H _ _ hnote0, hprep_eq,
                        progReadPairs_progBindRes_ok H _ _ hpr2]
                    cases hcf2 : core.result.Result.Insts.CoreOpsTry.branch pr2.1 with
                    | vis i k =>
                      exact ⟨Prep, [], by simp [progBindConstRes, progBindRes, progBind, progReadPairs, Prep],
                        ⟨Final, rfl⟩, fun _ h => by cases h⟩
                    | div =>
                      exact ⟨Prep, [], by simp [progBindConstRes, progBindRes, progBind, progReadPairs, Prep],
                        ⟨Final, rfl⟩, fun _ h => by cases h⟩
                    | ret cf2 =>
                      rw [progReadPairs_progBindConstRes_ok H _ _ rfl]
                      cases cf2 with
                      | Break _ =>
                        exact ⟨Prep, [], by simp [progReadPairs, Prep], ⟨Final, rfl⟩, fun _ h => by cases h⟩
                      | Continue val =>
                        set Prep0 := progReadPairs H (preparePackedProg pub (alloc.vec.Vec.deref packed)
                          verifier.candidate.one_tx.Hook.NONE
                          (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO))
                        have hpr2_0 : ManySpend.TraceFold.evalProgram H
                            (preparePackedProg pub (alloc.vec.Vec.deref packed) verifier.candidate.one_tx.Hook.NONE
                              (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO)) = ok pr2 := by
                          rw [← evalProgram_walletPreparePackedProg prepProg hprep, hprep_eq]; exact hpr2
                        have hV0_eq :
                            progReadPairs H (verifyProg pub (alloc.vec.Vec.deref packed)) =
                            Prep0 ++ progReadPairs H (walletVerifyTail (alloc.vec.Vec.deref packed) val pr2.2
                              (mergedMerkleProg (alloc.vec.Vec.deref packed) val)) := by
                          unfold verifyProg walletVerifyTail
                          rw [progReadPairs_progBindConstRes_ok H _ _ hpps,
                              progReadPairs_progBindConstRes_ok H _ _ hcf0,
                              progReadPairs_progBindConstRes_ok H _ _ hcs,
                              progReadPairs_progBindConstRes_ok H _ _ hcf1,
                              progReadPairs_progBindConstRes_ok H _ _ hnote0,
                              progReadPairs_progBindRes_ok H _ _ hpr2_0,
                              progReadPairs_progBindConstRes_ok H _ _ hcf2]
                          rfl
                        have hP0_eq :
                            progReadPairs H (packProg pub proof) = Prep0 ++ Final := by
                          unfold packProg
                          have hpp_eq : preparePackedProg pub (alloc.vec.Vec.deref packed)
                              verifier.candidate.one_tx.Hook.NONE
                              (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) =
                            preparePackedProg pub proof verifier.candidate.one_tx.Hook.NONE
                              (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) := by
                            unfold preparePackedProg; rw [hparse_eq]
                          have hpr2_0' : ManySpend.TraceFold.evalProgram H
                              (preparePackedProg pub proof verifier.candidate.one_tx.Hook.NONE
                                (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO)) = ok pr2 := by
                            rw [← hpp_eq]; exact hpr2_0
                          rw [progReadPairs_progBindConstRes_ok H _ _ hr_ps,
                              progReadPairs_progBindConstRes_ok H _ _ hcf_ps,
                              progReadPairs_progBindConstRes_ok H _ _ hr_cs,
                              progReadPairs_progBindConstRes_ok H _ _ hcf_cs,
                              progReadPairs_progBindRes_ok H _ _ hpr2_0',
                              progReadPairs_progBindConstRes_ok H _ _ hrvec,
                              progReadPairs_progBindConstRes_ok H _ _ hcfvec,
                              progReadPairs_progBindRes_ok H _ _ hcert]
                          simp [progReadPairs, Prep0, Final, hpp_eq]
                        obtain ⟨Pre, optFr, hT1, hT2, hPre_nm⟩ :=
                          progReadPairs_walletVerifyTail_split H (alloc.vec.Vec.deref packed) val pr2.2
                            (mergedMerkleProgDead (alloc.vec.Vec.deref packed) val)
                            (mergedMerkleProg (alloc.vec.Vec.deref packed) val)
                        obtain ⟨V_nm0, M0, hVM0, hVpref0, hM0_m, _, hM0_ne⟩ :=
                          verify_reads_prefix_append_merkle H pub proof packed hpack
                        rw [hV0_eq, hT2] at hVM0
                        rw [hP0_eq] at hVpref0 hM0_ne
                        have hPre_pref : Pre <+: Final := by
                          by_cases hM0e : M0 = []
                          · subst hM0e
                            rw [List.append_nil] at hVM0
                            have h1 : Prep0 ++ (Pre ++ optFr.elim [] (fun fr => progReadPairs H (mergedMerkleProg (alloc.vec.Vec.deref packed) val fr))) <+: Prep0 ++ Final := by
                              rw [hVM0]; exact hVpref0
                            have h2 : Pre ++ optFr.elim [] (fun fr => progReadPairs H (mergedMerkleProg (alloc.vec.Vec.deref packed) val fr)) <+: Final :=
                              (List.prefix_append_right_inj Prep0).mp h1
                            exact (List.prefix_append Pre _).trans h2
                          · have hVeq := hM0_ne hM0e
                            rw [hVeq, List.append_assoc] at hVM0
                            have hcancel := List.append_cancel_left hVM0
                            have hFinal_nm : ∀ pr ∈ Final, ¬ isMerkleQuery pr.1 := by
                              have hall := progAllQueries_finalSumcheckRoundsProg p claim rhs2 f
                                (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query) H
                              have hiff : ∀ {α : Type} (P : HonestCall.Program Bytes State α) (Q : Bytes → Prop),
                                  progAllQueries H Q P ↔ ∀ pr ∈ progReadPairs H P, Q pr.1 := by
                                intro α P Q; induction P with
                                | done _ => simp [progAllQueries, progReadPairs]
                                | ask q k ih => simp [progAllQueries, progReadPairs, ih (H q)]
                              exact fun pr hpr => isFinalSumcheckQuery_not_merkle ((hiff _ _).mp hall pr hpr)
                            have hMold_m : ∀ pr ∈ optFr.elim [] (fun fr => progReadPairs H (mergedMerkleProg (alloc.vec.Vec.deref packed) val fr)), isMerkleQuery pr.1 := by
                              cases optFr with
                              | none => intro _ h; cases h
                              | some fr =>
                                have hall := progAllQueries_mergedMerkleProg (alloc.vec.Vec.deref packed) val fr H
                                have hiff : ∀ {α : Type} (P : HonestCall.Program Bytes State α) (Q : Bytes → Prop),
                                    progAllQueries H Q P ↔ ∀ pr ∈ progReadPairs H P, Q pr.1 := by
                                  intro α P Q; induction P with
                                  | done _ => simp [progAllQueries, progReadPairs]
                                  | ask q k ih => simp [progAllQueries, progReadPairs, ih (H q)]
                                exact (hiff _ _).mp hall
                            have hPre_eq : Pre = Final :=
                              list_append_eq_of_pred_disjoint (fun pr => isMerkleQuery pr.1)
                                Pre _ Final M0 hcancel hPre_nm hMold_m hFinal_nm hM0_m
                            rw [hPre_eq]
                        refine ⟨Prep ++ Pre,
                          optFr.elim [] (fun fr => progReadPairs H (mergedMerkleProgDead (alloc.vec.Vec.deref packed) val fr)),
                          ?_, ?_, ?_⟩
                        · rw [hT1, List.append_assoc]
                        · exact (List.prefix_append_right_inj Prep).mpr hPre_pref
                        · cases optFr with
                          | none => intro _ h; cases h
                          | some fr =>
                            have hz := progCountQueries_mergedMerkleProgDead_zero (alloc.vec.Vec.deref packed) val fr hscan_ok H
                            rw [progCountQueries_eq_filter_length] at hz
                            intro pr hpr
                            by_contra hnd
                            have hmem : pr ∈ (progReadPairs H (mergedMerkleProgDead (alloc.vec.Vec.deref packed) val fr)).filter
                                (fun pr => decide (isNonDead pr.1)) :=
                              List.mem_filter.mpr ⟨hpr, by simp [isNonDead, hnd]⟩
                            have hpos := List.length_pos_of_mem hmem
                            omega

/-- Fresh non-dead read count of `walletPostProg prepareViewProg35` is at most `42`
for EVERY oracle `H` and EVERY already-seen set `S`. -/
theorem walletPostProg35_freshNonDead_le_42
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (w : WireI) (H : Hash) (S : Finset Bytes) :
    freshNonDeadPairs S (progReadPairs H (walletPostProg prepareViewProg35 payment compiled w)) ≤ 42 := by
  unfold walletPostProg
  cases bytesToSlice w.1.proofBytes with
  | none => simp [progReadPairs, freshNonDeadPairs]
  | some rawSlice =>
    dsimp only
    rw [progReadPairs_progBind, freshNonDeadPairs_append]
    have hpack42 : freshNonDeadPairs S
        (progReadPairs H (walletPackProg prepareViewProg35 (WrapDCore.publicOfPayment payment compiled) rawSlice)) ≤ 42 := by
      have h1 := freshNonDeadPairs_le_count S
        (progReadPairs H (walletPackProg prepareViewProg35 (WrapDCore.publicOfPayment payment compiled) rawSlice))
      rw [← progCountQueries_eq_filter_length] at h1
      exact h1.trans (progCountQueries_walletPackProg35_nonDead_le _ _ H)
    have hver0 : freshNonDeadPairs
        (S ∪ pairsAddrSet (progReadPairs H (walletPackProg prepareViewProg35
          (WrapDCore.publicOfPayment payment compiled) rawSlice)))
        (progReadPairs H
          (match (ManySpend.TraceFold.evalProgram H (walletPackProg prepareViewProg35
              (WrapDCore.publicOfPayment payment compiled) rawSlice)).match with
           | .ok (core.result.Result.Ok body) =>
             progBind (walletVerifyProg prepareViewProg35 (WrapDCore.publicOfPayment payment compiled)
               (alloc.vec.Vec.deref body)) fun r1Res =>
             match r1Res.match with
             | .ok (core.result.Result.Ok _) =>
               .done (extractOk (walletFrameTail compiled body)
                 (fun opt => match opt with
                   | some framed => some ((⟨w.1.statement, vecToBytes framed, w.1.usedKey⟩ : RplWire), w.2)
                   | none => none) none)
             | _ => .done none
           | _ => .done none)) = 0 := by
      cases hpk : ManySpend.TraceFold.evalProgram H (walletPackProg prepareViewProg35
          (WrapDCore.publicOfPayment payment compiled) rawSlice) with
      | vis i k =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k
        rw [he]; simp [Result.match.fail, progReadPairs, freshNonDeadPairs]
      | div => simp [Result.match.div, progReadPairs, freshNonDeadPairs]
      | ret r =>
        simp only [Result.match.ok]
        cases r with
        | Err _ => simp [progReadPairs, freshNonDeadPairs]
        | Ok packed =>
          rw [progReadPairs_progBind]
          have htail0 : ∀ res : Result (core.result.Result Unit verifier.Error),
              progReadPairs H
                (match res.match with
                 | .ok (core.result.Result.Ok _) =>
                   .done (extractOk (walletFrameTail compiled packed)
                     (fun opt => match opt with
                       | some framed => some ((⟨w.1.statement, vecToBytes framed, w.1.usedKey⟩ : RplWire), w.2)
                       | none => none) none)
                 | _ => .done none) = [] := by
            intro res; cases res.match with
            | ok r1 => cases r1 <;> rfl
            | vis _ _ => rfl
            | div => rfl
          rw [htail0, List.append_nil]
          have hpack_eq : verifier.candidate.one_tx.pack Asm.oracleDigest
              (WrapDCore.publicOfPayment payment compiled) rawSlice H =
              ok (core.result.Result.Ok packed) := by
            rw [← evalProgram_walletPackProg prepareViewProg35 evalProgram_prepareViewProg35]; exact hpk
          obtain ⟨V_nm, M, hV, hpref, hMdead⟩ :=
            walletVerifyProg_reads_prefix_append_dead prepareViewProg35 evalProgram_prepareViewProg35
              H (WrapDCore.publicOfPayment payment compiled) rawSlice packed hpack_eq
          rw [hV, freshNonDeadPairs_append]
          have hV0 : freshNonDeadPairs
              (S ∪ pairsAddrSet (progReadPairs H (walletPackProg prepareViewProg35
                (WrapDCore.publicOfPayment payment compiled) rawSlice))) V_nm = 0 := by
            refine freshNonDeadPairs_eq_zero_of_subset _ _ fun pr hpr => ?_
            exact Finset.mem_union_right _
              ((mem_pairsAddrSet_iff pr.1 _).mpr ⟨pr.2, hpref.subset hpr⟩)
          rw [hV0, freshNonDeadPairs_eq_zero_of_dead _ _ hMdead]
    exact (Nat.add_le_add hpack42 (Nat.le_of_eq hver0)).trans (by decide)

end AspisRRPageOut3Call

#check @AspisRRPageOut3Call.Fwallet
#check @AspisRRPageOut3Call.Fwallet_fresh_nz_step
#check @AspisRRPageOut3Call.walletPostProg35_freshNonDead_le_42
#print axioms AspisRRPageOut3Call.Fwallet_fresh_nz_step
#print axioms AspisRRPageOut3Call.walletPostProg35_freshNonDead_le_42
end
