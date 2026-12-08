import R2LGuardsRows
import R2LGuardsActiveMasks
import R2LGuardsCoverage
import R2LGuardsNode
import R2LGuardsRaw
import R2LGuardsPublicWeights
import R2LGuardsTranscript
import R2LBridge4
import R2LAttemptCExtraBridge
import R2LAttemptCEarlyBridge

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Unified code-determined public record for all five guards at the emitted prover
call sites (`prover.check_extra_mask_challenges` and `prover.prove_from_semantics`). -/
def issuedGuardRecord {Ch : Type} (R : GuardLibraryRows)
    (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) :
    PTOP.GuardModel.Public Ch :=
  { issuedTraceRecord payload alpha z queries R.toRevBits with
    gamma := absWide gamma
    kappa := absWide kappa
    alpha0 := absWide alpha0
    alpha1 := absWide alpha1
    queries := fun q => (queries.val[q.val]!).val
    node := lineNodeWide R.toPlatform }

theorem issuedGuardRecord_early {Ch : Type} (R : GuardLibraryRows)
    (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) :
    issuedEarlyRecord (issuedGuardRecord R payload alpha z gamma kappa alpha0 alpha1 queries) alpha =
      issuedGuardRecord R payload alpha z gamma kappa alpha0 alpha1 queries := rfl

theorem issuedGuardRecord_trace {Ch : Type} (R : GuardLibraryRows)
    (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) :
    issuedTraceRecord (issuedGuardRecord R payload alpha z gamma kappa alpha0 alpha1 queries)
        alpha z queries R.toRevBits =
      issuedGuardRecord R payload alpha z gamma kappa alpha0 alpha1 queries := rfl

/-- ONE named interface predicate for package 3 (`archive wip/privacy/pv-r2l-p3`):
canonicality of the semantic challenge point `sem.alpha` and circle endpoints `sem.z`
produced by the earlier sumcheck/semantic phase (`host_semantic.BuiltSemantics`).
Sumcheck functions are intentionally not unfolded. -/
def Package3SemanticInputsCanonical {H : Type} (sem : host_semantic.BuiltSemantics H) : Prop :=
  ValuePointCanonical sem.alpha ∧ EndpointCanonical sem.z

/-! ### Call Site 1: `prover.check_extra_mask_challenges` (`B_extra`, `B_early16`, `B_guard3`) -/

/-- At the emitted call site `prover.check_extra_mask_challenges 9#u32 point`,
the accept / retry decision equals the conjunction of the three early model guards
(`ExtraFullRank`, `early16`, `earlySearch`), with `DynamicActiveMasksMatchPinned`
discharged from `GuardLibraryRows`. -/
theorem check_extra_mask_challenges_decision {Ch : Type}
    (R : GuardLibraryRows) (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (payload : PTOP.GuardModel.Public Ch)
    (point : Array K 10#usize) (ca : ValuePointCanonical point) :
    prover.check_extra_mask_challenges 9#u32 point =
      ok (if decide (AspisRefine.CompleteV2Guard.ExtraFullRank
              (iota (absQM31 point.val[8]!)) (iota (absQM31 point.val[9]!)) ∧
            PTOP.GuardModel.early16 (issuedEarlyRecord payload point) ∧
            PTOP.GuardModel.earlySearch (issuedEarlyRecord payload point))
          then core.result.Result.Ok ()
          else core.result.Result.Err r1_wire.Error.ActivePole) := by
  unfold prover.check_extra_mask_challenges
  rw [if_pos rfl]
  have h8 : Array.index_usize point 8#usize = ok point.val[8]! := by
    unfold Array.index_usize
    have hlt : 8 < point.val.length := by rw [point.property]; decide
    simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt,
      getElem!_pos point.val 8 hlt]
  have h9 : Array.index_usize point 9#usize = ok point.val[9]! := by
    unfold Array.index_usize
    have hlt : 9 < point.val.length := by rw [point.property]; decide
    simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt,
      getElem!_pos point.val 9 hlt]
  have hextra := B_extra_result R.toPlatform point.val[8]! point.val[9]!
    (ca 8 (by decide)) (ca 9 (by decide))
  have hearly := B_early16_result hAny hPair R.toPlatform payload point ca
  have hguard3 := B_guard3_result R.toPlatform payload point ca
    (dynamicActiveMasksMatchPinned_of_rows R)
  rw [h8, bind_ok, h9, bind_ok, hextra, bind_ok]
  by_cases hE : AspisRefine.CompleteV2Guard.ExtraFullRank
      (iota (absQM31 point.val[8]!)) (iota (absQM31 point.val[9]!))
  · simp only [hE, decide_true, ite_true, true_and, hearly, bind_ok]
    by_cases h16 : PTOP.GuardModel.early16 (issuedEarlyRecord payload point)
    · simp only [h16, decide_true, ite_true, true_and, hguard3, bind_ok]
      by_cases h3 : PTOP.GuardModel.earlySearch (issuedEarlyRecord payload point)
      · simp only [h3, decide_true, ite_true]
      · simp only [h3, decide_false, Bool.false_eq_true, ite_false]
    · simp only [h16, decide_false, Bool.false_eq_true, ite_false, false_and]
  · simp only [hE, decide_false, Bool.false_eq_true, ite_false, false_and]

/-! ### Call Site 2: `prover.prove_from_semantics` (`B_trace`, `B_guard4`) -/

/-- Discharges ALL input bindings of `B_guard4_result_uncond` from what
`prover.prove_from_semantics` has computed (`Weights.new`, `Weights.materialize`,
`Transcript.scalar`, `Transcript.queries`), `GuardLibraryRows`, and the single
package-3 interface lemma `Package3SemanticInputsCanonical sem`. -/
theorem B_guard4_at_call_site {Ch H : Type}
    (R : GuardLibraryRows) (payload : PTOP.GuardModel.Public Ch)
    (inst : aspis_core.digest.Digest32 H)
    (sem : host_semantic.BuiltSemantics H) (hP3 : Package3SemanticInputsCanonical sem)
    (t t1 t2 t3 t4 t5 : transcript.Transcript H)
    (s2 s5 s9 s19 s22 : Slice U8)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (w : weights.Weights)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize)
    (hgamma : transcript.Transcript.scalar inst t 27#u8 s2 true = ok (gamma, t1))
    (hw_new : weights.Weights.new .S2 sem.alpha sem.z = ok (.Ok w))
    (hkappa : transcript.Transcript.scalar inst t1 28#u8 s5 false = ok (kappa, t2))
    (hmat : weights.Weights.materialize w kappa = ok (.Ok val1))
    (halpha0 : transcript.Transcript.scalar inst t2 29#u8 s9 false = ok (alpha0, t3))
    (halpha1 : transcript.Transcript.scalar inst t3 30#u8 s19 false = ok (alpha1, t4))
    (hqueries : transcript.Transcript.queries inst t4 31#u8 s22 = ok (.Ok queries, t5)) :
    prover.guard4.check w sem.alpha (alloc.vec.Vec.deref val1) gamma alpha0 alpha1 queries =
      ok (decide (PTOP.GuardModel.guard4Fixed
        (issuedGuardRecord R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries))) := by
  let c := issuedGuardRecord R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
  have hEarly : issuedEarlyRecord c sem.alpha = c :=
    issuedGuardRecord_early R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
  have hTrace : issuedTraceRecord c sem.alpha sem.z queries R.toRevBits = c :=
    issuedGuardRecord_trace R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
  have hgamma_c : CanonWideExact gamma := transcript_scalar_canon inst t t1 27#u8 s2 true gamma hgamma
  have hkappa_c : CanonWideExact kappa := transcript_scalar_canon inst t1 t2 28#u8 s5 false kappa hkappa
  have halpha0_c : CanonWideExact alpha0 := transcript_scalar_canon inst t2 t3 29#u8 s9 false alpha0 halpha0
  have halpha1_c : CanonWideExact alpha1 := transcript_scalar_canon inst t3 t4 30#u8 s19 false alpha1 halpha1
  have hqr : QueriesInRange queries := transcript_queries_in_range R inst t4 t5 31#u8 s22 queries hqueries
  obtain ⟨⟨raw, raw1, hw, hq, hraw_c, hraw_m⟩, hraw_all⟩ :=
    guard4_raw_and_weights R.toPlatform c sem.alpha hP3.1 sem.z hP3.2 w hw_new queries hqr
      R.toRevBits hTrace
  have hcov : CoverageSemanticsMatches c sem.alpha :=
    coverageSemanticsMatches_of_early R.toPlatform c sem.alpha hP3.1 hEarly
  have hact : ActiveMasksMatch c
      (activeRowMasksV1 R.toPlatform R.toTryReserveContents R.toReserve72
        R.toSortTotal R.toSortRow R.toDedupTotal R.toDedupRow) :=
    activeMasksMatch_of_rows R c (fun r hr => by
      rw [← hTrace]; exact issued_trace_inactive c sem.alpha sem.z queries R.toRevBits r hr)
  obtain ⟨hpubw_len, hpubw_c, hpubw_e⟩ :=
    materialize_public_weights_spec R c w kappa hkappa_c rfl val1 hmat hraw_all
  have hagg : AggregateInputsMatch R.toPlatform c raw1 w (alloc.vec.Vec.deref val1) alpha0 alpha1 queries := {
    raw_canon := hraw_c
    raw_match := hraw_m
    queries_lt := fun q => by
      have h := hqr q.val q.isLt
      rw [Array.getElem!_Nat_eq]
      omega
    queries_eq := fun q => by simp only [Array.getElem!_Nat_eq]; rfl
    line_node_eq := fun idx hidx => line_node_eq_of_wide R.toPlatform idx hidx
    pubw_len := hpubw_len
    pubw_canon := hpubw_c
    pubw_eq := hpubw_e
    alpha0_canon := halpha0_c
    alpha0_eq := rfl
    alpha1_canon := halpha1_c
    alpha1_eq := rfl
    row_order := row_order_of_chart R.toPlatform c rfl
    w0_eq := fun j => by
      have h0 := hraw_all j 0
      have h0u : Usize.ofNatCore (0 : Fin 7).val (by scalar_tac) = 0#usize :=
        UScalar.eq_of_val_eq rfl
      rw [h0u] at h0
      exact h0 }
  exact B_guard4_result_uncond R.toPlatform R.toTryReserveContents R.toReserve72
    R.toSortTotal R.toSortRow R.toDedupTotal R.toDedupRow R.toOptBranch
    c w sem.alpha (alloc.vec.Vec.deref val1) gamma alpha0 alpha1 queries raw raw1
    hw hq hcov hact hgamma_c rfl hagg

/-- At the emitted call site `prover.prove_from_semantics`, `prover.trace_guard`
computes `decide (PTOP.GuardModel.traceGuard c)` at the unified record `c`. -/
theorem B_trace_at_call_site {Ch H : Type}
    (R : GuardLibraryRows) (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (payload : PTOP.GuardModel.Public Ch)
    (inst : aspis_core.digest.Digest32 H)
    (sem : host_semantic.BuiltSemantics H) (hP3 : Package3SemanticInputsCanonical sem)
    (t4 t5 : transcript.Transcript H) (s22 : Slice U8)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (w : weights.Weights) (queries : Array U32 22#usize)
    (hw_new : weights.Weights.new .S2 sem.alpha sem.z = ok (.Ok w))
    (hqueries : transcript.Transcript.queries inst t4 31#u8 s22 = ok (.Ok queries, t5)) :
    prover.trace_guard w sem.alpha queries =
      ok (if decide (PTOP.GuardModel.traceGuard
            (issuedGuardRecord R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries))
          then core.result.Result.Ok ()
          else core.result.Result.Err verifier.Error.Rejected) := by
  let c := issuedGuardRecord R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
  have hqr : QueriesInRange queries := transcript_queries_in_range R inst t4 t5 31#u8 s22 queries hqueries
  have hbt := B_trace_result hAny hPair R.toPlatform c sem.alpha hP3.1 sem.z hP3.2 w hw_new queries hqr R.toRevBits
  have hTrace : issuedTraceRecord c sem.alpha sem.z queries R.toRevBits = c :=
    issuedGuardRecord_trace R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
  rw [hTrace] at hbt
  exact hbt

/-! ### Combined Five-Guard Theorem at the Two Emitted Prover Call Sites -/

/-- Exact emitted late-guard gate in `prover.prove_from_semantics` (`Funs.lean:58343-58351`):
runs `prover.trace_guard` followed by `prover.guard4.check`, returning `Ok ()` iff both accept
and `Err verifier.Error.Rejected` otherwise. -/
def lateGuardsGate (w : weights.Weights) (alpha : Array K 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) :
    Result (core.result.Result Unit verifier.Error) := do
  let r7 ← prover.trace_guard w alpha queries
  let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r7
  match cf5 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b1 ← prover.guard4.check w alpha publicWeights gamma alpha0 alpha1 queries
    if b1 then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err verifier.Error.Rejected)
  | core.ops.control_flow.ControlFlow.Break residual =>
    @core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit verifier.Error verifier.Error (core.convert.FromSame verifier.Error) residual

/-- Combined five-guard decision theorem: at the two emitted prover call sites
(`prover.check_extra_mask_challenges 9#u32 sem.alpha` and the `trace_guard` + `guard4.check`
gate in `prover.prove_from_semantics`), under `GuardLibraryRows` and the single package-3
interface predicate `Package3SemanticInputsCanonical sem`, the prover's accept / retry
decision equals the model's decision for all five guards at the unified record `c`. -/
theorem all_five_guards_decision {Ch H : Type}
    (R : GuardLibraryRows) (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (payload : PTOP.GuardModel.Public Ch)
    (inst : aspis_core.digest.Digest32 H)
    (sem : host_semantic.BuiltSemantics H) (hP3 : Package3SemanticInputsCanonical sem)
    (t t1 t2 t3 t4 t5 : transcript.Transcript H)
    (s2 s5 s9 s19 s22 : Slice U8)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (w : weights.Weights)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize)
    (hgamma : transcript.Transcript.scalar inst t 27#u8 s2 true = ok (gamma, t1))
    (hw_new : weights.Weights.new .S2 sem.alpha sem.z = ok (.Ok w))
    (hkappa : transcript.Transcript.scalar inst t1 28#u8 s5 false = ok (kappa, t2))
    (hmat : weights.Weights.materialize w kappa = ok (.Ok val1))
    (halpha0 : transcript.Transcript.scalar inst t2 29#u8 s9 false = ok (alpha0, t3))
    (halpha1 : transcript.Transcript.scalar inst t3 30#u8 s19 false = ok (alpha1, t4))
    (hqueries : transcript.Transcript.queries inst t4 31#u8 s22 = ok (.Ok queries, t5)) :
    let c := issuedGuardRecord R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
    (prover.check_extra_mask_challenges 9#u32 sem.alpha =
      ok (if decide (AspisRefine.CompleteV2Guard.ExtraFullRank
              (iota (absQM31 sem.alpha.val[8]!)) (iota (absQM31 sem.alpha.val[9]!)) ∧
            PTOP.GuardModel.early16 c ∧ PTOP.GuardModel.earlySearch c)
          then core.result.Result.Ok ()
          else core.result.Result.Err r1_wire.Error.ActivePole)) ∧
    (lateGuardsGate w sem.alpha (alloc.vec.Vec.deref val1) gamma alpha0 alpha1 queries =
      ok (if decide (PTOP.GuardModel.traceGuard c ∧ PTOP.GuardModel.guard4Fixed c)
          then core.result.Result.Ok ()
          else core.result.Result.Err verifier.Error.Rejected)) := by
  intro c
  have hEarly : issuedEarlyRecord c sem.alpha = c :=
    issuedGuardRecord_early R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
  constructor
  · have h1 := check_extra_mask_challenges_decision R hAny hPair c sem.alpha hP3.1
    rw [hEarly] at h1
    exact h1
  · unfold lateGuardsGate
    have htr : prover.trace_guard w sem.alpha queries =
        ok (if decide (PTOP.GuardModel.traceGuard c)
            then core.result.Result.Ok ()
            else core.result.Result.Err verifier.Error.Rejected) :=
      B_trace_at_call_site R hAny hPair payload inst sem hP3 t4 t5 s22
        gamma kappa alpha0 alpha1 w queries hw_new hqueries
    have hg4 : prover.guard4.check w sem.alpha (alloc.vec.Vec.deref val1) gamma alpha0 alpha1 queries =
        ok (decide (PTOP.GuardModel.guard4Fixed c)) :=
      B_guard4_at_call_site R payload inst sem hP3 t t1 t2 t3 t4 t5
        s2 s5 s9 s19 s22 gamma kappa alpha0 alpha1 w val1 queries
        hgamma hw_new hkappa hmat halpha0 halpha1 hqueries
    rw [htr, bind_ok]
    by_cases hT : PTOP.GuardModel.traceGuard c
    · simp only [hT, decide_true, ite_true, true_and,
        core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
      rw [hg4, bind_ok]
      by_cases hG : PTOP.GuardModel.guard4Fixed c
      · simp [hG]
      · simp [hG]
    · simp [hT, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]

#print axioms check_extra_mask_challenges_decision
#print axioms B_trace_at_call_site
#print axioms B_guard4_at_call_site
#print axioms all_five_guards_decision

end PTOP.R2L.C
end
