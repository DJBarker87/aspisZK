import Pin3ConBridge
import Pin3ConCompose
import Pin3ConHonest

/-!
# Stage-7 Target: Folded Sumcheck Complete with Both Undischarged Contracts Eliminated

Combines:
- `Pin3ConBridge.prove_sumcheck_folded_complete_at` + `host_closure_3_preserves_capture`
- `Pin3ConCompose.host_compose_spec_at_discharged` / `_r35` (discharges `ComposeSpecAt`
  at the real `build_with_helper_mode.closure_3` call site with no `htotal` hypothesis,
  requiring only `ValidSemanticPublic sp`)
- `Pin3ConHonest.folded_sumcheck_honest_discharged` (discharges `FinishRoundTrace` and
  `FoldedSumcheckHonest` across all 10 rounds outside the named round-9 `ActivePole` event)
-/

set_option maxHeartbeats 600000

noncomputable section
namespace Pin3Con
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold

attribute [local irreducible] Pin3Redo.hostEvalCompose

/-- Full completeness of `host_sumcheck.prove_sumcheck_folded` at the real
    `build_with_helper_mode.closure_3` call site (`I3.StdArrayMapPointwise19` variant).
    Free of `ComposeSpec`, `ComposeSpecAt`, `FinishRoundTrace`, and `FoldedSumcheckHonest`. -/
theorem prove_sumcheck_folded_complete_host
    {H T1 T2 : Type}
    (digest : aspis_core.digest.Digest32 H)
    (hdigest_total : ∀ (h : H) (s : Slice (Slice U8)), ∃ out, digest.digest h s = ok out)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (hmap : StdArrayMapTotal)
    (hclone : StdRangeCloneUsizeTotal)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (sp : I3.DigestPublic) (cpub : I3.DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self = ok sp)
    (hvalid : ValidSemanticPublic sp)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (coefficients : Std.Array aspis_core.field.QM31 1024#usize)
    (clambda : PVQM31.CanonQM31 c.lambda) (cchi : PVQM31.CanonQM31 c.chi) (ctheta : PVQM31.CanonQM31 c.theta)
    (cmu : PVQM31.CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, PVQM31.CanonQM31 q)
    (ceta : PVQM31.CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, PVQM31.CanonQM31 q)
    (ca : PVQM31.CanonM31 sp.asset_id) (cw : PVQM31.CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (hpoly : Pin3Fold.PolyOpsSpec)
    (columns : Std.Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : Pin3Fold.ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, Pin3Fold.CanonQM31 x)
    (hpc : Pin3Fold.PointClaimsSpec columns)
    (roundPoly : (Nat → Pin3Fold.QM31Exact) → Nat → Polynomial Pin3Fold.QM31Exact)
    (hrp : Pin3Fold.RoundPolySpec columns (Pin3Redo.hostEvalCompose sp c eta coefficients) roundPoly)
    (transcript : r1_wire.SemanticTranscript H)
    (hnext : transcript.next_row = 15#u8)
    (output : alloc.vec.Vec U8)
    (hfit : output.val.length + 9010 ≤ Usize.max)
    (initial_claim : aspis_core.field.QM31)
    (cclaim : Pin3Fold.CanonQM31 initial_claim)
    (eclaim : Pin3Fold.absQM31 initial_claim =
      (roundPoly (fun _ => 0) 0).eval 0 + (roundPoly (fun _ => 0) 0).eval 1)
    (hno_pole : ∀ finalPoint,
      HonestTranscriptPoint digest roundPoly 10 0#u32
        transcript (Std.Array.repeat 10#usize aspis_core.field.QM31.ZERO) (fun _ => 0) finalPoint →
      NoActivePole finalPoint) :
    ∃ pointF runningF transcriptF outputF,
      host_sumcheck.prove_sumcheck_folded digest
        (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error digest fn commit)
        transcript output initial_claim columns (self, c, eta, coefficients) =
        ok (.Ok (pointF, runningF), transcriptF, outputF) ∧
      (∀ q ∈ pointF.val, Pin3Fold.CanonQM31 q) ∧
      Pin3Fold.CanonQM31 runningF ∧
      ∃ base : Nat → Pin3Fold.QM31Exact,
        (∀ i < 10, (if i < 9 then base i else Pin3Fold.absQM31 pointF.val[9]!) = Pin3Fold.absQM31 pointF.val[i]!) ∧
        Pin3Fold.absQM31 runningF = (roundPoly base 9).eval (Pin3Fold.absQM31 pointF.val[9]!) :=
  prove_sumcheck_folded_complete_at digest
    (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error digest fn commit)
    (Pin3Redo.hostEvalCompose sp c eta coefficients)
    (self, c, eta, coefficients)
    (fun arg r f' h => host_closure_3_preserves_capture digest fn commit (self, c, eta, coefficients) arg r f' h)
    (host_compose_spec_at_discharged digest fn commit self c eta coefficients
      platform mapRow hmap hclone hco htz sp cpub hsp hvalid clambda cchi ctheta cmu czc ceta cd ca cw)
    hpoly columns hcols ccols hpc roundPoly hrp
    transcript output initial_claim cclaim eclaim
    (folded_sumcheck_honest_discharged digest hdigest_total hpoly
      roundPoly hrp.deg transcript hnext output hfit hno_pole)

/-- Full completeness of `host_sumcheck.prove_sumcheck_folded` at the real
    `build_with_helper_mode.closure_3` call site (R35 `I3.MapRows35S7` variant).
    Free of `ComposeSpec`, `ComposeSpecAt`, `FinishRoundTrace`, and `FoldedSumcheckHonest`. -/
theorem prove_sumcheck_folded_complete_host_r35
    {H T1 T2 : Type}
    (digest : aspis_core.digest.Digest32 H)
    (hdigest_total : ∀ (h : H) (s : Slice (Slice U8)), ∃ out, digest.digest h s = ok out)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (platform : I1.PlatformWord64)
    (mapRow : I3.MapRows35S7)
    (hmap : StdArrayMapTotal)
    (hclone : StdRangeCloneUsizeTotal)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (sp : I3.DigestPublic) (cpub : I3.DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self = ok sp)
    (hvalid : ValidSemanticPublic sp)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (coefficients : Std.Array aspis_core.field.QM31 1024#usize)
    (clambda : PVQM31.CanonQM31 c.lambda) (cchi : PVQM31.CanonQM31 c.chi) (ctheta : PVQM31.CanonQM31 c.theta)
    (cmu : PVQM31.CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, PVQM31.CanonQM31 q)
    (ceta : PVQM31.CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, PVQM31.CanonQM31 q)
    (ca : PVQM31.CanonM31 sp.asset_id) (cw : PVQM31.CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (hpoly : Pin3Fold.PolyOpsSpec)
    (columns : Std.Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : Pin3Fold.ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, Pin3Fold.CanonQM31 x)
    (hpc : Pin3Fold.PointClaimsSpec columns)
    (roundPoly : (Nat → Pin3Fold.QM31Exact) → Nat → Polynomial Pin3Fold.QM31Exact)
    (hrp : Pin3Fold.RoundPolySpec columns (Pin3Redo.hostEvalCompose sp c eta coefficients) roundPoly)
    (transcript : r1_wire.SemanticTranscript H)
    (hnext : transcript.next_row = 15#u8)
    (output : alloc.vec.Vec U8)
    (hfit : output.val.length + 9010 ≤ Usize.max)
    (initial_claim : aspis_core.field.QM31)
    (cclaim : Pin3Fold.CanonQM31 initial_claim)
    (eclaim : Pin3Fold.absQM31 initial_claim =
      (roundPoly (fun _ => 0) 0).eval 0 + (roundPoly (fun _ => 0) 0).eval 1)
    (hno_pole : ∀ finalPoint,
      HonestTranscriptPoint digest roundPoly 10 0#u32
        transcript (Std.Array.repeat 10#usize aspis_core.field.QM31.ZERO) (fun _ => 0) finalPoint →
      NoActivePole finalPoint) :
    ∃ pointF runningF transcriptF outputF,
      host_sumcheck.prove_sumcheck_folded digest
        (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error digest fn commit)
        transcript output initial_claim columns (self, c, eta, coefficients) =
        ok (.Ok (pointF, runningF), transcriptF, outputF) ∧
      (∀ q ∈ pointF.val, Pin3Fold.CanonQM31 q) ∧
      Pin3Fold.CanonQM31 runningF ∧
      ∃ base : Nat → Pin3Fold.QM31Exact,
        (∀ i < 10, (if i < 9 then base i else Pin3Fold.absQM31 pointF.val[9]!) = Pin3Fold.absQM31 pointF.val[i]!) ∧
        Pin3Fold.absQM31 runningF = (roundPoly base 9).eval (Pin3Fold.absQM31 pointF.val[9]!) :=
  prove_sumcheck_folded_complete_at digest
    (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error digest fn commit)
    (Pin3Redo.hostEvalCompose sp c eta coefficients)
    (self, c, eta, coefficients)
    (fun arg r f' h => host_closure_3_preserves_capture digest fn commit (self, c, eta, coefficients) arg r f' h)
    (host_compose_spec_at_discharged_r35 digest fn commit self c eta coefficients
      platform mapRow hmap hclone hco htz sp cpub hsp hvalid clambda cchi ctheta cmu czc ceta cd ca cw)
    hpoly columns hcols ccols hpc roundPoly hrp
    transcript output initial_claim cclaim eclaim
    (folded_sumcheck_honest_discharged digest hdigest_total hpoly
      roundPoly hrp.deg transcript hnext output hfit hno_pole)

#print axioms Pin3Con.prove_sumcheck_folded_complete_host
#print axioms Pin3Con.prove_sumcheck_folded_complete_host_r35

end Pin3Con
