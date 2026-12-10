import ValidJoin49ae
import CompilerRowPartialZero23S7
noncomputable section
namespace I3
open Classical Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
attribute [local irreducible] encodeColumns42 R0P.copyLinks actualTerminalPolynomial

attribute [local irreducible] PTOP.EarlyRows.mle PTOP.MaskValidity2.view
attribute [local irreducible] evaluatedCopyRow44 copyPolyRow
attribute [local irreducible] PTOP.ConcreteSources2Pivot.bSource2

/-- Exact all-mask boundary, with ADDED local readback/transport/balance
premises explicit. No noninterference structure is assumed. -/
theorem model_all_masks49 {E A : Type} [Field E] [AddCommGroup A]

 (trailing : StdU16TrailingZerosAdopted16Nov)
    (platform : I1.PlatformWord64) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (shape : PTOP.TraceReadsP.TerminalShape pivot pub)
    (hpivot : pivot ∉ pub.inactive) (added_shift49 : PublicShiftOn10_45 pub.shift)
    (aSource : A →+ Columns QM31Exact 10) (T : Columns QM31Exact 10)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (sp : DigestPublic)
    (added_public49 : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (added_agree_value49 : ColumnsAgree23 (encodeColumns42 T) compiled)
    (added_agree_copy49 : ColumnsAgreeCopy27 (encodeColumns42 T) compiled)
    (added_agree_partial49 : ColumnsAgreePartial23 (encodeColumns42 T) compiled)
    (added_balance49 : ∀ i, inactiveLAt pivot pub.inactive (T (uLane i)) = 0)
    (c : aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda)
    (added_match49 : TerminalMatchOn10_45 base (terminalTransport42 base (canonicalEmbedding42 base))
      sp pub c encodeColumns42)
    (added_genuine49 : GenuineColumns44 sp c (encodeColumns42 T))
    (added_sums49 : LaneSums31 (encodeColumns42 T)) :
    PTOP.SpecAttemptPivot.boundaryValid pivot aSource
      (PTOP.ConcreteSources2Pivot.bSource2 pivot pub base (PTOP.TraceModelP.elig pivot pub)
        (PTOP.TraceModelP.depR pivot pub))
      (terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp) pub T := by
  intro a b
  let bSource := PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub)
  have hbal := (PTOP.TraceReadsP.source_fields pivot pub base shape.toSelectedShape hpivot).1
  have hv : (fun x => (traceClaims (row25 (extraCoefficients pub.order pub.first) pub.shift x
      (sourceColumns pivot pub.inactive aSource bSource T a b))).1) =
      (fun x => PTOP.MaskValidity2.view pub.shift (T+bSource b) x) := by
    funext x
    rw [claims_view44]
    exact PTOP.MaskValidity2Pivot.source_view pivot pub.inactive aSource bSource T added_balance49 hbal
      pub.shift a b x
  have hz := model_terminal_cube_zero49 base sp pub platform trailing c added_match49 (T+bSource b)
    (masked_comp_zero49 trailing platform pivot pub base shape added_shift49 T
      payment compiled hcompile sp added_public49 added_agree_value49 added_agree_copy49 added_agree_partial49 b c hlam added_genuine49)
    (encoded_lane_sums_add49 T (bSource b) added_sums49 (mask_lane_sums49 pivot pub base shape hpivot b))
  apply Eq.trans _ hz
  apply congrArg (cube 10)
  funext x
  exact congrArg (fun U => terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp U x pub.challenge)
    (congrFun hv x)

/-- Unconditional all-mask boundary under the muted copy residual (no `rowClear44`). -/
theorem model_all_masks49_total {E A : Type} [Field E] [AddCommGroup A]
    (trailing : StdU16TrailingZerosAdopted16Nov)
    (platform : I1.PlatformWord64) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (shape : PTOP.TraceReadsP.TerminalShape pivot pub)
    (hpivot : pivot ∉ pub.inactive) (added_shift49 : PublicShiftOn10_45 pub.shift)
    (aSource : A →+ Columns QM31Exact 10) (T : Columns QM31Exact 10)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (sp : DigestPublic)
    (added_public49 : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (added_agree_value49 : ColumnsAgree23 (encodeColumns42 T) compiled)
    (added_agree_copy49 : ColumnsAgreeCopy27 (encodeColumns42 T) compiled)
    (added_agree_partial49 : ColumnsAgreePartial23 (encodeColumns42 T) compiled)
    (added_balance49 : ∀ i, inactiveLAt pivot pub.inactive (T (uLane i)) = 0)
    (c : aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda)
    (added_match49 : TerminalMatchOn10_45 base (terminalTransport42 base (canonicalEmbedding42 base))
      sp pub c encodeColumns42)
    (added_genuine49 : GenuineColumns44Total sp c (encodeColumns42 T))
    (added_sums49 : LaneSums31 (encodeColumns42 T)) :
    PTOP.SpecAttemptPivot.boundaryValid pivot aSource
      (PTOP.ConcreteSources2Pivot.bSource2 pivot pub base (PTOP.TraceModelP.elig pivot pub)
        (PTOP.TraceModelP.depR pivot pub))
      (terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp) pub T := by
  intro a b
  let bSource := PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub)
  have hbal := (PTOP.TraceReadsP.source_fields pivot pub base shape.toSelectedShape hpivot).1
  have hv : (fun x => (traceClaims (row25 (extraCoefficients pub.order pub.first) pub.shift x
      (sourceColumns pivot pub.inactive aSource bSource T a b))).1) =
      (fun x => PTOP.MaskValidity2.view pub.shift (T+bSource b) x) := by
    funext x
    rw [claims_view44]
    exact PTOP.MaskValidity2Pivot.source_view pivot pub.inactive aSource bSource T added_balance49 hbal
      pub.shift a b x
  have hz := model_terminal_cube_zero49 base sp pub platform trailing c added_match49 (T+bSource b)
    (masked_comp_zero49_total trailing platform pivot pub base shape added_shift49 T
      payment compiled hcompile sp added_public49 added_agree_value49 added_agree_copy49 added_agree_partial49 b c hlam added_genuine49)
    (encoded_lane_sums_add49 T (bSource b) added_sums49 (mask_lane_sums49 pivot pub base shape hpivot b))
  apply Eq.trans _ hz
  apply congrArg (cube 10)
  funext x
  exact congrArg (fun U => terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp U x pub.challenge)
    (congrFun hv x)

#print axioms model_all_masks49
#print axioms model_all_masks49_total
end I3
