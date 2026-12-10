import ValidJoin49y
import ValidJoin49ac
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
theorem trace_constraints_arbitrary49

    (platform : I1.PlatformWord64) (payment : Payment32) (compiled : I1.Compilation)
    (hcompile : CompileReturn32 payment compiled) (sp : DigestPublic)
    (added_public44 : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic (publicOf32 payment compiled) = ok sp)
    (columns : QColumns)
    (added_columns_agree_value44 : ColumnsAgree23 columns compiled)
    (added_columns_agree_copy44 : ColumnsAgreeCopy27 columns compiled)
    (added_columns_agree_partial44 : ColumnsAgreePartial23 columns compiled)
    (point : Nat → Polynomial QM31Exact) (x : QM31Exact) (r : Nat) (hr : r < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r / 2 ^ (9-i)) % 2 = 0 then 0 else 1) :
    (∀ j, (semanticPackedPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 0)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 1)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 2)
      (publicDigestPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point)
        (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 0)) j).eval x = 0) ∧
    (∀ j, j < 4 → (projectedPoseidonPolynomial
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 0)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 1)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 2)
      (pointLowPolynomial point) (highRangePolynomial (pointHighPolynomial point) 0 57) j).eval x = 0) := by
  constructor
  · intro j
    exact sem_zero31 platform (publicOf32 payment compiled) compiled
      (spendinput32 payment compiled hcompile) sp added_public44 columns
      added_columns_agree_value44 added_columns_agree_copy44 point _ _ _ x r hr hp
      (fun i hi => selected_opening_claim26 columns _ 0 (by omega) i hi)
      (fun i hi => selected_opening_claim26 columns _ 1 (by omega) i hi)
      (fun i hi => selected_opening_claim26 columns _ 2 (by omega) i hi) added_columns_agree_partial44 j
  · intro j hj
    exact composition_poseidon_arbitrary49 compiled
      (compile_poseidon_rows44 platform payment compiled hcompile) columns
      (columns_agree_poseidon_of_copy27 columns compiled added_columns_agree_copy44)
      point x r hr hp j hj

attribute [local irreducible] PTOP.EarlyRows.mle PTOP.MaskValidity2.view
attribute [local irreducible] evaluatedCopyRow44 copyPolyRow
attribute [local irreducible] PTOP.ConcreteSources2Pivot.bSource2

/-- Composition vanishing on arbitrary model b-masks. ADDED premises are
public binding, length-ten shift, original genuine columns and original
bank agreement; compile-bound theorems supply the last two. -/
theorem masked_comp_zero49 {E : Type} [Field E]

 (trailing : StdU16TrailingZerosAdopted16Nov)
    (platform : I1.PlatformWord64) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (shape : PTOP.TraceReadsP.TerminalShape pivot pub)
    (added_shift49 : PublicShiftOn10_45 pub.shift) (T : Columns QM31Exact 10)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (sp : DigestPublic)
    (added_public49 : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (added_agree_value49 : ColumnsAgree23 (encodeColumns42 T) compiled)
    (added_agree_copy49 : ColumnsAgreeCopy27 (encodeColumns42 T) compiled)
    (added_agree_partial49 : ColumnsAgreePartial23 (encodeColumns42 T) compiled)
    (bmask : PTOP.LinkModelPivot.BIndependent pivot pub base (PTOP.TraceModelP.elig pivot pub))
    (c : aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda)
    (added_genuine49 : GenuineColumns44 sp c (encodeColumns42 T)) :
    CompZero31 sp c (encodeColumns42 (T + PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) bmask)) := by
  let columns := encodeColumns42 (T + PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) bmask)
  have hag := masked_trace_agreements49 pivot pub base shape.toSelectedShape.toPublicShape T compiled
    added_agree_value49 added_agree_copy49 bmask
  have hpar := public_copy_parameters49 payment compiled sp added_public49
  intro r hr point x hp
  have ht := trace_constraints_arbitrary49 platform payment compiled hcompile sp
    added_public49 columns hag.1 hag.2
    (masked_trace_partial49 pivot pub base shape.toSelectedShape.toPublicShape T compiled added_agree_partial49 bmask) point x r hr hp
  unfold completeCompositionPolynomial assembledCompositionPolynomial
  apply comp_zero31
  · exact masked_copy_zero49 platform trailing pivot pub base shape added_shift49 T bmask sp
      (modelVariantOf48 payment) hpar.2 c hlam added_genuine49 point ⟨r,hr⟩ x hp
  · intro j _
    exact ht.1 j
  · exact ht.2

/-- Unconditional composition vanishing on arbitrary model b-masks under the muted copy residual. -/
theorem masked_comp_zero49_total {E : Type} [Field E]
    (trailing : StdU16TrailingZerosAdopted16Nov)
    (platform : I1.PlatformWord64) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (shape : PTOP.TraceReadsP.TerminalShape pivot pub)
    (added_shift49 : PublicShiftOn10_45 pub.shift) (T : Columns QM31Exact 10)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (sp : DigestPublic)
    (added_public49 : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (added_agree_value49 : ColumnsAgree23 (encodeColumns42 T) compiled)
    (added_agree_copy49 : ColumnsAgreeCopy27 (encodeColumns42 T) compiled)
    (added_agree_partial49 : ColumnsAgreePartial23 (encodeColumns42 T) compiled)
    (bmask : PTOP.LinkModelPivot.BIndependent pivot pub base (PTOP.TraceModelP.elig pivot pub))
    (c : aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda)
    (added_genuine49 : GenuineColumns44Total sp c (encodeColumns42 T)) :
    CompZero31 sp c (encodeColumns42 (T + PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) bmask)) := by
  let columns := encodeColumns42 (T + PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) bmask)
  have hag := masked_trace_agreements49 pivot pub base shape.toSelectedShape.toPublicShape T compiled
    added_agree_value49 added_agree_copy49 bmask
  have hpar := public_copy_parameters49 payment compiled sp added_public49
  intro r hr point x hp
  have ht := trace_constraints_arbitrary49 platform payment compiled hcompile sp
    added_public49 columns hag.1 hag.2
    (masked_trace_partial49 pivot pub base shape.toSelectedShape.toPublicShape T compiled added_agree_partial49 bmask) point x r hr hp
  unfold completeCompositionPolynomial assembledCompositionPolynomial
  apply comp_zero31
  · exact masked_copy_zero49_total platform trailing pivot pub base shape added_shift49 T bmask sp
      (modelVariantOf48 payment) hpar.2 c hlam added_genuine49 point ⟨r,hr⟩ x hp
  · intro j _
    exact ht.1 j
  · exact ht.2

#print axioms trace_constraints_arbitrary49
#print axioms masked_comp_zero49
#print axioms masked_comp_zero49_total
end I3
