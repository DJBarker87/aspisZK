import R2LMaterialHelper

noncomputable section
namespace PTOP.R2L.Material
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open I3
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] encodeColumns42 actualTerminalPolynomial
  PTOP.EarlyRows.mle PTOP.MaskValidity2.view

/-- Generic compiler-backed all-mask terminal boundary, before any reached
attempt. Challenges and masks remain variables; no fixture bank is used. -/
theorem boundary_compiled {E : Type} [Field E]
    (contents : I2.StdVecTryReserveExactContents)
    (trailing : StdU16TrailingZerosAdopted16Nov) (platform : I1.PlatformWord64)
    (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : PTOP.SpecAttempt.Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceReadsP.TerminalShape pivot pub) (hpivot : pivot ∉ pub.inactive)
    (shift : PublicShiftOn10_45 pub.shift)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (sp : DigestPublic)
    (public_eq : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (clear : helperClear23 (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) pub.challenge.lambda pub.challenge.chi) :
    PTOP.SpecAttemptPivot.boundaryValid pivot (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 pivot pub base (PTOP.TraceModelP.elig pivot pub)
        (PTOP.TraceModelP.depR pivot pub))
      (terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp) pub
      (witnessAt23 pivot pub (preOf39 (canonicalEmbedding42 base) compiled)
        (indexOf47 compiled) (modelVariantOf48 payment) pub.challenge.lambda pub.challenge.chi) := by
  let pre := preOf39 (canonicalEmbedding42 base) compiled
  let T := witnessAt23 pivot pub pre (indexOf47 compiled) (modelVariantOf48 payment)
    pub.challenge.lambda pub.challenge.chi
  let c := emittedChallenge42 pub.challenge pub.eta
  have hc : helperClear23 pre (indexOf47 compiled) (modelVariantOf48 payment)
      (absQM31 c.lambda) (absQM31 c.chi) := by
    simpa only [c, emittedChallenge42, abs_emittedRep42] using clear
  have cn : CanonQM31 c.lambda := emitted_rep_canonical49 _
  have pars := public_copy_parameters49 payment compiled sp public_eq
  have genuine := genuine_columns49 platform pivot pub shape.toSelectedShape.toPublicShape pre
    compiled.public_statement.live_snapshot.next_pair_index (modelVariantOf48 payment) sp
    pars.1 pars.2 c cn hc
  have sums := model_helper_sums49_literal contents platform base pivot pub
    shape.toSelectedShape.toPublicShape payment compiled hcompile sp public_eq c cn hc
  have genuine' : GenuineColumns44 sp c (encodeColumns42 T) := by
    simpa only [T, c, indexOf47, emittedChallenge42, abs_emittedRep42] using genuine
  have sums' : LaneSums31 (encodeColumns42 T) := by
    simpa only [T, c, emittedChallenge42, abs_emittedRep42] using sums
  have agree := model_trace_agreements44 base pivot pub shape.toSelectedShape.toPublicShape
    platform payment compiled hcompile (indexOf47 compiled) (modelVariantOf48 payment)
    pub.challenge.lambda pub.challenge.chi
  exact model_all_masks49 trailing platform pivot pub base shape hpivot shift
    (PTOP.ConcreteSources.aSource base 10) T payment compiled hcompile sp public_eq agree.1 agree.2
    (model_trace_partial44 base pivot pub shape.toSelectedShape.toPublicShape platform
      payment compiled hcompile (indexOf47 compiled) (modelVariantOf48 payment) pub.challenge.lambda pub.challenge.chi)
    (witness_at_balanced43 pivot pub shape hpivot pre (indexOf47 compiled) (modelVariantOf48 payment)
      pub.challenge.lambda pub.challenge.chi) c cn
    (terminal_match_on10_45 base (terminalTransport42 base (canonicalEmbedding42 base)) sp pub c
      encodeColumns42 (terminalChallenge42_canonical base (canonicalEmbedding42 base) pub)
      (terminalClaims45_of_shift pub shift)) genuine' sums'

/-- Unconditional compiler-backed all-mask terminal boundary under the muted copy residual
(no `helperClear23` guard). -/
theorem boundary_compiled_total {E : Type} [Field E]
    (trailing : StdU16TrailingZerosAdopted16Nov) (platform : I1.PlatformWord64)
    (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : PTOP.SpecAttempt.Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceReadsP.TerminalShape pivot pub) (hpivot : pivot ∉ pub.inactive)
    (shift : PublicShiftOn10_45 pub.shift)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (sp : DigestPublic)
    (public_eq : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp) :
    PTOP.SpecAttemptPivot.boundaryValid pivot (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 pivot pub base (PTOP.TraceModelP.elig pivot pub)
        (PTOP.TraceModelP.depR pivot pub))
      (terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp) pub
      (witnessAt23 pivot pub (preOf39 (canonicalEmbedding42 base) compiled)
        (indexOf47 compiled) (modelVariantOf48 payment) pub.challenge.lambda pub.challenge.chi) := by
  let pre := preOf39 (canonicalEmbedding42 base) compiled
  let T := witnessAt23 pivot pub pre (indexOf47 compiled) (modelVariantOf48 payment)
    pub.challenge.lambda pub.challenge.chi
  let c := emittedChallenge42 pub.challenge pub.eta
  have cn : CanonQM31 c.lambda := emitted_rep_canonical49 _
  have pars := public_copy_parameters49 payment compiled sp public_eq
  have genuine := genuine_columns49_total platform pivot pub shape.toSelectedShape.toPublicShape pre
    compiled.public_statement.live_snapshot.next_pair_index (modelVariantOf48 payment) sp
    pars.1 pars.2 c cn
  have sums := model_helper_sums49_literal_total platform base pivot pub
    shape.toSelectedShape.toPublicShape payment compiled hcompile sp public_eq c cn
  have genuine' : GenuineColumns44Total sp c (encodeColumns42 T) := by
    simpa only [T, c, indexOf47, emittedChallenge42, abs_emittedRep42] using genuine
  have sums' : LaneSums31 (encodeColumns42 T) := by
    simpa only [T, c, emittedChallenge42, abs_emittedRep42] using sums
  have agree := model_trace_agreements44 base pivot pub shape.toSelectedShape.toPublicShape
    platform payment compiled hcompile (indexOf47 compiled) (modelVariantOf48 payment)
    pub.challenge.lambda pub.challenge.chi
  exact model_all_masks49_total trailing platform pivot pub base shape hpivot shift
    (PTOP.ConcreteSources.aSource base 10) T payment compiled hcompile sp public_eq agree.1 agree.2
    (model_trace_partial44 base pivot pub shape.toSelectedShape.toPublicShape platform
      payment compiled hcompile (indexOf47 compiled) (modelVariantOf48 payment) pub.challenge.lambda pub.challenge.chi)
    (witness_at_balanced43 pivot pub shape hpivot pre (indexOf47 compiled) (modelVariantOf48 payment)
      pub.challenge.lambda pub.challenge.chi) c cn
    (terminal_match_on10_45 base (terminalTransport42 base (canonicalEmbedding42 base)) sp pub c
      encodeColumns42 (terminalChallenge42_canonical base (canonicalEmbedding42 base) pub)
      (terminalClaims45_of_shift pub shift)) genuine' sums'

#print axioms boundary_compiled
#print axioms boundary_compiled_total
end PTOP.R2L.Material
end
