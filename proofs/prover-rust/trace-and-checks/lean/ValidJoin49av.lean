import ValidJoin49au
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.ComposeArithmetic23P
open PTOP.SpecAttempt (Public)
open I2 aspis_statement.pool_v1.pair_forest_trace
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] R0P.copyLinks encodeColumns42 actualSelectedPolynomial
/-- Both helper sums with native registry-success removed. The only ADDED
public equation is unchanged from model_helper_sums49; local literal table
and pairing facts are discharged in this proof. -/
theorem model_helper_sums49_literal {E : Type} [Field E]
 (contents : StdVecTryReserveExactContents)
    (platform : I1.PlatformWord64) (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (sp : DigestPublic)
    (added_public49 : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (c : aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda)
    (clear : helperClear23 (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi)) :
    LaneSums31 (encodeColumns42 (witnessAt23 pivot pub (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi))) := by
  obtain ⟨R,htable⟩ := literal_table49 platform
  have hpair := literal_pairing49 platform payment compiled hcompile R htable
  have hsum := rational_balance_literal49 platform compiled R htable hpair c.lambda (absQM31 c.chi)
  have hread := helper_literal_readback49 platform base pivot pub shape payment compiled hcompile sp
    added_public49 R htable c hlam clear
  constructor
  · calc
      _ = ∑ r ∈ Finset.range 1024,
          (regP (absQM31 c.chi) compiled.trace compiled.public_statement.live_snapshot.next_pair_index c.lambda R.val 136 r -
           regC (absQM31 c.chi) compiled.trace compiled.public_statement.live_snapshot.next_pair_index c.lambda R.val 136 r) :=
        Finset.sum_congr rfl (fun r hr => hread r (Finset.mem_range.mp hr))
      _ = 0 := hsum
  · exact model_helper_off_active47 pivot pub (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi)


/-- Unconditional helper sums without `helperClear23`. -/
theorem model_helper_sums49_literal_total {E : Type} [Field E]
    (platform : I1.PlatformWord64) (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (sp : DigestPublic)
    (added_public49 : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (c : aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda) :
    LaneSums31 (encodeColumns42 (witnessAt23 pivot pub (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi))) := by
  obtain ⟨R,htable⟩ := literal_table49 platform
  have hpair := literal_pairing49 platform payment compiled hcompile R htable
  have hsum := rational_balance_literal49 platform compiled R htable hpair c.lambda (absQM31 c.chi)
  have hread := helper_literal_readback49_total platform base pivot pub shape payment compiled hcompile sp
    added_public49 R htable c hlam
  constructor
  · calc
      _ = ∑ r ∈ Finset.range 1024,
          (regP (absQM31 c.chi) compiled.trace compiled.public_statement.live_snapshot.next_pair_index c.lambda R.val 136 r -
           regC (absQM31 c.chi) compiled.trace compiled.public_statement.live_snapshot.next_pair_index c.lambda R.val 136 r) :=
        Finset.sum_congr rfl (fun r hr => hread r (Finset.mem_range.mp hr))
      _ = 0 := hsum
  · exact model_helper_off_active47 pivot pub (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi)

#print axioms model_helper_sums49_literal
#print axioms model_helper_sums49_literal_total
end I3
