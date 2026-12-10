import R2LMaterialPadding

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Material
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open I3
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
attribute [local irreducible] encodeColumns42 colCell23 rowBits42

/-- Pull the literal emitted helper's lane-sum supplier back to ALL field
challenges, using canonical encoding and the physical row bijection. -/
theorem helper_balance_compiled {E : Type} [Field E]
    (contents : I2.StdVecTryReserveExactContents)
    (platform : I1.PlatformWord64)
    (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : PTOP.SpecAttempt.Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (sp : DigestPublic)
    (public_eq : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (lambda chi : QM31Exact)
    (clear : helperClear23 (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) lambda chi) :
    ∑ r, PTOP.TraceValidityP.helperR (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) lambda chi r = 0 := by
  let ch : SemanticChallenges22 QM31Exact :=
    { lambda := lambda, chi := chi, theta := 0, zc := fun _ => 0, mu := 0 }
  let c := emittedChallenge42 ch 0
  have cn : CanonQM31 c.lambda := emitted_rep_canonical49 lambda
  have hc : helperClear23 (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi) := by
    simpa only [c, ch, emittedChallenge42, abs_emittedRep42] using clear
  have hs := (model_helper_sums49_literal contents platform base pivot pub shape
    payment compiled hcompile sp public_eq c cn hc).1
  simp only [c, ch, emittedChallenge42, abs_emittedRep42] at hs
  let T := witnessAt23 pivot pub (preOf39 (canonicalEmbedding42 base) compiled)
    (indexOf47 compiled) (modelVariantOf48 payment) lambda chi
  have cell (r : Fin 1024) : colCell23 (encodeColumns42 T) 26 r.val = T 26 (rowBits42 r) := by
    simpa only [rowIndex_bits42, show (26 : Fin 29).val = 26 from rfl]
      using encodeColumns42_cells T 26 (rowBits42 r)
  change (∑ r ∈ Finset.range 1024, colCell23 (encodeColumns42 T) 26 r) = 0 at hs
  rw [← Fin.sum_univ_eq_sum_range (fun r => colCell23 (encodeColumns42 T) 26 r) 1024] at hs
  simp_rw [cell] at hs
  rw [row_sum_field42] at hs
  simpa only [T, witnessAt23, if_pos rfl, ite_true] using hs

/-- Exact Package4 helper field. Compiler return and the native semantic-public
equation remain explicit; no exported bank or reached attempt is substituted. -/
theorem helper_balance {E : Type} [Field E]
    (m : ModelData QM31Exact E)
    (contents : I2.StdVecTryReserveExactContents)
    (platform : I1.PlatformWord64)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (binding : CompileBinding m payment compiled) (sp : DigestPublic)
    (public_eq : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp) : m.helper_balance_added := by
  change ∀ lambda chi, helperClear23 m.pre m.index m.variant lambda chi →
    ∑ r, PTOP.TraceValidityP.helperR m.pre m.index m.variant lambda chi r = 0
  rw [binding.1, binding.2.1, binding.2.2]
  exact helper_balance_compiled contents platform m.base m.pivot m.g
    m.terminalShape.toSelectedShape.toPublicShape payment compiled hcompile sp public_eq

/-- Unconditional helper balance for ALL `(lambda, chi)` (no `helperClear23`). -/
theorem helper_balance_compiled_total {E : Type} [Field E]
    (platform : I1.PlatformWord64)
    (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : PTOP.SpecAttempt.Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (sp : DigestPublic)
    (public_eq : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (lambda chi : QM31Exact) :
    ∑ r, PTOP.TraceValidityP.helperR (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) lambda chi r = 0 := by
  let ch : SemanticChallenges22 QM31Exact :=
    { lambda := lambda, chi := chi, theta := 0, zc := fun _ => 0, mu := 0 }
  let c := emittedChallenge42 ch 0
  have cn : CanonQM31 c.lambda := emitted_rep_canonical49 lambda
  have hs := (model_helper_sums49_literal_total platform base pivot pub shape
    payment compiled hcompile sp public_eq c cn).1
  simp only [c, ch, emittedChallenge42, abs_emittedRep42] at hs
  let T := witnessAt23 pivot pub (preOf39 (canonicalEmbedding42 base) compiled)
    (indexOf47 compiled) (modelVariantOf48 payment) lambda chi
  have cell (r : Fin 1024) : colCell23 (encodeColumns42 T) 26 r.val = T 26 (rowBits42 r) := by
    simpa only [rowIndex_bits42, show (26 : Fin 29).val = 26 from rfl]
      using encodeColumns42_cells T 26 (rowBits42 r)
  change (∑ r ∈ Finset.range 1024, colCell23 (encodeColumns42 T) 26 r) = 0 at hs
  rw [← Fin.sum_univ_eq_sum_range (fun r => colCell23 (encodeColumns42 T) 26 r) 1024] at hs
  simp_rw [cell] at hs
  rw [row_sum_field42] at hs
  simpa only [T, witnessAt23, if_pos rfl, ite_true] using hs

/-- Unconditional helper balance on a `ModelData` record (no `helperClear23`). -/
theorem helper_balance_total {E : Type} [Field E]
    (m : ModelData QM31Exact E)
    (platform : I1.PlatformWord64)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (binding : CompileBinding m payment compiled) (sp : DigestPublic)
    (public_eq : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp) :
    ∀ lambda chi, ∑ r, PTOP.TraceValidityP.helperR m.pre m.index m.variant lambda chi r = 0 := by
  rw [binding.1, binding.2.1, binding.2.2]
  exact helper_balance_compiled_total platform m.base m.pivot m.g
    m.terminalShape.toSelectedShape.toPublicShape payment compiled hcompile sp public_eq

#print axioms helper_balance_compiled
#print axioms helper_balance_compiled_total
#print axioms helper_balance
#print axioms helper_balance_total
end PTOP.R2L.Material
end
