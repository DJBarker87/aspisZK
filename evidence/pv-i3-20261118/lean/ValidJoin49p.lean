import ValidJoin49o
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

/-- Canonicality of the already-used field-to-emission representative. -/
theorem emitted_rep_canonical49 (x : QM31Exact) : CanonQM31 (emittedRep42 x) := by
  have hb (v : M31Exact) : CanonM31 (baseWord42 v) := by
    change (baseWord42 v).val < 2147483647
    rw [baseWord42_val]
    exact ZMod.val_lt v
  exact ⟨⟨hb _, hb _⟩, ⟨hb _, hb _⟩⟩

/-- Both helper sums at every clear pair, using cellwise registry readback
and compile_registry_pairing45. ADDED public correspondence and successful
registry constructor remain named; allocation availability is not asserted. -/
theorem model_helper_sums49 {E : Type} [Field E]
    (std : StdRangeInclusiveContains) (contents : StdVecReserveContents) (mapRow : StdArrayMapIdentityM31)
    (platform : I1.PlatformWord64) (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (sp : DigestPublic)
    (added_public49 : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (R : alloc.vec.Vec CLink)
    (added_registry_success49 : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok R))
    (c : aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda)
    (clear : helperClear23 (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi)) :
    LaneSums31 (encodeColumns42 (witnessAt23 pivot pub (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi))) := by
  have hp := compile_registry_pairing45 std contents mapRow platform payment compiled hcompile R added_registry_success49
  obtain ⟨R',hR',hsum,hoff⟩ := registry_rational_sums45 platform contents compiled hp c.lambda (absQM31 c.chi)
  have he : R' = R := core.result.Result.Ok.inj (Result.ok_injective (hR'.symm.trans added_registry_success49))
  subst R'
  have hread := helper_registry_readback49 platform contents base pivot pub shape payment compiled hcompile sp
    added_public49 R added_registry_success49 c hlam clear
  constructor
  · calc
      _ = ∑ r ∈ Finset.range 1024,
          (regP (absQM31 c.chi) compiled.trace compiled.public_statement.live_snapshot.next_pair_index c.lambda R.val 136 r -
           regC (absQM31 c.chi) compiled.trace compiled.public_statement.live_snapshot.next_pair_index c.lambda R.val 136 r) :=
        Finset.sum_congr rfl (fun r hr => hread r (Finset.mem_range.mp hr))
      _ = 0 := hsum
  · exact model_helper_off_active47 pivot pub (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi)

#print axioms emitted_rep_canonical49
#print axioms model_helper_sums49
end I3
