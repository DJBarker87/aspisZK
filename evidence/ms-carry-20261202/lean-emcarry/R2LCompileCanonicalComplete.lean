import R2LCompileNextFrontier
import R2LCompileCanonicalConstructor

noncomputable section
namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Every one of the seven previously explicit residual word obligations now
comes from the exact successful compilation. All retained rows are named. -/
theorem compile_canonical_rest (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31)
    (p : I3.Payment32) (c : I1.Compilation) (returned : I3.CompileReturn32 p c) :
    PublicCanonicalRest (semanticView (I3.publicOf32 p c)) := by
  obtain ⟨ha,hn,hr,hc,ht⟩ := compile_five_canonical platform std mapRow p c returned
  refine ⟨ha,hn,hr,hc,compile_amount_canonical platform p c returned,ht,?_⟩
  cases p <;> exact compile_next_frontier_canonical platform mapRow _ c returned

/-- Returningness of the actual public serializer for every CompileReturn32,
without a fixture identity, serializer-success premise or residual word bundle. -/
theorem compile_public_bytes_returns (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31)
    (p : I3.Payment32) (c : I1.Compilation) (returned : I3.CompileReturn32 p c) :
    ∃ bytes : alloc.vec.Vec U8, r0.Public.public_bytes (I3.publicOf32 p c) = ok (.Ok bytes) := by
  apply public_bytes_success platform
  exact compile_canonical_of_rest platform p c returned
    (compile_canonical_rest platform std mapRow p c returned)

/-- Source-attached constructor result. The three named top rows and actual
compile return suffice; no extra canonicality or serializer hypothesis remains.
The separate record/domain/chart attachment is not asserted by this theorem. -/
theorem from_source_compiler_returns (i : Inputs) (p : I3.Payment32) (c : I1.Compilation)
    (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains)
    (mapRow : I2.StdArrayMapIdentityM31) (returned : I3.CompileReturn32 p c) :
    fromSource i p c = ok (.Ok (sourceModel i p c)) ∧
      (∃ bytes : alloc.vec.Vec U8,
        r0.Public.public_bytes (I3.publicOf32 p c) = ok (.Ok bytes) ∧
        (sourceModel i p c).publicInput.pubBytes = bytes.val.map modelByte) ∧
      PTOP.R2L.CompileBinding (sourceModel i p c) p c ∧
      PTOP.R2L.Package2 (sourceModel i p c) := by
  exact from_source_of_canonical_rest i p c platform returned
    (compile_canonical_rest platform std mapRow p c returned)

#print axioms compile_canonical_rest
#print axioms compile_public_bytes_returns
#print axioms from_source_compiler_returns
end PTOP.R2L.Compile
end
