import R2LEffectsPublicAddress
import R2LCompileCanonicalRest

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisV8R19.SourceDuplexStep PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PVSim.Causal
set_option autoImplicit false

theorem compiled_statement_digest (p : I3.Payment32)
    (c : I1.Compilation) (platform : I1.PlatformWord64)
    (returned : I3.CompileReturn32 p c) (oracle : Hash) :
    SourceStatementDigest oracleDigest (I3.publicOf32 p c) oracle
      (sourceState (oracle (Compile.sourcePublic (I3.publicOf32 p c)).pubBytes)) := by
  obtain ⟨bytes,serialized⟩ := Compile.compile_public_bytes_returns platform p c returned
  apply (interpreted_statement_digest _ _ _).mpr
  refine ⟨bytes,serialized,?_⟩
  rw [source_public_digest_address _ _ serialized]

theorem compiled_statement_digest_iff (p : I3.Payment32)
    (c : I1.Compilation) (platform : I1.PlatformWord64)
    (returned : I3.CompileReturn32 p c) (oracle : Hash) (statement : Array U8 32#usize) :
    SourceStatementDigest oracleDigest (I3.publicOf32 p c) oracle statement ↔
      statement = sourceState (oracle (Compile.sourcePublic (I3.publicOf32 p c)).pubBytes) := by
  constructor
  · exact statement_digest_model _ _ _
  · intro eq
    rw [eq]
    exact compiled_statement_digest p c platform returned oracle

end PTOP.R2L
end
