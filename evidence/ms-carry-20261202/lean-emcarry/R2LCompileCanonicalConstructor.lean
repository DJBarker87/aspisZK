import R2LCompileCanonicalSource
import R2LCompileSerializePublic
import R2LCompileSourceData

noncomputable section
namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The remaining seven word-level source obligations after the compiler's
witness check supplies asset and live frontier. This is an OPEN supplier target,
not an adopted library row or a hidden serialization-success assumption. -/
structure PublicCanonicalRest (p : SemanticPublic) : Prop where
  anchor : ∀ v ∈ p.anchor.val, v < aspis_core.field.P
  nullifier : ∀ v ∈ p.nullifier.val, v < aspis_core.field.P
  recipient : ∀ r, p.recipient = some r → ∀ v ∈ r.val, v < aspis_core.field.P
  change : ∀ v ∈ p.change.val, v < aspis_core.field.P
  amount : ∀ v, p.withdrawal_amount = some v → v < aspis_core.field.P
  root : ∀ v ∈ p.transition.candidate_afterstate.next_root.val, v < aspis_core.field.P
  frontier : ∀ row ∈ frontierWords p.transition.candidate_afterstate.next_frontier,
    ∀ v ∈ row, v < aspis_core.field.P

theorem compile_canonical_of_rest (platform : I1.PlatformWord64)
    (p : I3.Payment32) (c : I1.Compilation) (returned : I3.CompileReturn32 p c)
    (rest : PublicCanonicalRest (semanticView (I3.publicOf32 p c))) :
    PublicCanonical (semanticView (I3.publicOf32 p c)) := by
  obtain ⟨asset,live,feeValid⟩ := compile_asset_live_canonical platform p c returned
  exact ⟨rest.anchor,rest.nullifier,asset,rest.recipient,rest.change,
    rest.amount,live,rest.root,rest.frontier,feeValid⟩

/-- The exact remaining task is to discharge PublicCanonicalRest for every
CompileReturn32. With those seven explicit word facts the source constructor
returns, its bytes attach, and the existing Package2 candidate is supplied. -/
theorem from_source_of_canonical_rest (i : Inputs) (p : I3.Payment32) (c : I1.Compilation)
    (platform : I1.PlatformWord64) (returned : I3.CompileReturn32 p c)
    (rest : PublicCanonicalRest (semanticView (I3.publicOf32 p c))) :
    fromSource i p c = ok (.Ok (sourceModel i p c)) ∧
      (∃ bytes : alloc.vec.Vec U8,
        r0.Public.public_bytes (I3.publicOf32 p c) = ok (.Ok bytes) ∧
        (sourceModel i p c).publicInput.pubBytes = bytes.val.map modelByte) ∧
      PTOP.R2L.CompileBinding (sourceModel i p c) p c ∧
      PTOP.R2L.Package2 (sourceModel i p c) := by
  obtain ⟨bytes,hbytes⟩ := public_bytes_success platform (I3.publicOf32 p c)
    (compile_canonical_of_rest platform p c returned rest)
  obtain ⟨hmodel,hdata⟩ := from_source_ok i p c bytes hbytes
  exact ⟨hmodel,⟨bytes,hbytes,hdata⟩,source_model_binding i p c,
    source_model_package2 i p c platform returned⟩

#print axioms compile_canonical_of_rest
#print axioms from_source_of_canonical_rest
end PTOP.R2L.Compile
end
