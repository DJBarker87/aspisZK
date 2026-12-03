import R2LCompilePublicShape
import R2LCompileModel

noncomputable section
namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false

/-- Candidate model with public bytes computed from this payment and the
compiler's late public statement, using the proved serializer byte list. -/
def sourceModel (i : Inputs) (p : I3.Payment32) (c : I1.Compilation) :=
  model { i with publicInput := sourcePublic (I3.publicOf32 p c) } p c

theorem source_model_binding (i : Inputs) (p : I3.Payment32) (c : I1.Compilation) :
    PTOP.R2L.CompileBinding (sourceModel i p c) p c := model_binding _ _ _

/-- The guard is supplied, rather than kept as an Inputs hypothesis. Whole
source attachment still requires the emitted serializer's result below. -/
theorem source_model_guard (i : Inputs) (p : I3.Payment32) (c : I1.Compilation) :
    (sourceModel i p c).guard := source_public_guard _

theorem source_model_package2 (i : Inputs) (p : I3.Payment32) (c : I1.Compilation)
    (platform : I1.PlatformWord64) (returned : I3.CompileReturn32 p c) :
    PTOP.R2L.Package2 (sourceModel i p c) :=
  model_package2 _ _ _ platform returned (source_public_guard _)

/-- Source-attached constructor. It runs the exact emitted serializer and
retains its Rust errors and every Aeneas outcome. Compilation success is not
silently used as serialization totality. -/
def fromSource (i : Inputs) (p : I3.Payment32) (c : I1.Compilation) :
    Result (core.result.Result
      (PTOP.R2L.ModelData PTOP.Satisfier.F PTOP.Satisfier.E) PublicError) :=
  Aeneas.Std.bind (r0.Public.public_bytes (I3.publicOf32 p c)) fun result =>
    match result with
    | .Err e => ok (.Err e)
    | .Ok _ => ok (.Ok (sourceModel i p c))

/-- Complete equation using the separately proved exact serializer model. -/
theorem from_source_spec (i : Inputs) (p : I3.Payment32) (c : I1.Compilation) :
    fromSource i p c =
      Aeneas.Std.bind (publicRun (semanticView (I3.publicOf32 p c))) (fun result =>
        match result with
        | .Err e => ok (.Err e)
        | .Ok _ => ok (.Ok (sourceModel i p c))) := by
  unfold fromSource
  rw [public_bytes_spec]
  rfl

theorem from_source_ok (i : Inputs) (p : I3.Payment32) (c : I1.Compilation)
    (bytes : alloc.vec.Vec U8)
    (serialized : r0.Public.public_bytes (I3.publicOf32 p c) = ok (.Ok bytes)) :
    fromSource i p c = ok (.Ok (sourceModel i p c)) ∧
      (sourceModel i p c).publicInput.pubBytes = bytes.val.map modelByte := by
  constructor
  · unfold fromSource
    rw [serialized]
    simp only [Aeneas.Std.bind_ok]
  · exact source_public_bytes _ _ serialized

theorem from_source_error (i : Inputs) (p : I3.Payment32) (c : I1.Compilation)
    (e : PublicError)
    (serialized : r0.Public.public_bytes (I3.publicOf32 p c) = ok (.Err e)) :
    fromSource i p c = ok (.Err e) := by
  unfold fromSource
  rw [serialized]
  simp only [Aeneas.Std.bind_ok]

/-- A returned model is attached to actual serializer bytes and has Package2
under precisely the platform and original compiler-return hypotheses. -/
theorem from_source_returns (i : Inputs) (p : I3.Payment32) (c : I1.Compilation)
    (m : PTOP.R2L.ModelData PTOP.Satisfier.F PTOP.Satisfier.E)
    (platform : I1.PlatformWord64) (returned : I3.CompileReturn32 p c)
    (h : fromSource i p c = ok (.Ok m)) :
    ∃ bytes : alloc.vec.Vec U8,
      r0.Public.public_bytes (I3.publicOf32 p c) = ok (.Ok bytes) ∧
      m = sourceModel i p c ∧ m.publicInput.pubBytes = bytes.val.map modelByte ∧
      PTOP.R2L.CompileBinding m p c ∧ PTOP.R2L.Package2 m := by
  unfold fromSource at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  cases r with
  | Err e => simp at h
  | Ok bytes =>
    have he : sourceModel i p c = m := by simpa using Result.ok_injective h
    subst m
    exact ⟨bytes, hr, rfl, source_public_bytes _ _ hr,
      source_model_binding i p c, source_model_package2 i p c platform returned⟩

#print axioms source_model_binding
#print axioms source_model_guard
#print axioms source_model_package2
#print axioms from_source_spec
#print axioms from_source_ok
#print axioms from_source_error
#print axioms from_source_returns
end PTOP.R2L.Compile
end
