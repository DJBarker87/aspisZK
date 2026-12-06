import V1SaltRoles

noncomputable section
namespace V1Close
open PTOP.ComposeInstance44P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep
set_option autoImplicit false

/-- Normalize the cursor at symbolic count BEFORE specializing to a concrete
stream length. This avoids comparing large recurrences at convertible cursors. -/
theorem initial_stream_path (source : Bool) (seed : State) (n : Nat) (bound : 2*n < 2^64) :
    ∃ out, PPath (streamCode source seed n initial) (2*n) out ∧ out.value.isSome = true := by
  obtain ⟨out,hp,hv,_,_⟩ := stream_path44 source seed n 0 (fun _ => 0) (by omega)
  exact ⟨out,hp,hv⟩

#print axioms initial_stream_path
end V1Close
