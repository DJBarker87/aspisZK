import V1ArithmeticRoles

noncomputable section
namespace V1Close
open PTOP.ComposeInstance44P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude PVSim.ConsumerBridge
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false

/-- Opaque existential output prevents reduction of the concrete salt table
when a later role proof uses its path. The count remains symbolic in n. -/
theorem salts_path (c : Context) (seed : State) (tag : Fin 256) (n : Nat) :
    ∃ out, PPath (saltsCode c seed tag (List.range n)) (2*n) out := by
  let H : Hash := fun _ => 0
  have hp := ppath_eval44 H (saltsCode c seed tag (List.range n))
  rw [salts_pair_rows36s,pair_rows_length36s,List.length_range] at hp
  exact ⟨_,hp⟩

#print axioms salts_path
end V1Close
