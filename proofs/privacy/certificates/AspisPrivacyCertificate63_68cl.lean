import AspisPrivacyCertificate63_68cg

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] saltsCode

/-- Symbolic list count: no concrete salt-loop reduction is performed. -/
theorem salts_reads_count68 (H : Hash) (ctx : Context) (seed : State) (tag : Fin 256) (indices : List Nat) :
    (eval H (saltsCode ctx seed tag indices)).1.length = 2*indices.length := by
  simp only [saltsCode_eval,reads,List.length_map]
  exact flatmap_fixed_count36s _ 2 (fun _ => rfl) indices

theorem salt_reads_length68 (H : Hash) (ctx : Context) (seed : State) (tag : Fin 256) :
    (eval H (saltsCode ctx seed tag (List.range (2^18)))).1.length = 2*2^18 := by
  rw [salts_reads_count68,List.length_range]

#print axioms salts_reads_count68
#print axioms salt_reads_length68
end PTOP.AspisPrivacyCertificate62
