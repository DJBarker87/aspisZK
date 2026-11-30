import V1SemanticPath

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeInstance44P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
attribute [local irreducible] saltsCode foldedTreeCode6 PModel.offset

/-- Keep the large path's result abstract at consumers. -/
theorem salts_record_path (ctx : Context) (seed : State) (tag : Fin 256) :
    ∃ sv, PPath (record (saltsCode ctx seed tag (List.range (2^18)))) (2*2^18) sv := by
  let H : Hash := fun _ => 0
  have hp := ppath_eval44 H (record (saltsCode ctx seed tag (List.range (2^18))))
  rw [record_eval] at hp
  rw [salts_native_length36s] at hp
  exact ⟨_,hp⟩

theorem folded_tree_path (x : AspisRR.Public) (d : PModel.Input) :
    ∃ tv, PPath (foldedTreeCode6 x d 18) (PModel.offset 18 19) tv := by
  let H : Hash := fun _ => 0
  have hp := ppath_eval44 H (foldedTreeCode6 x d 18)
  have hl : (eval H (foldedTreeCode6 x d 18)).1.length = PModel.offset 18 19 :=
    native_tree_count36s x H d .folded 18
  rw [hl] at hp
  exact ⟨_,hp⟩

#print axioms salts_record_path
#print axioms folded_tree_path
end V1Close
