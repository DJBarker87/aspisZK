import V1SemanticPath
import V1SaltPath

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

/-- Record a symbolic path without evaluating its output trace. -/
theorem record_program_path {O : Type} {p : Program Bytes State O} {L : Nat} {o : O}
    (path : PPath p L o) : ∃ trace, PPath (record p) L (trace,o) := by
  induction path with
  | done o => exact ⟨[],PPath.done _⟩
  | @ask i k v L o path ih =>
    obtain ⟨trace,htrace⟩ := ih
    refine ⟨(i,v)::trace,PPath.ask i _ v ?_⟩
    simpa only [Nat.add_zero] using PPath_bind44
      (f := fun r => .done ((i,v)::r.1,r.2)) htrace (PPath.done ((i,v)::trace,o))

theorem salts_record_path (ctx : Context) (seed : State) (tag : Fin 256) (n : Nat) :
    ∃ sv, PPath (record (saltsCode ctx seed tag (List.range n))) (2*n) sv := by
  obtain ⟨out,hp⟩ := salts_path ctx seed tag n
  obtain ⟨trace,hr⟩ := record_program_path hp
  exact ⟨(trace,out),hr⟩

theorem folded_tree_path (x : AspisRR.Public) (d : PModel.Input) (h : Nat) :
    ∃ tv, PPath (foldedTreeCode6 x d h) (PModel.offset h (h+1)) tv := by
  let H : Hash := fun _ => 0
  have hp := ppath_eval44 H (foldedTreeCode6 x d h)
  have hl : (eval H (foldedTreeCode6 x d h)).1.length = PModel.offset h (h+1) :=
    native_tree_count36s x H d .folded h
  rw [hl] at hp
  exact ⟨_,hp⟩

#print axioms record_program_path
#print axioms salts_record_path
#print axioms folded_tree_path
end V1Close
