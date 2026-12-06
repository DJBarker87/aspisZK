import V1QueryPath

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeInstance44P PTOP.ComposeChallenge40P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] saltsCode foldedTreeCode6 PModel.offset

theorem block_path (s : State) (r : Nat) (payload : Bytes) :
    PPath (blockCode5 s r payload) 3 (⟨s,r,payload,0,0,0⟩ : Block5) :=
  PPath.ask _ _ 0 (PPath.ask _ _ 0 (PPath.ask _ _ 0 (PPath.done _)))

theorem after_tree_success_path {Z : Type} (a : Arith5 Z) (m : Material5)
    (q1 w1 : Vector5 256) (x : AspisRR.Public) (b0 : Block5) (o : OpeningResult6)
    (t : State × List PVSim.Round23.Provenance.SEvent) :
    ∃ result, PPath (afterTree6 a m q1 w1 x b0 o t) 23 result ∧ result.cut = .success := by
  let b1 : Block5 := ⟨b0.advanced,30,bytes t.1 ++ (a.encode (a.round q1 w1)).1,0,0,0⟩
  let finalMessage := a.fold (n := 64) q1 (ordinarySample5 b1.squeezed) false
  let newer := {o with tree := t.2,second := some b1,finalMessage := some finalMessage}
  obtain ⟨qr,hq,qs,selected,accepted⟩ := query_success_path b1.advanced (a.encode finalMessage).1
  let rho : Block5 := ⟨selected,32,[],0,0,0⟩
  let result := {newer with queries := some qr,rho := some rho,cut := OpeningCut6.success}
  refine ⟨result,?_,rfl⟩
  unfold afterTree6
  apply PPath_bind44 (L2 := 20) (block_path _ _ _)
  apply PPath_bind44 (L2 := 3) hq
  unfold finishQuery6
  rw [accepted]
  simpa only [Nat.add_zero] using PPath_bind44 (f := fun rho => .done {newer with queries := some qr,rho := some rho,cut := OpeningCut6.success})
    (block_path selected 32 []) (PPath.done result)


#print axioms block_path
#print axioms after_tree_success_path
end V1Close
