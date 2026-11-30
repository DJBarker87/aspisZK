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

theorem after_alpha_success_path {Z : Type} (a : Arith5 Z) (m : Material5)
    (x : AspisRR.Public) (attempt : Nat) (ctx : Context) (seed : State)
    (q w : Vector5 1024) (o : OpeningResult6) (b0 : Block5)
    (total : ∀ v, ∃ word, a.evaluate v = some word) :
    ∃ result, PPath (afterAlpha06 a m x attempt ctx seed q w o b0)
      (2*2^18 + PModel.offset 18 19 + 23) result ∧ result.cut = .success := by
  let q1 := a.fold (n := 256) q (ordinarySample5 b0.squeezed) false
  let w1 := a.fold (n := 256) w (ordinarySample5 b0.squeezed) true
  let newer := {o with first := o.first ++ [b0],q1 := some q1}
  obtain ⟨word,hw⟩ := total q1
  let H : Hash := fun _ => 0
  let salts := saltsCode ctx seed 0x72 (List.range (2^18))
  let sv := eval H salts
  have ps : PPath (record salts) (2*2^18) sv := by
    have h := ppath_eval44 H (record salts)
    rw [record_eval] at h
    have length : (eval H salts).1.length = 2*2^18 := salts_native_length36s H ctx seed 0x72
    rw [length] at h
    exact h
  let d : PModel.Input := ⟨attempt,fun i => (foldedPayload5 a word i).1,answerAt sv.2.1⟩
  let tree := foldedTreeCode6 x d 18
  have pt := ppath_eval44 H tree
  have lt : (eval H tree).1.length = PModel.offset 18 19 := native_tree_count36s x H d .folded 18
  rw [lt] at pt
  obtain ⟨result,pr,cut⟩ := after_tree_success_path a m q1 w1 x b0
    {newer with saltReads := sv.1} (eval H tree).2
  refine ⟨result,?_,cut⟩
  have hp : PPath (afterAlpha06 a m x attempt ctx seed q w o b0)
      (2*2^18 + (PModel.offset 18 19 + 23)) result := by
    unfold afterAlpha06
    dsimp only
    dsimp only [q1] at hw
    rw [hw]
    exact PPath_bind44 ps (PPath_bind44 pt pr)
  convert hp using 1 <;> omega

/-- A full opening path for every material, with only the existing allocation
success obligations. The scanner retains all eight pairs. No public guard
success or actual full opening Hash is required for occurrence coverage. -/
theorem opening_success_path {Z : Type} (a : Arith5 Z) (m : Material5)
    (x : AspisRR.Public) (semanticState : State) (attempt : Nat) (ctx : Context) (seed : State)
    (weights : ∀ m k, ∃ w, a.weights m k = some w)
    (evaluation : ∀ v, ∃ word, a.evaluate v = some word) :
    ∃ result, PPath (openingCode a m x 2 semanticState attempt ctx seed)
      (B40+32) result ∧ result.cut = .success := by
  let material := restrictMaterial5 m
  let columns := a.columns material
  let g : Block5 := ⟨0,27,(a.encode (a.y1 columns material.z1)).1,0,0,0⟩
  let q := a.batch columns (gammaSample5 g.squeezed)
  let k : Block5 := ⟨g.advanced,28,(a.encode (fun _ : Fin 1 => a.inactive q material)).1,0,0,0⟩
  let o : OpeningResult6 := {emptyOpening6 .success with
    start := [((OpeningFrame5.start 2 semanticState).address,0)], first := [g,k]}
  obtain ⟨w,hw⟩ := weights material (ordinarySample5 k.squeezed)
  let b0 : Block5 := ⟨k.advanced,29,(a.encode (a.round q w)).1,0,0,0⟩
  obtain ⟨result,pr,cut⟩ := after_alpha_success_path a material x attempt ctx seed q w o b0 evaluation
  refine ⟨result,?_,cut⟩
  have hp : PPath (openingCode a m x 2 semanticState attempt ctx seed)
      ((3+(3+(3+(2*2^18+PModel.offset 18 19+23))))+1) result := by
    unfold openingCode
    rw [if_neg (by simp)]
    apply PPath.ask _ _ (0 : State)
    apply PPath_bind44 (block_path _ _ _)
    apply PPath_bind44 (block_path _ _ _)
    rw [hw]
    exact PPath_bind44 (block_path _ _ _) pr
  have count := height18_count36s
  have hb := B40_eq
  convert hp using 1 <;> omega

#print axioms block_path
#print axioms after_tree_success_path
#print axioms after_alpha_success_path
#print axioms opening_success_path
end V1Close
