import V1OpeningTail
import V1OpeningTreePath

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
  obtain ⟨sv,ps⟩ := salts_record_path ctx seed 0x72 (2^18)
  let d : PModel.Input := ⟨attempt,fun i => (foldedPayload5 a word i).1,answerAt sv.2.1⟩
  obtain ⟨tv,pt⟩ := folded_tree_path x d 18
  obtain ⟨result,pr,cut⟩ := after_tree_success_path a m q1 w1 x b0
    {newer with saltReads := sv.1} tv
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

#print axioms after_alpha_success_path
#print axioms opening_success_path
end V1Close
