import CoverSemanticFront

/-! Consistent programming of all13 later semantic challenges and the final
state while retaining one accepted native prelude and its selected masks. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode c2Code3 rowsCode3 stepCode3

def semanticFront (d : AttemptData) (x : AspisRR.Public) (J : Hash) (ready : Ready)
    (start : State) (enc : Semantic.EncodeC2) (hs : List Q4) :=
  let tree1 := treeCode x (input (nonceId d.coins.1) ready) 18
  let step0 := stepCode3 x start 0 0 []
  let step1 := stepCode3 x (eval J step0).2.state 1 0 []
  let dtree := Semantic.c2Input (nonceId d.coins.1) ready hs (fun _ => enc (restrictReady ready))
  let tree2 := c2Code3 x dtree 18
  bind (preludeProgram14m d x) (fun _ => bind tree1 (fun _ =>
    bind step0 (fun _ => bind step1 (fun _ => tree2))))

theorem semanticFront_fresh (d : AttemptData) (x : AspisRR.Public)
    (guard : sourcePublicCheck x = true) (J : Hash) (ready : Ready) (start : State)
    (enc : Semantic.EncodeC2) (hs : List Q4) (readyWidth : ready_width35 ready)
    (width : ∀ r hs i, (enc r hs i).length = 128) :
    BeforeSemanticRow 2 (eval J (semanticFront d x J ready start enc hs)).1 := by
  unfold semanticFront
  apply beforeSemanticRow_bind
  · exact beforeSemanticRow_mono (prelude_before_semantic x guard d J) (by omega)
  · intro _
    apply beforeSemanticRow_bind
    · exact beforeSemanticRow_mono (c1_before_semantic x guard J _ 18
        (fun i _ => readyWidth i)) (by omega)
    · intro _
      apply beforeSemanticRow_bind
      · exact beforeSemanticRow_mono (step_before_next x J start 0 0 [] (by omega)) (by omega)
      · intro _
        apply beforeSemanticRow_bind
        · exact step_before_next x J _ 1 0 [] (by omega)
        · intro _
          exact beforeSemanticRow_mono (tree_before_semantic x J _ .c2 18
            (fun i _ => Or.inr (width (restrictReady ready) hs i))) (by omega)

end ManySpend.Cover
end
#print axioms ManySpend.Cover.semanticFront_fresh
