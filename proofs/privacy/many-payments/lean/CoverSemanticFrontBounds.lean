import CoverSemanticFrontFresh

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

theorem eval_sequence_length {A B : Type} (J : Hash) (p : Program Bytes State A)
    (q : Program Bytes State B) :
    (eval J (bind p (fun _ => q))).1.length = (eval J p).1.length+(eval J q).1.length := by
  rw [eval_bind]
  exact List.length_append

theorem semanticFront_room (d : AttemptData) (x : AspisRR.Public)
    (guard : sourcePublicCheck x = true) (J : Hash) (ready : Ready) (start : State)
    (enc : Semantic.EncodeC2) (hs : List Q4) (readyWidth : ready_width35 ready)
    (width : ∀ r hs i, (enc r hs i).length = 128) :
    2*((eval J (semanticFront d x J ready start enc hs)).1.length+39) < 2^128 := by
  let tree1 := treeCode x (input (nonceId d.coins.1) ready) 18
  let step0 := stepCode3 x start 0 0 []
  let step1 := stepCode3 x (eval J step0).2.state 1 0 []
  let dtree := Semantic.c2Input (nonceId d.coins.1) ready hs (fun _ => enc (restrictReady ready))
  let tree2 := c2Code3 x dtree 18
  let front := semanticFront d x J ready start enc hs
  have prebound : (eval J (preludeProgram14m d x)).1.length ≤ 6+16*(21345+4096)+4*2^18 := by
    unfold preludeProgram14m
    rw [preludeCode_eval]
    simpa only [reads,List.length_map] using prelude_trace_le3 ⟨x,d.variant⟩ d.witness d.coins J
      (eraseEncoder d.encoder) d.available d.store
  have st0length : (eval J step0).1.length = 3 := by simp only [step0,stepCode3,eval,List.length_cons,List.length_nil]
  have st1length : (eval J step1).1.length = 3 := by simp only [step1,stepCode3,eval,List.length_cons,List.length_nil]
  have t2length : (eval J tree2).1.length = PModel.offset 18 19 := native_tree_count36s x J dtree .c2 18
  have lengthEq : (eval J front).1.length = (eval J (preludeProgram14m d x)).1.length+
      ((eval J tree1).1.length+((eval J step0).1.length+((eval J step1).1.length+(eval J tree2).1.length))) := by
    dsimp only [front,semanticFront]
    rw [eval_sequence_length J (preludeProgram14m d x),eval_sequence_length J tree1,
      eval_sequence_length J step0,eval_sequence_length J step1]
  rw [lengthEq,st0length,st1length]
  dsimp only [tree1]
  rw [c1_full_count36s,t2length]
  simp only [Nat.reduceAdd]
  have offsetBound := height18_count36s
  omega

end ManySpend.Cover
end
#print axioms ManySpend.Cover.eval_sequence_length
#print axioms ManySpend.Cover.semanticFront_room
