import V1SemanticFreshness

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode

/-- Every complete prefix execution leaves the protocol-shaped arithmetic
absorbs fresh. This includes rejection and helper-failure paths. -/
theorem honest_prefix_before_arithmetic (d : AttemptData) (x : AspisRR.Public)
    (history : AspisRR.History) (H : Hash) (guard : sourcePublicCheck x = true)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (width : ∀ r hs i, (enc r hs i).length = 128) :
    BeforeSemanticRow 15
      (eval H (honestCode3 (fun _ : Unit => d) () x history helper padding enc mask)).1 := by
  have hp := prelude_before_arithmetic x guard d H
  unfold honestCode3
  rw [eval_bind,record_eval]
  apply beforeSemanticRow_append hp
  cases ha : (eval H (preludeProgram14m d x)).2.outcome with
  | Rejected why =>
    change BeforeSemanticRow 15 (eval H (match (eval H (preludeProgram14m d x)).2.outcome with
      | .Rejected why => _
      | .Accepted ready => _)).1
    rw [ha]
    exact beforeSemanticRow_nil 15
  | Accepted ready =>
    change BeforeSemanticRow 15 (eval H (match (eval H (preludeProgram14m d x)).2.outcome with
      | .Rejected why => _
      | .Accepted ready => _)).1
    rw [ha,eval_bind]
    apply beforeSemanticRow_append
    · apply c1_before_arithmetic x guard H _ 18
      intro i hi
      have hw := accepted_width35 H d x guard ready ha i
      change (ready.payload i).length = 480 at hw
      change (ready.payload i).length ≤ 480
      omega
    · rw [eval_bind]
      apply beforeSemanticRow_append
      · exact semantic_before_arithmetic x H _ _ _ _ _ _ helper _ enc mask width
      · exact beforeSemanticRow_nil 15

#print axioms honest_prefix_before_arithmetic
end V1Close
