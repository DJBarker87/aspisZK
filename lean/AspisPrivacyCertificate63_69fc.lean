import AspisPrivacyCertificate63_69fa

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- A semantic row has exactly its absorb, squeeze and advance asks. -/
theorem semantic_step_count69 (x : AspisRR.Public) (H : Hash) (state : State)
    (row : Nat) (tag : Fin 256) (payload : Bytes) :
    (eval H (stepCode3 x state row tag payload)).1.length = 3 := by
  simp only [stepCode3,eval,List.length_cons,List.length_nil]

/-- Reuse the symbolic native C2 builder count without evaluating a tree. -/
theorem c2_read_count69 (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (height : Nat) :
    (eval H (c2Code3 x d height)).1.length = PModel.offset height (height+1) :=
  native_tree_count36s x H d .c2 height

#print axioms semantic_step_count69
#print axioms c2_read_count69
end PTOP.AspisPrivacyCertificate62
