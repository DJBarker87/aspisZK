import V1SumcheckConsistency
import V1HonestPrefixFreshness

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeInstance44P PTOP.ComposeObligations26P PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode

/-- Keeping the complete prefix keeps its prelude, and hence the selected
padding. This uses actual oracle consistency, including repeated addresses. -/
theorem prefix_keeps_prelude (d : AttemptData) (x : AspisRR.Public)
    (history : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (H K : Hash)
    (keep : eval K (honestCode3 (fun _ : Unit => d) () x history helper padding enc mask) =
      eval H (honestCode3 (fun _ : Unit => d) () x history helper padding enc mask)) :
    eval K (preludeProgram14m d x) = eval H (preludeProgram14m d x) := by
  apply contained_eval_preserved H K _ _ _ (congrArg Prod.fst keep)
  intro av hav
  rw [honestCode3,eval_bind,record_eval]
  exact List.mem_append_left _ hav

theorem prefix_room (d : AttemptData) (x : AspisRR.Public)
    (history : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (H : Hash) :
    2*((eval H (honestCode3 (fun _ : Unit => d) () x history helper padding enc mask)).1.length
      + 36) < 2^128 := by
  have bound := honestCode3_slots (fun _ : Unit => d) () x history H helper padding enc mask
  have numeric : 2*(N3+36) < 2^128 := by rw [N3_value]; norm_num
  omega

#print axioms prefix_keeps_prelude
#print axioms prefix_room
end V1Close
