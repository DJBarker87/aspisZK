import AspisRRKS15Trace
import AspisRRKS5Weight

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS15
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OracleDecisionMultiTree AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisOneTx AspisRR.RoundKS14 AspisRR.RoundKS9 AspisRR.RoundKS5
open AspisPerStep.WeightedFirstRead
attribute [local instance] Classical.propDecidable

def Separated (node : Node) : Prop :=
  ∀ l r : State, ∀ T : Table Bytes State,
    AspisRows40.FinalStarts.decFinal (node (children l r)) T = none

theorem separated_nodeC : Separated separatedNode := by
  intro l r T
  exact nodeC_ff_separated l r T

theorem levels_weight_zero (node : Node) (hsep : Separated node) (H : Bytes → State)
    (height : Nat) (live : Live) (nodes : Bytes) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (levels node height live nodes)).1 = 0 := by
  apply weight_zero_of_none _ _ T
  intro x hx T'
  obtain ⟨l,r,he⟩ := levels_addr node H height live nodes x hx
  rw [he]
  exact hsep l r T'

theorem inPlace_weight_zero (node : Node) (hsep : Separated node) (H : Bytes → State)
    (n : Nat) (root : State) (live : Live) (nodes : Bytes) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (inPlace node n root live nodes)).1 = 0 := by
  unfold inPlace
  split
  · simp only [eval_bind, eval, List.append_nil]
    exact levels_weight_zero node hsep H 18 live nodes T
  · simp [eval, decoderFirstWeight]

theorem tail_weight_zero (node : Node) (hsep : Separated node) (H : Bytes → State)
    (n cap start : Nat) (p : Parsed) (kind : Nat) (live : Live) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (tail node n cap start p kind live)).1 = 0 := by
  unfold tail
  dsimp only
  split
  · split
    · exact inPlace_weight_zero node hsep H _ _ _ _ T
    · simp [eval, decoderFirstWeight]
  · simp [eval, decoderFirstWeight]

#print axioms separated_nodeC
#print axioms levels_weight_zero
#print axioms inPlace_weight_zero
#print axioms tail_weight_zero
end AspisRR.RoundKS15
end
