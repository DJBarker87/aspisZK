import AspisRRKS14Decision
import AspisOneTxMergedBudget
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC2
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8PairedCommitment AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortFrozenOrder AspisR1.OraclePortFrozen2Resource
open AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable
theorem level_conservation_node (node : Node) (H : Bytes → State) (fuel : Nat) (live : Live) (nodes : Bytes) :
    (eval H (AspisRR.RoundKS14.level node fuel live nodes)).1.length +
      weight (eval H (AspisRR.RoundKS14.level node fuel live nodes)).2 ≤ live.length + nodes.length / 32 := by
  induction fuel generalizing live nodes with
  | zero => simp [AspisRR.RoundKS14.level,eval,weight]
  | succ fuel ih =>
    cases live with
    | nil => simp [AspisRR.RoundKS14.level,eval,weight]
    | cons entry rest =>
      rcases entry with ⟨i,v⟩
      cases rest with
      | nil =>
        simp only [AspisRR.RoundKS14.level,Bool.false_eq_true,if_false]
        cases hd : SemanticRecordCodec.decodeState (nodes.take 32) with
        | none => simp [eval,weight]
        | some sibling =>
            have bound := ih [] (nodes.drop 32)
            have enough : 32 ≤ nodes.length := by
              have size : (nodes.take 32).length = 32 := by
                unfold SemanticRecordCodec.decodeState at hd
                split at hd
                · assumption
                · contradiction
              rw [List.length_take] at size
              omega
            have div : (nodes.drop 32).length / 32 + 1 = nodes.length / 32 := by
              rw [List.length_drop]; omega
            simp only [eval,eval_bind,List.length_cons,List.length_append,List.length_nil]
            cases out : (eval H (AspisRR.RoundKS14.level node fuel [] (nodes.drop 32))).2 with
            | none => simp only [out,Option.map_none,weight,List.length_cons,List.length_nil] at *; omega
            | some pair =>
              rcases pair with ⟨next,remaining⟩
              simp only [out,Option.map_some,weight,List.length_cons,List.length_nil] at *
              omega
      | cons entry tail =>
        rcases entry with ⟨j,w⟩
        simp only [AspisRR.RoundKS14.level,decide_eq_true_eq]
        by_cases both : paired i j
        · simp only [if_pos both,List.drop_succ_cons,List.drop_zero]
          have bound := ih tail nodes
          simp only [eval,eval_bind,List.length_cons,List.length_append,List.length_nil]
          cases out : (eval H (AspisRR.RoundKS14.level node fuel tail nodes)).2 with
          | none => simp only [out,Option.map_none,weight,List.length_cons,List.length_nil] at *; omega
          | some pair =>
            rcases pair with ⟨next,remaining⟩
            simp only [out,Option.map_some,weight,List.length_cons,List.length_nil] at *
            omega
        · simp only [if_neg both]
          cases hd : SemanticRecordCodec.decodeState (nodes.take 32) with
          | none => simp [eval,weight]
          | some sibling =>
              have bound := ih ((j,w)::tail) (nodes.drop 32)
              have enough : 32 ≤ nodes.length := by
                have size : (nodes.take 32).length = 32 := by
                  unfold SemanticRecordCodec.decodeState at hd
                  split at hd
                  · assumption
                  · contradiction
                rw [List.length_take] at size
                omega
              have div : (nodes.drop 32).length / 32 + 1 = nodes.length / 32 := by
                rw [List.length_drop]; omega
              simp only [eval,eval_bind,List.length_cons,List.length_append,List.length_nil]
              cases out : (eval H (AspisRR.RoundKS14.level node fuel ((j,w)::tail) (nodes.drop 32))).2 with
              | none => simp only [out,Option.map_none,weight,List.length_cons,List.length_nil] at *; omega
              | some pair =>
                rcases pair with ⟨next,remaining⟩
                simp only [out,Option.map_some,weight,List.length_cons,List.length_nil] at *
                omega
theorem level_node (node : Node) (H : Bytes → State) (fuel : Nat) (live : Live) (nodes : Bytes) :
    (eval H (AspisRR.RoundKS14.level node fuel live nodes)).1.length +
      potential (eval H (AspisRR.RoundKS14.level node fuel live nodes)).2 ≤ max 1 (live.length + nodes.length / 32) := by
  cases fuel with
  | zero => simp only [AspisRR.RoundKS14.level,eval,List.length_nil,Nat.zero_add,potential,weight]
            omega
  | succ fuel =>
    cases live with
    | nil => simp [AspisRR.RoundKS14.level,eval,potential,weight]
    | cons entry rest =>
      rcases entry with ⟨i,v⟩
      cases rest with
      | nil =>
        simp only [AspisRR.RoundKS14.level,Bool.false_eq_true,if_false]
        cases hd : SemanticRecordCodec.decodeState (nodes.take 32) with
        | none => simp [eval,potential,weight]
        | some sibling =>
          have bound := level_conservation_node node H fuel [] (nodes.drop 32)
          have enough : 32 ≤ nodes.length := by
            have size : (nodes.take 32).length = 32 := by
              unfold SemanticRecordCodec.decodeState at hd
              split at hd
              · assumption
              · contradiction
            rw [List.length_take] at size
            omega
          have div : (nodes.drop 32).length / 32 + 1 = nodes.length / 32 := by
            rw [List.length_drop]; omega
          simp only [eval,eval_bind,List.length_cons,List.length_append,List.length_nil]
          cases out : (eval H (AspisRR.RoundKS14.level node fuel [] (nodes.drop 32))).2 with
          | none => simp only [out,Option.map_none,potential,weight,List.length_nil] at *; omega
          | some pair =>
            rcases pair with ⟨next,remaining⟩
            simp only [out,Option.map_some,potential,weight,List.length_cons,List.length_nil] at *
            omega
      | cons entry tail =>
        rcases entry with ⟨j,w⟩
        simp only [AspisRR.RoundKS14.level,decide_eq_true_eq]
        by_cases both : paired i j
        · simp only [if_pos both,List.drop_succ_cons,List.drop_zero]
          have bound := level_conservation_node node H fuel tail nodes
          simp only [eval,eval_bind,List.length_cons,List.length_append,List.length_nil]
          cases out : (eval H (AspisRR.RoundKS14.level node fuel tail nodes)).2 with
          | none => simp only [out,Option.map_none,potential,weight,List.length_cons,List.length_nil] at *; omega
          | some pair =>
            rcases pair with ⟨next,remaining⟩
            simp only [out,Option.map_some,potential,weight,List.length_cons,List.length_nil] at *
            omega
        · simp only [if_neg both]
          cases hd : SemanticRecordCodec.decodeState (nodes.take 32) with
          | none => simp [eval,potential,weight]
          | some sibling =>
            have bound := level_conservation_node node H fuel ((j,w)::tail) (nodes.drop 32)
            have enough : 32 ≤ nodes.length := by
              have size : (nodes.take 32).length = 32 := by
                unfold SemanticRecordCodec.decodeState at hd
                split at hd
                · assumption
                · contradiction
              rw [List.length_take] at size
              omega
            have div : (nodes.drop 32).length / 32 + 1 = nodes.length / 32 := by
              rw [List.length_drop]; omega
            simp only [eval,eval_bind,List.length_cons,List.length_append,List.length_nil]
            cases out : (eval H (AspisRR.RoundKS14.level node fuel ((j,w)::tail) (nodes.drop 32))).2 with
            | none => simp only [out,Option.map_none,potential,weight,List.length_cons,List.length_nil] at *; omega
            | some pair =>
              rcases pair with ⟨next,remaining⟩
              simp only [out,Option.map_some,potential,weight,List.length_cons,List.length_nil] at *
              omega

theorem levels_node (node : Node) (H : Bytes → State) (h : Nat) (live : Live) (nodes : Bytes) :
    (eval H (AspisRR.RoundKS14.levels node h live nodes)).1.length +
      potential (eval H (AspisRR.RoundKS14.levels node h live nodes)).2 ≤ max 1 (live.length + nodes.length / 32) := by
  induction h generalizing live nodes with
  | zero => simp [AspisRR.RoundKS14.levels,eval,potential,weight]
  | succ h ih =>
    have bound := level_node node H live.length live nodes
    simp only [AspisRR.RoundKS14.levels,eval_bind,List.length_append]
    cases out : (eval H (AspisRR.RoundKS14.level node live.length live nodes)).2 with
    | none => simpa only [out,eval,List.length_nil,Nat.add_zero] using bound
    | some pair =>
      rcases pair with ⟨next,remaining⟩
      have nextBound := ih next remaining
      simp only [out,potential,weight] at bound
      simp only
      omega


#print axioms level_conservation_node
#print axioms level_node
#print axioms levels_node
end AspisRR.RoundKSC2
end
