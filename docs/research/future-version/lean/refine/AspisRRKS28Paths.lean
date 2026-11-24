import AspisRRKS28Levels
import AspisRRKS27Terminal
import AspisRRKS25Terminal

/-! Recorded paths for the parameterised merged tree. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS28
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OracleDecisionMultiTree AspisR1.BinMerkle32Path
open AspisR1.OraclePortFrozenOrder AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

theorem inPlace_path (node : Node) (n : Nat) (H : Bytes → State) (root : State) (live : Live) (nodes : Bytes)
    (accepted : (eval H (inPlace node n root live nodes)).2 = true)
    (i : Nat) (v : State) (member : (i,v) ∈ live) :
    ∃ path : Path (BinMultiproof.slots 18 i), fold node path v H = root ∧
      ∀ a ∈ trace node path v H, Read (eval H (inPlace node n root live nodes)).1 a := by
  have success := AspisRR.RoundKS27.inPlace_success node n H root live nodes accepted
  obtain ⟨path,hm,hr⟩ := levels_path node H 18 live nodes [(0,root)] [] success i v member
  have eq : fold node path v H = root := by simpa using congrArg Prod.snd (List.mem_singleton.mp hm)
  refine ⟨path,eq,?_⟩
  unfold inPlace at accepted ⊢
  split
  · simpa only [eval_bind,eval,List.append_nil] using hr
  · rename_i bad
    simp only [if_neg bad,eval,Bool.false_eq_true] at accepted

theorem merged_path (node : Node) (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind pos : Nat) (member : pos ∈ sortedAll q kind)
    (accepted : (eval H (merged node p q kind)).2 = true) :
    ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
      fold node path (H (leaf p kind pos)) H = committedRoot p kind ∧
      ∀ a ∈ (leaf p kind pos :: trace node path (H (leaf p kind pos)) H),
        Read (eval H (merged node p q kind)).1 a := by
  simp only [merged,eval_bind] at accepted ⊢
  cases out : (eval H (hashLeaves p q kind (sortedAll q kind) [])).2 with
  | none => simp [out,eval] at accepted
  | some live =>
    simp only [out] at accepted ⊢
    have retained := (leaves_retained H p q kind (sortedAll q kind) [] live out).2 pos member
    unfold tail at accepted ⊢
    dsimp only at accepted ⊢
    split
    · rename_i wf
      simp only [if_pos wf] at accepted
      split
      · rename_i pad
        simp only [if_pos pad] at accepted
        obtain ⟨path,root,reads⟩ := inPlace_path node 22 H (committedRoot p kind) live _ accepted
          (index q kind pos) (H (leaf p kind pos)) retained.1
        refine ⟨path,root,?_⟩
        intro a ha
        simp only [List.mem_cons] at ha
        simp only [Read,List.map_append,List.mem_append]
        rcases ha with rfl | ha
        · exact Or.inl retained.2
        · exact Or.inr (reads a ha)
      · rename_i pad
        simp [pad,eval] at accepted
    · rename_i wf
      simp [wf,eval] at accepted


#print axioms inPlace_path
#print axioms merged_path
end AspisRR.RoundKS28
end
