import AspisRRKS14Decision

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS15
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OracleDecisionMultiTree AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisOneTx AspisRR.RoundKS14 AspisRR.RoundKS9
attribute [local instance] Classical.propDecidable

theorem level_addr (node : Node) (H : Bytes → State) :
    ∀ (fuel : Nat) (live : Live) (nodes : Bytes),
      ∀ x ∈ (eval H (level node fuel live nodes)).1,
        ∃ l r : State, x.1 = node (children l r) := by
  intro fuel
  induction fuel with
  | zero => intro live nodes x hx; simp [level, eval] at hx
  | succ fuel ih =>
    intro live nodes x hx
    cases live with
    | nil => simp [level, eval] at hx
    | cons e rest =>
      obtain ⟨i,v⟩ := e
      have unpaired : ∀ (rest : Live),
          ∀ x ∈ (eval H (match SemanticRecordCodec.decodeState (nodes.take 32) with
            | none => Program.done none
            | some sibling => Program.ask
                (node (if i % 2 = 0 then children v sibling else children sibling v)) fun d =>
                bind (level node fuel rest (nodes.drop 32)) fun out =>
                  Program.done (out.map fun y => ((i/2,d)::y.1,y.2)))).1,
            ∃ l r : State, x.1 = node (children l r) := by
        intro rest x hx
        cases hs : SemanticRecordCodec.decodeState (nodes.take 32) with
        | none => simp [hs, eval] at hx
        | some sibling =>
          simp only [hs, eval, eval_bind, List.append_nil, List.mem_cons] at hx
          rcases hx with hx | hx
          · by_cases hi : i % 2 = 0
            · exact ⟨v, sibling, by simp only [hi, ite_true] at hx; rw [hx]⟩
            · exact ⟨sibling, v, by simp only [hi, ite_false] at hx; rw [hx]⟩
          · exact ih _ _ x hx
      cases rest with
      | nil =>
        simp only [level, Bool.false_eq_true, ite_false] at hx
        exact unpaired [] x hx
      | cons e rest =>
        obtain ⟨j,w⟩ := e
        by_cases hp : paired i j
        · simp only [level, decide_eq_true_eq, hp, ite_true, eval, eval_bind,
            List.append_nil, List.mem_cons] at hx
          rcases hx with hx | hx
          · exact ⟨v, w, by rw [hx]; rfl⟩
          · exact ih _ _ x hx
        · simp only [level, decide_eq_true_eq, hp, ite_false] at hx
          exact unpaired _ x hx

theorem levels_addr (node : Node) (H : Bytes → State) :
    ∀ (height : Nat) (live : Live) (nodes : Bytes),
      ∀ x ∈ (eval H (levels node height live nodes)).1,
        ∃ l r : State, x.1 = node (children l r) := by
  intro height
  induction height with
  | zero => intro live nodes x hx; simp [levels, eval] at hx
  | succ height ih =>
    intro live nodes x hx
    simp only [levels, eval_bind, List.mem_append] at hx
    rcases hx with hx | hx
    · exact level_addr node H _ _ _ x hx
    · cases h : (eval H (level node live.length live nodes)).2 with
      | none => simp [h, eval] at hx
      | some p => exact ih _ _ x (by simpa only [h] using hx)

#print axioms level_addr
#print axioms levels_addr
end AspisRR.RoundKS15
end
