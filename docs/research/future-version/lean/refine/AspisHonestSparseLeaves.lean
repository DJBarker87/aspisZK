import AspisOneTxMergedSlot

/-! Forward leaf ingestion in the frozen sorted order. The premises concern
only index order; no hash equation, successful run or collision exclusion is
assumed. Duplicate ingestion with canonical repeated payloads is separate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSparseLeaves
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 AspisR1.OraclePortFrozenOrder AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft


theorem hashLeaves_forward (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat) (ps : List Nat) (rev : Live)
    (sorted : (ps.map (index q kind)).Pairwise (· < ·))
    (before : ∀ pos ∈ ps, ∀ e ∈ rev, e.1 < index q kind pos) :
    (eval H (hashLeaves p q kind ps rev)).2 =
      some (rev.reverse ++ ps.map (fun pos => (index q kind pos, H (leaf p kind pos)))) := by
  induction ps generalizing rev with
  | nil => simp only [hashLeaves, eval, List.map_nil, List.append_nil]
  | cons pos rest ih =>
    have pair : (index q kind pos :: rest.map (index q kind)).Pairwise (· < ·) := sorted
    have hs := (List.pairwise_cons.mp pair).2
    have hb : ∀ x ∈ rest, index q kind pos < index q kind x := by
      intro x hx
      exact (List.pairwise_cons.mp pair).1 _ (List.mem_map_of_mem hx)
    have before' : ∀ x ∈ rest, ∀ e ∈ (index q kind pos, H (leaf p kind pos))::rev,
        e.1 < index q kind x := by
      intro x hx e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hb x hx
      · exact before x (List.mem_cons_of_mem pos hx) e he
    have h := ih ((index q kind pos, H (leaf p kind pos))::rev) hs before'
    cases rev with
    | nil =>
      simpa only [hashLeaves, eval, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.map_cons, List.cons_append, List.singleton_append] using h
    | cons e tail =>
      have ne : index q kind pos ≠ e.1 := by
        have lt := before pos (List.mem_cons_self ..) e (List.mem_cons_self ..)
        omega
      rcases e with ⟨j,v⟩
      simpa only [hashLeaves, eval, ne, ite_false, List.reverse_cons,
        List.append_assoc, List.nil_append, List.map_cons, List.cons_append, List.singleton_append] using h

#print axioms hashLeaves_forward
end AspisRefine.HonestSparseLeaves
