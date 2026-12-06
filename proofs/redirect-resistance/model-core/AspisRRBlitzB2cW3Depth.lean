import AspisRRKS29Terminal
import AspisRRBlitzB2cW2Final

/-! The model closes each accepted path after exactly eighteen node reads.
The last read is identified independently of any provider patch. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2cW3
open FS FS2 FS2.Duplex AspisR1 BinMerkle32Path
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.AdaptiveFirstReadLaw
open OraclePortStoredExperimentC4 OraclePortSelectedDraft
open OraclePortFrozenOrder OraclePortCompactDraft OraclePortBatchDraft
open OraclePortStoredAdmissionC4 OraclePortStoredDecisionDraftC4
open AspisRR.RoundKS14 AspisRR.RoundKS23 AspisOneTx AspisR33 AspisR33.Run

private theorem slots_length (n i : Nat) : (BinMultiproof.slots n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [BinMultiproof.slots, List.length_cons, ih]

theorem node_trace_length {slots : List (Fin 2)} (path : Path slots)
    (v : State) (H : Bytes → State) : (trace path v H).length = slots.length := by
  induction path generalizing v with
  | nil => rfl
  | cons s p ih => simp only [trace, List.length_cons, ih]

private theorem final_read {slots : List (Fin 2)} (path : Path slots)
    (v : State) (H : Bytes → State) :
    (trace path v H = [] ∧ fold path v H = v) ∨
      ∃ pre a, trace path v H = pre ++ [a] ∧ H a = fold path v H := by
  induction path generalizing v with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons slot slots s p ih =>
    let a := AspisRR.RoundKS23.node (fillChild slot s v)
    rcases ih (H a) with empty | ⟨pre, last, eq, root⟩
    · exact Or.inr ⟨[], a, by simp only [trace, a, empty.1, List.nil_append], empty.2.symm⟩
    · exact Or.inr ⟨a :: pre, last, by simp only [trace, a, eq, List.cons_append], root⟩

/-- The root-closing address occurs after exactly seventeen other node reads
on this path. This holds for the accepted MODEL, without any provider premise.
Honest inputs, when present, are chosen by the arbitrary campaign. -/
theorem accepted_closing_depth (D : LiteralByteProtocol.Decoder) (P : Prover)
    (K : Bytes → State)
    (accepted : (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).2.2 = true) :
    ∃ p q, parseReachedS (AspisR33.Run.input P K).stored (AspisR33.Run.reached40 D P K) = some p ∧
      queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P K)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ (path : Path (BinMultiproof.slots 18 (index q kind pos))) (pre : List Bytes) (top : Bytes),
          trace path (K (leaf p kind pos)) K = pre ++ [top] ∧
          pre.length = 17 ∧ K top = committedRoot p kind ∧
          (top, K top) ∈ (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).1 := by
  obtain ⟨p, q, parsed, query, paths⟩ := AspisRR.RoundKS29.accepted_paths_terminal D P K accepted
  refine ⟨p, q, parsed, query, ?_⟩
  intro kind hk pos hp
  obtain ⟨path, root, reads⟩ := paths kind hk pos hp
  have len : (trace path (K (leaf p kind pos)) K).length = 18 :=
    (node_trace_length path _ K).trans (slots_length 18 _)
  rcases final_read path (K (leaf p kind pos)) K with empty | ⟨pre, top, eq, closes⟩
  · rw [empty.1] at len
    cases len
  · refine ⟨path, pre, top, eq, ?_, closes.trans root, ?_⟩
    · rw [eq, List.length_append, List.length_singleton] at len
      omega
    · have read := reads top (List.mem_cons_of_mem _ (eq ▸ List.mem_append_right pre (List.mem_singleton_self top)))
      obtain ⟨av, hav, same⟩ := List.mem_map.mp read
      have consistent := FS.eval_consistent K (AspisR33.HitMass.original D (decision separatedNode) P) av hav
      have pair : av = (top, K top) := Prod.ext same (consistent.trans (congrArg K same))
      exact pair ▸ hav

#check @node_trace_length
#print axioms node_trace_length
#check @accepted_closing_depth
#print axioms accepted_closing_depth
end AspisRR.BlitzB2cW3
end
