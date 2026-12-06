import AspisSecondFoldConflict

namespace AspisRefine
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4

/-- Proposed additional caller event. It is not part of Join.Context and is
not silently assumed by any endpoint theorem. -/
def secondPayloadConsistent (p : Parsed) (q : Fin 22 → Fin 262144) : Prop :=
  ∀ i j : Fin 22, (q i).val / 4 = (q j).val / 4 →
    slice (opening p i.val) 672 128 = slice (opening p j.val) 672 128

private theorem find_payload {α β : Type} (l : List α) (P : α → Prop) [DecidablePred P]
    (F : α → β) (x : α) (hx : x ∈ l) (hp : P x)
    (hc : ∀ j ∈ l, P j → F j = F x) :
    (l.find? (fun j => decide (P j))).map F = some (F x) := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases hy : P y
    · simp [List.find?,hy,hc y (by simp) hy]
    · have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with h | h
        · subst x; exact False.elim (hy hp)
        · exact h
      simpa [List.find?,hy] using ih hx' (fun j hj => hc j (by simp [hj]))

/-- The exact first-occurrence projection needed by the second-fold caller.
It follows from literal payload consistency, without any hash injectivity
assumption. This does not prove that the proposed event holds for Context. -/
theorem second_packed_at_query (p : Parsed) (q : Fin 22 → Fin 262144)
    (hc : secondPayloadConsistent p q) (i : Fin 22) :
    packed p q 2 ((q i).val/4) = some (slice (opening p i.val) 672 128) := by
  unfold packed selectedPosition
  simp only [show ¬(2 : Nat) = 0 by decide,show ¬(2 : Nat) = 1 by decide,ite_false]
  apply find_payload _ _ _ i.val (by simp) ?_ ?_
  · simp [index,Nat.mod_eq_of_lt i.isLt]
  · intro j hj hp
    have hj22 : j < 22 := List.mem_range.mp hj
    have same : (q ⟨j,hj22⟩).val/4 = (q i).val/4 := by
      simpa [index,Nat.mod_eq_of_lt hj22] using hp
    exact hc ⟨j,hj22⟩ i same

#print axioms secondPayloadConsistent
#print axioms second_packed_at_query
end AspisRefine
