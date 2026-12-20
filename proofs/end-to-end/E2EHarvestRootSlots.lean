import E2EHarvestWeightedWork

set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.G3
open AspisX2 AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.PortH.Night.AttemptedCalls AspisE2E.PortH.G1.DepositOccurrences

/-- One marker per observed Pool call. Sequences preserve depth.
Under a call every descendant is below transaction level. -/
def topMarkers (pool : solana_pubkey.Pubkey) : Execution21 → List Bool
  | .atom _ _ => []
  | .seq a b => topMarkers pool a ++ topMarkers pool b
  | e@(.call _ _ _ _ _ _ body) =>
    (if atProgram pool e then [true] else []) ++
      ((inOrder body).filter (atProgram pool)).map (fun _ => false)

def poolMarkers (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :=
  ts.flatMap fun t => t.1.instructions.flatMap (topMarkers pool)

def topPool (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :=
  ts.flatMap fun t => (t.1.instructions.flatMap directCalls22).filter (atProgram pool)

variable (pool : solana_pubkey.Pubkey)

private theorem one_tree (e : Execution21) :
    (topMarkers pool e).length = ((inOrder e).filter (atProgram pool)).length ∧
    (topMarkers pool e).countP id = ((directCalls22 e).filter (atProgram pool)).length := by
  induction e with
  | atom => exact ⟨rfl,rfl⟩
  | seq a b ha hb => simp [topMarkers, inOrder, directCalls22, List.filter_append, ha.1, ha.2, hb.1, hb.2]
  | call ix infos sg b a ok body =>
    simp only [topMarkers, inOrder, directCalls22, List.filter_cons, List.filter_nil]
    split <;> simp [List.countP_map]

private theorem forest (es : List Execution21) :
    (es.flatMap (topMarkers pool)).length = ((es.flatMap inOrder).filter (atProgram pool)).length ∧
    (es.flatMap (topMarkers pool)).countP id =
      ((es.flatMap directCalls22).filter (atProgram pool)).length ∧
    (es.filter (atProgram pool)).Sublist ((es.flatMap directCalls22).filter (atProgram pool)) := by
  induction es with
  | nil => exact ⟨rfl,rfl,.slnil⟩
  | cons e es ih =>
    obtain ⟨x,y⟩ := one_tree pool e
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.countP_append,
      x, y, ih.1, ih.2.1, true_and]
    rw [List.filter_cons]
    split
    · rename_i h
      cases e with
      | atom => cases h
      | seq => cases h
      | call => simp only [directCalls22, List.filter_cons, h, ite_true, List.filter_nil,
          List.singleton_append]; exact ih.2.2.cons_cons _
    · exact ih.2.2.trans (List.sublist_append_right _ _)

theorem marker_account (ts : List ObservedTransaction13) :
    (poolMarkers pool ts).length = (observedPoolAttempts pool ts).length ∧
    (poolMarkers pool ts).countP id = (topPool pool ts).length ∧
    (committedPoolRoots pool ts).Sublist (topPool pool ts) := by
  induction ts with
  | nil => exact ⟨rfl,rfl,.slnil⟩
  | cons t ts ih =>
    obtain ⟨x,y,sub⟩ := forest pool t.1.instructions
    unfold poolMarkers observedPoolAttempts topPool committedPoolRoots at *
    simp only [List.flatMap_cons, List.length_append, List.countP_append, x, y, ih.1,
      ih.2.1, true_and]
    split
    · exact sub.append ih.2.2
    · exact (List.nil_sublist _).append ih.2.2

#print axioms marker_account
end AspisE2E.PortH.G3
