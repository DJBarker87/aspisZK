import AspisPrivacyCertificate63_69eu

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33

/-- Retry-prefix induction. Local comparison is requested only at equal
actual prefix lengths; equal whole-call lengths are NOT an antecedent.
ADDED P, tags, next and local facts are generic relational inputs. -/
theorem call_labels_from_local69 {C D C' D' : Type} (H H' : Hash)
    (s : CallInputs21 C D) (s' : CallInputs21 C' D')
    (whole whole' : List ((Occurrence33 × Bytes) × State))
    (P : Nat → Nat → Store → Store → Prop)
    (tags_added : ∀ n k st st', P (n+1) k st st' →
      pathClass21 (eval H (attemptCode21 s k st)).2.outcome =
        pathClass21 (eval H' (attemptCode21 s' k st')).2.outcome)
    (next_added : ∀ n k st st' why, P (n+1) k st st' → 0 < n →
      (eval H (attemptCode21 s k st)).2.outcome = .refused why →
      (eval H' (attemptCode21 s' k st')).2.outcome = .refused why →
      P n (k+1) (eval H (attemptCode21 s k st)).2.store
        (eval H' (attemptCode21 s' k st')).2.store)
    (local_added : ∀ n k st st' before before', P (n+1) k st st' →
      whole = before ++ (eval (nativeLabelHash36s H) (call33 s (n+1) k st)).1 →
      whole' = before' ++ (eval (nativeLabelHash36s H') (call33 s' (n+1) k st')).1 →
      before.length = before'.length →
      (eval (nativeLabelHash36s H) (attempt33 s k st)).1.map (fun e => e.1.1) =
        (eval (nativeLabelHash36s H') (attempt33 s' k st')).1.map (fun e => e.1.1)) :
    ∀ n k st st' before before', P n k st st' →
      whole = before ++ (eval (nativeLabelHash36s H) (call33 s n k st)).1 →
      whole' = before' ++ (eval (nativeLabelHash36s H') (call33 s' n k st')).1 →
      before.length = before'.length →
      (eval (nativeLabelHash36s H) (call33 s n k st)).1.map (fun e => e.1.1) =
        (eval (nativeLabelHash36s H') (call33 s' n k st')).1.map (fun e => e.1.1) := by
  intro n
  induction n with
  | zero => intro k st st' before before' paired_added left_added right_added offset_added; rfl
  | succ n ih =>
    intro k st st' before before' paired_added left_added right_added offset_added
    have head_added := local_added n k st st' before before' paired_added left_added right_added offset_added
    have count_added := congrArg List.length head_added
    simp only [List.length_map] at count_added
    have tags_pair_added := tags_added n k st st' paired_added
    cases left_outcome_added : (eval H (attemptCode21 s k st)).2.outcome with
    | refused why =>
      have right_outcome_added : (eval H' (attemptCode21 s' k st')).2.outcome = .refused why :=
        (pathClass_refused_iff69 _ why).mp
          (tags_pair_added.symm.trans (congrArg pathClass21 left_outcome_added))
      rw [call_labelled_step69,call_labelled_step69,left_outcome_added,right_outcome_added,
        List.map_append,List.map_append,head_added]
      congr 1
      cases n with
      | zero => rfl
      | succ m =>
        apply ih (k+1) _ _
          (before ++ (eval (nativeLabelHash36s H) (attempt33 s k st)).1)
          (before' ++ (eval (nativeLabelHash36s H') (attempt33 s' k st')).1)
          (next_added (m+1) k st st' why paired_added (by omega) left_outcome_added right_outcome_added)
        · rw [left_added,call_labelled_step69,left_outcome_added,List.append_assoc]
        · rw [right_added,call_labelled_step69,right_outcome_added,List.append_assoc]
        · simp only [List.length_append,offset_added,count_added]
    | terminal tag =>
      cases right_outcome_added : (eval H' (attemptCode21 s' k st')).2.outcome with
      | refused why => simp only [left_outcome_added,right_outcome_added,pathClass21,reduceCtorEq] at tags_pair_added
      | terminal tag' =>
        rw [call_labelled_step69,call_labelled_step69,left_outcome_added,right_outcome_added]
        simpa only [List.append_nil] using head_added
      | published pub =>
        have terminal_added := (pathClass_terminal_iff69 _ tag).mp
          (tags_pair_added.symm.trans (congrArg pathClass21 left_outcome_added))
        rw [right_outcome_added] at terminal_added
        cases terminal_added
    | published pub =>
      cases right_outcome_added : (eval H' (attemptCode21 s' k st')).2.outcome with
      | refused why => simp only [left_outcome_added,right_outcome_added,pathClass21,reduceCtorEq] at tags_pair_added
      | terminal tag =>
        have terminal_added := (pathClass_terminal_iff69 _ tag).mp
          (tags_pair_added.trans (congrArg pathClass21 right_outcome_added))
        rw [left_outcome_added] at terminal_added
        cases terminal_added
      | published pub' =>
        rw [call_labelled_step69,call_labelled_step69,left_outcome_added,right_outcome_added]
        simpa only [List.append_nil] using head_added

#print axioms call_labels_from_local69
end PTOP.AspisPrivacyCertificate62
