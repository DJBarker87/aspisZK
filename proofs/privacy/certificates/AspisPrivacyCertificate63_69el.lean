import AspisPrivacyCertificate63_69ax
import AspisPrivacyCertificate63_69ay

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeFactor39P
open PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The native threaded store is unique at a reached attempt index.
ADDED facts are the two original reachability receipts. -/
theorem reached_target_unique69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel start : Nat) (store : Store) (k : Nat) (left right : Store)
    (left_added : Reached35 H s fuel start store k left)
    (right_added : Reached35 H s fuel start store k right) : left = right := by
  obtain ⟨m,left_index_added,left_store_added⟩ := reached_threaded35 H s fuel start store k left left_added
  obtain ⟨n,right_index_added,right_store_added⟩ := reached_threaded35 H s fuel start store k right right_added
  have same_added : m = n := by omega
  exact left_store_added.trans (same_added ▸ right_store_added.symm)

/-- Matching actual chronological receipt tags fix the tags at ANY paired
reached attempts. Both threaded stores are retained. ADDED facts are the
tag-list equality and original reachability receipts, without Good. -/
theorem reached_tags_pair69 {C D C' D' : Type} (H H' : Hash)
    (s : CallInputs21 C D) (s' : CallInputs21 C' D') (fuel start : Nat) (store store' : Store)
    (tags_added : (callAnswers21 H s fuel start store).2.attempts.map (fun r => pathClass21 r.result.outcome) =
      (callAnswers21 H' s' fuel start store').2.attempts.map (fun r => pathClass21 r.result.outcome))
    (k : Nat) (target target' : Store)
    (left_reached_added : Reached35 H s fuel start store k target)
    (right_reached_added : Reached35 H' s' fuel start store' k target') :
    pathClass21 (eval H (attemptCode21 s k target)).2.outcome =
      pathClass21 (eval H' (attemptCode21 s' k target')).2.outcome := by
  obtain ⟨r,member_added,index_added,result_added⟩ := reached_receipt69 H s fuel start store k target left_reached_added
  obtain ⟨r',right_member_added,right_index_added,same_tag_added⟩ :=
    receipt_tags_match69 H H' s s' fuel start store store' tags_added r member_added
  have right_index_added := right_index_added.trans index_added
  obtain ⟨actual_target,right_actual_reached_added,right_actual_added⟩ :=
    receipt_reached39 H' s' fuel start store' r' (by rw [callCode_eval21]; exact right_member_added)
  rw [right_index_added] at right_actual_reached_added right_actual_added
  have target_added := reached_target_unique69 H' s' fuel start store' k actual_target target'
    right_actual_reached_added right_reached_added
  rw [target_added] at right_actual_added
  rw [← result_added,congrArg Prod.snd right_actual_added]
  exact same_tag_added.symm

#print axioms reached_target_unique69
#print axioms reached_tags_pair69
end PTOP.AspisPrivacyCertificate62
