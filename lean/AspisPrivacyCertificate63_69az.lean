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

/-- Equal literal receipt-tag lists transport reached entropy success at
its SAME attempt index. ADDED facts are the displayed tag-list equality,
reachability and local entropy result; no read comparison is assumed. -/
theorem reached_entropy_tags_transport69 {C D C' D' : Type} (H H' : Hash)
    (s : CallInputs21 C D) (s' : CallInputs21 C' D') (fuel start : Nat) (store store' : Store)
    (tags_added : (callAnswers21 H s fuel start store).2.attempts.map (fun r => pathClass21 r.result.outcome) =
      (callAnswers21 H' s' fuel start store').2.attempts.map (fun r => pathClass21 r.result.outcome))
    (k : Nat) (target : Store) (sec : Secrets)
    (reached_added : Reached35 H s fuel start store k target)
    (entropy_added : getSecrets (s.data k).coins (s.data k).available = .ok sec) :
    ∃ target' sec', Reached35 H' s' fuel start store' k target' ∧
      getSecrets (s'.data k).coins (s'.data k).available = .ok sec' := by
  obtain ⟨r,member_added,index_added,result_added⟩ :=
    reached_receipt69 H s fuel start store k target reached_added
  obtain ⟨r',right_member_added,right_index_added,same_tag_added⟩ :=
    receipt_tags_match69 H H' s s' fuel start store store' tags_added r member_added
  have right_index_added := right_index_added.trans index_added
  obtain ⟨target',right_reached_added,right_actual_added⟩ :=
    receipt_reached39 H' s' fuel start store' r' (by rw [callCode_eval21]; exact right_member_added)
  rw [right_index_added] at right_reached_added right_actual_added
  have right_result_added := congrArg Prod.snd right_actual_added
  have tag_added : pathClass21 (eval H (attemptCode21 s k target)).2.outcome =
      pathClass21 (eval H' (attemptCode21 s' k target')).2.outcome := by
    rw [← result_added,right_result_added]
    exact same_tag_added.symm
  obtain ⟨sec',right_entropy_added⟩ := (attempt_entropy_same_tag69 H H' s s' k k target target' tag_added).mp
    ⟨sec,entropy_added⟩
  exact ⟨target',sec',right_reached_added,right_entropy_added⟩

#print axioms reached_entropy_tags_transport69
end PTOP.AspisPrivacyCertificate62
