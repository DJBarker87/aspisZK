import AspisRRSalt103LabelLog

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt104
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- The stored arm identifies a same-instance hidden label and its observed answer. -/
theorem stored_label_log (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (arm : Round56.MissingLabelSHA D z) :
    ∃ (id : CommitmentId) (label : State) (address : Bytes),
      label ∈ Round133.honestFor z id ∧ (address,label) ∈ z.1 ∧
      label ∉ Round132.shownFor z.2.2.2 id ∧
      Round56.SuppliedLabel z.2.1.1.forgery.stored label := by
  obtain ⟨p,q,kind,k,v,id,t,candidate,built,event,l,read,hi,root,window,unseen⟩ := arm
  have owned : l.label ∈ Round133.honestFor z id := by
    simp only [Round133.honestFor, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
      true_and, decide_eq_true_eq]
    exact ⟨v,event,t,l,read,hi,rfl⟩
  obtain ⟨address,logged⟩ := RoundSalt103.honest_label_in_log z id l.label owned
  refine ⟨id,l.label,address,owned,logged,?_,window⟩
  rw [Round132.mem_shownFor]
  exact unseen

#print axioms stored_label_log
end AspisRR.RoundSalt104
end
