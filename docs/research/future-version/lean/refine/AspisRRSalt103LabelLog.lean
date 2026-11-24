import AspisRRSalt95Campaign
import AspisRRSalt102Inventory

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt103
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt74
attribute [local instance] Classical.propDecidable

/-- Every label in the semantic inventory is present in the observation log. -/
theorem honest_label_in_log (z : Round56.Observation) (id : CommitmentId) (label : State)
    (member : label ∈ Round133.honestFor z id) :
    ∃ address, (address,label) ∈ z.1 := by
  simp only [Round133.honestFor, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
    true_and, decide_eq_true_eq] at member
  obtain ⟨v,event,t,l,read,_,eq⟩ := member
  obtain ⟨fallback,pole,commit,origin,hit,received,logged⟩ := read
  refine ⟨l.address, ?_⟩
  rw [← eq]
  exact List.mem_of_getElem? logged

/-- A nodeC terminal hidden-label query has a matching actual observation-log answer. -/
theorem terminal_hidden_label_log {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (id : CommitmentId)
    (event : Round133.HiddenLabelQuery
      (RoundSalt95.terminalReads dec (run K (genI nodeC D tape C dec)))
      (fun _ => Round133.honestFor (run K (genI nodeC D tape C dec)) id)
      (fun _ => Round132.shownFor (run K (genI nodeC D tape C dec)).2.2.2 id)) :
    ∃ (k : Nat) (input : Bytes) (label : State) (address : Bytes),
      (RoundSalt95.terminalReads dec (run K (genI nodeC D tape C dec)))[k]? =
        some (VisitTrace.Origin.verifier,input) ∧
      (address,label) ∈ (run K (genI nodeC D tape C dec)).1 ∧
      label ∉ Round132.shownFor (run K (genI nodeC D tape C dec)).2.2.2 id ∧
      Round56.SuppliedLabel input label := by
  obtain ⟨k,origin,input,label,read,eligible,owned,unseen,window⟩ := event
  have originEq : origin = .verifier := by
    have mem := List.mem_of_getElem? read
    simp only [RoundSalt95.terminalReads, List.mem_map] at mem
    obtain ⟨av,_,eq⟩ := mem
    exact (Prod.mk.inj eq).1.symm
  obtain ⟨address,logged⟩ := honest_label_in_log _ id label owned
  subst origin
  exact ⟨k,input,label,address,read,logged,unseen,window⟩

#print axioms honest_label_in_log
#print axioms terminal_hidden_label_log
end AspisRR.RoundSalt103
end
