import AspisRRSalt124Terminal
import AspisRRSalt109Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt125
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt46
open AspisRR.RoundSalt74 AspisRR.RoundSalt120
attribute [local irreducible] sampleR callCode

/-- Extract the selected visit and its saved leaf before attaching a coordinate. -/
theorem terminal_saved_visit (dec : LiteralByteProtocol.Decoder)
    (z : Round56.Observation)
    (arm : Round56.Semantic dec z (fun p _ kind v id t =>
      RoundSalt94.preimageAt nodeC dec z p kind v id t)) :
    ∃ (id : CommitmentId) (v : Invocation SRun) (t : Tree) (event : Nat) (l : Leaf),
      v ∈ z.2.2.2 ∧ Round56.LeafRead z v event t l ∧
      Round49.Saved v.call.privateRun t l ∧ l.instanceId = id ∧
      l.label ∉ Round132.shownFor z.2.2.2 id := by
  obtain ⟨p,q,kind,k,v,id,t,candidate,built,actual,accept,pos,event,l,bound,read,hi,root,addr,logged,unseen⟩ := arm
  refine ⟨id,v,t,event,l,List.mem_of_getElem? candidate.2.2.2.1,read,?_,hi,?_⟩
  · obtain ⟨fallback,pole,commit,origin,hit,_,_⟩ := read
    exact ⟨fallback,pole,commit,origin,List.mem_of_getElem? hit⟩
  · rw [Round132.mem_shownFor]
    simpa only [hi] using unseen

#print axioms terminal_saved_visit
end AspisRR.RoundSalt125
end
