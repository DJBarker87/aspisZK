import AspisRRSalt111Window

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt112
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt74
attribute [local irreducible] sampleR callCode

/-- The stored arm supplies a candidate in the submitted bytes and the same
historical answer in the observation. It does not assert an issued query. -/
theorem one_call_stored_candidate (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input)
    (arm : Round56.MissingLabelSHA dec
      (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec))) :
    let z := run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
      (RoundSalt107.campaign Pr) dec)
    ∃ (id : CommitmentId) (label : State) (address : Bytes),
      (address,label) ∈ z.1 ∧ label ∉ Round132.shownFor z.2.2.2 id ∧
      label ∈ Round153.byteCandidates z.2.1.1.forgery.stored := by
  obtain ⟨p,q,kind,k,v,id,t,_,_,event,leaf,read,hi,_,window,unseen⟩ := arm
  obtain ⟨fallback,pole,commit,origin,hit,received,logged⟩ := read
  refine ⟨id,leaf.label,leaf.address,List.mem_of_getElem? logged,?_,
    (Round153.byteCandidates_iff _ _).2 window⟩
  rw [Round132.mem_shownFor]
  exact unseen

#print axioms one_call_stored_candidate
end AspisRR.RoundSalt112
end
