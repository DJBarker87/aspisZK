import AspisRRSalt112Stored

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt113
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt74
attribute [local irreducible] sampleR callCode

/-- Exact per-label criterion for a stored window to appear in an issued input. -/
theorem issued_candidate_iff (label : State) (reads : List (Bytes × State)) :
    (∃ input answer, (input, answer) ∈ reads ∧
      label ∈ Round153.byteCandidates input) ↔
    bytes label ∈ reads.flatMap (fun r => Round125.windows r.1) := by
  constructor
  · rintro ⟨input,answer,mem,candidate⟩
    apply List.mem_flatMap.mpr
    exact ⟨(input,answer),mem,(Round125.supplied_iff input label).mp
      ((Round153.byteCandidates_iff input label).mp candidate)⟩
  · intro mem
    obtain ⟨⟨input,answer⟩,hit,window⟩ := List.mem_flatMap.mp mem
    exact ⟨input,answer,hit,(Round153.byteCandidates_iff input label).mpr
      ((Round125.supplied_iff input label).mpr window)⟩

/-- The stored-arm witness is either routed to an issued suffix input or its
bytes are absent from every suffix window. The suffix is arbitrary here. -/
theorem one_call_stored_window_split (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input) (reads : List (Bytes × State))
    (arm : Round56.MissingLabelSHA dec
      (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec))) :
    let z := run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
      (RoundSalt107.campaign Pr) dec)
    ∃ (id : CommitmentId) (label : State) (address : Bytes),
      (address,label) ∈ z.1 ∧ label ∉ Round132.shownFor z.2.2.2 id ∧
      label ∈ Round153.byteCandidates z.2.1.1.forgery.stored ∧
      ((∃ input answer, (input,answer) ∈ reads ∧ label ∈ Round153.byteCandidates input) ∨
       bytes label ∉ reads.flatMap (fun r => Round125.windows r.1)) := by
  obtain ⟨id,label,address,logged,unseen,candidate⟩ :=
    RoundSalt112.one_call_stored_candidate D dec K Pr arm
  refine ⟨id,label,address,logged,unseen,candidate,?_⟩
  by_cases h : bytes label ∈ reads.flatMap (fun r => Round125.windows r.1)
  · exact Or.inl ((issued_candidate_iff label reads).mpr h)
  · exact Or.inr h

#print axioms issued_candidate_iff
#print axioms one_call_stored_window_split
end AspisRR.RoundSalt113
end
