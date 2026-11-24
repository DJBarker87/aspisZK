import AspisRRSalt123Terminal
import AspisRR124IdealMass

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt124
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt46
open AspisRR.RoundSalt74 AspisRR.RoundSalt120
attribute [local irreducible] sampleR callCode

/-- Retain the actual leaf and its salt in the terminal witness. A submission
query of its address has that salt as its last 32 bytes. -/
theorem terminal_leaf_salt (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input)
    (arm : Round56.Semantic dec
      (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec)) (fun p _ kind v id t =>
      RoundSalt94.preimageAt nodeC dec
        (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
          (RoundSalt107.campaign Pr) dec)) p kind v id t)) :
    let z := run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
      (RoundSalt107.campaign Pr) dec)
    ∃ (id : CommitmentId) (v : Invocation SRun) (t : Tree) (event : Nat) (l : Leaf),
      Round56.LeafRead z v event t l ∧ l.instanceId = id ∧
      l.label ∉ Round132.shownFor z.2.2.2 id ∧
      Round123.seedSuffix l.address = bytes l.salt ∧
      (l.address ∈ (submissionView K Pr).map Prod.fst ∨
       ∀ L : Bytes → State, (∀ a, a ≠ l.address → K a = L a) →
          submissionView K Pr = submissionView L Pr ∧ (eval K Pr).2 = (eval L Pr).2) := by
  dsimp only
  obtain ⟨p,q,kind,k,v,id,t,candidate,built,actual,accept,pos,event,l,bound,read,hi,root,addr,logged,unseen⟩ := arm
  refine ⟨id,v,t,event,l,read,hi,?_,?_,?_⟩
  · rw [Round132.mem_shownFor]
    simpa only [hi] using unseen
  · simp [Round123.seedSuffix,Leaf.address,AspisRR.Fixed.saltedLeafAddress,
      AspisR1.BinMerkle32Leaf.leafInput,List.append_assoc,bytes_length,List.drop_append]
  · by_cases queried : l.address ∈ (submissionView K Pr).map Prod.fst
    · exact Or.inl queried
    · right
      intro L agree
      apply RoundSalt121.view_eq_of_agree_on_view Pr K L
      intro a ha
      apply agree a
      intro eq
      subst a
      exact queried ha

#print axioms terminal_leaf_salt
end AspisRR.RoundSalt124
end
