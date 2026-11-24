import AspisRRSalt111Window
import AspisRRSalt121View

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt123
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt46
open AspisRR.RoundSalt74 AspisRR.RoundSalt120
attribute [local irreducible] sampleR callCode

/-- An actual terminal candidate has an oracle address. If the submission
queried that address it received the candidate; otherwise any change confined
to that address leaves its submission view and output unchanged. -/
theorem terminal_candidate_query_split (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input)
    (arm : Round56.Semantic dec
      (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec)) (fun p _ kind v id t =>
      RoundSalt94.preimageAt nodeC dec
        (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
          (RoundSalt107.campaign Pr) dec)) p kind v id t)) :
    let z := run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
      (RoundSalt107.campaign Pr) dec)
    ∃ (id : CommitmentId) (k : Nat) (input : Bytes) (label : State) (address : Bytes),
      (RoundSalt95.terminalReads dec z)[k]? = some (VisitTrace.Origin.verifier,input) ∧
      (address,label) ∈ z.1 ∧ label = K address ∧
      label ∉ Round132.shownFor z.2.2.2 id ∧ label ∈ Round153.byteCandidates input ∧
      ((address ∈ (submissionView K Pr).map Prod.fst ∧
          label ∈ (submissionView K Pr).map Prod.snd) ∨
       (∀ L : Bytes → State, (∀ a, a ≠ address → K a = L a) →
          submissionView K Pr = submissionView L Pr ∧ (eval K Pr).2 = (eval L Pr).2)) := by
  dsimp only
  obtain ⟨id,k,input,label,address,read,logged,unseen,candidate⟩ :=
    RoundSalt111.one_call_terminal_candidate D dec K Pr arm
  have eqlog : (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
      (RoundSalt107.campaign Pr) dec)).1 =
      (eval K (erase (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec))).1 :=
    congrArg Prod.fst (run_projection K _)
  have consistency : label = K address := by
    rw [eqlog] at logged
    exact FS.eval_consistent K _ (address,label) logged
  refine ⟨id,k,input,label,address,read,?_,consistency,unseen,candidate,?_⟩
  · exact logged
  · by_cases queried : address ∈ (submissionView K Pr).map Prod.fst
    · left
      refine ⟨queried, ?_⟩
      obtain ⟨⟨a,b⟩,mem,eq⟩ := List.mem_map.mp queried
      simp only at eq
      subst a
      have hb : b = K address := FS.eval_consistent K Pr (address,b) mem
      apply List.mem_map.mpr
      exact ⟨(address,b),mem,by simpa [consistency] using hb⟩
    · right
      intro L agree
      apply RoundSalt121.view_eq_of_agree_on_view Pr K L
      intro a ha
      apply agree a
      intro eq
      subst a
      exact queried ha

#print axioms terminal_candidate_query_split
end AspisRR.RoundSalt123
end
