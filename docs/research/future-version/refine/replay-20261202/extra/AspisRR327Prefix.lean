import AspisRR326Recovery
import AspisRR111PrefixScanner

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round327
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

/-- Transcript-row receipts do not depend on the terminal decision. -/
theorem row_inclusion (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (H : Bytes → State) (j : Nat) (hj : j < 33) (av : Bytes × State)
    (member : av ∈ (eval H ((LiteralByteProtocol.protocol D).chain H
      (input P H).statement (input P H).proof j).toProgram).1) :
    av ∈ (eval H (HitMass.original D d P)).1 := by
  have he : chainR33 (pr D) (input P H).stored H (input P H).statement (input P H).proof j =
      (LiteralByteProtocol.protocol D).chain H (input P H).statement (input P H).proof j := by
    simpa only [pr, AspisRows40.Protocol.protocol] using
      (chain_first33 D (AspisRows40.Protocol.protocol D).extract (input P H).stored H
        (input P H).statement (input P H).proof j hj)
  rw [← he] at member
  rw [HitMass.original_eval]
  change av ∈ (eval H P).1 ++ (eval H (AspisR33.Decision.verifier D (input P H).stored
    (d (input P H).stored) (input P H).statement (input P H).proof)).1
  rw [AspisR33.Decision.verifier_eval]
  apply List.mem_append_right
  apply List.mem_append_left
  exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩,member⟩

/-- Parsing derives the canonical row shapes and all producer receipts in the
actual experiment with the supplied decision. -/
theorem parsed_prefix (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (H : Bytes → State) (parsed : Parsed)
    (hp : parseReachedS (input P H).stored (reached40 D P H) = some parsed) :
    ∃ (c1 : State) (word : LiteralTranscript.C1Word) (b : Nat → SelectedTranscriptParams.Message),
      (input P H).proof 0 = .initial c1 word ∧
      (∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase ((input P H).proof r) = .payload (b r)) ∧
      BuildRecorded H (eval H (HitMass.original D d P)).1
        (input P H).statement c1 (fun r => (b r).val) 64 := by
  have aligned := (AspisOneTx.parsedS _ _ parsed hp).2.2.1
  rw [AspisR33.Run.reached_take33] at aligned
  obtain ⟨_,_,_,⟨root,c,row0,bytes0⟩,rows⟩ := aligned
  obtain ⟨c0,at0⟩ := OraclePortReachedRootsC6.erased_index D P H 0 (by omega)
  have erase0 := congrArg Prod.fst (Option.some.inj (at0.symm.trans row0))
  have initial : ∃ word, (AspisR33.Run.input P H).proof 0 = .initial root word := by
    cases eq : (AspisR33.Run.input P H).proof 0 with
    | initial r w =>
      simp only [eq,LiteralTranscript.erase,TranscriptView.Message.initial.injEq] at erase0
      subst r
      exact ⟨w,rfl⟩
    | payload b => simp [eq,LiteralTranscript.erase] at erase0
    | c2 b w => simp [eq,LiteralTranscript.erase] at erase0
    | second b w => simp [eq,LiteralTranscript.erase] at erase0
  obtain ⟨word,initial⟩ := initial
  have payloads (r : Nat) (valid : 0 < r ∧ r ≤ 31) :
      ∃ b : SelectedTranscriptParams.Message,
        LiteralTranscript.erase ((AspisR33.Run.input P H).proof r) = .payload b := by
    obtain ⟨b,c,row,_⟩ := rows r valid.1 (by omega)
    obtain ⟨c',atRow⟩ := OraclePortReachedRootsC6.erased_index D P H r (by omega)
    exact ⟨b,congrArg Prod.fst (Option.some.inj (atRow.symm.trans row))⟩
  let b : Nat → SelectedTranscriptParams.Message := fun r =>
    if valid : 0 < r ∧ r ≤ 31 then Classical.choose (payloads r valid)
    else ⟨[],by simp⟩
  have payload (r : Nat) (lo : 0 < r) (hi : r ≤ 31) :
      LiteralTranscript.erase ((AspisR33.Run.input P H).proof r) = .payload (b r) := by
    dsimp only [b]
    rw [dif_pos (show 0 < r ∧ r ≤ 31 from ⟨lo,hi⟩)]
    exact Classical.choose_spec (payloads r ⟨lo,hi⟩)
  refine ⟨root,word,b,initial,payload,?_⟩
  apply canonical_recorded64 D H _ _ root word b _ initial payload
  intro r hr av mem
  exact row_inclusion D d P H r (by omega) av mem

#print axioms row_inclusion
#print axioms parsed_prefix
end AspisRR.Round327
end
