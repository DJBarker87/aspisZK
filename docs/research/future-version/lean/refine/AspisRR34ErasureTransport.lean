import AspisRR33AcceptedPrefix
import AspisRRRootSplit

/-! Erased proof equality preserves the executable extractor inputs on the
same complete log. These are model identities, not source refinements. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round34
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
attribute [local irreducible] transcriptR33 RawCutWordsFromRunExecutableBin.extractFromRun
  GSByteJointSpendExtractor.extract

theorem raw_frameAt_erasure (pub : LiteralTranscript.Public) (st : State) (n : Nat)
    (m m' : LiteralTranscript.Message) (same : LiteralTranscript.erase m = LiteralTranscript.erase m') :
    RawCommitmentFrameReplay.frameAt pub st n m = RawCommitmentFrameReplay.frameAt pub st n m' := by
  cases n <;> cases m <;> cases m' <;>
    simp_all [LiteralTranscript.erase, RawCommitmentFrameReplay.frameAt]

theorem raw_successor_erasure (H : Bytes → State) (pub : LiteralTranscript.Public)
    (st : State) (n : Nat) (m m' : LiteralTranscript.Message)
    (same : LiteralTranscript.erase m = LiteralTranscript.erase m') :
    RawCommitmentFrameReplay.successor H pub st n m =
      RawCommitmentFrameReplay.successor H pub st n m' := by
  cases n <;> cases m <;> cases m' <;>
    simp_all [LiteralTranscript.erase, RawCommitmentFrameReplay.successor]

theorem raw_words_erasure (v v' : RawCutProverCompiler.RunView)
    (log : v.1 = v'.1) (pub : v.2.1.1 = v'.2.1.1)
    (same : ∀ n, LiteralTranscript.erase (v.2.1.2 n) = LiteralTranscript.erase (v'.2.1.2 n)) :
    RawCutWordsFromRunExecutableBin.wordsFromRun v =
      RawCutWordsFromRunExecutableBin.wordsFromRun v' := by
  have states (H : Bytes → State) (n : Nat) :
      RawCommitmentFrameReplay.stateBefore H v.2.1.1 v.2.1.2 n =
        RawCommitmentFrameReplay.stateBefore H v'.2.1.1 v'.2.1.2 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [RawCommitmentFrameReplay.stateBefore]
      rw [ih, pub]
      exact raw_successor_erasure H _ _ n _ _ (same n)
  have frames (n : Nat) : RawCommitmentFrameReplay.frameFromView v n =
      RawCommitmentFrameReplay.frameFromView v' n := by
    unfold RawCommitmentFrameReplay.frameFromView RawCommitmentFrameReplay.frame
    rw [log, states, pub]
    exact raw_frameAt_erasure _ _ n _ _ (same n)
  unfold RawCutWordsFromRunExecutableBin.wordsFromRun
  rw [frames 0, frames 2, frames 30, log]

theorem extract_of_words_eq (v v' : RawCutProverCompiler.RunView)
    (pub : v.2.1.1 = v'.2.1.1)
    (words : RawCutWordsFromRunExecutableBin.wordsFromRun v =
      RawCutWordsFromRunExecutableBin.wordsFromRun v')
    (c : GSConcreteByteDecoderBank.RawCoins) :
    RawRecordedPublicSpendExtractorBin.extract v c =
      RawRecordedPublicSpendExtractorBin.extract v' c := by
  unfold RawRecordedPublicSpendExtractorBin.extract
    RawCutWordsFromRunPublicValidBin.runDecodedPublic
  rw [pub]
  congr 1
  funext decoded
  unfold RawCutWordsFromRunExecutableBin.extractFromRun
    RawCutWordsFromRunExecutableBin.initialWordsFromRun
    RawCutWordsFromRunExecutableBin.finalWordFromRun
  rw [words]

/-- Canonical retagging preserves the entire causal verifier program, including
rejections, the derived row 33 and terminal completion queries. -/
theorem rows_terminal_erasure (D : LiteralByteProtocol.Decoder) (s : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (pf pf' : LiteralByteProtocol.Proof)
    (same : ∀ n, LiteralTranscript.erase (pf n) = LiteralTranscript.erase (pf' n))
    (k i : Nat) (P Q : LiteralTranscript.Prefix)
    (prefix : LiteralTranscript.erasePrefix P = LiteralTranscript.erasePrefix Q) :
    bind (rowsR33 (pr D) s pf k i P)
      (fun R => d (LiteralTranscript.erasePrefix R) (LiteralTranscript.erase (pf 40))) =
    bind (rowsR33 (pr D) s pf' k i Q)
      (fun R => d (LiteralTranscript.erasePrefix R) (LiteralTranscript.erase (pf' 40))) := by
  induction k generalizing i P Q with
  | zero => simp only [rowsR33, AspisV8R19.OracleProgramOps.bind, prefix, same]
  | succ k ih =>
    have msg : LiteralTranscript.erase ((pr D).msg s pf i P) =
        LiteralTranscript.erase ((pr D).msg s pf' i Q) := by
      by_cases hi : i = 33
      · simp only [pr, protocolR33, hi, if_pos]
        unfold derived33 read33
        rw [prefix]
      · simpa only [pr, protocolR33, if_neg hi] using same i
    have samp : LiteralByteSampler.samp i P ((pr D).msg s pf i P) =
        LiteralByteSampler.samp i Q ((pr D).msg s pf' i Q) := by
      unfold LiteralByteSampler.samp LiteralTranscript.samp
      rw [prefix, msg]
    simp only [rowsR33, program_bind_assoc]
    change bind (LiteralByteSampler.samp i P _).toProgram _ =
      bind (LiteralByteSampler.samp i Q _).toProgram _
    rw [samp]
    congr 1
    funext c
    apply ih
    rw [LiteralTranscript.erasePrefix_ext, LiteralTranscript.erasePrefix_ext, prefix, msg]

theorem verifier_canon (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Input) :
    HitMass.verifier D d (canonInput i) = HitMass.verifier D d i := by
  exact rows_terminal_erasure D i.stored (d i.stored) _ _
    (R16CanonReduction.erase_proof i.proof) 40 0 _ _ rfl

#print axioms raw_frameAt_erasure
#print axioms raw_successor_erasure
#print axioms raw_words_erasure
#print axioms extract_of_words_eq
#print axioms rows_terminal_erasure
#print axioms verifier_canon
end AspisRR.Round34
end
