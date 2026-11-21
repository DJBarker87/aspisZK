import AspisRR190Verifier
import AspisR33CleanJoin
import AspisR33FinalDecoding

/-! Round 190, step 2: the extractor of the recorded experiment `AspisR33.exp`
equals the extractor on the SINGLE-PASS verifier run (raw submitted proof, no
repeated verifier segment), on every oracle where the recorded run is accepted
and not in the binary-collision event. Generic in the prover. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round190
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33

/-- The single-pass run view of the RR game for a prover: raw submitted input,
one verifier pass. -/
def singleView (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    RawCutProverCompiler.RunView :=
  view (eval H (HitMass.original D dV_aspisR33 P))

theorem original_canon33 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    eval H (HitMass.original D dV_aspisR33 (canon P)) =
      ((eval H (HitMass.original D dV_aspisR33 P)).1,
        (canonInput (eval H (HitMass.original D dV_aspisR33 P)).2.1,
          (eval H (HitMass.original D dV_aspisR33 P)).2.2)) := by
  rw [HitMass.original_eval, HitMass.original_eval, canon_eval]
  dsimp only
  rw [hitmass_verifier_canon]

/-- Exact log of the recorded experiment: the single-pass log followed by one
repeated verifier segment (on the canonical input). -/
theorem exp_log (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (eval H (exp D P)).1 = (eval H (HitMass.original D dV_aspisR33 P)).1 ++
      (eval H (HitMass.verifier D dV_aspisR33 (canonInput (eval H P).2))).1 := by
  unfold exp HitMass.projected
  rw [eval_bind, HitMass.annotated, HitMass.recorded_eval]
  simp only [eval, List.append_nil]
  rw [original_canon33]
  rw [HitMass.original_eval]

theorem same_single_canon (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    R16CanonExtractor.Same (singleView D P H)
      (view (eval H (HitMass.original D dV_aspisR33 (canon P)))) := by
  unfold singleView
  rw [original_canon33]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [view, canonInput]
  · intro j
    simp only [view, canonInput]
    exact (R16CanonReduction.erase_proof _ j).symm


/-- Off the binary-collision event, on an accepted recorded run, the recorded
experiment's extractor result equals the single-pass extractor result. -/
theorem extract_exp_eq (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State)
    (ha : (eval H (exp D P)).2.2 = true)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (exp D P)))
    (coins : GSConcreteByteDecoderBank.RawCoins) :
    RawRecordedPublicSpendExtractorBin.extract (eval H (exp D P)) coins =
      RawRecordedPublicSpendExtractorBin.extract (singleView D P H) coins := by
  obtain ⟨c⟩ := CleanFacts.accepted_checks40 D P Q hq H ha hc
  have fmt := CleanFacts.format_of_checks D (CleanFacts.stored P H) H _ _ c
  have out := FinalDecoding.exp_output D P H
  dsimp only at out
  have fmtC : RWireCheckedFormat.Format (eval H (canon P)).2.proof := by
    rw [out] at fmt
    exact RWireCheckedFormat.format_of_enrich _ _ fmt
  have stmt : (singleView D P H).2.1.1 = (eval H (exp D P)).2.1.1 := by
    rw [out]
    unfold singleView
    rw [HitMass.original_eval]
    simp only [view, canon_eval, canonInput]
  have step1 := R16CanonExtractor.extract_congr _ _ (same_single_canon D P H) coins
  have validA : RawCutWordsFromRunExecutableBin.ValidPrefix (eval H (exp D P)) := by
    intro row hrow
    exact fmt.1 row (by omega)
  have validC : RawCutWordsFromRunExecutableBin.ValidPrefix
      (view (eval H (HitMass.original D dV_aspisR33 (canon P)))) := by
    intro row hrow
    rw [original_canon33]
    simp only [view, canonInput]
    have := fmtC.1 row (by omega)
    simp only [canon_eval, canonInput] at this
    rw [HitMass.original_eval]
    exact this
  have words : RawCutWordsFromRunExecutableBin.wordsFromRun
      (view (eval H (HitMass.original D dV_aspisR33 (canon P)))) =
      RawCutWordsFromRunExecutableBin.wordsFromRun (eval H (exp D P)) := by
    rw [RawCutWordsFromRunExecutableBin.wordsFromRun_eq_buildWords D _ validC,
      RawCutWordsFromRunExecutableBin.wordsFromRun_eq_buildWords D _ validA,
      CleanFacts.words_recorded D P H]
  have stmtC : (view (eval H (HitMass.original D dV_aspisR33 (canon P)))).2.1.1 =
      (eval H (exp D P)).2.1.1 := by
    rw [← stmt]
    exact (same_single_canon D P H).statement.symm
  have step2 : RawRecordedPublicSpendExtractorBin.extract
      (view (eval H (HitMass.original D dV_aspisR33 (canon P)))) coins =
      RawRecordedPublicSpendExtractorBin.extract (eval H (exp D P)) coins := by
    unfold RawRecordedPublicSpendExtractorBin.extract
      RawCutWordsFromRunPublicValidBin.runDecodedPublic
      RawCutWordsFromRunExecutableBin.extractFromRun
      RawCutWordsFromRunExecutableBin.initialWordsFromRun
      RawCutWordsFromRunExecutableBin.finalWordFromRun
    rw [stmtC, words]
  exact (step2.symm.trans step1.symm)

#print axioms original_canon33
#print axioms exp_log
#print axioms extract_exp_eq
#print axioms same_single_canon
end AspisRR.Round190
end
