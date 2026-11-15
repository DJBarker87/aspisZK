import AspisR33CleanFactsCore

/-! Accepted causal checks, syntax and extractor word alignment. Model only:
packed verify_hooked, two-fold; external-certificate and one-fold excluded. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisR33.CleanFacts
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open CanonicalCutEnrichedTranscript (Words enrichMessage)
open RawCutWordsFromView (frame frameFromView)
attribute [local irreducible] transcriptR33 AspisAcceptance.bad GenericNoHit.hitFrom
  R0C.V3.hitsChain3 dV_aspisR33 exp HitMass.original HitMass.recorded HitMass.compiled
  ChargePrefix.charged LiteralByteProtocol.protocol effectiveProof
/-- Recording and the repeated verifier preserve the actual binary builder. -/
theorem words_recorded (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    BinCompiledRunWordStability.wordsFromRun D (eval H (exp D P)) =
      BinCompiledRunWordStability.wordsFromRun D
        (view (eval H (HitMass.original D dV_aspisR33 (canon P)))) := by
  let C := canon P
  let orig := view (eval H (HitMass.original D dV_aspisR33 C))
  let run := eval H (exp D P)
  have out := FinalDecoding.exp_output D P H
  have pub : run.2.1.1 = orig.2.1.1 := by
    rw [out]; dsimp only [orig]; rw [HitMass.original_eval]; rfl
  have pf : run.2.1.2 = RawCutTranscriptRun.proof
      (BinCompiledRunWordStability.wordsFromRun D orig) orig.2.1.2 := by
    rw [out]; dsimp only [orig]; rw [HitMass.original_eval]; rfl
  have frames (i : Nat) (hi : i < 33) : frameFromView D run i = frameFromView D orig i := by
    have full := Run.frame_eq40 D
      (HitMass.compiled D dV_aspisR33 (BinCompiledRunWordStability.wordsFromRun D) C) H i (by omega)
    have raw := Run.frame_eq40 D C H i (by omega)
    have he : run = view (eval H (HitMass.original D dV_aspisR33
        (HitMass.compiled D dV_aspisR33 (BinCompiledRunWordStability.wordsFromRun D) C))) :=
      by simpa only [HitMass.annotated, HitMass.recorded] using full_view D P H
    have ffull : frameFromView D run i = frame D H run.2.1.1 run.2.1.2 i := by
      rw [he, full, HitMass.original_eval]
      rfl
    have fraw : frameFromView D orig i = frame D H orig.2.1.1 orig.2.1.2 i := by
      dsimp only [orig]
      rw [raw, HitMass.original_eval]
      rfl
    rw [ffull, fraw, pub, pf]
    exact congrArg (fun s => (firstCell s).getD []) (RawCutTranscriptRun.chain_eq D _ H _ _ i)
  have trace : ∃ tail, run.1 = orig.1 ++ tail := by
    simpa only [run, orig, C, exp, view] using HitMass.projected_trace D dV_aspisR33 P H
  obtain ⟨tail, ht⟩ := trace
  have cuts (i : Nat) (hi : i < 33) :
      BinRawByteCutRecovery.cut run.1 (frameFromView D orig i) =
        BinRawByteCutRecovery.cut orig.1 (frameFromView D orig i) := by
    rw [ht]
    apply OracleProgramRecording.cut_append_of_read
    exact Run.frame_read40 D C H i hi
  change BinCompiledRunWordStability.wordsFromRun D run = BinCompiledRunWordStability.wordsFromRun D orig
  unfold BinCompiledRunWordStability.wordsFromRun
  rw [frames 0 (by decide), frames 2 (by decide), frames 30 (by decide)]
  unfold BinCanonicalCutWords.wordsFromRawCuts BinCanonicalCutWords.rawC1Map
    BinCanonicalCutWords.rawC2Map BinCanonicalCutWords.rawFoldedMap
  dsimp only
  rw [cuts 0 (by decide), cuts 2 (by decide), cuts 30 (by decide)]

theorem proof_idempotent (w : Words) (pf : LiteralProtocol.Proof) :
    RawCutTranscriptRun.proof w (RawCutTranscriptRun.proof w pf) = RawCutTranscriptRun.proof w pf := by
  funext i
  cases h : pf i <;> simp [RawCutTranscriptRun.proof, enrichMessage, h]

theorem word_alignment40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (c : AspisChecksR33 (eval H (exp D P)).2.1.1 (rounds40 D P H (eval H (exp D P)))) :
    RawCutTranscriptRun.proof (RawCutWordsFromRunExecutableBin.wordsFromRun (eval H (exp D P)))
      (eval H (exp D P)).2.1.2 = (eval H (exp D P)).2.1.2 := by
  have format := format_of_checks D (stored P H) H _ _ c
  have hw := RawCutWordsFromRunExecutableBin.wordsFromRun_eq_buildWords D (eval H (exp D P))
    (fun i hi => format.1 i (by omega))
  rw [hw, words_recorded, FinalDecoding.exp_output]
  exact proof_idempotent _ _

#print axioms words_recorded
#print axioms word_alignment40
end AspisR33.CleanFacts
end
