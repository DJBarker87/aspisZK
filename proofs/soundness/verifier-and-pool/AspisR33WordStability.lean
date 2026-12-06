import AspisR33FinalWords

/-! Causal word stability across the terminal suffix. Model only, deployed
packed `verify_hooked`, two-fold schedule; external-certificate and one-fold
variants excluded. Only data views of effective proofs are used. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.WordStability
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open WordRun
open RawCutWordsFromView (frame frameFromView)

def extended (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (tail : List (Bytes × State)) : RawCutProverCompiler.RunView :=
  ((Run40 D P H).1 ++ tail, (Run40 D P H).2)

theorem frame_extended (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (tail : List (Bytes × State))
    (hc : ∀ q ∈ (Run40 D P H).1 ++ tail, q.2 = H q.1) (i : Nat) (hi : i ≤ 40) :
    frameFromView D (extended D P H tail) i =
      frame D H (Run40 D P H).2.1.1 (Run40 D P H).2.1.2 i := by
  unfold frameFromView
  rw [AspisRec40.Frames.frame_eq, AspisRec40.Frames.frame_eq]
  unfold FS2.Protocol.chain
  apply congrArg (fun x => (firstCell ((AspisRows40.Protocol.protocol D).samp i x
    ((AspisRows40.Protocol.protocol D).msg (Run40 D P H).2.1.2 i))).getD [])
  apply OracleProgramReplay.transcript_eq_of_agrees (AspisRows40.Protocol.protocol D)
    (fun _ _ => true) H _ _ _ _ i hi
  intro a ha
  apply OracleProgramReplay.oracleOf_eq H _ hc
  rw [List.map_append]
  exact List.mem_append_left _ (verifier_read40 D P H a ha)

theorem words_extended (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (tail : List (Bytes × State))
    (hc : ∀ q ∈ (Run40 D P H).1 ++ tail, q.2 = H q.1) :
    BinCompiledRunWordStability.wordsFromRun D (extended D P H tail) =
      BinCompiledRunWordStability.wordsFromRun D (Run40 D P H) := by
  have frames (i : Nat) (hi : i < 33) :
      frameFromView D (extended D P H tail) i = frameFromView D (Run40 D P H) i := by
    rw [frame_extended D P H tail hc i (by omega), frameFromView_eq40 D P H i (by omega)]
  have cuts (i : Nat) (hi : i < 33) :
      BinRawByteCutRecovery.cut (extended D P H tail).1 (frameFromView D (Run40 D P H) i) =
        BinRawByteCutRecovery.cut (Run40 D P H).1 (frameFromView D (Run40 D P H) i) := by
    apply OracleProgramRecording.cut_append_of_read
    rw [frameFromView_eq40 D P H i (by omega)]
    exact frame_read40 D P H i (by omega)
  unfold BinCompiledRunWordStability.wordsFromRun
  rw [frames 0 (by decide), frames 2 (by decide), frames 30 (by decide)]
  unfold BinCanonicalCutWords.wordsFromRawCuts BinCanonicalCutWords.rawC1Map
    BinCanonicalCutWords.rawC2Map BinCanonicalCutWords.rawFoldedMap
  dsimp only
  rw [cuts 0 (by decide), cuts 2 (by decide), cuts 30 (by decide)]

/-- The builder actually used by the causal recording compiler equals the
builder on the pointwise effective row prefix. No format or security premise. -/
theorem original_words (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    BinCompiledRunWordStability.wordsFromRun D
      (OraclePortStoredExperimentC4.view (eval H (HitMass.original D dV_aspisR33 P))) =
      BinCompiledRunWordStability.wordsFromRun D (Run40 D P H) := by
  obtain ⟨tail, ht⟩ := FinalRun.original_split D P H
  let v := OraclePortStoredExperimentC4.view (eval H (HitMass.original D dV_aspisR33 P))
  let e : RawCutProverCompiler.RunView := ((extended D P H tail).1, ((extended D P H tail).2.1, v.2.2))
  have same : SameView33
      (OraclePortStoredExperimentC4.view (eval H (HitMass.original D dV_aspisR33 P)))
      e := by
    refine ⟨ht, ?_, ?_, ?_⟩
    · rw [HitMass.original_eval]; rfl
    · intro j hj
      rw [HitMass.original_eval]
      exact (effectiveProof_off33 D _ H _ _ j hj).symm
    · rfl
  have he := builder_congr D _ _ same
  exact he.trans (words_extended D P H tail (by
    change ∀ q ∈ FinalRun.proverPrefix D P H ++ tail, q.2 = H q.1
    rw [← ht]; exact FS.eval_consistent H _))

/-- W3 discharges the chosen-word premise of the actual-prior W4 theorem.
The words here are exactly those used by the NEW recording compiler. -/
theorem prover_decodes_and_follows40 (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (format : RWireCheckedFormat.Format (eval H P).2.proof)
    (late : FinalLiteral.LateLiteral (eval H P).2.proof)
    (tag : (eval H P).2.statement.tag = 2) (Q : Nat)
    (hQ : firstReads emptyTable (FinalRun.proverPrefix D P H) ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable (FinalRun.proverPrefix D P H))
    (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40) (raw : Bytes)
    (hf : firstCell (chainR33 (pr D) (eval H P).2.stored H (eval H P).2.statement
      (eval H P).2.proof n) = some raw) :
    let i := (eval H P).2
    let W := BinCompiledRunWordStability.wordsFromRun D
      (OraclePortStoredExperimentC4.view (eval H (HitMass.original D dV_aspisR33 P)))
    let T := tableBefore emptyTable (FinalRun.proverPrefix D P H) raw
    ∃ own pend g, AspisRows40.FinalByte.fin n raw T = some (own, pend, g) ∧
      R0C.V3.bfollow g (traceFrom (FinalRun.proverPrefix D P H) raw) own pend T =
        some (CanonicalCutEnrichedTranscript.enrichPrefix W
            (transcriptR33 (pr D) i.stored H i.statement i.proof n),
          CanonicalCutEnrichedTranscript.enrichMessage W (effectiveMessage D i.stored H i.statement i.proof n),
          (eval H (chainR33 (pr D) i.stored H i.statement i.proof n).toProgram).2) := by
  apply FirstReadPrefix.prover_decodes_and_follows40 D P H format.1 late tag Q hQ hout n hlo hhi raw hf
  have erased : FinalShape.LatePayload (eval H P).2.proof := by
    intro j hj hj40
    obtain ⟨b, hb⟩ := late j hj hj40
    exact ⟨b, by rw [hb]; rfl⟩
  have hw := FinalWords.constructed_components40 D P H SelectedTranscriptParams.params.iv Q
    hQ hout format erased n hlo hhi
  dsimp only at hw
  rw [hf, Option.getD_some] at hw
  exact hw.trans (original_words D P H).symm

#print axioms prover_decodes_and_follows40
#print axioms frame_extended
#print axioms words_extended
#print axioms original_words
end AspisR33.WordStability
end
