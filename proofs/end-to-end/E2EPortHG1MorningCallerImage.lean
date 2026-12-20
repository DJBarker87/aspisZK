import E2EClose

/-! Replay the extractor on the same observed log from the returned
caller preflight tuple, without using the selected image as program input. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.CallerImage

open Aeneas Aeneas.Std AspisX1 AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2 AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.CausalFirstHitUnionBound
open AspisRefine AspisRefine.Stage2 AspisRefine.Join
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW5 AspisBlitzRustEmb
open AspisE2E.Close AspisE2E.NativeJoin
open RawCutWordsFromView

/-- The model carrier built from the actual abstracted public statement and
summed proof bytes. Row 33 and annotation choices are irrelevant to extraction. -/
def imageFromInputs (pub : Join.Public) (proof : Slice U8) : Result (Option Input) := do
  let abstracted ← Semantic.absPublic pub
  .ok (abstracted.bind fun statement =>
    let stored := codecModelBytes proof
    (AspisOneTx.parseSummed stored).map fun parsed =>
      { statement, stored, proof := Messages.baseMsgs stored parsed })

private theorem imageFromInputs_of_image {pub : Join.Public} {proof : Slice U8} {input : Input}
    (hasImage : InputImage pub proof input) :
    ∃ canonical, imageFromInputs pub proof = .ok (some canonical) ∧
      canonical.statement = input.statement ∧ canonical.stored = input.stored ∧
      ∀ j, j ≠ 33 → LiteralTranscript.erase (canonical.proof j) = LiteralTranscript.erase (input.proof j) := by
  obtain ⟨statement, parsed, abstracted, parsedEq, stored, publicEq, erased⟩ := hasImage
  refine ⟨⟨statement, Messages.baseMsgs (codecModelBytes proof) parsed, codecModelBytes proof⟩,
    ?_, publicEq.symm, stored.symm, fun j off => (erased j off).symm⟩
  simp only [imageFromInputs, abstracted, bind_ok, Option.bind_some, parsedEq, Option.map_some]

private theorem erased_prefix_before_33 (H : LiteralRun.Address → State)
    (pub : LiteralTranscript.Public) (a b : LiteralByteProtocol.Proof)
    (same : ∀ j, j ≠ 33 → LiteralTranscript.erase (a j) = LiteralTranscript.erase (b j))
    (n : Nat) (early : n ≤ 33) :
    LiteralRun.erasedTranscript H pub a n = LiteralRun.erasedTranscript H pub b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have prior := ih (by omega)
      have row := same n (by omega)
      simp only [LiteralRun.erasedTranscript, prior, row]

private theorem frame_off33 (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (a b : LiteralByteProtocol.Proof)
    (same : ∀ j, j ≠ 33 → LiteralTranscript.erase (a j) = LiteralTranscript.erase (b j))
    (i : Nat) (early : i < 33) :
    frame D H pub a i = frame D H pub b i := by
  unfold frame FS2.Protocol.chain
  change (firstCell (LiteralByteSampler.samp i ((LiteralByteProtocol.protocol D).transcript H pub a i)
    (a i))).getD [] = (firstCell (LiteralByteSampler.samp i
      ((LiteralByteProtocol.protocol D).transcript H pub b i) (b i))).getD []
  rw [LiteralByteProtocol.transcript_eq, LiteralByteProtocol.transcript_eq]
  unfold LiteralByteSampler.samp LiteralTranscript.samp
  rw [LiteralRun.erase_transcript, LiteralRun.erase_transcript,
    erased_prefix_before_33 _ _ _ _ same i early.le, same i early.ne]

private theorem words_agree (D : LiteralByteProtocol.Decoder) (a b : Input)
    (log : List (Bytes × State)) (reply : Bool)
    (pub : a.statement = b.statement)
    (same : ∀ j, j ≠ 33 → LiteralTranscript.erase (a.proof j) = LiteralTranscript.erase (b.proof j)) :
    AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (log, (a, reply))) =
      AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (log, (b, reply))) := by
  apply AspisRR.RoundKS79.words_eq_of_cuts
  · intro i row
    have early : i < 33 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at row; omega
    change frame D (OracleProgramReplay.oracleOf log) a.statement a.proof i =
      frame D (OracleProgramReplay.oracleOf log) b.statement b.proof i
    rw [pub]
    exact frame_off33 D _ _ _ _ same i early
  · intro i _
    rfl

/-- Replay the established extractor on the fixed semantic image and exact
recorded model log, through the original three commitment cuts. -/
def extractUsingInputs (D : LiteralByteProtocol.Decoder)
    (r : Submission Bytes State EntryContext Bool) (coins : GSConcreteByteDecoderBank.RawCoins) :
    Result (Option Wspend) := do
  let preflight ← callerInputs r.context
  match preflight with
  | .Err _ => .ok none
  | .Ok (_, pub, proof) =>
      let image ← imageFromInputs pub proof
      .ok (image.bind fun i => AspisRR.RoundKS83.extractWords i.statement
        (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (r.log, (i, r.reply)))) coins)

/-- On an admitted campaign submission the returned preflight tuple
determines the extractor output for each original coin value, despite
the model image's unconstrained annotations and ignored row 33. -/
theorem extractUsingInputs_eq (D : LiteralByteProtocol.Decoder) (d : Input)
    (r : Submission Bytes State EntryContext Bool) (coins : GSConcreteByteDecoderBank.RawCoins)
    (admitted : EntryImage r.context (callerImage d r.context)) :
    extractUsingInputs D r coins = .ok (extractOut D d r coins) := by
  obtain ⟨s, pub, proof, preflight, image⟩ := admitted
  have called : callerInputs r.context = .ok (.Ok (s, pub, proof)) := preflight
  obtain ⟨canonical, built, publicEq, _, erased⟩ := imageFromInputs_of_image image
  have words := words_agree D canonical (callerImage d r.context) r.log r.reply publicEq erased
  unfold extractUsingInputs
  simp only [called, bind_ok, built, Option.bind_some, publicEq, words]
  rfl

/-- A reached accepted Stage2 entry supplies exactly the admission fact
needed for the same extractor result, under the existing chunks row. -/
theorem extractUsingInputs_of_accepted_entry (D : LiteralByteProtocol.Decoder) (d : Input)
    (H : Bytes → State) (r : Submission Bytes State EntryContext Bool)
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (answer : ResultBytes)
    (accepted : entry (finish (dig H)) r.context.program_id r.context.accounts
      r.context.data r.context.current_slot = .ok (.Ok answer)) :
    extractUsingInputs D r coins = .ok (extractOut D d r coins) :=
  extractUsingInputs_eq D d r coins
    (stage2_entry_ok_rustVerdict_true D d contract H r.context answer accepted).2.2

#print axioms extractUsingInputs_eq
#print axioms extractUsingInputs_of_accepted_entry

end AspisE2E.PortH.G1.CallerImage
