import E2EPortHG1MorningEarlyCut
import OracleProgramReplay

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ReplyCut

open Aeneas Aeneas.Std AspisRefine AspisRefine.Stage2 AspisRefine.Payment
open AspisBlitzRustConvW5 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.ReplyBit

/-- Two returned verdicts, divergence, and seven Aeneas failures. -/
abbrev FeedbackSymbol := Fin 10

def encodeFeedback (outcome : Result Bool) : FeedbackSymbol :=
  match outcome.match with
  | .ok false => 0
  | .ok true => 1
  | .div => 2
  | .vis (.fail .assertionFailure) _ => 3
  | .vis (.fail .integerOverflow) _ => 4
  | .vis (.fail .divisionByZero) _ => 5
  | .vis (.fail .arrayOutOfBounds) _ => 6
  | .vis (.fail .maximumSizeExceeded) _ => 7
  | .vis (.fail .panic) _ => 8
  | .vis (.fail .undef) _ => 9

def decodeFeedback : FeedbackSymbol → Result Bool :=
  ![.ok false, .ok true, .div, .fail .assertionFailure, .fail .integerOverflow,
    .fail .divisionByZero, .fail .arrayOutOfBounds, .fail .maximumSizeExceeded,
    .fail .panic, .fail .undef]

theorem decode_encodeFeedback (outcome : Result Bool) :
    decodeFeedback (encodeFeedback outcome) = outcome := by
  rcases AspisE2E.PoolCostF.result_trichotomy outcome with ⟨b, rfl⟩ | ⟨e, rfl⟩ | rfl
  · cases b <;> rfl
  · cases e <;> rfl
  · rfl

theorem encode_decodeFeedback (symbol : FeedbackSymbol) :
    encodeFeedback (decodeFeedback symbol) = symbol := by
  fin_cases symbol <;> rfl

def FeedbackCut.runSymbol {A : Type} (cut : FeedbackCut A)
    (reply : EntryContext → FeedbackSymbol) : Result A :=
  cut.run (fun ctx => decodeFeedback (reply ctx))

/-- The finite symbol is lossless at the actual observed source reply. -/
theorem FeedbackCut.runSymbol_exact {A : Type} (cut : FeedbackCut A) (H : Oracle) :
    cut.resolveEarly.runSymbol (fun c => encodeFeedback (translatedFeedback H c)) =
      cut.run (translatedFeedback H) := by
  simp only [FeedbackCut.runSymbol, decode_encodeFeedback, FeedbackCut.resolveEarly_exact]

/-- Compute the full feedback symbol with the existing translated
Stage 2 query program, retaining the same private history. -/
def sourceFeedbackProgram (c : EntryContext) : Program Bytes State FeedbackSymbol :=
  bind (stage2Reads c) fun outcome => .done (encodeFeedback (resultFeedback outcome))

theorem sourceFeedbackProgram_exact (H : Oracle) (c : EntryContext) :
    eval H (sourceFeedbackProgram c) =
      ((eval H (stage2Reads c)).1, encodeFeedback (translatedFeedback H c)) ∧
    (eval H (sourceFeedbackProgram c)).1.length ≤ 1585 := by
  have source := stage2Reads_spec H c
  simp only [sourceFeedbackProgram, eval_bind, eval, List.append_nil, translatedFeedback,
    source.1, source.2, and_self]

theorem encoded_verdict (r : Stage2Outcome) :
    decide (encodeFeedback (resultFeedback r) = 1) = stage2Bit r := by
  rcases AspisE2E.PoolCostF.result_trichotomy r with ⟨out, rfl⟩ | ⟨err, rfl⟩ | rfl
  · cases out <;> simp only [resultFeedback, bind_ok, stage2Bit, encodeFeedback, Result.match.ok] <;> decide
  · cases err <;> simp only [resultFeedback, bind_fail, stage2Bit, encodeFeedback, Result.match.fail] <;> decide
  · simp only [resultFeedback, bind_div, stage2Bit, encodeFeedback, Result.match.div]
    decide

theorem sourceFeedbackProgram_verdict (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (c : EntryContext) :
    decide ((eval H (sourceFeedbackProgram c)).2 = 1) = rustVerdict H c := by
  rw [(sourceFeedbackProgram_exact H c).1]
  change decide (encodeFeedback (resultFeedback (observed (dig H) c)) = 1) = _
  rw [encoded_verdict, ← (stage2Reads_spec H c).1, stage2Reads_bit D d ContractAny H c]

/-- Resolve fixed source feedback locally and use the exact translated
Stage 2 execution only for a remaining request. The bound is for this
source computation, independent of whether a campaign may charge it. -/
def FeedbackCut.resolveBySource {A : Type} (cut : FeedbackCut A) : Program Bytes State (Result A) :=
  match cut.resolveEarly with
  | .stop outcome _ => .done outcome
  | .ask c next => bind (sourceFeedbackProgram c) fun symbol => .done (next (decodeFeedback symbol))

theorem FeedbackCut.resolveBySource_exact {A : Type} (cut : FeedbackCut A) (H : Oracle) :
    (eval H cut.resolveBySource).2 = cut.run (translatedFeedback H) ∧
    (eval H cut.resolveBySource).1.length ≤ 1585 := by
  unfold FeedbackCut.resolveBySource
  rw [← FeedbackCut.resolveEarly_exact cut H]
  cases cut.resolveEarly with
  | stop outcome ctx => simp only [eval, FeedbackCut.run, List.length_nil, Nat.zero_le, and_self]
  | ask c next =>
    obtain ⟨source, bound⟩ := sourceFeedbackProgram_exact H c
    simp only [eval_bind, eval, source, List.append_nil, decode_encodeFeedback, FeedbackCut.run]
    exact ⟨True.intro, by simpa only [source] using bound⟩

/-- Run the actual pooled or direct source call with exact feedback.
Only unresolved asks require a translated verifier replay. -/
def shaCallBySource {R : Type} (dc : DataCells) (lc : LamportCells) (c : ShaCall R) :
    Program Bytes State c.Answer :=
  bind (shaCallCut dc lc c) fun cut =>
    bind cut.resolveBySource fun answer => .done (asShaAnswer c answer)

theorem shaCallBySource_exact {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (c : ShaCall R) :
    let before := eval H (shaCallCut dc lc c)
    let replay := eval H before.2.resolveBySource
    eval H (shaCallBySource dc lc c) = (before.1 ++ replay.1, c.run dc lc H) ∧
    (eval H (shaCallBySource dc lc c)).1.length ≤ 2 * c.isPool.toNat + 1585 := by
  have before := shaCallCut_exact dc lc H c
  have replay := FeedbackCut.resolveBySource_exact (eval H (shaCallCut dc lc c)).2 H
  simp only [shaCallBySource, eval_bind, eval, List.append_nil, replay.1, before.1,
    List.length_append, true_and]
  exact Nat.add_le_add before.2.2 replay.2

/-- Fixed source outcomes require no private verifier replay. -/
def replayFeedbackProgram (c : EntryContext) : Program Bytes State FeedbackSymbol :=
  match earlyFeedback c with
  | some status => .done (encodeFeedback status)
  | none => sourceFeedbackProgram c

theorem replayFeedbackProgram_exact (H : Oracle) (c : EntryContext) :
    (eval H (replayFeedbackProgram c)).2 = encodeFeedback (translatedFeedback H c) ∧
    (eval H (replayFeedbackProgram c)).1.length ≤ 1585 := by
  unfold replayFeedbackProgram
  cases early : earlyFeedback c with
  | none =>
    have exactRun := sourceFeedbackProgram_exact H c
    exact ⟨congrArg Prod.snd exactRun.1, exactRun.2⟩
  | some status =>
    rw [earlyFeedback_exact H c status early]
    exact ⟨rfl, Nat.zero_le _⟩

/-- A full-symbol strategy can be lowered to the existing Bool shape
by obtaining the symbol causally as its own reads before submitting
for the verdict. The continuation uses that exact symbol. -/
def replayFeedbackNext {S : Type}
    (next : S → Program Bytes State (EntryContext × (FeedbackSymbol → S))) (s : S) :
    Program Bytes State (EntryContext × (Bool → S)) :=
  bind (next s) fun choice =>
    bind (replayFeedbackProgram choice.1) fun symbol => .done (choice.1, fun _ => choice.2 symbol)

theorem replayFeedbackNext_exact {S : Type}
    (next : S → Program Bytes State (EntryContext × (FeedbackSymbol → S)))
    (H : Oracle) (s : S) :
    let selected := eval H (next s)
    let verifier := eval H (replayFeedbackProgram selected.2.1)
    eval H (replayFeedbackNext next s) =
      (selected.1 ++ verifier.1,
        (selected.2.1, fun _ => selected.2.2 (encodeFeedback (translatedFeedback H selected.2.1)))) ∧
    (eval H (replayFeedbackNext next s)).1.length ≤ selected.1.length + 1585 := by
  have verifier := replayFeedbackProgram_exact H (eval H (next s)).2.1
  simp only [replayFeedbackNext, eval_bind, eval, List.append_nil, verifier.1, List.length_append,
    true_and]
  apply Nat.add_le_add_left
  exact verifier.2

/-- The full source symbol is determined by exactly the realized queries,
even when different replies cause subsequent driver choices. -/
theorem sourceFeedback_agrees (H J : Oracle) (c : EntryContext)
    (agree : ∀ address ∈ (eval H (sourceFeedbackProgram c)).1.map Prod.fst,
      J address = H address) :
    translatedFeedback J c = translatedFeedback H c := by
  have reads := OracleProgramReplay.eval_eq_of_agrees H J (sourceFeedbackProgram c) agree
  have same := congrArg Prod.snd reads
  rw [(sourceFeedbackProgram_exact J c).1, (sourceFeedbackProgram_exact H c).1] at same
  simpa only [decode_encodeFeedback] using congrArg decodeFeedback same

/-- Ordered contexts, final state, and the charged own reads of a
strategy with the specified feedback shape. -/
def feedbackRun {S F : Type} (next : S → Program Bytes State (EntryContext × (F → S)))
    (H : Oracle) (reply : EntryContext → F) : Nat → S → List EntryContext × S × Nat
  | 0, s => ([], s, 0)
  | round+1, s =>
    let thisStep := eval H (next s)
    let tail := feedbackRun next H reply round (thisStep.2.2 (reply thisStep.2.1))
    (thisStep.2.1 :: tail.1, tail.2.1, thisStep.1.length + tail.2.2)

/-- A Boolean strategy using local verifier replays follows exactly the
full-symbol strategy's contexts and state on every round. Its own-read
cap includes up to 1,585 extra queries for each replayed round. -/
theorem replayFeedbackRun_exact {S : Type}
    (next : S → Program Bytes State (EntryContext × (FeedbackSymbol → S)))
    (H : Oracle) (reply : EntryContext → Bool) (rounds : Nat) (initial : S) :
    let original := feedbackRun next H (fun c => encodeFeedback (translatedFeedback H c)) rounds initial
    let replayed := feedbackRun (replayFeedbackNext next) H reply rounds initial
    replayed.1 = original.1 ∧ replayed.2.1 = original.2.1 ∧
      replayed.2.2 ≤ original.2.2 + 1585 * rounds := by
  induction rounds generalizing initial with
  | zero => simp only [feedbackRun, Nat.mul_zero, Nat.add_zero, le_refl, and_self]
  | succ round ih =>
    have step := replayFeedbackNext_exact next H initial
    have tail := ih ((eval H (next initial)).2.2
      (encodeFeedback (translatedFeedback H (eval H (next initial)).2.1)))
    simp only [feedbackRun, step.1, List.length_append]
    refine ⟨congrArg (List.cons _) tail.1, tail.2.1, ?_⟩
    have extra := (replayFeedbackProgram_exact H (eval H (next initial)).2.1).2
    have bound := tail.2.2
    omega

/-- Exact obstruction to reconstructing a returned rejection and an
outer failure from the same verdict bit at one entry context. An
actual pair of source worlds with these observations would witness it. -/
theorem no_bit_reconstruction_of_abort_and_reject
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (c : EntryContext) (H J : Oracle) (err : Aeneas.Std.Error)
    (abort : translatedFeedback H c = .fail err)
    (reject : translatedFeedback J c = .ok false) :
    ¬ ∃ reconstruct : Bool → Result Bool,
      ∀ W : Oracle, reconstruct (rustVerdict W c) = translatedFeedback W c := by
  have h := sourceFeedbackProgram_verdict D d ContractAny H c
  have j := sourceFeedbackProgram_verdict D d ContractAny J c
  rw [(sourceFeedbackProgram_exact H c).1, abort] at h
  rw [(sourceFeedbackProgram_exact J c).1, reject] at j
  have hfalse : rustVerdict H c = false := by cases err <;> exact h.symm
  have jfalse : rustVerdict J c = false := j.symm
  rintro ⟨reconstruct, exactReply⟩
  have same := (exactReply H).symm.trans ((congrArg reconstruct (hfalse.trans jfalse.symm)).trans (exactReply J))
  rw [abort, reject] at same
  exact AspisE2E.PortH.Night.QueryForm.fail_ne_ok _ _ same

#print axioms decode_encodeFeedback
#print axioms encode_decodeFeedback
#print axioms FeedbackCut.runSymbol_exact
#print axioms sourceFeedbackProgram_exact
#print axioms sourceFeedbackProgram_verdict
#print axioms FeedbackCut.resolveBySource_exact
#print axioms shaCallBySource_exact
#print axioms replayFeedbackProgram_exact
#print axioms replayFeedbackNext_exact
#print axioms sourceFeedback_agrees
#print axioms replayFeedbackRun_exact
#print axioms no_bit_reconstruction_of_abort_and_reject
end AspisE2E.PortH.G1.ReplyCut
