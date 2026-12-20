import E2EPortHG1MorningPoolCut
import E2EPortHG1MorningPreDigest

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ReplyCut

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisRefine AspisRefine.Payment
open AspisRefine.Stage2 AspisBlitzRustConvW5
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.ReplyBit

private def bufferedObservation (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (result : RawVerifierResult) : StageReturned Observation := do
  let inner ← result
  match inner with
  | .Ok _ =>
    let result ← AspisX1.r1_pool_adapter.emit_result s
    .ok (match result with | .Ok bytes => .Ok (s, pub, proof, bytes) | .Err e => .Err e)
  | .Err err =>
    let code ← AspisX1.error err
    .ok (.Err code)

private def earlyRawStop (pub : Join.Public) (proof : Slice U8) : Option RawVerifierResult :=
  match earlyVerifierStop proof with
  | some raw => some raw
  | none => preDigestRawStop pub proof

private theorem earlyRawStop_exact (H : Oracle) (pub : Join.Public) (proof : Slice U8)
    (raw : RawVerifierResult) (stopped : earlyRawStop pub proof = some raw) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
      (dig H) pub proof () = raw := by
  unfold earlyRawStop at stopped
  cases original : earlyVerifierStop proof with
  | none => exact preDigestRawStop_exact H pub proof raw (by simpa only [original] using stopped)
  | some prior =>
    have equal : prior = raw := Option.some.inj (by simpa only [original] using stopped)
    exact (earlyVerifierStop_exact H pub proof prior original).trans equal

private theorem observed_buffered (c : EntryContext) (H : Oracle)
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (input : callerInputs c = .ok (.Ok (s, pub, proof)))
    (raw : RawVerifierResult) (stopped : earlyRawStop pub proof = some raw) :
    observed (dig H) c = bufferedObservation s pub proof raw := by
  unfold observed
  rw [entry_afterInputs]
  simp only [input, afterInputs, bind_ok, captureFinish, finish_control,
    earlyRawStop_exact H pub proof raw stopped, bufferedObservation, Aeneas.Std.bind_assoc]
  congr 1
  funext inner
  cases inner with
  | Ok _ =>
    congr 1
    funext code
    cases code <;> rfl
  | Err _ => simp only [Aeneas.Std.bind_assoc, bind_ok]

/-- Stores feedback only after identifying a fixed early raw result.
The diagnostic syscall's exact outer result is part of that feedback. -/
def earlyFeedback (c : EntryContext) : Option (Result Bool) :=
  match (callerInputs c).match with
  | .ok (.Ok (s, pub, proof)) =>
    (earlyRawStop pub proof).map fun raw => resultFeedback (bufferedObservation s pub proof raw)
  | _ => none

theorem earlyFeedback_exact (H : Oracle) (c : EntryContext) (stored : Result Bool)
    (selected : earlyFeedback c = some stored) :
    translatedFeedback H c = stored := by
  unfold earlyFeedback at selected
  rcases AspisE2E.PoolCostF.result_trichotomy (callerInputs c) with
    ⟨inner, input⟩ | ⟨error, failed⟩ | diverged
  · cases inner with
    | Err e =>
      simp only [input, Result.match.ok] at selected
      cases selected
    | Ok triple =>
      obtain ⟨s, pub, proof⟩ := triple
      simp only [input, Result.match.ok] at selected
      obtain ⟨raw, stopped, eq⟩ := Option.map_eq_some_iff.mp selected
      rw [translatedFeedback, observed_buffered c H s pub proof input raw stopped]
      exact eq
  · simp only [failed, Result.match.fail] at selected
    cases selected
  · simp only [diverged, Result.match.div] at selected
    cases selected

theorem earlyFeedback_of_stopped (H : Oracle) (c : EntryContext)
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (input : callerInputs c = .ok (.Ok (s, pub, proof)))
    (raw : RawVerifierResult) (stopped : earlyVerifierStop proof = some raw) :
    earlyFeedback c = some (translatedFeedback H c) := by
  have early : earlyRawStop pub proof = some raw := by
    simp only [earlyRawStop, stopped]
  rw [translatedFeedback, observed_buffered c H s pub proof input raw early]
  simp only [earlyFeedback, input, Result.match.ok, early, Option.map_some]

/-- The passed scratch path can also supply exact local feedback through
the last fixed source operation before the first digest. -/
theorem earlyFeedback_of_preDigest (H : Oracle) (c : EntryContext)
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (input : callerInputs c = .ok (.Ok (s, pub, proof)))
    (raw : RawVerifierResult) (stopped : preDigestRawStop pub proof = some raw) :
    earlyFeedback c = some (translatedFeedback H c) := by
  cases original : earlyVerifierStop proof with
  | none =>
    have early : earlyRawStop pub proof = some raw := by
      simp only [earlyRawStop, original, stopped]
    rw [translatedFeedback, observed_buffered c H s pub proof input raw early]
    simp only [earlyFeedback, input, Result.match.ok, early, Option.map_some]
  | some prior => exact earlyFeedback_of_stopped H c s pub proof input prior original

/-- Resolve a reached request without consulting feedback whenever the
source's early result determines that continuation input. -/
def FeedbackCut.resolveEarly {A : Type} : FeedbackCut A → FeedbackCut A
  | .stop result ctx => .stop result ctx
  | .ask ctx resume =>
    match earlyFeedback ctx with
    | some stored => .stop (resume stored) (some ctx)
    | none => .ask ctx resume

theorem FeedbackCut.resolveEarly_context {A : Type} (cut : FeedbackCut A) :
    cut.resolveEarly.context = cut.context := by
  cases cut with
  | stop => rfl
  | ask c next => cases h : earlyFeedback c <;> simp [FeedbackCut.resolveEarly, FeedbackCut.context, h]

theorem FeedbackCut.resolveEarly_exact {A : Type} (cut : FeedbackCut A) (H : Oracle) :
    cut.resolveEarly.run (translatedFeedback H) = cut.run (translatedFeedback H) := by
  cases cut with
  | stop => rfl
  | ask c next =>
    cases early : earlyFeedback c with
    | none => simp only [FeedbackCut.resolveEarly, early]
    | some stored =>
      simp only [FeedbackCut.resolveEarly, FeedbackCut.run, early, earlyFeedback_exact H c stored early]

def FeedbackCut.runBit {A : Type} (cut : FeedbackCut A) (feedback : EntryContext → Bool) :
    Result A :=
  cut.run (fun c => .ok (feedback c))

/-- No returned-status premise is needed if the actual refined cut has
already stopped. Its stored result may itself be an outer failure or
divergence. -/
theorem FeedbackCut.resolveEarly_stopped_bit {A : Type} (cut : FeedbackCut A)
    (H : Oracle) (feedback : EntryContext → Bool) (outcome : Result A) (ctx : Option EntryContext)
    (stopped : cut.resolveEarly = .stop outcome ctx) :
    cut.resolveEarly.runBit feedback = cut.run (translatedFeedback H) := by
  rw [FeedbackCut.runBit, stopped, ← FeedbackCut.resolveEarly_exact cut H, stopped]
  rfl

theorem FeedbackCut.resolveEarly_known_ask_bit {A : Type} (c : EntryContext)
    (resume : Result Bool → Result A) (stored : Result Bool)
    (known : earlyFeedback c = some stored) (H : Oracle) (feedback : EntryContext → Bool) :
    ((FeedbackCut.ask c resume).resolveEarly).runBit feedback =
      (FeedbackCut.ask c resume).run (translatedFeedback H) :=
  FeedbackCut.resolveEarly_stopped_bit _ H feedback (resume stored) (some c)
    (by simp only [FeedbackCut.resolveEarly, known])

theorem FeedbackCut.resolveEarly_runBit_exact {A : Type} (cut : FeedbackCut A)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8) (H : Oracle)
    (later : ∀ c resume, cut.resolveEarly = .ask c resume →
      ∃ out, observed (dig H) c = .ok out) :
    cut.resolveEarly.runBit (rustVerdict H) = cut.run (translatedFeedback H) := by
  cases chosen : cut.resolveEarly with
  | stop outcome ctx =>
    simpa only [chosen] using FeedbackCut.resolveEarly_stopped_bit cut H (rustVerdict H) outcome ctx chosen
  | ask c resume =>
    obtain ⟨out, status⟩ := later c resume chosen
    rw [← FeedbackCut.resolveEarly_exact cut H, chosen, FeedbackCut.runBit, FeedbackCut.run,
      FeedbackCut.run, translatedFeedback_returned D d ContractAny H c out status]

/-- Same direct snapshot cut, with the additional fixed early stop
resolved locally. -/
def directEarlyCut (dc : DataCells) (lc : LamportCells)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) :
    FeedbackCut Reply :=
  (directCut dc lc ix infos).resolveEarly

theorem directEarlyCut_exact (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) :
    (directEarlyCut dc lc ix infos).run (translatedFeedback H) =
      (oracleSpec dc lc H).vr.invoke_for_return_data_v1 () ix infos ∧
    (directEarlyCut dc lc ix infos).context = (directCut dc lc ix infos).context :=
  ⟨(FeedbackCut.resolveEarly_exact _ H).trans (directCut_exact dc lc H ix infos),
    FeedbackCut.resolveEarly_context _⟩

/-- Preserve every preparation read and resolve only the reached source
feedback cut. This covers both direct and Pool calls. -/
def shaCallEarlyCut {R : Type} (dc : DataCells) (lc : LamportCells) (c : ShaCall R) :
    Program Bytes State (FeedbackCut (FeedbackAnswer c)) :=
  bind (shaCallCut dc lc c) fun cut => .done cut.resolveEarly

theorem shaCallEarlyCut_eval {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (c : ShaCall R) :
    let base := eval H (shaCallCut dc lc c)
    eval H (shaCallEarlyCut dc lc c) = (base.1, base.2.resolveEarly) := by
  simp only [shaCallEarlyCut, eval_bind, eval, List.append_nil]

theorem shaCallEarlyCut_exact {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (c : ShaCall R) :
    let run := eval H (shaCallEarlyCut dc lc c)
    asShaAnswer c (run.2.run (translatedFeedback H)) = c.run dc lc H ∧
    run.1 = c.poolHistory H ∧ run.1.length ≤ 2 * c.isPool.toNat := by
  rw [shaCallEarlyCut_eval]
  simp only [FeedbackCut.resolveEarly_exact]
  exact shaCallCut_exact dc lc H c

theorem shaCallEarlyCut_canonical_prefix {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (c : ShaCall R) :
    let prep := (eval H (shaCallEarlyCut dc lc c)).1
    (eval H (c.canonicalProgram dc lc)).1.take prep.length = prep := by
  rw [shaCallEarlyCut_eval]
  exact shaCallCut_canonical_prefix dc lc H c

theorem shaCallEarlyCut_frame_contexts {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (c : ShaCall R) (padding : EntryContext) (own syscalls : ShaHistory) :
    let cut := (eval H (shaCallEarlyCut dc lc c)).2
    let frame : ShaFrame R := ⟨c, asShaAnswer c (cut.run (translatedFeedback H)), own, syscalls⟩
    frame.returnedRecords.map (recordContext dc lc padding) = cut.returnedContexts (translatedFeedback H) := by
  rw [shaCallEarlyCut_eval]
  simp only [FeedbackCut.resolveEarly_exact, FeedbackCut.returnedContexts, FeedbackCut.resolveEarly_context]
  exact shaCallCut_frame_contexts dc lc H c padding own syscalls

#print axioms earlyFeedback_exact
#print axioms earlyFeedback_of_preDigest
#print axioms FeedbackCut.resolveEarly_stopped_bit
#print axioms FeedbackCut.resolveEarly_runBit_exact
#print axioms shaCallEarlyCut_exact
#print axioms shaCallEarlyCut_canonical_prefix
#print axioms shaCallEarlyCut_frame_contexts
end AspisE2E.PortH.G1.ReplyCut
