import E2EPortHG1MorningReplyBit
import E2EPortHNightReplayReduction

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ReplyCut

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisRefine AspisRefine.Payment
open AspisRefine.Stage2 AspisBlitzRustConvW5
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisE2E.PortH.Night AspisE2E.PortH.Night.Sha
open AspisE2E.PortH.G1.ReplyBit
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortStoredExperimentC4

/-- A returned preflight rejection retains its observed context even
when the reply uses no verifier feedback. -/
inductive FeedbackCut (A : Type) where
  | stop (outcome : Result A) (entry : Option EntryContext)
  | ask (entry : EntryContext) (resume : Result Bool → Result A)

def FeedbackCut.run {A : Type} (cut : FeedbackCut A) (feedback : EntryContext → Result Bool) :
    Result A :=
  match cut with
  | .stop outcome _ => outcome
  | .ask entry resume => resume (feedback entry)

def FeedbackCut.context {A : Type} : FeedbackCut A → Option EntryContext
  | .stop _ context => context
  | .ask context _ => some context

def FeedbackCut.after {A B : Type} (cut : FeedbackCut A) (next : A → Result B) :
    FeedbackCut B :=
  match cut with
  | .stop outcome entry => .stop (Aeneas.Std.bind outcome next) entry
  | .ask entry resume => .ask entry (fun answer => Aeneas.Std.bind (resume answer) next)

theorem FeedbackCut.run_after {A B : Type} (cut : FeedbackCut A) (next : A → Result B)
    (feedback : EntryContext → Result Bool) :
    (cut.after next).run feedback = Aeneas.Std.bind (cut.run feedback) next := by
  cases cut <;> rfl

theorem FeedbackCut.context_after {A B : Type} (cut : FeedbackCut A) (next : A → Result B) :
    (cut.after next).context = cut.context := by
  cases cut <;> rfl

def translatedFeedback (H : Oracle) (c : EntryContext) : Result Bool :=
  resultFeedback (observed (dig H) c)

theorem translatedFeedback_returned
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (c : EntryContext)
    (out : core.result.Result Observation AspisX1.solana_program_error.ProgramError)
    (run : observed (dig H) c = .ok out) :
    translatedFeedback H c = .ok (rustVerdict H c) := by
  have eq := stage2Reads_bit D d ContractAny H c
  rw [(stage2Reads_spec H c).1, run] at eq
  rw [← eq]
  cases out <;> simp only [translatedFeedback, run, resultFeedback, bind_ok, stage2Bit, Result.match.ok]

def replyContinuation (c : EntryContext) (status : Result Bool) : Result Reply :=
  observedReply c.program_id (Aeneas.Std.bind status (observationFromBit c))

theorem replyContinuation_exact (H : Oracle) (c : EntryContext) :
    replyContinuation c (translatedFeedback H c) = observedReply c.program_id (observed (dig H) c) :=
  congrArg (observedReply c.program_id) (observation_from_resultFeedback c H)

def entryCut (c : EntryContext) : FeedbackCut Reply :=
  match (callerInputs c).match with
  | .ok (.Ok _) => .ask c (replyContinuation c)
  | .ok (.Err err) => .stop (observedReply c.program_id (.ok (.Err err))) (some c)
  | .vis (.fail err) _ => .stop (.fail err) (some c)
  | .div => .stop .div (some c)

theorem entryCut_context (c : EntryContext) : (entryCut c).context = some c := by
  unfold entryCut
  rcases AspisE2E.PoolCostF.result_trichotomy (callerInputs c) with
    ⟨out, returned⟩ | ⟨err, failed⟩ | diverged
  · cases out <;> simp only [returned, Result.match.ok, FeedbackCut.context]
  · simp only [failed, Result.match.fail, FeedbackCut.context]
  · simp only [diverged, Result.match.div, FeedbackCut.context]

theorem entryCut_exact (H : Oracle) (c : EntryContext) :
    (entryCut c).run (translatedFeedback H) = observedReply c.program_id (observed (dig H) c) := by
  unfold entryCut
  rcases AspisE2E.PoolCostF.result_trichotomy (callerInputs c) with
    ⟨out, returned⟩ | ⟨err, failed⟩ | diverged
  · cases out with
    | Ok input =>
      simpa only [returned, Result.match.ok, FeedbackCut.run] using replyContinuation_exact H c
    | Err err =>
      simp only [observed, entry_afterInputs, returned, afterInputs, bind_ok, Result.match.ok, FeedbackCut.run]
  · simp only [observed, entry_afterInputs, failed, afterInputs, bind_fail, Result.match.fail, FeedbackCut.run,
      observedReply, mapStage]
  · simp only [observed, entry_afterInputs, diverged, afterInputs, bind_div, Result.match.div, FeedbackCut.run,
      observedReply, mapStage]

def directCut (dc : DataCells) (lc : LamportCells)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) :
    FeedbackCut Reply :=
  match (paymentOwnedEntry (paymentCpiEntry dc lc infos)).match with
  | .ok (owned, clock) => entryCut ⟨ix.program_id, owned, ix.data.slice, clock⟩
  | .vis (.fail err) _ => .stop (.fail err) none
  | .div => .stop .div none

theorem directCut_context (dc : DataCells) (lc : LamportCells)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (owned : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount)
    (clock : core.result.Result U64 AspisX1.solana_program_error.ProgramError)
    (snapshot : paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock)) :
    (directCut dc lc ix infos).context = some ⟨ix.program_id, owned, ix.data.slice, clock⟩ := by
  rw [directCut, snapshot, Result.match.ok, entryCut_context]

theorem directCut_exact (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) :
    (directCut dc lc ix infos).run (translatedFeedback H) =
      (oracleSpec dc lc H).vr.invoke_for_return_data_v1 () ix infos := by
  rw [verifier_reply_observed]
  unfold directCut
  rcases AspisE2E.PoolCostF.result_trichotomy (paymentOwnedEntry (paymentCpiEntry dc lc infos)) with
    ⟨⟨owned, clock⟩, snapshot⟩ | ⟨err, snapshot⟩ | snapshot
  · rw [snapshot, Result.match.ok, bind_ok]
    exact
      entryCut_exact H ⟨ix.program_id, owned, ix.data.slice, clock⟩
  · simp only [snapshot, bind_fail, Result.match.fail, FeedbackCut.run]
  · simp only [snapshot, bind_div, Result.match.div, FeedbackCut.run]

theorem directCut_returned_context (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (ret : core.result.Result InvocationReturnData solana_program_error.ProgramError)
    (padding : EntryContext) (run : (directCut dc lc ix infos).run (translatedFeedback H) = .ok (ret, ())) :
    (directCut dc lc ix infos).context =
      some (recordContext dc lc padding (.invoke_for_return_data () () ix infos ret)) := by
  rw [directCut_exact, verifier_reply_observed] at run
  obtain ⟨⟨owned, clock⟩, snapshot, _⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  rw [directCut_context dc lc ix infos owned clock snapshot, recordContext, snapshot, Result.match.ok]

def fromVerifierCut {A : Type} (dc : DataCells) (lc : LamportCells) :
    VerifierCut A → FeedbackCut A
  | .stop r => .stop r none
  | .call ix infos next => (directCut dc lc ix infos).after next

theorem fromVerifierCut_exact {A : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (cut : VerifierCut A) :
    (fromVerifierCut dc lc cut).run (translatedFeedback H) = cut.run (oracleSpec dc lc H).vr := by
  cases cut with
  | stop => rfl
  | call ix infos next =>
    rw [fromVerifierCut, FeedbackCut.run_after, directCut_exact]
    rfl

#print axioms translatedFeedback_returned
#print axioms directCut_exact
#print axioms directCut_context
#print axioms directCut_returned_context
#print axioms fromVerifierCut_exact
end AspisE2E.PortH.G1.ReplyCut
