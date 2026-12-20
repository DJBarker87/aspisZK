import E2EPortHG1MorningReplyCut

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ReplyCut

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisRefine AspisRefine.Payment
open AspisRefine.Stage2 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisE2E.PortH.Night.Sha

private def selectedCut {R : Type} (c : TerminalCall R) (dc : DataCells) (lc : LamportCells)
    (inputs : pair_forest.TerminalInputsV1) (prepared : TerminalPrepared R) :
    VerifierCut (TerminalVerified R) :=
  Classical.choose (verifyPrepared_canonical_cut dc lc c.pool c.accounts inputs c.slot c.host prepared)

private def afterPreparation {R : Type} (c : TerminalCall R) (dc : DataCells) (lc : LamportCells)
    (inputs : pair_forest.TerminalInputsV1) (prepared : Result (TerminalPrepared R)) :
    FeedbackCut (TerminalAnswer R) :=
  match prepared.match with
  | .ok ready =>
    (fromVerifierCut dc lc (selectedCut c dc lc inputs ready)).after
      (finishPreparedTerminal c.inst c.accounts inputs ready)
  | .vis (.fail err) _ => .stop (.fail err) none
  | .div => .stop .div none

def loadedPoolCut {R : Type} (c : TerminalCall R) (dc : DataCells) (lc : LamportCells)
    (inputs : pair_forest.TerminalInputsV1) :
    Program Bytes State (FeedbackCut (TerminalAnswer R)) :=
  bind (oracleProgram (prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial))
    (fun prepared => .done (afterPreparation c dc lc inputs prepared))

theorem loadedPoolCut_reads {R : Type} (c : TerminalCall R) (dc : DataCells) (lc : LamportCells)
    (inputs : pair_forest.TerminalInputsV1) (H : Oracle) :
    (eval H (loadedPoolCut c dc lc inputs)).1 = c.preparation H inputs ∧
    (eval H (loadedPoolCut c dc lc inputs)).1.length ≤ 2 := by
  have exactReads : (eval H (loadedPoolCut c dc lc inputs)).1 = c.preparation H inputs := by
    simp only [loadedPoolCut, eval_bind, eval, List.append_nil, TerminalCall.preparation, oracleProgram_eval]
    rfl
  refine ⟨exactReads, ?_⟩
  rw [exactReads, TerminalCall.preparation, List.length_map]
  exact prepareTrace32Reads_count _ _ _ _ _ _ _ _

theorem loadedPoolCut_exact {R : Type} (c : TerminalCall R) (dc : DataCells) (lc : LamportCells)
    (inputs : pair_forest.TerminalInputsV1) (H : Oracle)
    (loaded : pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs)) :
    (eval H (loadedPoolCut c dc lc inputs)).2.run (translatedFeedback H) = c.run dc lc H := by
  dsimp only [loadedPoolCut]
  rw [eval_bind]
  simp only [eval, oracleProgram_eval]
  rw [TerminalCall.run, terminalWithDigest_loaded_compose dc lc H c.inst c.pool c.accounts c.data inputs
    c.slot c.rent c.runtime c.host c.initial loaded]
  let reached :=  outcome (sharedDigest H) (prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial)
  change (afterPreparation c dc lc inputs reached).run (translatedFeedback H) =
    (Aeneas.Std.bind reached fun ready =>
      Aeneas.Std.bind (verifyPrepared dc lc c.pool c.accounts inputs c.slot c.host ready H)
        (finishPreparedTerminal c.inst c.accounts inputs ready))
  rcases AspisE2E.PoolCostF.result_trichotomy reached with ⟨ready, returned⟩ | ⟨err, failed⟩ | diverged
  · simp only [returned, afterPreparation, Result.match.ok, FeedbackCut.run_after, bind_ok,
      fromVerifierCut_exact, selectedCut,
      (Classical.choose_spec (verifyPrepared_canonical_cut dc lc c.pool c.accounts inputs c.slot c.host ready)).1 H]
  · simp only [failed, afterPreparation, Result.match.fail, FeedbackCut.run, bind_fail]
  · simp only [diverged, afterPreparation, Result.match.div, FeedbackCut.run, bind_div]

theorem loadedPoolCut_returned_contexts {R : Type} (c : TerminalCall R) (dc : DataCells) (lc : LamportCells)
    (inputs : pair_forest.TerminalInputsV1) (H : Oracle) (padding : EntryContext)
    (loaded : pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs))
    (answer : TerminalAnswer R)
    (returned : (eval H (loadedPoolCut c dc lc inputs)).2.run (translatedFeedback H) = .ok answer) :
    (verifierRecords (answer.2.drop c.initial.length)).map (recordContext dc lc padding) =
      (eval H (loadedPoolCut c dc lc inputs)).2.context.toList := by
  obtain ⟨result, out⟩ := answer
  have source := (loadedPoolCut_exact c dc lc inputs H loaded).symm.trans returned
  obtain ⟨ready, ⟨checked, checkedLog⟩, prepared, verified, pre, post⟩ :=
    terminalWithDigest_loaded_returns dc lc H c.inst c.pool c.accounts c.data inputs c.slot c.rent
      c.runtime c.host c.initial out result loaded source
  have contextEq :
      (eval H (loadedPoolCut c dc lc inputs)).2.context =
        (fromVerifierCut dc lc (selectedCut c dc lc inputs ready)).context := by
    simp only [loadedPoolCut, eval_bind, eval, oracleProgram_eval]
    change (afterPreparation c dc lc inputs
      (outcome (sharedDigest H) (prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent
        c.runtime c.initial))).context = _
    rw [prepared, afterPreparation, Result.match.ok, FeedbackCut.context_after]
  rw [contextEq]
  cases cut : selectedCut c dc lc inputs ready with
  | stop outcome =>
    have same :=
      (Classical.choose_spec (verifyPrepared_canonical_cut dc lc c.pool c.accounts inputs c.slot c.host ready)).2.2
        outcome H checked checkedLog cut verified
    rw [same] at post
    obtain ⟨suffix, rfl, noRecords⟩ := pre.trans post
    simp only [List.drop_left, noRecords, List.map_nil, fromVerifierCut, FeedbackCut.context]
    rfl
  | call ix infos resume =>
    obtain ⟨ret, owned, clock, same, _, snapshot, _⟩ :=
      (Classical.choose_spec (verifyPrepared_canonical_cut dc lc c.pool c.accounts inputs c.slot c.host ready)).2.1
        ix infos resume H checked checkedLog cut verified
    rw [same] at post
    obtain ⟨front, preEq, noFront⟩ := pre
    obtain ⟨back, postEq, noBack⟩ := post
    let record : VerifierRecord Unit := .invoke_for_return_data () () ix infos ret
    have history : verifierRecords (front ++ [.verifier record] ++ back) = [record] := by
      unfold verifierRecords at noFront noBack ⊢
      rw [List.filterMap_append, List.filterMap_append, noFront, noBack]
      rfl
    have tailLog : out.drop c.initial.length = front ++ [.verifier record] ++ back := by
      rw [postEq, preEq]
      simp only [record, List.append_assoc, List.drop_left]
    rw [tailLog, history, List.map_cons, List.map_nil, fromVerifierCut, FeedbackCut.context_after,
      directCut_context dc lc ix infos owned clock snapshot, Option.toList_some]
    simp only [record, recordContext, snapshot, Result.match.ok]

/-- Loading, preparation, and the verifier's own preflight can each
stop before any typed feedback request. -/
def terminalCut {R : Type} (c : TerminalCall R) (dc : DataCells) (lc : LamportCells) :
    Program Bytes State (FeedbackCut (TerminalAnswer R)) :=
  match (pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data).match with
  | .ok (.Ok inputs) => loadedPoolCut c dc lc inputs
  | .ok (.Err err) => .done (.stop (.ok ((.Err err, c.runtime, c.host), c.initial)) none)
  | .vis (.fail err) _ => .done (.stop (.fail err) none)
  | .div => .done (.stop .div none)

theorem terminalCut_exact {R : Type} (c : TerminalCall R) (dc : DataCells) (lc : LamportCells)
    (H : Oracle) :
    let run := eval H (terminalCut c dc lc)
    run.2.run (translatedFeedback H) = c.run dc lc H ∧
    run.1 = c.poolHistory H ∧ run.1.length ≤ 2 := by
  dsimp only [terminalCut]
  rcases AspisE2E.PoolCostF.result_trichotomy
      (pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data) with
    ⟨out, loaded⟩ | ⟨err, failed⟩ | diverged
  · cases out with
    | Ok inputs =>
      rw [loaded, Result.match.ok, TerminalCall.poolHistory, loaded, Result.match.ok]
      exact ⟨loadedPoolCut_exact c dc lc inputs H loaded, loadedPoolCut_reads c dc lc inputs H⟩
    | Err err =>
      simp only [loaded, Result.match.ok, eval, FeedbackCut.run, TerminalCall.run,
        TerminalCall.poolHistory, terminalWithDigest, bind_ok]
      exact ⟨trivial, trivial, Nat.zero_le _⟩
  · simp only [failed, Result.match.fail, eval, FeedbackCut.run, TerminalCall.run,
      TerminalCall.poolHistory, terminalWithDigest, bind_fail]
    exact ⟨trivial, trivial, Nat.zero_le _⟩
  · simp only [diverged, Result.match.div, eval, FeedbackCut.run, TerminalCall.run,
      TerminalCall.poolHistory, terminalWithDigest, bind_div]
    exact ⟨trivial, trivial, Nat.zero_le _⟩

theorem terminalCut_returned_contexts {R : Type} (c : TerminalCall R) (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (padding : EntryContext) (answer : TerminalAnswer R)
    (returned : (eval H (terminalCut c dc lc)).2.run (translatedFeedback H) = .ok answer) :
    (verifierRecords (answer.2.drop c.initial.length)).map (recordContext dc lc padding) =
      (eval H (terminalCut c dc lc)).2.context.toList := by
  unfold terminalCut at returned ⊢
  rcases AspisE2E.PoolCostF.result_trichotomy
      (pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data) with
    ⟨out, loaded⟩ | ⟨err, failed⟩ | diverged
  · cases out with
    | Ok inputs =>
      simp only [loaded, Result.match.ok] at returned ⊢
      exact loadedPoolCut_returned_contexts c dc lc inputs H padding loaded answer returned
    | Err err =>
      simp only [loaded, Result.match.ok, eval, FeedbackCut.run] at returned
      have same := Result.ok_injective returned
      subst answer
      simp only [loaded, Result.match.ok, eval, FeedbackCut.context, List.drop_length]
      rfl
  · simp only [failed, Result.match.fail, eval, FeedbackCut.run] at returned
    exact (AspisE2E.PortH.Night.QueryForm.fail_ne_ok _ _ returned).elim
  · simp only [diverged, Result.match.div, eval, FeedbackCut.run] at returned
    exact (AspisE2E.PortH.Night.QueryForm.div_ne_ok _ returned).elim

abbrev FeedbackAnswer {R : Type} : ShaCall R → Type
  | .terminal _ => TerminalAnswer R
  | .direct _ _ => Reply

def asShaAnswer {R : Type} : (c : ShaCall R) → Result (FeedbackAnswer c) → c.Answer
  | .terminal _, answer => answer
  | .direct _ _, answer => answer

def shaCallCut {R : Type} (dc : DataCells) (lc : LamportCells) :
    (c : ShaCall R) → Program Bytes State (FeedbackCut (FeedbackAnswer c))
  | .terminal c => terminalCut c dc lc
  | .direct ix infos => .done (directCut dc lc ix infos)

theorem shaCallCut_exact {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (c : ShaCall R) :
    let run := eval H (shaCallCut dc lc c)
    asShaAnswer c (run.2.run (translatedFeedback H)) = c.run dc lc H ∧
    run.1 = c.poolHistory H ∧ run.1.length ≤ 2 * c.isPool.toNat := by
  cases c with
  | terminal c =>
    change (eval H (terminalCut c dc lc)).2.run (translatedFeedback H) = c.run dc lc H ∧
      (eval H (terminalCut c dc lc)).1 = c.poolHistory H ∧
      (eval H (terminalCut c dc lc)).1.length ≤ 2
    exact terminalCut_exact c dc lc H
  | direct ix infos =>
    exact ⟨directCut_exact dc lc H ix infos, rfl, Nat.zero_le _⟩

/-- The new program issues exactly the preparation prefix from the
canonical SHA interpretation. The feedback continuation is outside
that SHA preparation program. -/
theorem shaCallCut_canonical_prefix {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (c : ShaCall R) :
    let prep := (eval H (shaCallCut dc lc c)).1
    ((eval H (c.canonicalProgram dc lc)).1.take prep.length) = prep := by
  dsimp only
  rw [(shaCallCut_exact dc lc H c).2.1]
  obtain ⟨suffix, exactReads, _, _⟩ := (ShaCall.canonicalProgram_spec dc lc H c).2
  rw [exactReads]
  exact List.take_left

def FeedbackCut.returnedContexts {A : Type} (cut : FeedbackCut A)
    (feedback : EntryContext → Result Bool) : List EntryContext :=
  match (cut.run feedback).match with
  | .ok _ => cut.context.toList
  | _ => []

theorem shaCallCut_frame_contexts {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (c : ShaCall R) (padding : EntryContext) (own syscalls : ShaHistory) :
    let cut := (eval H (shaCallCut dc lc c)).2
    let frame : ShaFrame R := ⟨c, asShaAnswer c (cut.run (translatedFeedback H)), own, syscalls⟩
    frame.returnedRecords.map (recordContext dc lc padding) = cut.returnedContexts (translatedFeedback H) := by
  cases c with
  | terminal c =>
    let cut := (eval H (terminalCut c dc lc)).2
    let result := cut.run (translatedFeedback H)
    change ((match result.match with
      | .ok (_, log) => verifierRecords (log.drop c.initial.length)
      | _ => []).map (recordContext dc lc padding)) = cut.returnedContexts (translatedFeedback H)
    rw [FeedbackCut.returnedContexts, show cut.run (translatedFeedback H) = result from rfl]
    rcases AspisE2E.PoolCostF.result_trichotomy result with ⟨⟨answer, log⟩, returned⟩ | ⟨err, failed⟩ | diverged
    · rw [returned, Result.match.ok]
      exact terminalCut_returned_contexts c dc lc H padding (answer, log) returned
    · rw [failed, Result.match.fail]
      rfl
    · rw [diverged, Result.match.div]
      rfl
  | direct ix infos =>
    let cut := directCut dc lc ix infos
    let result := cut.run (translatedFeedback H)
    change ((match result.match with
      | .ok (ret, ()) => [VerifierRecord.invoke_for_return_data () () ix infos ret]
      | _ => []).map (recordContext dc lc padding)) = cut.returnedContexts (translatedFeedback H)
    rw [FeedbackCut.returnedContexts, show cut.run (translatedFeedback H) = result from rfl]
    rcases AspisE2E.PoolCostF.result_trichotomy result with ⟨⟨ret, ⟨⟩⟩, returned⟩ | ⟨err, failed⟩ | diverged
    · have linked := directCut_returned_context dc lc H ix infos ret padding returned
      simp only [returned, Result.match.ok, cut, linked, Option.toList_some, List.map_cons, List.map_nil]
    · rw [failed, Result.match.fail]
      rfl
    · rw [diverged, Result.match.div]
      rfl

#print axioms terminalCut_exact
#print axioms terminalCut_returned_contexts
#print axioms shaCallCut_exact
#print axioms shaCallCut_canonical_prefix
#print axioms shaCallCut_frame_contexts
end AspisE2E.PortH.G1.ReplyCut
