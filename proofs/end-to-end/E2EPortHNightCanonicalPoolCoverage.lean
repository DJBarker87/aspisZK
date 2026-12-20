import E2EPortHNightCanonicalCoverage

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine AspisRefine.Payment
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

private theorem terminal_no_loaded_log {R : Type} (c : TerminalCall R)
    (dc : DataCells) (lc : LamportCells) (H : Oracle) (answer : TerminalAnswer R)
    (noLoad : ¬ ∃ inputs, pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs))
    (returned : (eval H (c.canonicalProgram dc lc)).2 = .ok answer) :
    answer.2 = c.initial := by
  have run := (c.canonicalProgram_spec dc lc H).1.symm.trans returned
  unfold TerminalCall.run terminalWithDigest at run
  obtain ⟨status, loading, done⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  cases status with
  | Err err => exact (congrArg Prod.snd (Result.ok_injective done)).symm
  | Ok inputs => exact False.elim (noLoad ⟨inputs, loading⟩)

/-- Every returned verifier record of this Pool frame comes from its selected
cut, and a calling cut of a returned frame contributes its exact record at
local index zero. The raw entry is still at the preparation boundary. Its
Stage2 history is the actual verifier suffix charged at this frame. -/
theorem canonicalShaCampaign_pool_returned_at {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n i j : Nat) (state : S) (own : ShaHistory)
    (c : TerminalCall R) (answer : TerminalAnswer R) (issued calls : ShaHistory)
    (atCall : (eval H (canonicalShaCampaign dc lc select step n state own)).2[i]? =
      some ⟨.terminal c, .ok answer, issued, calls⟩)
    (record : VerifierRecord Unit) :
    (ShaFrame.returnedRecords ⟨.terminal c, .ok answer, issued, calls⟩)[j]? = some record ↔
      j = 0 ∧ ∃ (inputs : pair_forest.TerminalInputsV1)
        (loaded : pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs)),
        let prep := prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial
        let cut := Classical.choose (terminal_loaded_canonical_history c dc lc inputs loaded)
        ∃ a ix infos next ret owned clock,
          outcome (sharedDigest H) prep = .ok a ∧
          cut a = .call ix infos next ∧
          record = .invoke_for_return_data () () ix infos ret ∧
          answer.2[a.2.length]? = some (.verifier record) ∧
          paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) ∧
          let stage := eval H (stage2Reads ⟨ix.program_id, owned, ix.data.slice, clock⟩)
          calls.drop (c.poolHistory H).length = stage.1 ∧
          observedReply ix.program_id stage.2 = .ok (ret, ()) := by
  have inFrames := List.mem_of_getElem? atCall
  obtain ⟨value, reads⟩ := (canonicalShaCampaign_trace dc lc select step H n state own).2.2 _ inFrames
  change Result.ok answer = c.run dc lc H at value
  change calls = (eval H (c.canonicalProgram dc lc)).1 at reads
  have returned := (c.canonicalProgram_spec dc lc H).1.trans value.symm
  change (verifierRecords (answer.2.drop c.initial.length))[j]? = some record ↔ _
  constructor
  · intro found
    have hasLoad : ∃ inputs, pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs) := by
      by_contra missing
      rw [terminal_no_loaded_log c dc lc H answer missing returned, List.drop_length] at found
      cases found
    obtain ⟨inputs, loaded⟩ := hasLoad
    obtain ⟨a, ready, log⟩ := c.canonicalProgram_loaded_returned dc lc inputs loaded H answer returned
    let cut := Classical.choose (terminal_loaded_canonical_history c dc lc inputs loaded)
    change ReturnedCutLog H dc lc c.initial a.2 answer.2 (cut a) at log
    cases atCut : cut a with
    | stop r =>
      rw [atCut, ReturnedCutLog] at log
      rw [log] at found
      cases found
    | call ix infos next =>
      rw [atCut, ReturnedCutLog] at log
      obtain ⟨ret, owned, clock, atRaw, projectionEq, snapshot, reply⟩ := log
      rw [projectionEq] at found
      cases j with
      | zero =>
        have recEq := (Option.some.inj found).symm
        refine ⟨rfl, inputs, loaded, a, ix, infos, next, ret, owned, clock, ready,
          atCut, recEq, by rw [recEq]; exact atRaw, snapshot, ?_, reply⟩
        rw [reads]
        exact c.canonicalProgram_stage dc lc inputs loaded H a ix infos next owned clock ready atCut snapshot
      | succ k => cases k <;> cases found
  · rintro ⟨rfl, inputs, loaded, a, ix, infos, next, ret, owned, clock, ready,
      atCut, recEq, raw, _, _, _⟩
    obtain ⟨prepared, preparedRun, log⟩ :=
      c.canonicalProgram_loaded_returned dc lc inputs loaded H answer returned
    have eq := Result.ok_injective (preparedRun.symm.trans ready)
    subst prepared
    rw [atCut, ReturnedCutLog] at log
    obtain ⟨actual, _, _, atRaw, projectionEq, _, _⟩ := log
    rw [projectionEq]
    -- The ABI reply in the record is fixed by the exact raw position.
    rw [recEq] at raw ⊢
    have same := Option.some.inj (atRaw.symm.trans raw)
    cases same
    rfl

/-- Conversely, once the actual loaded selector reaches a call in a
returned frame, derive the ABI reply and both its log positions. No record
equality or Stage2 verdict is required as an input. -/
theorem canonicalShaCampaign_pool_reached_call {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n i : Nat) (state : S) (own : ShaHistory)
    (c : TerminalCall R) (answer : TerminalAnswer R) (issued calls : ShaHistory)
    (atCall : (eval H (canonicalShaCampaign dc lc select step n state own)).2[i]? =
      some ⟨.terminal c, .ok answer, issued, calls⟩)
    (inputs : pair_forest.TerminalInputsV1)
    (loaded : pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs)) :
    let cut := Classical.choose (terminal_loaded_canonical_history c dc lc inputs loaded)
    ∀ a ix infos next,
      outcome (sharedDigest H) (prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial) =
        .ok a →
      cut a = .call ix infos next →
      ∃ ret owned clock,
        let record := VerifierRecord.invoke_for_return_data () () ix infos ret
        let frames := (eval H (canonicalShaCampaign dc lc select step n state own)).2
        let rank := ((frames.take i).flatMap ShaFrame.returnedRecords).length
        (frames.flatMap ShaFrame.returnedRecords)[rank]? = some record ∧
        answer.2[a.2.length]? = some (.verifier record) ∧
        paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) ∧
        let stage := eval H (stage2Reads ⟨ix.program_id, owned, ix.data.slice, clock⟩)
        calls.drop (c.poolHistory H).length = stage.1 ∧
        observedReply ix.program_id stage.2 = .ok (ret, ()) := by
  intro cut a ix infos next ready atCut
  have inFrames := List.mem_of_getElem? atCall
  obtain ⟨value, reads⟩ := (canonicalShaCampaign_trace dc lc select step H n state own).2.2 _ inFrames
  change Result.ok answer = c.run dc lc H at value
  change calls = (eval H (c.canonicalProgram dc lc)).1 at reads
  have returned := (c.canonicalProgram_spec dc lc H).1.trans value.symm
  obtain ⟨prepared, preparedRun, log⟩ :=
    c.canonicalProgram_loaded_returned dc lc inputs loaded H answer returned
  have eq := Result.ok_injective (preparedRun.symm.trans ready)
  subst prepared
  change ReturnedCutLog H dc lc c.initial a.2 answer.2 (cut a) at log
  rw [atCut, ReturnedCutLog] at log
  obtain ⟨ret, owned, clock, raw, projectionEq, snapshot, reply⟩ := log
  refine ⟨ret, owned, clock, ?_, raw, snapshot, ?_, reply⟩
  · apply (canonicalShaCampaign_returned_at dc lc select step H n _ state own _).mpr
    refine ⟨i, 0, _, atCall, ?_, Nat.add_zero _⟩
    change (verifierRecords (answer.2.drop c.initial.length))[0]? = some _
    rw [projectionEq]
    rfl
  · rw [reads]
    exact c.canonicalProgram_stage dc lc inputs loaded H a ix infos next owned clock ready atCut snapshot

#print axioms canonicalShaCampaign_pool_reached_call
#print axioms canonicalShaCampaign_pool_returned_at

end AspisE2E.PortH.Night.Sha
