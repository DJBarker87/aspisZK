import R2LAttemptCQueryScan

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A stop test is distinct from a tested draw, including the read of the
candidate before the source tests fullness. The exact membership/update result
is retained so a failed candidate test has a receipt. -/
inductive QueryCandidateOutcome where
  | stopFull | stopLimit
  | tested : Result (Bool × QueryScan) → QueryCandidateOutcome

structure QueryCandidateReceipt where
  word : Nat
  drawsBefore : Usize
  candidate : U32
  outcome : QueryCandidateOutcome

/-- History of the bounded source scan. Duplicate candidates remain separate
receipts with duplicate=true; failed tests keep their prefix and failing test. -/
def queryScanObserved (words : Array U32 8#usize) :
    Nat → QueryScan → Usize → Result (Bool × QueryScan) × List QueryCandidateReceipt
  | 0, self, _ => (ok (false, self), [])
  | fuel+1, self, i =>
    if i < 8#usize then
      let candidate := words[i.val]!
      if self.accepted_len = 22#usize then
        (ok (true, self), [⟨i.val, self.draws, candidate, .stopFull⟩])
      else if self.draws = 64#usize then
        (ok (true, self), [⟨i.val, self.draws, candidate, .stopLimit⟩])
      else
        let answer := queryCandidate self candidate
        let receipt : QueryCandidateReceipt := ⟨i.val, self.draws, candidate, .tested answer⟩
        match answer.match with
        | .ok (_, next) =>
          let (out, rest) := queryScanObserved words fuel next (Usize.wrapping_add i 1#usize)
          (out, receipt :: rest)
        | .div => (.div, [receipt])
        | .vis effect _ => (readAbort effect, [receipt])
    else (ok (false, self), [])

theorem query_scan_observed_model (words : Array U32 8#usize) (fuel : Nat)
    (self : QueryScan) (i : Usize) :
    (queryScanObserved words fuel self i).1 = queryScanModel words fuel self i := by
  induction fuel generalizing self i with
  | zero => rfl
  | succ fuel ih =>
    simp only [queryScanObserved, queryScanModel, queryScanStep]
    split
    · split
      · simp only [bind_ok]
      · split
        · simp only [bind_ok]
        · simp only [Std.bind_assoc, bind_ok]
          cases answer : queryCandidate self words[i.val]! with
          | ret pair =>
            rcases pair with ⟨duplicate, next⟩
            simp! only [Result.match.ok, bind_ok]
            exact ih next _
          | div => simp only [Result.match.div, bind_div]
          | vis effect k =>
            simp only [Result.match.vis]
            exact (read_abort_bind effect k _).symm
    · simp only [bind_ok]

/-- Attach candidate history to the exact emitted loop, all starting states.
The platform row pays only for the wrapping index increment, not sampler laws. -/
theorem query_scan_observed_source (platform : I1.PlatformWord64)
    (words : Array U32 8#usize) (self : QueryScan) (i : Usize) :
    (queryScanObserved words (8-i.val) self i).1 =
      aspis_core.r0_transcript.QueryScan.scan_loop self words i := by
  rw [query_scan_observed_model, query_scan_loop_spec platform]

/-- Every completed test is retained, including a duplicate. The suffix may
itself fail; its full observed prefix is still appended after this occurrence. -/
theorem query_test_receipt (words : Array U32 8#usize) (fuel : Nat)
    (self next : QueryScan) (i : Usize) (duplicate : Bool)
    (entered : i < 8#usize) (full : self.accepted_len ≠ 22#usize)
    (limit : self.draws ≠ 64#usize)
    (tested : queryCandidate self words[i.val]! = ok (duplicate, next)) :
    (queryScanObserved words (fuel+1) self i).2 =
      ⟨i.val, self.draws, words[i.val]!, .tested (ok (duplicate, next))⟩ ::
        (queryScanObserved words fuel next (Usize.wrapping_add i 1#usize)).2 := by
  simp only [queryScanObserved, entered, full, limit, ite_true, ite_false,
    tested, Result.match.ok]

/-- Failed tests keep the failing candidate without evaluating a later word. -/
theorem query_test_failure_receipt (words : Array U32 8#usize) (fuel : Nat)
    (self : QueryScan) (i : Usize) (e : Error)
    (entered : i < 8#usize) (full : self.accepted_len ≠ 22#usize)
    (limit : self.draws ≠ 64#usize)
    (tested : queryCandidate self words[i.val]! = .fail e) :
    queryScanObserved words (fuel+1) self i =
      (.fail e, [⟨i.val, self.draws, words[i.val]!, .tested (.fail e)⟩]) := by
  simp only [queryScanObserved, entered, full, limit, ite_true, ite_false,
    tested, Result.match.fail, readAbort]

/-- Fullness is checked before a draw, and there is no final post-word check.
This explains the extra pair selected after success at a block boundary. -/
theorem query_scan_at_eight (words : Array U32 8#usize) (self : QueryScan) :
    aspis_core.r0_transcript.QueryScan.scan_loop self words 8#usize = ok (false, self) := by
  rw [query_scan_loop_step]
  simp only [queryScanStep, show ¬ (8#usize < 8#usize) from by decide,
    ite_false, bind_ok]

/-- The byte decoder's own failures precede candidate events. Its successful
words feed the exact observed loop; no uniform sampler law is assumed. -/
def queryBlockObserved (self : QueryScan) (block : Array U8 32#usize) :
    Result (Bool × QueryScan) × List QueryCandidateReceipt :=
  match (aspis_core.r0_transcript.query_words block).match with
  | .ok words => queryScanObserved words 8 self 0#usize
  | .div => (.div, [])
  | .vis effect _ => (readAbort effect, [])

theorem query_block_observed_source (platform : I1.PlatformWord64)
    (self : QueryScan) (block : Array U8 32#usize) :
    (queryBlockObserved self block).1 = aspis_core.r0_transcript.QueryScan.scan self block := by
  rw [query_scan_spec platform]
  unfold queryBlockObserved
  cases answer : aspis_core.r0_transcript.query_words block with
  | ret words => simp only [Result.match.ok, bind_ok, query_scan_observed_model]
  | div => simp only [Result.match.div, bind_div]
  | vis effect k =>
    simp only [Result.match.vis]
    exact (read_abort_bind effect k _).symm

#print axioms query_scan_observed_model
#print axioms query_scan_observed_source
#print axioms query_test_receipt
#print axioms query_test_failure_receipt
#print axioms query_scan_at_eight
#print axioms query_block_observed_source
end PTOP.R2L.C
end
