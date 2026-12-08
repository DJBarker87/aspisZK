import R2LAttemptCQueryResult

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

abbrev QueryScan := aspis_core.r0_transcript.QueryScan

/-- Exact slice/membership computation, retaining malformed scan-state errors.
A duplicate still increments draws; only fresh candidates change accepted_len. -/
def queryCandidate (self : QueryScan) (candidate : U32) : Result (Bool × QueryScan) := do
  let s ← core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice U32))
    self.accepted { «end» := self.accepted_len }
  let duplicate ← core.slice.Slice.contains core.cmp.PartialEqU32 s candidate
  let (accepted, accepted_len) ←
    if duplicate then ok (self.accepted, self.accepted_len)
    else do
      let accepted ← Array.update self.accepted self.accepted_len candidate
      ok (accepted, Usize.wrapping_add self.accepted_len 1#usize)
  ok (duplicate, { accepted, accepted_len, draws := Usize.wrapping_add self.draws 1#usize })

/-- Full one-word step; the source reads the candidate before either stop test.
The fixed typed word-array bound discharges that read's only failure. -/
def queryScanStep (words : Array U32 8#usize) (self : QueryScan) (i : Usize) :
    Result (ControlFlow (QueryScan × Usize) (Bool × QueryScan)) :=
  if i < 8#usize then
    if self.accepted_len = 22#usize then ok (.done (true, self))
    else if self.draws = 64#usize then ok (.done (true, self))
    else do
      let (_, next) ← queryCandidate self words[i.val]!
      ok (.cont (next, Usize.wrapping_add i 1#usize))
  else ok (.done (false, self))

theorem query_scan_body_spec (words : Array U32 8#usize) (self : QueryScan) (i : Usize) :
    aspis_core.r0_transcript.QueryScan.scan_loop.body words self i =
      queryScanStep words self i := by
  by_cases entered : i < 8#usize
  · simp only [aspis_core.r0_transcript.QueryScan.scan_loop.body, queryScanStep,
      entered, ite_true]
    rw [I2.idx_ok29 words i entered, bind_ok]
    simp only [aspis_core.r0_transcript.QUERY_COUNT, aspis_core.r0_transcript.QUERY_MAX_DRAWS]
    split
    · rfl
    · split
      · rfl
      · simp only [queryCandidate, lift, bind_ok, Std.bind_assoc]
        apply congrArg (fun f => core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U32)) self.accepted
          { «end» := self.accepted_len } >>= f)
        funext s
        apply congrArg (fun f => core.slice.Slice.contains core.cmp.PartialEqU32 s words[i.val]! >>= f)
        funext duplicate
        cases duplicate <;> simp! only [Bool.false_eq_true, Bool.true_eq,
          ite_false, ite_true, bind_ok, Std.bind_assoc]
  · simp only [aspis_core.r0_transcript.QueryScan.scan_loop.body, queryScanStep,
      entered, ite_false]

/-- A fuel bound, not an execution truncation: the native index increases
until eight and every stop/failure is retained. -/
def queryScanModel (words : Array U32 8#usize) : Nat → QueryScan → Usize → Result (Bool × QueryScan)
  | 0, self, _ => ok (false, self)
  | fuel+1, self, i => do
    let flow ← queryScanStep words self i
    match flow with
    | .done out => ok out
    | .cont (next, j) => queryScanModel words fuel next j

theorem query_scan_loop_step (words : Array U32 8#usize) (self : QueryScan) (i : Usize) :
    aspis_core.r0_transcript.QueryScan.scan_loop self words i = (do
      let flow ← queryScanStep words self i
      match flow with
      | .done out => ok out
      | .cont (next, j) => aspis_core.r0_transcript.QueryScan.scan_loop next words j) := by
  unfold aspis_core.r0_transcript.QueryScan.scan_loop
  rw [loop.eq_1]
  dsimp! only
  rw [query_scan_body_spec]
  apply congrArg (fun f => queryScanStep words self i >>= f)
  funext flow
  cases flow with
  | done out => rfl
  | cont next => rcases next with ⟨_, _⟩; rfl

theorem query_scan_loop_fuel (platform : I1.PlatformWord64) (words : Array U32 8#usize)
    (fuel : Nat) (self : QueryScan) (i : Usize) (budget : 8 ≤ i.val + fuel) :
    aspis_core.r0_transcript.QueryScan.scan_loop self words i = queryScanModel words fuel self i := by
  induction fuel generalizing self i with
  | zero =>
    have stop : ¬i < 8#usize := by change ¬i.val < 8; omega
    rw [query_scan_loop_step]
    simp only [queryScanModel, queryScanStep, stop, ite_false, bind_ok]
  | succ fuel ih =>
    rw [query_scan_loop_step, queryScanModel]
    by_cases entered : i < 8#usize
    · simp only [queryScanStep, entered, ite_true]
      by_cases full : self.accepted_len = 22#usize
      · simp only [full, ite_true, bind_ok]
      · simp only [full, ite_false]
        by_cases limit : self.draws = 64#usize
        · simp only [limit, ite_true, bind_ok]
        · simp only [limit, ite_false, Std.bind_assoc, bind_ok]
          apply congrArg (fun f => queryCandidate self words[i.val]! >>= f)
          funext out
          rcases out with ⟨duplicate, next⟩
          dsimp! only
          simp only [bind_ok]
          apply ih
          have inc : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
            simpa only [show (1#usize).val = 1 from rfl] using
              I2.wrap_add_small platform i 1#usize
                (by change i.val + 1 < 65536; change i.val < 8 at entered; omega)
          rw [inc]; omega
    · simp only [queryScanStep, entered, ite_false, bind_ok]

theorem query_scan_loop_spec (platform : I1.PlatformWord64) (words : Array U32 8#usize)
    (self : QueryScan) (i : Usize) :
    aspis_core.r0_transcript.QueryScan.scan_loop self words i =
      queryScanModel words (8-i.val) self i := by
  exact query_scan_loop_fuel platform words _ self i (by omega)

theorem query_scan_spec (platform : I1.PlatformWord64) (self : QueryScan)
    (block : Array U8 32#usize) :
    aspis_core.r0_transcript.QueryScan.scan self block = (do
      let words ← aspis_core.r0_transcript.query_words block
      queryScanModel words 8 self 0#usize) := by
  simp only [aspis_core.r0_transcript.QueryScan.scan, query_scan_loop_spec platform,
    show (0#usize).val = 0 from rfl, Nat.sub_zero]

theorem query_finish_spec (self : QueryScan) :
    aspis_core.r0_transcript.QueryScan.finish self =
      if self.accepted_len = 22#usize then ok (core.result.Result.Ok self.accepted)
      else ok (core.result.Result.Err (.DrawLimitExhausted self.accepted_len 64#usize)) := by
  simp only [aspis_core.r0_transcript.QueryScan.finish, aspis_core.r0_transcript.QUERY_COUNT,
    aspis_core.r0_transcript.QUERY_MAX_DRAWS]

#print axioms query_scan_body_spec
#print axioms query_scan_loop_step
#print axioms query_scan_loop_fuel
#print axioms query_scan_loop_spec
#print axioms query_scan_spec
#print axioms query_finish_spec
end PTOP.R2L.C
end
