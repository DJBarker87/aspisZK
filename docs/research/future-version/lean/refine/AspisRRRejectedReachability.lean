import AspisRROperational

/-! A predictable entry in the actual attempt prefix prevents blanket erasure.
The Rust source citation is recorded separately; this file proves the exact
shared-table interpreter obstruction, not a refinement of that Rust function. -/
set_option autoImplicit false
namespace AspisRR.RejectedReachability
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment

/-- Flattening digest(&[&public_bytes]) gives the public bytes themselves. -/
def publicDigest (pub : Bytes) : Program Bytes State State :=
  .ask pub (fun v => .done v)

/-- A later query at the public address reuses the rejected attempt's cached
answer, independently of every salt, root and duplex state. -/
theorem predictable_cached (pub : Bytes) (t : Table Bytes State)
    (H : Bytes → State) (v : State) :
    eval (complete (put t pub v) H) (publicDigest pub) = ([(pub,v)],v) := by
  simp [publicDigest, eval, complete_put_at]

/-- Resampling that entry changes a later observer whenever its value changes.
No salt guess or pair-state collision appears in this execution. -/
theorem resampling_observable (pub : Bytes) (t : Table Bytes State)
    (H : Bytes → State) (v w : State) (hne : v ≠ w) :
    (eval (complete (put t pub v) H) (publicDigest pub)).2 ≠
      (eval (complete (put t pub w) H) (publicDigest pub)).2 := by
  simpa only [predictable_cached] using hne

/-- Even if no continuation ever queries a rejected challenge again, the
operational game's full call record still contains its answer in the log.
A table-only resampling does not erase this observer. -/
theorem retained_log (pub : Bytes) (h : History) (H : Bytes → State) :
    (eval H (Operational.track (publicDigest pub) h)).2.2.log =
      h.log ++ [(pub,H pub)] := by
  simp [Operational.track, publicDigest, eval]

#print axioms predictable_cached
#print axioms resampling_observable
#print axioms retained_log
end AspisRR.RejectedReachability
