# Round 42 full statements and proofs

Model accounting only; target not yet established.

SHA256 `e04410da9095637644662280b93f9628278d0673d881de51341b9f671309ca60`.

```lean
import AspisRR32ImmutableCompletion
import AspisRR32ReuseSchedule

/-! Per-instance call accounting. The repaired event key alone imposes no
cross-call ownership law. No source conformance or freshness is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round42
open AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

/-- Count calls, not saves, roots, or internal attempts. -/
def savingCalls (calls : Finset Nat) (traces : Nat → AspisRR.Repaired.CompletionTrace)
    (id : CommitmentId) : Finset Nat :=
  calls.filter fun c => ∃ root pos label, .save id root pos label ∈ traces c

/-- Any number of calls can carry the same repaired key. Each has one save. -/
theorem arbitrary_call_count (n : Nat) (id : CommitmentId) (root label : State) :
    (savingCalls (Finset.range n) (fun _ => [.save id root 0 label]) id).card = n := by
  simp [savingCalls]

/-- Even global root/label immutability permits repeated saves by arbitrarily
many calls. It is not a provenance or a one-owner law. -/
theorem repeated_saves_immutable (n : Nat) (id : CommitmentId) (root label : State) :
    SavedRootUnique (List.replicate n (.save id root 0 label)) ∧
    SavedLabelUnique (List.replicate n (.save id root 0 label)) := by
  constructor
  · intro key r s i j v w first second
    have a := (List.mem_replicate.mp first).2
    have b := (List.mem_replicate.mp second).2
    cases a
    cases b
    rfl
  · intro key r s i v w first second
    have a := (List.mem_replicate.mp first).2
    have b := (List.mem_replicate.mp second).2
    cases a
    cases b
    rfl

/-- Conditional envelope, with k computed from actual saving calls. The
per-call bound is the named S2+ / four-point pullback precondition; this does
not assert it of the client. No bound on k is smuggled into the statement. -/
theorem original_union_bound (calls : Finset Nat) (traces : Nat → AspisRR.Repaired.CompletionTrace)
    (id : CommitmentId) (positions : Nat → Finset Nat)
    (perCall : ∀ c ∈ savingCalls calls traces id, (positions c).card ≤ 264) :
    ((savingCalls calls traces id).biUnion positions).card ≤
      264 * (savingCalls calls traces id).card := by
  calc
    _ ≤ ∑ c ∈ savingCalls calls traces id, (positions c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ savingCalls calls traces id, 264 := Finset.sum_le_sum perCall
    _ = _ := by simp [Nat.mul_comm]

#print axioms arbitrary_call_count
#print axioms repeated_saves_immutable
#print axioms original_union_bound
#check @arbitrary_call_count
#check @repeated_saves_immutable
#check @original_union_bound
end AspisRR.Round42
end
```

Compiler-expanded statements and axiom outputs: RR-LEAN-ROUND42-COMPILES.json, attempt rr-r42-instance-2.
