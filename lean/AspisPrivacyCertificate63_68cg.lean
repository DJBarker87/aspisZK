import AspisPrivacyCertificate63_68cb

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Native block labels depend only on the number of reads. This symbolic
list induction does not evaluate any stream, salt loop or tree. -/
theorem mark_labels_length68 (attempt : Nat) (block : Block33)
    (left right : List (Bytes × State)) (length_added : left.length = right.length) :
    ∀ j, (markReads36s attempt block j left).map (fun e => e.1.1) =
      (markReads36s attempt block j right).map (fun e => e.1.1) := by
  induction left generalizing right with
  | nil => cases right <;> simp_all [markReads36s]
  | cons a tail ih =>
    cases right with
    | nil => simp at length_added
    | cons b bs =>
      intro j
      simp only [List.length_cons,Nat.add_right_cancel_iff] at length_added
      simp only [markReads36s,List.map_cons,ih bs length_added]

/-- All-safe streams have the same cursor word and number of reads when
started at the same word, even with different roots, seeds, counters and
hashes. The hypotheses are named local sampler invariants. -/
theorem safe_stream_shape68 (H H' : Hash) (source source' : Bool) (seed seed' : State)
    (answers_left_added : ∀ counter, SafeBlock67 (answer H (.expand source seed counter)))
    (answers_right_added : ∀ counter, SafeBlock67 (answer H' (.expand source' seed' counter))) :
    ∀ (n : Nat) (s s' : Cursor), SafeBlock67 s.block → SafeBlock67 s'.block →
      s.word ≤ 8 → s'.word ≤ 8 → s.word = s'.word →
      (Prelude.stream H source seed n s).cursor.word = (Prelude.stream H' source' seed' n s').cursor.word ∧
      (Prelude.stream H source seed n s).trace.length = (Prelude.stream H' source' seed' n s').trace.length := by
  intro n
  induction n with
  | zero => intro s s' block_left_added block_right_added word_left_added word_right_added word_added; exact ⟨word_added,rfl⟩
  | succ n ih =>
    intro s s' block_left_added block_right_added word_left_added word_right_added word_added
    have next_left_added := next_safe67 H source seed s answers_left_added block_left_added word_left_added
    have next_right_added := next_safe67 H' source' seed' s' answers_right_added block_right_added word_right_added
    have next_word_added : (next H source seed s).2.1.word = (next H' source' seed' s').2.1.word := by
      simp only [next,word_added]
      split <;> rfl
    have next_length_added : (next H source seed s).2.2.length = (next H' source' seed' s').2.2.length := by
      simp only [next,word_added]
      split <;> rfl
    obtain ⟨tail_word_added,tail_length_added⟩ := ih _ _ next_left_added.2.1 next_right_added.2.1
      next_left_added.2.2 next_right_added.2.2 next_word_added
    simp only [Prelude.stream,
      sample_safe67 H source seed s answers_left_added block_left_added word_left_added,
      sample_safe67 H' source' seed' s' answers_right_added block_right_added word_right_added]
    exact ⟨tail_word_added,by simp only [List.length_append,next_length_added,tail_length_added]⟩

#print axioms mark_labels_length68
#print axioms safe_stream_shape68
end PTOP.AspisPrivacyCertificate62
