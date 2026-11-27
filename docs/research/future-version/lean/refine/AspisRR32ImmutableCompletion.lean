import AspisRR23CompletionGuards

/-! Repair save uniqueness without requiring distinct roots for distinct ids.
The two new laws concern source events, not a security conclusion. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
variable {Tape : Type}

/-- One commitment instance fixes one root, across ALL saved positions. -/
def SavedRootUnique (tr : CompletionTrace) : Prop :=
  ∀ id r s i j v w, .save id r i v ∈ tr → .save id s j w ∈ tr → r = s

/-- One position within an instance fixes one label, regardless of root. -/
def SavedLabelUnique (tr : CompletionTrace) : Prop :=
  ∀ id r s i v w, .save id r i v ∈ tr → .save id s i w ∈ tr → v = w

def ImmutableCompletion32 (S : Simulator Tape) (trace : CompletionObserver Tape) : Prop :=
  ImmutableCompletion S trace ∧
    ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
      SavedRootUnique (trace x h ow.1) ∧ SavedLabelUnique (trace x h ow.1)

def S2Plus32 (S : Simulator Tape)
    (spec : Public → History → Law (List (Bytes × State)))
    (opened : OpenedObserver Tape) (trace : CompletionObserver Tape) : Prop :=
  LeafOnlyProgramming S spec opened trace ∧ OpenedSetBound S opened 22 3 ∧
    ImmutableCompletion32 S trace

theorem S2Plus32_old (S : Simulator Tape)
    (spec : Public → History → Law (List (Bytes × State)))
    (opened : OpenedObserver Tape) (trace : CompletionObserver Tape)
    (good : S2Plus32 S spec opened trace) : S2PlusFixed S spec opened trace :=
  ⟨good.1, good.2.1, good.2.2.1⟩

/-- The label repair follows from the root repair and the old save law.
Consequently an independent label violator satisfying BOTH is impossible. -/
theorem label_unique_of_root_and_old (tr : CompletionTrace)
    (roots : SavedRootUnique tr)
    (old : ∀ id root pos v w, .save id root pos v ∈ tr →
      .save id root pos w ∈ tr → v = w) : SavedLabelUnique tr := by
  intro id r s i v w first second
  have same := roots id r s i i v w first second
  subst s
  exact old id r i v w first second

theorem changed_root_fails (id : CommitmentId) (r s v w : State) (i j : Nat)
    (different : r ≠ s) :
    ¬ SavedRootUnique [.save id r i v, .save id s j w] := by
  intro good
  exact different (good id r s i j v w (by simp) (by simp))

theorem changed_label_fails (id : CommitmentId) (r s v w : State) (i : Nat)
    (different : v ≠ w) :
    ¬ SavedLabelUnique [.save id r i v, .save id s i w] := by
  intro good
  exact different (good id r s i v w (by simp) (by simp))

theorem source_changed_root_fails (source : SourceObserver Tape)
    (trace : CompletionObserver Tape) (opened : OpenedObserver Tape)
    (attached : CompletionAdmissible source trace opened)
    (x : Public) (h : History) (call : JointCall Tape)
    (id : CommitmentId) (r s v w : State) (i j : Nat)
    (first : .save id r i v ∈ (source x h call).completion)
    (second : .save id s j w ∈ (source x h call).completion)
    (different : r ≠ s) :
    ¬ ImmutableCompletion32 (singletonSimulator call) trace := by
  intro good
  have unique := (good.2 x h (call,1) (List.mem_singleton_self _) (by norm_num)).1
  rw [attached.1] at unique
  exact different (unique id r s i j v w first second)

theorem source_changed_label_fails (source : SourceObserver Tape)
    (trace : CompletionObserver Tape) (opened : OpenedObserver Tape)
    (attached : CompletionAdmissible source trace opened)
    (x : Public) (h : History) (call : JointCall Tape)
    (id : CommitmentId) (r s v w : State) (i : Nat)
    (first : .save id r i v ∈ (source x h call).completion)
    (second : .save id s i w ∈ (source x h call).completion)
    (different : v ≠ w) :
    ¬ ImmutableCompletion32 (singletonSimulator call) trace := by
  intro good
  have unique := (good.2 x h (call,1) (List.mem_singleton_self _) (by norm_num)).2
  rw [attached.1] at unique
  exact different (unique id r s i v w first second)

theorem abort_ImmutableCompletion32 (tape : Tape) :
    ImmutableCompletion32 (abortSimulator tape) (fun _ _ _ => []) := by
  refine ⟨(abort_completion_components tape).2.2.2, ?_⟩
  intro x h ow member positive
  constructor <;> intro id r s i <;> simp [SavedRootUnique, SavedLabelUnique] at *

#print axioms S2Plus32_old
#print axioms label_unique_of_root_and_old
#print axioms changed_root_fails
#print axioms changed_label_fails
#print axioms source_changed_root_fails
#print axioms source_changed_label_fails
#print axioms abort_ImmutableCompletion32
end AspisRR.Repaired
end
