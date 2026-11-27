import AspisRR23JointGuards

set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.ReadScope
variable {Tape : Type}

theorem wrong_programmed_spec_fails (S : Simulator Tape)
    (spec : Public → History → Law (List (Bytes × State))) (x : Public) (h : History)
    (different : (S x h).map (fun ow => (ow.1.programmed,ow.2)) ≠ spec x h) :
    ¬ S2 S spec := by
  intro good
  exact different (good x h).1

theorem outside_opened_leaf_fails (source : SourceObserver Tape)
    (trace : CompletionObserver Tape) (opened : OpenedObserver Tape)
    (attached : CompletionAdmissible source trace opened)
    (spec : Public → History → Law (List (Bytes × State)))
    (x : Public) (h : History) (r : JointCall Tape) (av : Bytes × State)
    (programmed : av ∈ r.programmed) (outside : av.1 ∉ (source x h r).opened) :
    ¬ LeafOnlyProgramming (singletonSimulator r) spec opened trace := by
  intro good
  have allowed := ((good.2 x h (r,1) (List.mem_singleton_self _) (by norm_num)).2 av programmed).1
  rw [attached.2] at allowed
  exact outside allowed

theorem excess_opened_set_fails (source : SourceObserver Tape)
    (trace : CompletionObserver Tape) (opened : OpenedObserver Tape)
    (attached : CompletionAdmissible source trace opened)
    (x : Public) (h : History) (r : JointCall Tape) (q l : Nat)
    (excess : q*l < (source x h r).opened.card) :
    ¬ OpenedSetBound (singletonSimulator r) opened q l := by
  intro good
  have bound := good x h (r,1) (List.mem_singleton_self _) (by norm_num)
  rw [attached.2] at bound
  exact (not_le_of_gt excess) bound

theorem install_without_prior_save_fails (source : SourceObserver Tape)
    (trace : CompletionObserver Tape) (opened : OpenedObserver Tape)
    (attached : CompletionAdmissible source trace opened)
    (x : Public) (h : History) (r : JointCall Tape) (pre post : CompletionTrace)
    (id : CommitmentId) (root value : State) (pos : Nat) (address : Bytes)
    (event : (source x h r).completion = pre ++ .install id root pos address value :: post)
    (missing : .save id root pos value ∉ pre) :
    ¬ ImmutableCompletion (singletonSimulator r) trace := by
  intro good
  have reached : trace x h r = pre ++ .install id root pos address value :: post := by
    rw [attached.1]
    exact event
  exact missing ((good x h (r,1) (List.mem_singleton_self _) (by norm_num)).1
    pre post id root pos address value reached)

theorem abort_completion_components (tape : Tape) :
    S2 (abortSimulator tape) (fun _ _ => [([],1)]) ∧
    LeafOnlyProgramming (abortSimulator tape) (fun _ _ => [([],1)])
      (fun _ _ _ => ∅) (fun _ _ _ => []) ∧
    OpenedSetBound (abortSimulator tape) (fun _ _ _ => ∅) 22 3 ∧
    ImmutableCompletion (abortSimulator tape) (fun _ _ _ => []) :=
  ⟨(abort_S2Plus tape).1.1,(abort_S2Plus tape).1,
    (abort_S2Plus tape).2.1,(abort_S2Plus tape).2.2⟩

#print axioms wrong_programmed_spec_fails
#print axioms outside_opened_leaf_fails
#print axioms excess_opened_set_fails
#print axioms install_without_prior_save_fails
#print axioms abort_completion_components
end AspisRR.Repaired
end
