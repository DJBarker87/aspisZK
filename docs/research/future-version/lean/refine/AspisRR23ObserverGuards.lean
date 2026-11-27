import AspisRR23TargetGuards

set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR.ReadScope
variable {Tape : Type}
theorem log_laundering_not_admissible (source : (SourceObserver Tape))
    (x : Public) (h : History) (r : (JointCall Tape)) (av : Bytes × State)
    (read : av ∈ r.log) (outside : av.1 ∉ sourceFootprint source x h r) :
    ¬ ScopeAdmissible source (fun _ _ r => r.log.map Prod.fst) := by
  intro eq
  apply outside
  have same := congrFun (congrFun (congrFun eq x) h) r
  rw [← same]
  exact List.mem_map.mpr ⟨av,read,rfl⟩

theorem empty_draws_not_admissible (source : (SourceObserver Tape)) (bad : (DrawsObserver Tape))
    (empty : ∀ x h r, (bad x h r).roots = [])
    (x : Public) (h : History) (r : (JointCall Tape)) (root : State)
    (received : root ∈ (source x h r).draws.roots) :
    ¬ DrawsAdmissible source bad := by
  intro eq
  have same := congrArg (fun d : Draws => d.roots)
    (congrFun (congrFun (congrFun eq x) h) r)
  rw [empty] at same
  rw [← same] at received
  simp at received

theorem erased_completion_not_admissible (source : (SourceObserver Tape))
    (opened : (OpenedObserver Tape)) (x : Public) (h : History) (r : (JointCall Tape))
    (nonempty : (source x h r).completion ≠ []) :
    ¬ CompletionAdmissible source (fun _ _ _ => []) opened := by
  intro eq
  exact nonempty (congrFun (congrFun (congrFun eq.1 x) h) r).symm

theorem empty_poles_not_admissible {K : Type} (emitted : PoleObserver K)
    (w : Witness) (h : History) (lambda chi : K)
    (member : chi ∈ emitted w h lambda) :
    ¬ PoleSetAdmissible emitted (fun _ _ _ => ∅) := by
  intro eq
  have same := congrFun (congrFun (congrFun eq w) h) lambda
  rw [← same] at member
  simp at member

theorem erased_pole_reads_not_admissible (source : (SourceObserver Tape))
    (commit : (ChronologyObserver Tape)) (x : Public) (h : History) (r : (JointCall Tape))
    (i : Nat) (member : i ∈ (source x h r).poleReads) :
    ¬ ChronologyAdmissible source (fun _ _ _ => ∅) commit := by
  intro eq
  have same := congrFun (congrFun (congrFun eq.1 x) h) r
  rw [← same] at member
  simp at member

theorem reply_projection_not_admissible (source : (SourceObserver Tape))
    (x : Public) (h : History) (r : (JointCall Tape))
    (different : (source x h r).publication ≠ r.reply) :
    ¬ PublicationAdmissible source (fun _ _ r => r.reply) := by
  intro eq
  exact different (congrFun (congrFun (congrFun eq x) h) r).symm

theorem absent_paths_not_admissible (source : (SourceObserver Tape))
    (x : Public) (h : History) (r : (JointCall Tape)) (i : Nat)
    (site : i ∈ (source x h r).sourceSites) :
    ¬ SourcePathsAdmissible source (fun _ _ _ _ => none) := by
  intro eq
  exact ((eq.2 x h r i).mp site) rfl

theorem erased_selection_not_admissible (parsed bad : (FinalObserver Tape))
    (empty : ∀ r, (bad r).selected = ∅) (r : (JointCall Tape)) (i : Nat)
    (selected : i ∈ (parsed r).selected) : ¬ DecoderAdmissible parsed bad := by
  intro eq
  have same := congrArg AspisRR.Fixed.FinalObservation.selected (congrFun eq r)
  rw [empty] at same
  rw [← same] at selected
  simp at selected

/-- Simultaneous model satisfier for every equality-based source observer.
No target property (freshness, scope, completion, density, ...) is stored here.
SourcePaths coverage is intentionally separate and still has to be supplied. -/
theorem source_observers_admissible (source : (SourceObserver Tape)) :
    DrawsAdmissible source (fun x h r => (source x h r).draws) ∧
    ScopeAdmissible source (sourceFootprint source) ∧
    CompletionAdmissible source (fun x h r => (source x h r).completion)
      (fun x h r => (source x h r).opened) ∧
    ChronologyAdmissible source (fun x h r => (source x h r).poleReads)
      (fun x h r => (source x h r).commitReads) ∧
    PublicationAdmissible source (fun x h r => (source x h r).publication) :=
  ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩

theorem source_paths_admissible (source : (SourceObserver Tape))
    (coverage : ∀ x h r i, i ∈ (source x h r).sourceSites ↔
      (source x h r).paths i ≠ none) :
    SourcePathsAdmissible source (fun x h r => (source x h r).paths) :=
  ⟨rfl,coverage⟩

theorem parsed_observer_admissible (parsed : (FinalObserver Tape)) :
    DecoderAdmissible parsed parsed := rfl

theorem emitted_poles_admissible {K : Type} (emitted : PoleObserver K) :
    PoleSetAdmissible emitted emitted := rfl

#print axioms log_laundering_not_admissible
#print axioms empty_draws_not_admissible
#print axioms erased_completion_not_admissible
#print axioms empty_poles_not_admissible
#print axioms erased_pole_reads_not_admissible
#print axioms reply_projection_not_admissible
#print axioms absent_paths_not_admissible
#print axioms erased_selection_not_admissible
#print axioms source_observers_admissible
#print axioms source_paths_admissible
#print axioms parsed_observer_admissible
#print axioms emitted_poles_admissible
end AspisRR.Repaired
end
