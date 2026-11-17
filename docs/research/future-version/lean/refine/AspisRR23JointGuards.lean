import AspisRR23Execution
import AspisRR23InventoryGuards

set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.ReadScope
variable {Tape : Type}

def emptyFinal : FinalObserver Tape := fun _ => ⟨[],[],∅⟩

theorem empty_decoder_satisfier (H : Bytes → State) (log : List (Bytes × State))
    (h : History) (r : JointCall Tape) (path : PathAnnotation) :
    DecoderPathsFixed H log h r path emptyFinal := by
  intro i av selected
  exact (Finset.notMem_empty i selected).elim

theorem empty_poles_satisfier {K : Type} :
    PoleSetBoundFixed (fun (_ : Witness) (_ : History) (_ : K) => ∅) := by
  intro x w h lambda valid
  simp

/-- ONE joint abort model satisfies the revised targets together with the
same independently fixed observer shape. It supplies no real-client source
instance and no PublicHybridLawFixed instance for honest execution. -/
theorem abort_joint_fixed (tape : Tape) :
    JointLaw (abortSimulator tape) 1 (abortCode tape) ∧
    DrawsAdmissible (abortObserver (Tape := Tape)) (fun _ _ _ => abortSource.draws) ∧
    ScopeAdmissible (abortObserver (Tape := Tape)) (sourceFootprint (abortObserver (Tape := Tape))) ∧
    CompletionAdmissible (abortObserver (Tape := Tape)) (fun _ _ _ => []) (fun _ _ _ => ∅) ∧
    ChronologyAdmissible (abortObserver (Tape := Tape)) (fun _ _ _ => ∅) (fun _ _ _ => ∅) ∧
    PublicationAdmissible (abortObserver (Tape := Tape)) (fun _ _ _ => none) ∧
    DrawsFresh (abortSimulator tape) (fun _ _ _ => abortSource.draws)
      emptyReachable emptyInventory emptyKnowledge (fun _ => 0) (fun _ => 1) ∧
    DrawsCausal (abortSimulator tape) (abortObserver (Tape := Tape)) (fun _ _ _ => abortSource.draws) ∧
    S2PlusFixed (abortSimulator tape) (fun _ _ => [([],1)])
      (fun _ _ _ => ∅) (fun _ _ _ => []) ∧
    S6PrimeFixed (abortSimulator tape) (sourceFootprint (abortObserver (Tape := Tape))) ∧
    PoleAfterCommitFixed (abortSimulator tape) (fun _ _ _ => ∅) (fun _ _ _ => ∅) ∧
    S4Fixed (abortSimulator tape) 0 (fun _ _ _ => none) ∧
    SourcePathsFixed (abortSimulator tape) (fun _ _ _ => abortSource.draws)
      (fun _ _ _ _ => none) ∧
    SourcePathsAdmissible (abortObserver (Tape := Tape)) (fun _ _ _ _ => none) ∧
    ChronologicalProviderFixed 1 0 (abortCode tape) ∧
    ConditionalTableLawFixed (abortSimulator tape) 1 (abortCode tape) ∧
    OperationalRealizationFixed 1 (abortCode tape) abortOperation := by
  have attached := source_observers_admissible (abortObserver (Tape := Tape))
  have paths := abort_fresh_causal_paths tape
  have scope := abort_scope_order_publication tape (sourceFootprint (abortObserver (Tape := Tape)))
    (fun _ _ _ => ∅) (fun _ _ _ => ∅)
  exact ⟨abort_joint_law tape,attached.1,attached.2.1,attached.2.2.1,
    attached.2.2.2.1,attached.2.2.2.2,paths.1,paths.2.1,abort_S2Plus tape,
    scope.1,scope.2.1,scope.2.2,paths.2.2.1,paths.2.2.2,
    abort_joint_execution tape⟩

/-- S1 uses the SAME reachable domain as the toy's DrawsFresh. Its numerical
delta, S3 and S5 remain exactly the landed record Props after erasure. -/
theorem abort_record_props (tape : Tape) :
    AspisRR.Fixed.S1Fixed (records (abortSimulator tape)) AspisRR.Fixed.abortReal
      emptyReachable (fun _ => 0) ∧
    AspisRR.Fixed.S3Fixed (records (abortSimulator tape)) ∧
    AspisRR.S5 (records (abortSimulator tape)) := by
  rw [abort_record_six]
  have density := AspisRR.Fixed.abort_satisfies_S1Fixed
  exact ⟨⟨density.1,density.2.1,fun h _ => density.2.2 h trivial⟩,
    AspisRR.Fixed.abort_satisfies_S3Fixed,AspisRR.Fixed.abort_satisfies_S5⟩

#print axioms empty_decoder_satisfier
#print axioms empty_poles_satisfier
#print axioms abort_joint_fixed
#print axioms abort_record_props
end AspisRR.Repaired
end
