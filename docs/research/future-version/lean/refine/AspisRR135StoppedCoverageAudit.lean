import AspisRR134StoppedExecution
import AspisRR129CoverageObstruction

/-! Audit of the literal Round128 coverage requirement for Round134's online
stopper. The triggering read is retained. A cached changed trigger therefore
still violates FreshCoverage, independently of the stopping inventories.
This is a local model obstruction, not a complete-game counterexample. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round135
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.DuplexFrames
open AspisV8R19.SourceDuplexStep
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

/-- Round134 stops after asking. No inventory or exit-priority choice changes
this first constructor. This is why stopping alone cannot fix Round129. -/
theorem retained_trigger_obstruction {Tape O : Type}
    (D : Bytes → Bytes → (State ≃ State) → Prop)
    (honest shown honest' shown' : Nat → List State) (n m : Nat)
    (i j : Bytes) (p q : State → Trace Tape O)
    (t u : Table Bytes State) (a : State)
    (different : i ≠ j) (cached : t i = some a) :
    ¬ FreshCoverage D
      (Round134.stopped honest shown t n (.ask .simulator i p))
      (Round134.stopped honest' shown' u m (.ask .simulator j q)) t u := by
  exact Round129.cached_changed_read D i j _ _ t u a different cached

/-- The same issue persists after the ordinary Option projection required by
Round132. The discard constructor requires done none BEFORE the read; it
cannot discard an ask whose continuation later returns none. -/
theorem option_trigger_obstruction {Tape O X : Type}
    (D : Bytes → Bytes → (State ≃ State) → Prop)
    (honest shown honest' shown' : Nat → List State) (n m : Nat)
    (i j : Bytes) (p q : State → Trace Tape O)
    (t u : Table Bytes State) (a : State)
    (f g : List Round134.Read × Round134.Exit O → Option X)
    (different : i ≠ j) (cached : t i = some a) :
    ¬ Round132.StoppedCoverage D
      (Round134.mapOutput f (Round134.stopped honest shown t n (.ask .simulator i p)))
      (Round134.mapOutput g (Round134.stopped honest' shown' u m (.ask .simulator j q))) t u := by
  intro h
  cases h with
  | covered _ _ _ _ coverage =>
      exact Round129.cached_changed_read D i j _ _ t u a different cached coverage
  | retained => exact different rfl
  | fresh _ _ _ _ _ _ _ _ left => rw [cached] at left; contradiction

/-- The exact source-height Round128 family, lifted with simulator origin.
The whole builder remains in the trace, rather than a fabricated one-read
replacement. Inventories may be arbitrary and different in the two runs. -/
theorem height18_stopped_coverage_obstruction
    (kind : Tree) (own : Leaf) (source : Round84.SourceLeaf kind own)
    (position : own.position = 0)
    (honest shown honest' shown' : Nat → List State) :
    Round129.baseline own.address own.address = none ∧
    ¬ FreshCoverage
      (Round128.LeafSubstitution
        (Round128.replaceLeaf (fun _ _ => 0) own.position (fun _ => 0)) (Round128.replaceLeaf (fun _ _ => 0) own.position (fun _ => 1)))
      (Round134.stopped honest shown
        (put (Round129.baseline own.address) own.address (fun _ => 0)) 0
        (VisitTrace.lift (Tape := SRun) .simulator
          (Round128.nodes (Round89.treeHeight kind) (Round128.replaceLeaf (fun _ _ => 0) own.position (fun _ => 0)) 0)))
      (Round134.stopped honest' shown'
        (put (Round129.baseline own.address) own.address (fun _ => 1)) 0
        (VisitTrace.lift (Tape := SRun) .simulator
          (Round128.nodes (Round89.treeHeight kind) (Round128.replaceLeaf (fun _ _ => 0) own.position (fun _ => 1)) 0)))
      (put (Round129.baseline own.address) own.address (fun _ => 0))
      (put (Round129.baseline own.address) own.address (fun _ => 1)) := by
  refine ⟨by simp [Round129.baseline],?_⟩
  rw [Round89.height_eq,position]
  obtain ⟨p,hp⟩ := Round129.first_parent 17 (Round129.labels (fun _ => 0))
  obtain ⟨q,hq⟩ := Round129.first_parent 17 (Round129.labels (fun _ => 1))
  simp only [Round129.labels] at hp hq
  rw [hp,hq]
  apply retained_trigger_obstruction (a := fun _ => 0)
  · exact Round129.changed_parent
  · have sep := (Round129.source_leaf_ne_parent kind own source
        (Round129.labels (fun _ => 0) 0) (Round129.labels (fun _ => 0) 1)).symm
    have sep' : Fixed.nodeAddress (fun _ => 0) (fun _ => 0) ≠ own.address := by
      simpa [Round129.labels,Round128.replaceLeaf] using sep
    simp [put,Round129.baseline,sep',Round129.labels,Round128.replaceLeaf]

#print axioms retained_trigger_obstruction
#print axioms option_trigger_obstruction
#print axioms height18_stopped_coverage_obstruction
end AspisRR.Round135
