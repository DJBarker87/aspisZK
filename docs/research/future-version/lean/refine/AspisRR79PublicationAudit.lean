import AspisRR79FreshPrediction

/-! Audit of the extra step needed by round 79(a). These are local scheduling
and cache facts, NOT a counterexample to the full ReusedAccept experiment. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round79
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 OraclePortStoredExperimentC4

/-- A legal sampler: learn a value, then put it in the transcript's literal
root position, before the first invoke. There is no prediction in this prefix. -/
def predefiningSample (x : Public) (a : Bytes) :
    Nat → Unit → Program Bytes State Public :=
  fun _ _ => .ask a fun root =>
    .ask (Fixed.semanticStartAddress x root) fun _ => .done x

/-- This is the ACTUAL game constructor, for arbitrary subsequent code and
submission. No invocation has completed at the paid sampler frame, but the
root answer was already defined at index zero, also by the sampler.
Thus nonpublication alone does not imply an unread root address. -/
theorem unpublished_does_not_mean_unread (H : Bytes → State) (x : Public) (a : Bytes)
    (code : Unit → Public → History → Program Bytes State (JointCall SRun))
    (forgery : Forgery) :
    let G := VisitTrace.game (predefiningSample x a) code (fun _ => ()) (fun _ => ())
      (.prove_h 0 (fun _ => .output forgery)) 0 [] [] 0 ⟨emptyTable,[],[]⟩
    ∃ f, (Round72.cuts H G [] [])[1]? = some f ∧
      f.origin = .sampler ∧ f.address = Fixed.semanticStartAddress x (H a) ∧
      f.beforeCalls = [] ∧ f.beforeLog = [(a,H a)] ∧
      (VisitTrace.run H G).1[0]? = some (a,H a) ∧
      (VisitTrace.run H G).2.2.1[0]? = some .sampler := by
  intro G
  exact ⟨⟨.sampler,Fixed.semanticStartAddress x (H a),
    H (Fixed.semanticStartAddress x (H a)),[(a,H a)],[]⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Completion and an honest owning root receipt are compatible with a
prepopulated table. This is the depth-zero case explicitly allowed by the
existing RootRead interface; Round53.fresh_outside_then_owning_read gives
the corresponding internal-node cache equation. -/
theorem cached_completed_root (x : Public) (h : History) (t : Tree) (l : Leaf)
    (root : l.label = l.root) (position : l.position = 0)
    (cached : h.table l.address = some l.root) :
    Round54.RootRead x h (Round50.completedSingle t l) l.root := by
  refine ⟨1,l.instanceId,t,0,0,rfl,Or.inl ⟨rfl,l,l.label,false,false,
    (l.label,[]),rfl,rfl,position,rfl,?_⟩⟩
  simp only [Round50.receivedAt,Round50.completedSingle,List.take_zero,
    List.flatMap_nil,List.foldl_nil,cached,Option.getD_some]

#print axioms unpublished_does_not_mean_unread
#print axioms cached_completed_root
end AspisRR.Round79
end
