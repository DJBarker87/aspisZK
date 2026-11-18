import AspisRR157Shape
import AspisRR157Salts

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

abbrev base := Round156.base

/-- Allocate from the completed-reply ledger, retaining the existing callCode. -/
def callCode (seed : Fin 1) (x : Public) (h : History) :=
  publishedCode (base h.replies.length) seed x h

def callRuns (x : Public) (h : History) := publishedRuns (base h.replies.length) x h

theorem call_provider : ChronologicalProviderFixed 1 (Round89.cellCount 18+75) callCode :=
  ⟨by omega,fun seed x h H => (published_provider (base h.replies.length)).2 seed x h H⟩

theorem call_law : ConditionalTableLawFixed (Round47.simulator callRuns) 1 callCode := by
  refine ⟨by omega,?_,?_⟩
  · intro x h
    simpa only [Round47.simulator,callRuns] using (published_law (base h.replies.length)).2.1 x h
  · intro x h f
    simpa only [Round47.simulator,callRuns,callCode] using (published_law (base h.replies.length)).2.2 x h f

theorem call_sourceBudget : Round71.SourceOpeningBudget callCode :=
  fun seed x h H => published_sourceBudget (base h.replies.length) seed x h H

theorem call_classified : Round89.HonestRunsClassified callCode := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro seed x h H
    exact (published_classified (base h.replies.length)).1.1.1.1 seed x h H
  · intro seed x h H
    exact (published_classified (base h.replies.length)).1.1.1.2 seed x h H
  · intro seed x h H
    exact (published_classified (base h.replies.length)).1.1.2 seed x h H
  · intro seed x h H
    exact (published_classified (base h.replies.length)).1.2 seed x h H
  · intro seed x h H i a v
    exact (published_classified (base h.replies.length)).2 seed x h H i a v

/-- Uniform-tree reuse preserves its one structured identity. -/
theorem indexed_ids (b : Leaf) (H : Bytes → State) (root : State) (n i off : Nat)
    (e : SEvent) (mem : e ∈ indexedEvents b H root n i off)
    (id : CommitmentId) (carried : id ∈ Round95.eventIds e) : id = b.instanceId := by
  induction n generalizing i off with
  | zero =>
    have eq := List.mem_singleton.mp mem
    subst e
    simpa only [Round95.eventIds,List.mem_singleton,indexedLeaf,Round89.uniformLeaf] using carried
  | succ n ih =>
    rcases List.mem_append.mp mem with child | last
    · rcases List.mem_append.mp child with left | right
      · exact ih (2*i) off left
      · exact ih (2*i+1) (off+Round89.cellCount n) right
    · have eq := List.mem_singleton.mp last
      subst e
      simpa only [Round95.eventIds,List.mem_singleton,indexedLeaf,Round89.uniformLeaf] using carried

theorem joint_ids (b : Leaf) (H : Bytes → State) (n : Nat) (x : Public)
    (id : CommitmentId) (carried : Round95.Carries (jointRun b n H x) id) :
    id = b.instanceId := by
  obtain ⟨e,mem,carried⟩ := carried
  simp only [jointRun,Round87.extend,List.mem_append] at mem
  rcases mem with tree | ordinary
  · simp only [indexedRun,List.mem_append,List.mem_singleton] at tree
    rcases tree with tree | rfl
    · exact indexed_ids b H _ n 0 0 e tree id carried
    · simpa [Round95.eventIds] using carried
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp ordinary
    simp [Round95.eventIds] at carried

theorem call_ids (H : Bytes → State) (h : History) (id : CommitmentId)
    (carried : Round95.Carries (eval H (callCode 0 Round155.fixedPublic h)).2.privateRun id) :
    id.attempt = h.replies.length := by
  have ev := source_eval (base h.replies.length) 18 0 H Round155.fixedPublic
    Round155.fixed_public_source h
  change Round95.Carries (eval H (publishedCodeAt (base h.replies.length) 18 0
    Round155.fixedPublic h)).2.privateRun id at carried
  rw [ev] at carried
  exact congrArg CommitmentId.attempt (joint_ids (base h.replies.length) H 18 _ id carried)

theorem call_base_salts_distinct : (base 0).salt ≠ (base 1).salt := Round156.base_salts_distinct

#print axioms call_provider
#print axioms call_law
#print axioms call_sourceBudget
#print axioms call_classified
#print axioms indexed_ids
#print axioms joint_ids
#print axioms call_ids
#print axioms call_base_salts_distinct
end AspisRR.Round157
end
