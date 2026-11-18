import AspisRR156End
import AspisRR155Average

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round156
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

def base (attempt : Nat) : Leaf :=
  {Round155.fixedBase with
    instanceId := ⟨attempt,0⟩
    salt := fun _ => if attempt = 0 then 0 else 1}

/-- Allocate from the completed-reply ledger, retaining the existing code. -/
def code (seed : Fin 1) (x : Public) (h : History) :=
  Round155.publishedCode (base h.replies.length) seed x h

def runs (x : Public) (h : History) := Round155.publishedRuns (base h.replies.length) x h

theorem provider : ChronologicalProviderFixed 1 (Round89.cellCount 18+75) code :=
  ⟨by omega,fun seed x h H => (Round155.published_provider (base h.replies.length)).2 seed x h H⟩

theorem law : ConditionalTableLawFixed (Round47.simulator runs) 1 code := by
  refine ⟨by omega,?_,?_⟩
  · intro x h
    simpa only [Round47.simulator,runs] using (Round155.published_law (base h.replies.length)).2.1 x h
  · intro x h f
    simpa only [Round47.simulator,runs,code] using (Round155.published_law (base h.replies.length)).2.2 x h f

theorem sourceBudget : Round71.SourceOpeningBudget code :=
  fun seed x h H => Round155.published_sourceBudget (base h.replies.length) seed x h H

theorem classified : Round89.HonestRunsClassified code := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro seed x h H
    exact (Round155.published_classified (base h.replies.length)).1.1.1.1 seed x h H
  · intro seed x h H
    exact (Round155.published_classified (base h.replies.length)).1.1.1.2 seed x h H
  · intro seed x h H
    exact (Round155.published_classified (base h.replies.length)).1.1.2 seed x h H
  · intro seed x h H
    exact (Round155.published_classified (base h.replies.length)).1.2 seed x h H
  · intro seed x h H i a v
    exact (Round155.published_classified (base h.replies.length)).2 seed x h H i a v

/-- Uniform-tree reuse preserves its one structured identity. -/
theorem uniform_ids (b : Leaf) (H : Bytes → State) (root : State) (n i off : Nat)
    (e : SEvent) (mem : e ∈ Round89.uniformEvents b H root n i off)
    (id : CommitmentId) (carried : id ∈ Round95.eventIds e) : id = b.instanceId := by
  induction n generalizing i off with
  | zero =>
    have eq := List.mem_singleton.mp mem
    subst e
    simpa only [Round95.eventIds,List.mem_singleton,Round89.uniformLeaf] using carried
  | succ n ih =>
    rcases List.mem_append.mp mem with child | last
    · rcases List.mem_append.mp child with left | right
      · exact ih (2*i) off left
      · exact ih (2*i+1) (off+Round89.cellCount n) right
    · have eq := List.mem_singleton.mp last
      subst e
      simpa only [Round95.eventIds,List.mem_singleton,Round89.uniformLeaf] using carried

theorem joint_ids (b : Leaf) (H : Bytes → State) (n : Nat) (x : Public)
    (id : CommitmentId) (carried : Round95.Carries (Round89.jointRun b n H x) id) :
    id = b.instanceId := by
  obtain ⟨e,mem,carried⟩ := carried
  simp only [Round89.jointRun,Round87.extend,List.mem_append] at mem
  rcases mem with tree | ordinary
  · simp only [Round89.uniformRun,List.mem_append,List.mem_singleton] at tree
    rcases tree with tree | rfl
    · exact uniform_ids b H _ n 0 0 e tree id carried
    · simpa [Round95.eventIds] using carried
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp ordinary
    simp [Round95.eventIds] at carried

theorem code_ids (H : Bytes → State) (h : History) (id : CommitmentId)
    (carried : Round95.Carries (eval H (code 0 Round155.fixedPublic h)).2.privateRun id) :
    id.attempt = h.replies.length := by
  have ev := Round155.source_eval (base h.replies.length) 18 0 H Round155.fixedPublic
    Round155.fixed_public_source h
  change Round95.Carries (eval H (Round155.publishedCodeAt (base h.replies.length) 18 0
    Round155.fixedPublic h)).2.privateRun id at carried
  rw [ev] at carried
  exact congrArg CommitmentId.attempt (joint_ids (base h.replies.length) H 18 _ id carried)

theorem base_salts_distinct : (base 0).salt ≠ (base 1).salt := by
  intro eq
  have point :=  congrFun eq (0 : Fin 32)
  norm_num [base] at point

#print axioms provider
#print axioms law
#print axioms sourceBudget
#print axioms classified
#print axioms uniform_ids
#print axioms joint_ids
#print axioms code_ids
#print axioms base_salts_distinct
end AspisRR.Round156
end
