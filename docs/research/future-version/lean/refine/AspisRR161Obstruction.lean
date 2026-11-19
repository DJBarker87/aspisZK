import AspisRR160Nonvacuity
import AspisRR120AliasDesign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round161
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- ReuseAt does not supply an owning save. This small diagnostic is not
claimed to be a complete END campaign. -/
theorem owner_gap (o : Outcome) (x : Public) (l : Leaf) :
    let z := Round56.testObservation o [(l.address,l.label)] [.simulator] [Round56.hidden x l]
    Round56.ReuseAt z {l.instanceId with attempt := l.instanceId.attempt+1} l.address ∧
    ¬ Round67.DuplicateHonestLeaf z := by
  intro z
  refine ⟨Round56.reuse_satisfier o x l,?_⟩
  have uniqueSave (t : Tree) (m : Leaf) (h : Round67.HonestSave z.2.2.2 t m) :
      t = .C1 ∧ m = l := by
    obtain ⟨v,mem,save⟩ := h
    have eq : v = Round56.hidden x l := by simpa [z,Round56.testObservation] using mem
    subst v
    simpa [Round49.Saved,Round56.hidden,Round47.replay] using save
  rintro ⟨t,u,a,b,ha,hb,ne,_⟩
  obtain ⟨rfl,rfl⟩ := uniqueSave t a ha
  obtain ⟨rfl,rfl⟩ := uniqueSave u b hb
  exact ne rfl

#print axioms owner_gap
end AspisRR.Round161
end
