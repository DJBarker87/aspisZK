import AspisRRSalt94Terminal
import AspisRRSalt68Window
import AspisRRKS29Terminal
import AspisRR133HiddenLabelQuery

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt95
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open BinMerkle32Path AspisOneTx AspisRR.RoundSalt46
attribute [local instance] Classical.propDecidable

/-- Accepted nodeC terminal executions expose every opening and its path reads. -/
theorem accepted_paths (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) (H : Bytes → State)
    (accepted : (eval H (AspisRR.experiment D (RoundSalt68.terminal nodeC) P)).2.2 = true) :
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144),
      parseSummed (eval H P).2.forgery.stored = some p ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ a ∈ (leaf p kind pos :: RoundKS23.trace path (H (leaf p kind pos)) H),
            (a,H a) ∈ (eval H (AspisRR.experiment D (RoundSalt68.terminal nodeC) P)).1 := by
  let F := Round51.forgeryProgram P
  have projection : eval H (AspisR33.HitMass.original D (RoundKS14.decision RoundKS14.separatedNode) F) =
      let r := eval H (AspisRR.experiment D (RoundSalt68.terminal nodeC) P)
      (r.1,(r.2.1.forgery,r.2.2)) := by
    simp only [AspisR33.HitMass.original, F, Round51.forgeryProgram,
      AspisRR.experiment, RoundSalt68.terminal_nodeC, eval_bind, eval, List.append_nil]
  have ok : (eval H (AspisR33.HitMass.original D (RoundKS14.decision RoundKS14.separatedNode) F)).2.2 = true := by
    rw [projection]
    exact accepted
  obtain ⟨p,q,parsed,_,paths⟩ := RoundKS29.accepted_paths_terminal D F H ok
  have stored : (AspisR33.Run.input F H).stored = (eval H P).2.forgery.stored := by
    simp only [AspisR33.Run.input,F,Round51.forgeryProgram,eval_bind,eval]
  refine ⟨p,q,?_,?_⟩
  · rw [← stored]
    exact (AspisOneTx.parsedS _ _ p parsed).1
  · intro kind hk pos hp
    obtain ⟨path,root,reads⟩ := paths kind hk pos hp
    refine ⟨path,root,?_⟩
    intro a ha
    have read := reads a ha
    rw [projection] at read
    obtain ⟨av,mem,eq⟩ := List.mem_map.mp read
    have consistent := FS.eval_consistent H _ av mem
    have pair : av = (a,H a) := Prod.ext eq (consistent.trans (congrArg H eq))
    simpa only [pair] using mem

#print axioms accepted_paths
end AspisRR.RoundSalt95
end
