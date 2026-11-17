import AspisRR51HistoricalPath
import AspisR33Run

/-! Accepted paths come from the fixed R33 terminal decision, and their
recorded inputs belong to the full RR execution log. Model result only. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round51
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open AspisOneTx
open Round50

/-- Project the actual forgery, retaining every preceding query. -/
def forgeryProgram (P : Program Bytes State Outcome) : Prover :=
  bind P (fun o => .done o.forgery)

theorem accepted_projection (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) (H : Bytes → State) :
    AspisR33.Run.run40 D (forgeryProgram P) H =
      let r := eval H (AspisRR.experiment D AspisR33.dV_aspisR33 P)
      (r.1,(r.2.1.forgery,r.2.2)) := by
  simp only [AspisR33.Run.run40,AspisR33.HitMass.original,forgeryProgram,
    AspisRR.experiment,eval_bind,eval,List.append_nil]

/-- Every opened position in each accepted merged tree has its exact
18-slot path and all leaf/node addresses recorded in the actual RR log.
There is no supplied recorded-path premise. -/
theorem accepted_paths (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) (H : Bytes → State)
    (accepted : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 P)).2.2 = true) :
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144),
      parseSummed (eval H P).2.forgery.stored = some p ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          foldPath H path (H (leaf p kind pos)) = committedRoot p kind ∧
          RecordedInputs H (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 P)).1
            (BinMerkle32Leaf.fullTrace H path (leaf p kind pos)) := by
  let F := forgeryProgram P
  have accept40 : (AspisR33.Run.run40 D F H).2.2 = true := by
    rw [accepted_projection]
    exact accepted
  obtain ⟨_,_,p,q,_,parsed,query,merkle,_,_⟩ :=
    AspisR33.accepted_detailsSR33 _ _ _ H (AspisR33.Run.accepted40 D F H accept40)
  have stored : (AspisR33.Run.input F H).stored = (eval H P).2.forgery.stored := by
    simp only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval]
  refine ⟨p,q,?_,?_⟩
  · rw [← stored]
    exact (parsedS _ _ p parsed).1
  · intro kind kindBound pos posBound
    have member := merged_member p q kind kindBound
    have slotOK := short_accepted H _ merkle _ member
    obtain ⟨path,root,reads⟩ := slotB_path 22 (mergedCapacity kind) (mergedStart kind)
      (sortedAll q kind) H p q kind pos (sortedAll_mem q kind pos posBound) slotOK
    refine ⟨path,root,?_⟩
    intro a ha
    have inMerged := short_read H _ merkle _ member a (reads a ha)
    have inRun := AspisR33.Run.slots_read40 D F H accept40 p q parsed query a inMerged
    rw [accepted_projection] at inRun
    obtain ⟨av,mem,eq⟩ := List.mem_map.mp inRun
    have consistent : av.2 = H av.1 := FS.eval_consistent H _ av mem
    have pair : av = (a,H a) := Prod.ext eq (consistent.trans (congrArg H eq))
    rw [← pair]
    exact mem

#print axioms accepted_projection
#print axioms accepted_paths
end AspisRR.Round51
end
