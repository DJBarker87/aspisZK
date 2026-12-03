import AspisRR329Obstruction

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round329
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round323 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326

open AspisRR.Round327

/-- Earliest read in any nonempty address family in an arbitrary typed trace.
All four origins are retained. The stopped program returns the strict prefix,
including only completed calls, before executing this read. -/
theorem earliest_cut {O Block : Type} [Nonempty Block]
    (H : Bytes → State) (T : Trace SRun O) (address : Block → Bytes)
    (recorded : ∀ b, Read (run H T).1 (address b)) :
    ∃ (d : Block) (j : Nat) (f : Round72.QueryCut),
      (Round72.cuts H T [] [])[j]? = some f ∧
      f.address = address d ∧ f.answer = H (address d) ∧
      f.beforeLog.length = j ∧
      (run H T).2.2.1[j]? = some f.origin ∧
      (∀ b i, i < j → ∀ value, (run H T).1[i]? ≠ some (address b,value)) ∧
      (eval H (Round105.prefixProgram j T [] [])).2 =
        some (Round105.prefixOfCut f) ∧
      (∃ tail, (run H T).1 = f.beforeLog ++ (f.address,f.answer)::tail) ∧
      (∃ later, (run H T).2.2.2 = f.beforeCalls ++ later) := by
  obtain ⟨d,minimal⟩ := Round100.earliest_index (fun b => firstIdx (address b) (run H T).1)
  obtain ⟨value,read⟩ := Round95.firstIdx_read _ _ (recorded d)
  obtain ⟨f,atCut,addr,answer,len,origin,log,calls⟩ :=
    Round73.read_attachment H T _ _ value read
  have valueEq : value = H (address d) := by
    have mem := List.mem_of_getElem? read
    rw [congrArg Prod.fst (run_projection H T)] at mem
    exact FS.eval_consistent H _ _ mem
  refine ⟨d,firstIdx (address d) (run H T).1,f,atCut,addr,
    answer.trans valueEq,len,origin,?_,?_,?_,calls⟩
  · intro b i before value hit
    exact Round95.firstIdx_fresh (run H T).1 (address b) i
      (lt_of_lt_of_le before (minimal b)) (address b,value) hit rfl
  · rw [show (eval H (Round105.prefixProgram (firstIdx (address d) (run H T).1) T [] [])).2 =
      ((Round72.cuts H T [] [])[firstIdx (address d) (run H T).1]?).map Round105.prefixOfCut from
        Round105.prefixProgram_eval H T _ [] [],atCut]
    rfl
  · simpa only [addr,answer] using log

/-- The all-eight first read is fresh at its own address in the strict prefix.
This applies to each origin, including earlier verifier passes. -/
theorem earliest_prefix_fresh {O Block : Type}
    (H : Bytes → State) (T : Trace SRun O) (address : Block → Bytes)
    (d : Block) (j : Nat) (f : Round72.QueryCut)
    (atCut : (Round72.cuts H T [] [])[j]? = some f)
    (selected : f.address = address d)
    (earliest : ∀ b i, i < j → ∀ value,
      (run H T).1[i]? ≠ some (address b,value)) :
    ∀ value, (f.address,value) ∉ f.beforeLog := by
  intro value member
  obtain ⟨i,atRead⟩ := List.mem_iff_getElem?.mp member
  have bounds := (List.getElem?_eq_some_iff.mp atRead).1
  have len := (Round73.indexed_cut H T [] [] j f atCut).1
  obtain ⟨tail,whole⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).1
  have actual : (run H T).1[i]? = some (address d,value) := by
    simp only [List.nil_append] at whole
    rw [whole,List.getElem?_append_left bounds,← selected]
    exact atRead
  simp only [List.length_nil,Nat.zero_add] at len
  exact earliest d i (by omega) value actual

#print axioms earliest_cut
#print axioms earliest_prefix_fresh
end AspisRR.Round329
end
