import E2EHarvestLayoutPrompt
set_option autoImplicit false
noncomputable section
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (Tape Model)


open AspisE2E.HarvestLimit AspisE2E.CampaignConservation


open AspisRefine.Payment AspisRefine AspisE2E.PortH.G3


open AspisE2E.PortH.G1.ReplyCut
open Aeneas.Std (Result)

variable (dc : DataCells) (lc : LamportCells)

open AspisX2

attribute [local instance] Classical.propDecidable

/-- Oracle-independent admission for an individual call. Preserve the
original call, including its accounts, even when preparation later aborts. -/
def admitted : ShaCall Unit → Prop
  | .terminal c => ∃ inputs layout,
      pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs) ∧
      Placed c inputs layout
  | .direct ix infos => loadedWire dc lc (.direct ix infos) ≠ none

def layoutSlots (fs : List (ShaFrame Unit)) :=
  (fs.map ShaFrame.call).filter (fun c => decide (admitted dc lc c))

theorem active_admitted (H : Oracle) (c : ShaCall Unit)
    (active : c.poolHistory H ≠ [] ∨ (eval H (shaCallCut dc lc c)).2.context ≠ none) :
    admitted dc lc c := by
  have present : loadedWire dc lc c ≠ none := by
    intro absent
    obtain ⟨a,b⟩ := no_load_no_queries dc lc H c absent
    exact active.elim (fun h => h a) (fun h => h b)
  cases c with
  | direct => exact present
  | terminal t =>
    rcases AspisE2E.PoolCostF.result_trichotomy
        (pair_forest.load_terminal_inputs_v1 t.pool t.accounts t.data) with
      ⟨out, loaded⟩ | ⟨err, failed⟩ | diverged
    · cases out with
      | Ok inputs =>
        simp only [ShaCall.poolHistory,TerminalCall.poolHistory,shaCallCut,terminalCut,
          loaded,Result.match.ok] at active
        obtain ⟨layout,h⟩ := active.elim (read_requires_layout H t inputs)
          (prompt_requires_layout dc lc H t inputs)
        exact ⟨inputs,layout,loaded,h⟩
      | Err e => exact absurd (by simp only [loadedWire,loaded,Result.match.ok]) present
    · exact absurd (by simp only [loadedWire,failed,Result.match.fail]) present
    · exact absurd (by simp only [loadedWire,diverged,Result.match.div]) present

theorem slot_accounting (H : Oracle) (fs : List (ShaFrame Unit)) :
    (fs.map (ownAndPrep H)).sum ≤
      (fs.map (fun f => f.own.length)).sum + 2 * (layoutSlots dc lc fs).length ∧
    (fs.map (prompt dc lc H)).sum ≤ (layoutSlots dc lc fs).length ∧
    (layoutSlots dc lc fs).length ≤ (loadedWires dc lc fs).length := by
  induction fs with
  | nil => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | cons f fs ih =>
    have slots : layoutSlots dc lc (f::fs) =
        if admitted dc lc f.call then f.call :: layoutSlots dc lc fs else layoutSlots dc lc fs := by
      simp only [layoutSlots,List.map_cons,List.filter_cons,decide_eq_true_eq]
    have wires : loadedWires dc lc (f::fs) =
        (loadedWire dc lc f.call).toList ++ loadedWires dc lc fs := by
      simp only [loadedWires, List.filterMap_cons]
      cases loadedWire dc lc f.call <;> rfl
    rw [slots,wires,List.length_append]
    simp only [List.map_cons,List.sum_cons]
    unfold ownAndPrep prompt at *
    by_cases h : admitted dc lc f.call
    · have load : loadedWire dc lc f.call ≠ none := by
        generalize f.call = c at h ⊢
        cases c with
        | direct => exact h
        | terminal t =>
          obtain ⟨inputs,_,loaded,_⟩ := h
          rw [loadedWire,loaded,Result.match.ok]
          exact Option.some_ne_none _
      have pre := (shaCallCut_exact dc lc H f.call).2.2
      rw [(shaCallCut_exact dc lc H f.call).2.1] at pre
      have lim : (f.call.poolHistory H).length ≤ 2 :=
        pre.trans (by cases f.call.isPool <;> decide)
      obtain ⟨w,eq⟩ := Option.ne_none_iff_exists'.mp load
      simp only [ite_eq_left h,eq,Option.toList_some,List.length_cons,List.length_nil]
      cases (eval H (shaCallCut dc lc f.call)).2.context <;>
        simp only [Option.toList_none, Option.toList_some, List.length_cons, List.length_nil] <;> omega
    · have empty := mt (active_admitted dc lc H f.call) h
      simp only [not_or,not_not] at empty
      simp only [ite_eq_right h,empty.1,empty.2,Option.toList_none,List.length_nil]
      omega

#print axioms active_admitted
#print axioms slot_accounting
end AspisE2E.Interactive
