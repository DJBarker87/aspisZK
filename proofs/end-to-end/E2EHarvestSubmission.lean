import E2EHarvestAbortAccounts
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
abbrev WireData := Aeneas.Std.Slice Aeneas.Std.U8

/-- Keep the submitted instruction bytes with multiplicity, independently
of the verdict or later transaction commit. -/
def loadedWire : ShaCall Unit → Option WireData
  | .terminal c =>
    match (pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data).match with
    | .ok (.Ok _) => some c.data
    | .ok (.Err _) => none
    | .vis (.fail _) _ => none
    | .div => none
  | .direct ix infos =>
    match (paymentOwnedEntry (paymentCpiEntry dc lc infos)).match with
    | .ok _ => some ix.data.slice
    | .vis (.fail _) _ => none
    | .div => none

theorem no_load_no_queries (H : Oracle) (c : ShaCall Unit)
    (absent : loadedWire dc lc c = none) :
    c.poolHistory H = [] ∧ (eval H (shaCallCut dc lc c)).2.context = none := by
  cases c with
  | terminal t =>
    rcases AspisE2E.PoolCostF.result_trichotomy
        (pair_forest.load_terminal_inputs_v1 t.pool t.accounts t.data) with
      ⟨out, loaded⟩ | ⟨err, failed⟩ | diverged
    · cases out with
      | Ok inputs => simp only [loadedWire, loaded, Result.match.ok, reduceCtorEq] at absent
      | Err err =>
        simp only [ShaCall.poolHistory, TerminalCall.poolHistory, shaCallCut, terminalCut,
          loaded, Result.match.ok, eval, FeedbackCut.context, and_self]
    · simp only [ShaCall.poolHistory, TerminalCall.poolHistory, shaCallCut, terminalCut,
        failed, Result.match.fail, eval, FeedbackCut.context, and_self]
    · simp only [ShaCall.poolHistory, TerminalCall.poolHistory, shaCallCut, terminalCut,
        diverged, Result.match.div, eval, FeedbackCut.context, and_self]
  | direct ix infos =>
    rcases AspisE2E.PoolCostF.result_trichotomy (paymentOwnedEntry (paymentCpiEntry dc lc infos)) with
      ⟨⟨owned, clock⟩, snapshot⟩ | ⟨err, failed⟩ | diverged
    · simp only [loadedWire, snapshot, Result.match.ok, reduceCtorEq] at absent
    · simp only [ShaCall.poolHistory, shaCallCut, directCut, failed, Result.match.fail,
        eval, FeedbackCut.context, and_self]
    · simp only [ShaCall.poolHistory, shaCallCut, directCut, diverged, Result.match.div,
        eval, FeedbackCut.context, and_self]

def loadedWires (fs : List (ShaFrame Unit)) :=
  fs.filterMap fun f => loadedWire dc lc f.call

theorem loaded_accounting (H : Oracle) (fs : List (ShaFrame Unit)) :
    (fs.map (ownAndPrep H)).sum ≤
      (fs.map (fun f => f.own.length)).sum + 2 * (loadedWires dc lc fs).length ∧
    (fs.map (prompt dc lc H)).sum ≤ (loadedWires dc lc fs).length := by
  induction fs with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons f fs ih =>
    have h : loadedWires dc lc (f::fs) =
        (loadedWire dc lc f.call).toList ++ loadedWires dc lc fs := by
      simp only [loadedWires, List.filterMap_cons]
      cases loadedWire dc lc f.call <;> rfl
    rw [h, List.length_append]
    simp only [List.map_cons, List.sum_cons]
    have pre := (shaCallCut_exact dc lc H f.call).2.2
    rw [(shaCallCut_exact dc lc H f.call).2.1] at pre
    have lim : (f.call.poolHistory H).length ≤ 2 :=
      pre.trans (by cases f.call.isPool <;> decide)
    unfold ownAndPrep prompt at *
    cases load : loadedWire dc lc f.call with
    | none =>
      obtain ⟨p,q⟩ := no_load_no_queries dc lc H _ load
      simp only [p,q,Option.toList_none,List.length_nil]
      omega
    | some bytes =>
      simp only [Option.toList_some,List.length_cons,List.length_nil]
      cases (eval H (shaCallCut dc lc f.call)).2.context <;>
        simp only [Option.toList_none, Option.toList_some, List.length_cons, List.length_nil] <;> omega

#print axioms no_load_no_queries
#print axioms loaded_accounting
end AspisE2E.Interactive
