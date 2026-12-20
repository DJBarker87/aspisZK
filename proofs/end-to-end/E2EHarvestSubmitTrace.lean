import E2EPortHG1MorningCampaignProofSlots
import E2EPortHG1MorningDriverWork
set_option autoImplicit false
noncomputable section

namespace AspisE2E.Interactive
open AspisRefine.Payment AspisRefine.Stage2
open AspisR1 AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.DriverWork
open AspisE2E.PortH.G1.ZeroRecovery (PermState QueryProgram)
open Aeneas.Std (Result)
attribute [local instance] Classical.propDecidable

variable (dc : DataCells) (lc : LamportCells)

def ticket (c : ShaCall Unit) := (proofSlot dc lc c).map (Prod.mk c)

theorem ticket_present (c : ShaCall Unit) :
    (ticket dc lc c).isSome = decide (admitted dc lc c) := by
  by_cases h : admitted dc lc c
  · obtain ⟨slot,eq⟩ := admitted_proofSlot dc lc c h
    simp only [ticket,eq,Option.map_some,Option.isSome_some,decide_eq_true h]
  rw [decide_eq_false h]
  unfold ticket
  cases c with
  | terminal t =>
    rcases AspisE2E.PoolCostF.result_trichotomy
        (AspisX2.pair_forest.load_terminal_inputs_v1 t.pool t.accounts t.data) with
      ⟨out,load⟩ | ⟨e,load⟩ | load
    · cases out with
      | Err _ => simp [proofSlot,load]
      | Ok inputs =>
        rcases AspisE2E.PoolCostF.result_trichotomy
            (AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity) with
          ⟨native,tested⟩ | ⟨e,tested⟩ | tested
        · rcases AspisE2E.PoolCostF.result_trichotomy
              (AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 t.pool t.accounts
                inputs.lane inputs.withdrawal inputs.has_fee native inputs.hints) with
            ⟨planned,eq⟩ | ⟨e,eq⟩ | eq
          · cases planned with
            | Ok layout => exact absurd ⟨inputs,layout,load,native,tested,eq⟩ h
            | Err _ => simp [proofSlot,load,tested,eq]
          all_goals simp [proofSlot,load,tested,eq]
        all_goals simp [proofSlot,load,tested]
    all_goals simp [proofSlot,load]
  | direct ix infos =>
    rcases AspisE2E.PoolCostF.result_trichotomy (paymentOwnedEntry (paymentCpiEntry dc lc infos)) with
      ⟨⟨owned, clock⟩,snap⟩ | ⟨e,snap⟩ | snap
    · exact absurd (by simp [admitted,loadedWire,snap]) h
    all_goals simp [proofSlot,snap]

structure SubmissionTrace where
  reads : ShaHistory
  slots : List (ShaCall Unit × ProofSlot)
  perms : PermHistory

variable {S : Type} (P : PermState → PermState)
    (choose : S → ShaHistory → Selection (ShaCall Unit))
    (update : S → (c : ShaCall Unit) → c.Answer → QueryProgram S)
    (H : Bytes → State)

/-- Select the account before running the call. Only the returned ABI
answer and selector reads determine later choices. No syscall log is used. -/
def submitTrace : Nat → S → ShaHistory → SubmissionTrace
  | 0, _, _ => ⟨[],[],[]⟩
  | n+1, s, own =>
    let a := eval H ((choose s own).counted P)
    let c := a.2.2
    let slot := ticket dc lc c
    let u := eval P (update s c (c.run dc lc H))
    let rest := submitTrace n u.2 (own ++ a.1)
    ⟨a.1 ++ rest.reads, slot.toList ++ rest.slots, a.2.1 ++ u.1 ++ rest.perms⟩

theorem submitTrace_exact (n : Nat) (s : S) (own : ShaHistory) :
    let run := (eval H (countedCampaign dc lc P choose update n s own)).2
    let trace := submitTrace dc lc P choose update H n s own
    trace.reads = run.1.flatMap ShaFrame.own ∧
    trace.slots = (run.1.map ShaFrame.call).filterMap (ticket dc lc) ∧
    trace.perms = run.2 := by
  induction n generalizing s own with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    dsimp only
    simp only [countedCampaign, submitTrace, eval_bind, OracleProgramRecording.eval_record,
      eval, List.flatMap_cons,List.map_cons,List.filterMap_cons]
    rw [OracleProgramRecording.eval_record]
    generalize eval H ((choose s own).counted P) = a
    rw [(ShaCall.canonicalProgram_spec dc lc H a.2.2).1]
    obtain ⟨reads,slots,perms⟩ := ih (eval P (update s a.2.2 (a.2.2.run dc lc H))).2 (own ++ a.1)
    rw [reads, slots, perms]
    cases ticket dc lc a.2.2 <;> exact ⟨rfl,rfl,rfl⟩

theorem tickets_calls (cs : List (ShaCall Unit)) :
    (cs.filterMap (ticket dc lc)).map Prod.fst =
      cs.filter (fun c => decide (admitted dc lc c)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.filterMap_cons,List.filter_cons,← ticket_present]
    unfold ticket at *
    cases proofSlot dc lc c <;> simp only [Option.map_none,Option.map_some,Option.isSome_none,
      Option.isSome_some,Bool.false_eq_true,ite_false,ite_true,List.map_cons,ih]

theorem submission_projection (n : Nat) (s : S) :
    let fs := (eval H (projectedDriver dc lc choose update n s)).2
    let trace := submitTrace dc lc R0P.poseidonPermutation choose update H n s []
    (fs.map (fun f => f.own.length)).sum = trace.reads.length ∧
    layoutSlots dc lc fs = trace.slots.map Prod.fst ∧
    ownCharge dc lc choose update n s H = trace.perms.length := by
  dsimp only
  rw [projectedDriver_exact]
  obtain ⟨reads,slots,perms⟩ := submitTrace_exact dc lc R0P.poseidonPermutation choose update H n s []
  rw [reads,slots,perms,tickets_calls,List.length_flatMap]
  exact ⟨rfl,rfl,rfl⟩

#print axioms submission_projection
#print axioms submitTrace_exact
#print axioms tickets_calls
end AspisE2E.Interactive
