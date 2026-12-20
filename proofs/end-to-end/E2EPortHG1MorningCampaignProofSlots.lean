import E2EHarvestLayoutSlots
import E2EPortHG1MorningDirectProof

set_option autoImplicit false
noncomputable section

namespace AspisE2E.Interactive

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisRefine.Payment AspisRefine.Stage2
open AspisE2E.PortH.G1.ProofLayout AspisE2E.PortH.G1.ReplyCut
open AspisE2E.PortH.Night.Sha

attribute [local instance] Classical.propDecidable

abbrev ProofSlot := Usize × solana_account_info.AccountInfo

private def keepProof (infos : Slice solana_account_info.AccountInfo) (index : Usize) : Option ProofSlot :=
  match (Slice.index_usize infos index).match with
  | .ok account => some (index, account)
  | .vis (.fail _) _ => none
  | .div => none

/-- Select the proof account using the same loader, native test and layout
planner as Pool preparation, or the same ABI snapshot as a direct call. -/
def proofSlot (dc : DataCells) (lc : LamportCells) : ShaCall Unit → Option ProofSlot
  | .terminal t =>
    match (pair_forest.load_terminal_inputs_v1 t.pool t.accounts t.data).match with
    | .ok (.Ok inputs) =>
      match (vault.is_native_sol_identity_v1 inputs.master.identity).match with
      | .ok native =>
        match (pair_forest.plan_pair_forest_spend_layout_v1 t.pool t.accounts inputs.lane
            inputs.withdrawal inputs.has_fee native inputs.hints).match with
        | .ok (.Ok layout) => keepProof t.accounts layout.proof_index
        | .ok (.Err _) | .vis (.fail _) _ | .div => none
      | .vis (.fail _) _ | .div => none
    | .ok (.Err _) | .vis (.fail _) _ | .div => none
  | .direct _ infos =>
    match (paymentOwnedEntry (paymentCpiEntry dc lc infos)).match with
    | .ok _ => keepProof infos 0#usize
    | .vis (.fail _) _ => none
    | .div => none

theorem proofSlot_terminal (dc : DataCells) (lc : LamportCells) (t : TerminalCall Unit)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (loaded : pair_forest.load_terminal_inputs_v1 t.pool t.accounts t.data = .ok (.Ok inputs))
    (placed : Placed t inputs layout) :
    ∃ account, Slice.index_usize t.accounts layout.proof_index = .ok account ∧
      proofSlot dc lc (.terminal t) = some (layout.proof_index, account) := by
  obtain ⟨native, nativeTest, planned⟩ := placed
  obtain ⟨account, read, _⟩ :=
    spend_layout_proof_read t.pool t.accounts inputs.lane inputs.withdrawal
      inputs.has_fee native inputs.hints layout planned
  exact ⟨account, read, by simp [proofSlot, loaded, nativeTest, planned, keepProof, read]⟩

theorem proofSlot_direct (dc : DataCells) (lc : LamportCells) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (c : EntryContext)
    (present : (directCut dc lc ix infos).context = some c) :
    ∃ account, Slice.index_usize infos 0#usize = .ok account ∧
      proofSlot dc lc (.direct ix infos) = some (0#usize, account) := by
  obtain ⟨account, read, snapshot, _, _⟩ := directCut_proof_account dc lc ix infos c present
  exact ⟨account, read, by simp [proofSlot, snapshot, keepProof, read]⟩

theorem admitted_proofSlot (dc : DataCells) (lc : LamportCells) (c : ShaCall Unit)
    (admit : admitted dc lc c) : ∃ slot, proofSlot dc lc c = some slot := by
  cases c with
  | terminal t =>
    obtain ⟨inputs, layout, loaded, placed⟩ := admit
    obtain ⟨account, _, picked⟩ := proofSlot_terminal dc lc t inputs layout loaded placed
    exact ⟨(layout.proof_index, account), picked⟩
  | direct ix infos =>
    rcases AspisE2E.PoolCostF.result_trichotomy (paymentOwnedEntry (paymentCpiEntry dc lc infos)) with
      ⟨⟨owned, clock⟩, snapshot⟩ | ⟨_, failed⟩ | diverged
    · obtain ⟨account, _, picked⟩ := proofSlot_direct dc lc ix infos _
        (directCut_context dc lc ix infos owned clock snapshot)
      exact ⟨(0#usize, account), picked⟩
    · exact absurd (by simp [loadedWire, failed]) admit
    · exact absurd (by simp [loadedWire, diverged]) admit

/-- Each selected call carries its actual proof slot. The original call
is retained so campaign positions can be read back without merging
calls that happen to use the same account. -/
def proofSlots (dc : DataCells) (lc : LamportCells) (fs : List (ShaFrame Unit)) :
    List (ShaCall Unit × ProofSlot) :=
  (layoutSlots dc lc fs).filterMap (fun c => (proofSlot dc lc c).map (Prod.mk c))

theorem proofSlots_calls (dc : DataCells) (lc : LamportCells) (fs : List (ShaFrame Unit)) :
    (proofSlots dc lc fs).map Prod.fst = layoutSlots dc lc fs := by
  have admittedMem : ∀ c ∈ layoutSlots dc lc fs, admitted dc lc c := by
    intro c mem
    have keep := (List.mem_filter.mp mem).2
    exact of_decide_eq_true keep
  unfold proofSlots
  generalize layoutSlots dc lc fs = calls at admittedMem ⊢
  induction calls with
  | nil => rfl
  | cons c tail ih =>
    obtain ⟨slot, picked⟩ := admitted_proofSlot dc lc c (admittedMem c List.mem_cons_self)
    rw [List.filterMap_cons, picked]
    simp only [Option.map_some, List.map_cons]
    exact congrArg (List.cons c) (ih fun call mem => admittedMem call (List.mem_cons_of_mem c mem))

#print axioms proofSlot_terminal
#print axioms proofSlot_direct
#print axioms proofSlots_calls
end AspisE2E.Interactive
