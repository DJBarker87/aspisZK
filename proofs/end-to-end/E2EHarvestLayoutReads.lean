import E2EHarvestSubmission
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.Night.Sha
open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

private theorem read_after_lift {α β : Type} (digest : Parts → Result DigestBytes)
    (r : Result α) (k : α → Trace β)
    (read : (eval digest (Trace.bind (Trace.lift r) k)).1 ≠ []) :
    ∃ a, r = .ok a ∧ (eval digest (k a)).1 ≠ [] := by
  rcases AspisE2E.PoolCostF.result_trichotomy r with ⟨a,rfl⟩ | ⟨e,rfl⟩ | h
  · exact ⟨a,rfl,read⟩
  · exact absurd rfl read
  · rw [h] at read
    exact absurd rfl read

def Placed (c : TerminalCall Unit) (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1) : Prop :=
  ∃ native,
    vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧
    pair_forest.plan_pair_forest_spend_layout_v1 c.pool c.accounts inputs.lane
      inputs.withdrawal inputs.has_fee native inputs.hints = .ok (.Ok layout)

theorem read_requires_layout (H : Oracle) (c : TerminalCall Unit)
    (inputs : pair_forest.TerminalInputsV1)
    (read : c.preparation H inputs ≠ []) : ∃ layout, Placed c inputs layout := by
  unfold TerminalCall.preparation prepareTrace32Reads at read
  rw [reads_bind_lift] at read
  have nonempty : (eval (sharedDigest H)
      (prepareTerminal (AspisRefine.Pool.Logged28.logged c.inst)
        c.pool c.accounts inputs c.rent (c.runtime, []))).1 ≠ [] := by
    intro h
    exact read (by rw [h]; rfl)
  unfold prepareTerminal at nonempty
  obtain ⟨_,_,first⟩ := read_after_lift _ _ _ nonempty
  obtain ⟨native,identity,second⟩ := read_after_lift _ _ _ first
  obtain ⟨res,planned,third⟩ := read_after_lift _ _ _ second
  cases res with
  | Ok layout => exact ⟨layout,native,identity,planned⟩
  | Err e =>
    obtain ⟨cf,branch,fourth⟩ := read_after_lift _ _ _ third
    cases cf with
    | Continue _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
    | Break _ =>
      obtain ⟨_,_,last⟩ := read_after_lift _ _ _ fourth
      exact absurd rfl last

#print axioms read_requires_layout
end AspisE2E.PortH.Night.Sha
