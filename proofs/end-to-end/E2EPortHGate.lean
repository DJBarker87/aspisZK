import E2EPortH2Tree

/-!
# E2EPortHGate — the nested-Pool gate is host-independent

`NestedPoolGateS sp` (the generated copy of `NestedPoolGate` over `RuntimePoolNestedOutcome15At7S sp`)
implies the original `NestedPoolGate`: a nested Pool call (stack height `≠` transaction level) is
rejected by `processor.require_transaction_level_invocation_v1` before dispatch for every terminal
spec (`processAt7_stackHeight_eq_topS`), so both rows can only hold with `success = false`.  The ported
sequence induction (`E2EPortH3Bound`) therefore reuses M-F1-6's `nonPool_preserves_tree_inv` unchanged.

No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.State.Runtime6 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Payment AspisRefine.Pool AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.State.Log5 AspisRefine.State.Fold8
open AspisE2E.ForestBase

theorem nestedPoolGateS_orig {sp : TerminalSpec} (pool : solana_pubkey.Pubkey) :
    ∀ t : Execution21, AspisE2E.ForestBase.PortS.NestedPoolGateS sp pool t → NestedPoolGate pool t
  | .atom _ _, _ => by unfold NestedPoolGate; trivial
  | .seq x y, h => by
    unfold AspisE2E.ForestBase.PortS.NestedPoolGateS at h
    unfold NestedPoolGate
    exact ⟨nestedPoolGateS_orig pool x h.1, nestedPoolGateS_orig pool y h.2⟩
  | .call ix infos sg b a s body, h => by
    unfold AspisE2E.ForestBase.PortS.NestedPoolGateS at h
    unfold NestedPoolGate
    refine ⟨fun hProg => ?_, nestedPoolGateS_orig pool body h.2⟩
    obtain ⟨env, height, top, hStack, hTop, hNe, hRow⟩ := h.1 hProg
    refine ⟨env, height, top, hStack, hTop, hNe, ?_⟩
    unfold AspisX2.PortS.RuntimePoolNestedOutcome15At7S at hRow
    unfold AspisContracts.RuntimePoolNestedOutcome15At7
    intro hProg' hStack' hTop' hNe' hSucc
    exact absurd (hRow hProg' hStack' hTop' hNe' hSucc) (fun hProc => hNe (Result.ok_injective
      (hStack.symm.trans (AspisRefine.Pool.InvocationEnv7.PortS.processAt7_stackHeight_eq_topS
        env pool infos ix.data.slice top hTop hProc))))

#print axioms nestedPoolGateS_orig

end AspisE2E.PortH
