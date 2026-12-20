import F2NightSimulatorWork
import AspisRRFixCSwap

/-! The simulator journal counts attempted entries, including entries refused
because an address has been read or already patched. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night
open HonestCall HonestCall.Rev2
open AspisRR.RealHidden (preTrace)
open AspisRR.BlitzGlue (callPatch CallStart)

variable {Public Request Publication Q A Ctx : Type} [DecidableEq Q]

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

theorem simPhase_patchAttempts (i : Nat) (a : CallStart Public Request Q A Ctx SimStore Seed) :
    journalUnits .patchAttempt ((simPhaseCall RP i a.context a.request a.statement
      a.store a.samplerCoins a.codeCoins).runFrom a.oracle a.state).journal =
      (callPatch RP i a).length := by
  rw [simulator_journalUnits]
  simp only [reduceCtorEq, ite_false, ite_true, Nat.zero_add, callPatch, preTrace, runFrom_bind, PTrace.runFrom]

theorem install_refusedAttempts :
    let s : OracleState Bool Unit := ⟨[], [(true, .requester)]⟩
    let result := install 0 [(true, ()), (false, ()), (false, ())] s
    result.2 = [.patch 0 true () (.readBefore .requester), .patch 0 false () .installed,
      .patch 0 false () (.patchedBefore 0)] ∧
    journalUnits .patchAttempt (result.2.map (Sum.inr (α := Entry Unit Unit Unit Bool Unit Unit))) = 3 ∧
    result.1.patches.length = 1 := by
  exact ⟨rfl, rfl, rfl⟩

#print axioms simPhase_patchAttempts
#print axioms install_refusedAttempts
end AspisE2E.F2Night
