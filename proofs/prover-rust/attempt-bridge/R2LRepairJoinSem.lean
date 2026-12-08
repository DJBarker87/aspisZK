import R2LRepairJoinModel

/-!
# Semantic-success inversion (`R2LRepairJoinSem`)

`semanticCode_success_inv`: a successful semantic run exposes the raw helper output and the padded
helper column it succeeded with (the facts required by `s57ColumnsModel_eq_columnsAt23` and
`semantic_columns_eq_model_cols`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Repair

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Model

attribute [local instance] Classical.propDecidable Classical.decEq

theorem semanticCode_success_inv (x : Public) (H : Hash) (a : Nat) (c : Coins) (store : Store)
    (r : Ready) (s : State) (prior : List EEvent) (helper : Semantic.Helper)
    (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (h : (eval H (semanticCode x a c store r s prior helper pad enc mask)).2.outcome =
      .success sem) :
    ∃ raw, helper sem.lambda sem.chi = .ok raw ∧ pad raw = .ok sem.helper ∧
      sem.helper.length = 1024 ∧ Semantic.sum sem.helper = Semantic.zero := by
  rw [semanticCode_eval] at h
  dsimp only at h
  unfold semanticFrom3 at h
  simp only [] at h
  rcases hh : helper (Semantic.step x H s 0 0 []).value
      (Semantic.step x H (Semantic.step x H s 0 0 []).state 1 0 []).value with why | raw
  · rw [hh] at h; simp at h
  · rw [hh] at h
    dsimp only at h
    rcases hp : pad raw with e | hs
    · rw [hp] at h; simp at h
    · rw [hp] at h
      dsimp only at h
      by_cases hl : hs.length ≠ 1024
      · rw [if_pos hl] at h; simp at h
      · rw [if_neg hl] at h
        by_cases hsum : Semantic.sum hs ≠ Semantic.zero
        · rw [if_pos hsum] at h; simp at h
        · rw [if_neg hsum] at h
          simp only [Semantic.Outcome.success.injEq] at h
          subst h
          exact ⟨raw, hh, hp, not_not.mp hl, not_not.mp hsum⟩

end PTOP.R2L.Repair
end
