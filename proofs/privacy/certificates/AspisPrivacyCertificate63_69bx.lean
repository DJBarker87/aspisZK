import AspisPrivacyCertificate63_69bw
import AspisPrivacyCertificate63_69s

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Every actual output excludes every mask-seed address. This includes
all publishing replay entries; no concrete call is evaluated. The sole
ADDED fact is public validity. -/
theorem mask_absent_output69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (c : Context) (root : State) :
    match (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
    | none => True
    | some o => ∀ e ∈ outputReads62 o, e.1 ≠ (maskFrame c root).address := by
  rw [sim_native_emission69]
  dsimp only
  cases outcome_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
    (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome <;>
    simp only [nativeEmitX62,outcome_added]
  case published k p =>
    by_cases range_added : k < CallLawPivot.K
    · rw [dif_pos range_added]
      exact mask_ne_replay69 s0.publicInput guard_added c root p s0.variant _ _ _ _
    · rw [dif_neg range_added]
      simp only [outputReads62,List.not_mem_nil,false_implies,implies_true]
  all_goals simp only [outputReads62,List.not_mem_nil,false_implies,implies_true]

#print axioms mask_absent_output69
end PTOP.AspisPrivacyCertificate62
