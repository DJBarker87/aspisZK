import ComposeFinalWt
import ComposeFinal52bP
import ComposeStaged32V
/- Pass 37: executed stop event enlarged by the pole event.  NEW file, suffix V; no existing file edited. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeHelperW
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
open PTOP.SpecAttempt (Public)
open PTOP.ComposeFinal52P PTOP.CallLaw31V PTOP.ComposeStaged32V PTOP.CausalWitness20V
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv

/-- The covered premise's helper predicate is exactly the decoded helper-clear condition. -/
theorem decoded_helper_clearW {F : Type} [Field F] [Fintype F] {C D : Type}
    (s : CallInputs21 C D) (store : Store) (rep : PVSim.Causal.Q4 ≃ₑ F)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (tc : TCIndex33 (guarded33 s store) → State) :
    (¬ poleTC45 s store rep pre index variant tc) ↔
      helperClear23 pre index variant (rep (lambda40 (tcReader40 (guarded33 s store) tc)))
        (rep (chi40 (tcReader40 (guarded33 s store) tc))) := by
  simp [poleTC45]

#print axioms decoded_helper_clearW
end PTOP.ComposeHelperW
end
