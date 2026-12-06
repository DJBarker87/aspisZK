import AspisPrivacyCertificate63g19
import AspisPrivacyCertificate62t3
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate50P
open PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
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


open AspisV8R19.OracleProgramOps
open PTOP.ComposeMemo29P PTOP.AspisPrivacyCertificate57cP
open PrivacyGame PrivacyGame.Chain
/-- The lossless finite real observation is the direct-reader native output. -/
theorem native_finite_real63 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50) (x : ↥(AD57 s0 store) → State) :
    let s := withCoins50 s0 c
    let H : Hash := fun b => x (enc57 s0 store b)
    (real (gameFinite62 s0 store publish0 c) x).val =
      nativeEmitX62 s publish0 H (eval (nativeLabelHash36s H) (guarded33 s store)) :=
  (real_finite_val62 s0 store publish0 c x).trans (native_game_real63 s0 store publish0 c x)

/-- Exact real-side Boolean identity for every finite two-phase observer.
The finite wrapper and all observable native branches are retained. -/
theorem native_g0_63 {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (x : Space ↥(AD57 s0 store) State PC50 28423216) :
    let s := withCoins50 s0 x.2.1
    let H : Hash := fun b => x.1 (enc57 s0 store b)
    G0 (gameFinite62 s0 store publish0) d x =
      real (d.after (encodeObs62 s0 store publish0
        (nativeEmitX62 s publish0 H (eval (nativeLabelHash36s H) (guarded33 s store))))
        (real d.before x.1)) x.1 := by
  intro s H
  simp only [G0,gameFinite62,real_map62]
  rw [native_game_real63]

#print axioms native_finite_real63
#print axioms native_g0_63
end PTOP.AspisPrivacyCertificate62
end
