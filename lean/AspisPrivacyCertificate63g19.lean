import AspisPrivacyCertificate63g18
import AspisPrivacyCertificate62q0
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
/-- Recording and selecting an output preserves the entire evaluated log. -/
theorem eval_outputProgram63 {O P : Type} (L : (Occurrence33 × Bytes) → State) (p : Code33 O) :
    ∀ emit : Trace62 × O → P,
      eval L (outputProgram62 p emit) = ((eval L p).1,emit (eval L p)) := by
  induction p with
  | done o => intro emit; rfl
  | ask ra k ih =>
    intro emit
    rw [outputProgram_ask62]
    simp only [eval,ih]

/-- Native extended-program output is the lead-confirmed direct-reader emission. -/
theorem native_extended_eval63 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50) (H : Hash) :
    let s := withCoins50 s0 c
    (eval (nativeLabelHash36s H) (extendedCode62 s store publish0)).2 =
      nativeEmitX62 s publish0 H (eval (nativeLabelHash36s H) (guarded33 s store)) := by
  intro s
  rw [extendedCode62,eval_outputProgram63]
  exact realEmission63 s0 store publish0 c H

/-- The real game tree returns exactly the native call's direct-reader emission.
This connects the real side of the existing game without changing its bound. -/
theorem native_game_real63 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50) (x : ↥(AD57 s0 store) → State) :
    let s := withCoins50 s0 c
    let H : Hash := fun b => x (enc57 s0 store b)
    real (gameTree62 s0 store publish0 c) x =
      nativeEmitX62 s publish0 H (eval (nativeLabelHash36s H) (guarded33 s store)) := by
  intro s H
  let p := extendedCode62 s store publish0
  have erase_ext := erase_eval36s H p
  have erase_base := erase_eval36s H (guarded33 s store)
  have base_len : (eval (nativeLabelHash36s H) (guarded33 s store)).1.length ≤ 28427056 := by
    rw [erase_honest38] at erase_base
    have lengths := congrArg (fun z => z.1.length) erase_base
    simp only [List.length_map] at lengths
    exact lengths ▸ honestCallGuarded_slots21 H s store
  have bound : (eval H (erase33 p)).1.length ≤ 28427056 := by
    rw [erase_ext]
    simp only [List.length_map]
    change (eval (nativeLabelHash36s H) (outputProgram62 (guarded33 s store) (emit62 s publish0))).1.length ≤ _
    rw [eval_outputProgram63]
    exact base_len
  change real (ComposeP.toTree (enc57 s0 store) mode29 id (.inr none) 28427056 (erase33 p)) x = _
  rw [ComposeP.toTree_real _ _ _ _ _ _ x bound]
  change (eval H (erase33 p)).2 = _
  rw [erase_ext]
  exact native_extended_eval63 s0 store publish0 c H

#print axioms eval_outputProgram63
#print axioms native_extended_eval63
#print axioms native_game_real63
end PTOP.AspisPrivacyCertificate62
end
