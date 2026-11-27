import ComposeReplayXvr
import ComposeModelV

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReplayX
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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
local infix:25 " ≃ₑ " => _root_.Equiv


open PTOP.CallLaw31V

open PTOP.ComposeStopV PTOP.CausalWitness20V PTOP.ComposeStaged32V
attribute [local irreducible] pubOf50 publishX attachAttemptX replayLogX
set_option maxRecDepth 16384

open PTOP.CallNearV

open PTOP.ComposeFinal53 PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeFinalV PTOP.ComposeFinal52P PTOP.ComposeStopV PTOP.ComposeModelV
theorem sourceHash_anchorX {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State) :
    sourceHash35 s store cut u sigma s.publicInput.pubBytes = dig38 s store sigma := by
  let S := sourceShared35 s store
  let enc := enc38 s store
  let r := tapeEval29 S enc id cut 28427056 (honestCallGuarded21 s store) (fun _ => none) u sigma
  have hc : SharedCache25 S sigma r.cache := by
    unfold r tapeEval29
    rw [← ComposeP.toTree_fresh]
    exact fresh_shared_cache25 S _ _ u sigma (by intro a ha b hb; cases hb)
  have hs : sourceAnchor35 s store ∈ S := anchor_mem38 s store
  change firstTouchHash29 S enc 28427056 (honestCallGuarded21 s store) cut u sigma
    (enc38 s store s.publicInput.pubBytes) = _
  rw [enc_pub38]
  unfold firstTouchHash29 PrivacyGame.Chain.complete dig38
  cases he : r.cache (sourceAnchor35 s store) with
  | none =>
    change (tapeEval29 S enc id cut 28427056 (honestCallGuarded21 s store) (fun _ => none) u sigma).cache
      (sourceAnchor35 s store) = none at he
    simp [he, hs]
  | some b =>
    have h := hc (sourceAnchor35 s store) hs b he
    change (tapeEval29 S enc id cut 28427056 (honestCallGuarded21 s store) (fun _ => none) u sigma).cache
      (sourceAnchor35 s store) = some b at he
    simpa [he] using h


#print axioms sourceHash_anchorX
end PTOP.ComposeReplayX
end
