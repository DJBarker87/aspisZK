import AdaptiveAspisCarriers
import DecoderAddressCore
import CarrierB1
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
local infix:25 " ≃ₑ " => _root_.Equiv


open PTOP.CallLaw31V

open PTOP.ComposeStopV PTOP.CausalWitness20V PTOP.ComposeStaged32V
attribute [local irreducible] pubOf50 publishX attachAttemptX replayLogX
set_option maxRecDepth 16384

open PTOP.CallNearV
open PTOP.AspisPrivacyCertificate55gP

open PTOP.ComposeFinal53 PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeFinalV PTOP.ComposeFinal52P PTOP.ComposeStopV PTOP.ComposeModelV




open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate58cP PTOP.ComposeReplayX

open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate56cP
open scoped BigOperators
attribute [local irreducible] baselineInput62 nativeG063 Finset.sum mass weightK51 Fintype.card Finset.univ
attribute [-instance] Subtype.instDecidableEq
namespace AdaptiveAspis


open PrivacyGame.Chain.Carrier
open PTOP.AspisPrivacyCertificate56aP
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (a : I → AspisData pivot F E) {Pi : Type} (publish0 : Publication → Pi)
attribute [local irreducible] gameFinite62 nativeEmitX62


open AdaptiveDecoder PTOP.AspisPrivacyCertificate56bP

theorem finite_decoded_address {C D Pi : Type} (s : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50) (u : Fin (callSlots a) → State)
    (sigma : ↥(S57 s store) → State) (x : Bytes) (b : State)
    (decoded : det62 (fun q => q = s.publicInput.pubBytes)
      (fresh (S57 s store) (gameFinite62 s store publish0 c) (fun _ => none) u sigma).output.val x = some b) :
    x ∈ AD57 s store := by
  have val := encodeObs_val62 s store publish0
    (fresh (S57 s store) (gameTree62 s store publish0 c) (fun _ => none) u sigma).output
    (fresh_supported62 s store publish0 c (fun _ => none) u sigma)
  simp only [gameFinite62,fresh_map62] at decoded
  rw [val] at decoded
  have hp := (detOfLog_some39 decoded).2
  have core := fresh_output_address s store publish0 c u sigma (x,b)
  unfold runRaw at core
  exact core hp

theorem b1_union (i : I) (c : PC50) :
    B1cf56 (shared a i) (game a publish0 i c)
      (fun o x => ∃ b, det a publish0 i o x = some b) (det a publish0 i) (fun _ _ => True) := by
  rw [shared_image]
  unfold game
  apply Carrier.b1_lift (addressIn a i) (address_injective a i) (observationIn a publish0 i)
    (S57 (a i).s (a i).store) (gameFinite62 (a i).s (a i).store publish0 c)
    (markFinite62 (a i).s (a i).store publish0) (detFinite62 (a i).s (a i).store publish0)
    (det a publish0 i) (fun _ _ => True)
    (b1_finite62 (a i).s (a i).store publish0 c (fun _ _ => True)) (det_local a publish0 i)
  intro sigma u _ x b hd
  unfold det at hd
  rw [observation_val] at hd
  have mem := finite_decoded_address a (a i).s (a i).store publish0 c u
    (Carrier.pullShared (addressIn a i) (S57 (a i).s (a i).store) sigma) x.val b hd
  refine ⟨⟨x.val,mem⟩,?_⟩
  apply Subtype.ext
  exact address_val a i _

#print axioms finite_decoded_address
#print axioms b1_union
end AdaptiveAspis
end PTOP.AspisPrivacyCertificate62
end
