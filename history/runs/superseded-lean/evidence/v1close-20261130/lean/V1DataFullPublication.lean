import V1FullPublicSupport
import V1DataOracle
import V1DataNormalization
import V1NativeSupported
import V1BaselinePublic
import V1AnchorTransport
import V1PublicProtocol
import V1NativeSupported
import V1RawUnionDefs

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP PTOP.ComposeReplayX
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
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv



open PTOP.ComposeCheckZero
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62 PTOP.ComposeFinal53 PTOP.ComposeFinal52P PTOP.CallLaw31V
attribute [local irreducible] layout25 withCoins50
attribute [local irreducible] replayLogX publishX pubOf50 Finset.univ callExpectation


open PTOP.AspisPrivacyCertificate62.AdaptiveAspis

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

theorem data_enc_public (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k)
    (pre : Columns F 10) (b : Bytes) :
    dataOracleEquiv P v hv data hav (AdaptiveAspis.addressIn (dataFamily P v data) pre
      (enc57 (dataFamily P v data pre).s (dataFamily P v data pre).store b)) =
    AdaptiveAspis.addressIn (publicFamily P v) pre
      (enc57 (publicFamily P v pre).s (publicFamily P v pre).store b) := by
  apply Subtype.ext
  rw [dataOracleEquiv_value, AdaptiveAspis.address_val, AdaptiveAspis.address_val]
  by_cases hb : b ∈ AD57 (dataFamily P v data pre).s (dataFamily P v data pre).store
  · have hb' : b ∈ AD57 (publicFamily P v pre).s (publicFamily P v pre).store := by
      rw [← dataFamily_addresses P v hv data hav pre]
      exact hb
    simp only [enc57, ComposeP.recode, dif_pos hb, dif_pos hb']
  · have hb' : b ∉ AD57 (publicFamily P v pre).s (publicFamily P v pre).store := by
      rw [← dataFamily_addresses P v hv data hav pre]
      exact hb
    simp only [enc57, ComposeP.recode, dif_neg hb, dif_neg hb']
    rfl

theorem data_native_publication_decodes (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k)
    (pre : Columns F 10) (pc : PC50) (h : AU (dataFamily P v data) → State)
    (k : Fin 8) (p : Publication) (log : List (Bytes × State))
    (output :
      let a := dataFamily P v data pre
      let H := fun b => h (AdaptiveAspis.addressIn (dataFamily P v data) pre (enc57 a.s a.store b))
      nativeEmitX62 (withCoins50 a.s pc) id H
        (eval (nativeLabelHash36s H) (guarded33 (withCoins50 a.s pc) a.store)) = .inr (some (k,(p,log)))) :
    (publicFullPublish P v p).val = p := by
  let e := dataOracleEquiv P v hv data hav
  let hc : ↥(AD57 (publicFamily P v pre).s (publicFamily P v pre).store) → State :=
    fun b => h (e.symm (AdaptiveAspis.addressIn (publicFamily P v) pre b))
  have hashEq :
      (fun b => h (AdaptiveAspis.addressIn (dataFamily P v data) pre
        (enc57 (dataFamily P v data pre).s (dataFamily P v data pre).store b))) =
      (fun b => hc (enc57 (publicFamily P v pre).s (publicFamily P v pre).store b)) := by
    funext b
    unfold hc
    rw [← data_enc_public P v hv data hav pre b]
    exact congrArg h (e.symm_apply_apply _).symm
  have out := (dataFamily_native P v hv data hav pre pc id
    (fun b => h (AdaptiveAspis.addressIn (dataFamily P v data) pre
      (enc57 (dataFamily P v data pre).s (dataFamily P v data pre).store b)))).symm.trans output
  rw [hashEq] at out
  apply public_observation_publication_decodes P v pre k p log
  rw [← out]
  exact native_observation_supported (publicFamily P v pre).s (publicFamily P v pre).store id pc hc

#print axioms data_enc_public
#print axioms data_native_publication_decodes
end V1Close
end
