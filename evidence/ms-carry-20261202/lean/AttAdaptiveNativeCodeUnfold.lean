/- Attempt-count port of AdaptiveNativeCodeUnfold.lean at b9abdd62844.
Source SHA-256: a692be2666c7e6a14e3e918e2724524bfe9b0889f0f1260e85b106aa63e3327a.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AdaptiveNativeCodeUnfold
import AttAdaptiveNativeCodeReply
import AdaptiveNativeCodeReply

/-! Definitional unfolding of the actual nativeCode at a candidate record, in
the import context of nativeCode_reply (the same conversion it performs). The
guarded program itself stays opaque. -/
noncomputable section
open Classical
namespace ManySpend.AttFullPublication
open ManySpend.FullPublication hiding code_unfold nativeCode_reply native_decode native_map native_reply reply
open ManySpend.AttFullPublication
open V1Close   ManySpend.AdaptivePublic
open ManySpend.PublicSampler hiding adapterResult adapterResult_visible adapter_reply_patch_law callDraw_wire_observed observedWireReply simulateP wireReply
open ManySpend.AttSampler
open ManySpend.PublicProvider hiding adapterView_eq_native nativeCode nativeCode_run nativeReply native_wire_observed provider provider_coherent publicPhases
open ManySpend.AttProvider
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames
set_option autoImplicit false
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] Finset.univ guarded33 withCoins50
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (w : I → ManySpend.Witness F) (x : I → AspisRR.Public) (st : I → WalletStore)
set_option hygiene false in
local notation "a" => fun i => candidateData P aw ae (w i) (x i) (st i)

theorem code_unfold (serialize : Serializer8) (i : I) (ordinal : Nat) (r : ManySpend.Request)
    (pc : PC50) (seed : S pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint) (H : Bytes → State) :
    (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := ManySpend.AttSampler.Wire) (Ctx := Unit) (.code ordinal)
      (nativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
        ordinal () r (x i) (w i) pc (st i) seed)).run H =
    (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := ManySpend.AttSampler.Wire) (Ctx := Unit) (.code ordinal)
      ((convert (PVSim.Causal.record (honestCallGuarded21 (withCoins50 (a i).s pc) (a i).store))).bind
        (fun z => .done ((fun z => (nativeReply serialize (x i) pc z.2,
          {(retainReads (st i) z.1) with nonces := z.2.store})) z)))).run H := rfl

end ManySpend.AttFullPublication
end
#print axioms ManySpend.AttFullPublication.code_unfold
