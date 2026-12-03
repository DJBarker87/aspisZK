/- Attempt-count port of AdaptiveNativeCodeReply.lean at b9abdd62844.
Source SHA-256: fdecae5df1379485f195a01428d196a3bae00e88288630c03f6f6f12b6ca73f5.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AdaptiveNativeCodeReply
import AttAdaptiveNativeFullReply
import AdaptiveNativeFullReply

noncomputable section
open Classical
namespace ManySpend.AttFullPublication
open ManySpend.FullPublication hiding nativeCode_reply native_decode native_map native_reply reply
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

/-- The common carrier binds to the actual nativeCode implementation, retaining
the family witness, attempt data and pre-call store used by the cut. -/
theorem nativeCode_reply (serialize : Serializer8) (i : I) (ordinal : Nat) (r : ManySpend.Request)
    (pc : PC50) (seed : S pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint) (h : AU a → State) :
    let H := fun b => h (addressIn a i (enc57 (a i).s (a i).store b))
    let z := eval (nativeLabelHash36s H) (guarded33 (withCoins50 (a i).s pc) (a i).store)
    ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := ManySpend.AttSampler.Wire) (Ctx := Unit) (.code ordinal)
      (nativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
        ordinal () r (x i) (w i) pc (st i) seed)).run H).1.1 =
      reply P a serialize (x i) (nativeEmitX62 (withCoins50 (a i).s pc) (encode P a) H z) := by
  dsimp only
  have core := OperationalJoin.labelled_receipt_join
    (withCoins50 (a i).s pc) (a i).store
    (fun b => h (addressIn a i (enc57 (a i).s (a i).store b))) (.code ordinal)
    (fun z => (nativeReply serialize (x i) pc z.2,
      {(retainReads (st i) z.1) with nonces := z.2.store}))
    (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Ctx := Unit)
  have result := congrArg (fun z => z.1.1) core
  exact result.trans (native_reply P a serialize i pc h).symm

end ManySpend.AttFullPublication
end
#print axioms ManySpend.AttFullPublication.nativeCode_reply
