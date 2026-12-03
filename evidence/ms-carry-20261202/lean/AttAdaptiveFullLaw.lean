/- Attempt-count port of AdaptiveFullLaw.lean at b9abdd62844.
Source SHA-256: e309cbc63b95c7a2939a8bbd08d541d9b24fb7c8408efcba22a7bb0dbc0df619.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AdaptiveFullLaw
import AttAdaptiveSimFullReply
import AdaptiveSimFullReply

noncomputable section
open Classical
namespace ManySpend.AttFullPublication
open ManySpend.FullPublication hiding PublicTape draw kernel_decode kernel_reply_patches native_decode native_map native_reply reply sim_decode sim_patches sim_publication_mem sim_reply
open ManySpend.AttFullPublication
open V1Close  ManySpend.AdaptivePublic
open ManySpend.PublicSampler hiding adapterLaw adapterLaw_mass adapterResult adapterResult_visible adapter_reply_patch_law callDraw_wire_observed expectation_publicSeedLaw observedWireReply publicSeedLaw publicTapeLaw simulateP wireReply
open ManySpend.AttSampler
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
local notation "Wire" => ManySpend.AttSampler.Wire
attribute [-instance] Subtype.instDecidableEq
set_option synthInstance.maxSize 4096
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (P : PublicProtocol pivot F E) (a : I → AspisData pivot F E)
attribute [local irreducible] Finset.univ callDraw publicKernel

/-- Finite encoding is exactly removable from arbitrary full-observation
kernel tests. Thus the carrier's candidate family is not an observable input
to the public-only simulator. -/
theorem kernel_decode (i : I) (pc : PC50) (pv : State)
    (test : RawObservation PVSim.Causal.Publication → Prop) :
    publicKernel P (encode P a) (pubView (a i).s (a i).store) pc pv
      (fun o => test (mapRaw Subtype.val o)) =
    publicKernel P id (pubView (a i).s (a i).store) pc pv test := by
  unfold publicKernel
  rw [← callDraw_law,← callDraw_law]
  apply congrArg (tapeExpect _ _)
  funext tape
  rw [show mapRaw Subtype.val
      (callDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
        (pubView (a i).s (a i).store) pc pv (encode P a) tape) =
      callDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
        (pubView (a i).s (a i).store) pc pv id tape from sim_decode P a i pc pv tape]

/-- The joint wire-reply/patch kernel used by the cut is the actual public
simulator's joint kernel; hidden store updates are deliberately not erased by
asserting an unsupported full-state equality. -/
theorem kernel_reply_patches (serialize : Serializer8) (i : I) (pc : PC50) (pv : State)
    (test : HonestCall.Reply ManySpend.AttSampler.Wire ×
      HonestCall.Rev2.Patch Bytes State → Prop) :
    publicKernel P (encode P a) (pubView (a i).s (a i).store) pc pv
      (fun o => test (reply P a serialize (a i).s.publicInput o,outputReads62 o)) =
    publicKernel P id (pubView (a i).s (a i).store) pc pv
      (fun o => test (wireReply serialize (a i).s.publicInput pc o,outputReads62 o)) := by
  unfold publicKernel
  rw [← callDraw_law,← callDraw_law]
  apply congrArg (tapeExpect _ _)
  funext tape
  change PTOP.T1AssemblyPivot.indicator (test (reply P a serialize (a i).s.publicInput
      (draw P a i pc pv (encode P a) tape),outputReads62 (draw P a i pc pv (encode P a) tape))) =
    PTOP.T1AssemblyPivot.indicator (test (wireReply serialize (a i).s.publicInput pc
      (draw P a i pc pv id tape),outputReads62 (draw P a i pc pv id tape)))
  rw [sim_reply,sim_patches]

end ManySpend.AttFullPublication
end
#print axioms ManySpend.AttFullPublication.kernel_decode
#print axioms ManySpend.AttFullPublication.kernel_reply_patches
