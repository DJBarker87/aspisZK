/- Attempt-count port of AdaptiveAdapterLaw.lean at b9abdd62844.
Source SHA-256: f7325dfa39eccc3d69d56713b3c3c1fa2cba490b08104c123d53083d1b86633a.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AdaptiveAdapterLaw
import AttAdaptiveFullLaw
import AdaptiveFullLaw

noncomputable section
open Classical
namespace ManySpend.AttFullPublication
open ManySpend.FullPublication hiding PublicTape draw kernel_adapter_mass kernel_decode kernel_reply_patches native_decode native_map native_reply reply sim_decode sim_patches sim_publication_mem sim_reply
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

/-- Exact mass of the actual adapter's joint wire reply and patch list. The
only interface alignment is equality of its public view at the chosen store;
this is not a claim that a later simulator store equals the native store. -/
theorem kernel_adapter_mass (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (i : I) (st : WalletStore) (pc : PC50) (pv : State)
    (view : pubView (a i).s (a i).store = adapterView variant available (a i).s.publicInput st)
    (test : HonestCall.Reply ManySpend.AttSampler.Wire ×
      HonestCall.Rev2.Patch Bytes State → Prop) :
    publicKernel P (encode P a) (pubView (a i).s (a i).store) pc pv
      (fun o => test (reply P a serialize (a i).s.publicInput o,outputReads62 o)) =
    (adapterLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 variant available serialize
      (a i).s.publicInput st pc pv).mass (fun z => test z.1) := by
  rw [kernel_reply_patches,adapterLaw_mass]
  unfold publicKernel
  rw [view]

end ManySpend.AttFullPublication
end
#print axioms ManySpend.AttFullPublication.kernel_adapter_mass
