import AdaptiveAdapterLaw
import PublicAdapterStoreCoupling

noncomputable section
open Classical
namespace ManySpend.FullPublication
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
attribute [-instance] Subtype.instDecidableEq
set_option synthInstance.maxSize 4096
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (P : PublicProtocol pivot F E) (a : I → AspisData pivot F E)
attribute [local irreducible] Finset.univ callDraw publicKernel adapterResult

/-- The analytic full-wire kernel at the native prefix store agrees with the
actual selected simulator at its own prefix store. The charged-event supplier
for SameAt is endpoint_prefix_same_at. Variant/availability alignment is still
explicit and is not inferred from a collision bound. -/
theorem kernel_adapter_store_mass (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (i : I) (st ss : WalletStore) (pc : PC50) (pv : State)
    (view : pubView (a i).s (a i).store = adapterView variant available (a i).s.publicInput st)
    (hav : available (a i).s.publicInput st = available (a i).s.publicInput ss)
    (same : SameAt (SelectedKeys pc) st.nonces ss.nonces)
    (test : HonestCall.Reply ManySpend2.AspisPublication.Publication ×
      HonestCall.Rev2.Patch Bytes State → Prop) :
    publicKernel P (encode P a) (pubView (a i).s (a i).store) pc pv
      (fun o => test (reply P a serialize (a i).s.publicInput o,outputReads62 o)) =
    (adapterLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 variant available serialize
      (a i).s.publicInput ss pc pv).mass (fun z => test z.1) := by
  rw [kernel_adapter_mass P a variant available serialize i st pc pv view test]
  simp only [adapterLaw,mass_expectation,expectation_push]
  apply congrArg (expectation _)
  funext tape
  rw [adapter_visible_same_at pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
    P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 variant available serialize
    (a i).s.publicInput st ss pc tape pv hav same]

end ManySpend.FullPublication
end
#print axioms ManySpend.FullPublication.kernel_adapter_store_mass
