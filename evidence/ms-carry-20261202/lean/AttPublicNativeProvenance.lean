/- Attempt-count port of PublicNativeProvenance.lean at b9abdd62844.
Source SHA-256: 85a5bd726ca82f00678d27dbeecccea5f7f243840e571e1eaddc0d4884dcad26.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicNativeProvenance
import AspisPublicProvider
import NativeGuardedReservationProvenance
import ProgrammedEmbeddedReadBudget

noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native nativeCode nativeCode_owned nativeCode_programmed_owned nativeCode_run nativeReply provider provider_coherent publicPhases
open ManySpend.AttProvider
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler hiding adapterResult adapterResult_visible adapter_reply_patch_law callDraw_wire_observed observedWireReply simulateP wireReply
open ManySpend.AttSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




open HonestCall HonestCall.Rev2
open PTOP.AspisPrivacyCertificate62

variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)

open ManySpend.LocalReservation ManySpend.NativeProvenance
open HonestCall.RevPublic

set_option hygiene false in
local notation "code" => nativeCode pivot g base words layout tower ext terminal queryPoint foldPoint
  earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize

/-- Native reservation ownership is attached to the actual interface code,
including its retained read history and every guarded failure branch. -/
theorem nativeCode_owned (i : Nat) (r : Request) (x : AspisRR.Public) (w : Witness F)
    (pc : PC50) (st : WalletStore)
    (seed : S pivot g base words layout tower ext terminal queryPoint foldPoint) (H : Bytes → State) :
    OwnedExtension (SelectedKeys pc) st.nonces
      (((HonestCall.lift (Public := AspisRR.Public) (Request := Request) (Publication := ManySpend.AttSampler.Wire)
        (Ctx := Unit) (.code i) (code i () r x w pc st seed)).run H).1.2.nonces) := by
  rw [nativeCode_run]
  exact guarded_extension _ pc st.nonces H

/-- The same ownership fact holds inside the one programmed oracle. Its
current effective oracle, including earlier patches, is passed to native code. -/
theorem nativeCode_programmed_owned (i : Nat) (r : Request) (x : AspisRR.Public) (w : Witness F)
    (pc : PC50) (st : WalletStore)
    (seed : S pivot g base words layout tower ext terminal queryPoint foldPoint) (H : Bytes → State)
    (state : OracleState Bytes State) :
    OwnedExtension (SelectedKeys pc) st.nonces
      (((embed (HonestCall.lift (Public := AspisRR.Public) (Request := Request) (Publication := ManySpend.AttSampler.Wire)
        (Ctx := Unit) (.code i) (code i () r x w pc st seed))).runFrom H state).result.2.nonces) := by
  rw [(runFrom_embed_effective H _ state).1]
  exact nativeCode_owned pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize i r x w pc st seed _

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.nativeCode_owned
#print axioms ManySpend.AttProvider.nativeCode_programmed_owned
