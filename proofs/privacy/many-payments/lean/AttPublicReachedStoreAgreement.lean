/- Attempt-count port of PublicReachedStoreAgreement.lean at b9abdd62844.
Source SHA-256: ae2a81d1e07a1b49bd345e68a53221fb4dd87405292adb5f40446d9dcb3d6c02.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicReachedStoreAgreement
import AttPublicNativePrefixOwnership
import AttPublicPrefixKeyAgreement
import PublicNativePrefixOwnership
import PublicPrefixKeyAgreement
import ProgrammedPrefixRequests

noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native checked_real_owned nativeCode nativeCode_owned nativeCode_programmed_owned nativeCode_run nativeReply native_phase_trace prefix_owned prefix_same_at provider provider_coherent publicPhases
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
variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "RP" => provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges

open ManySpend.LocalReservation ManySpend.NativeProvenance HonestCall.RevPublic

/-- Concrete reached prefix store agreement under the charged event itself.
Every foreign-key origin and request-membership premise is discharged by the
native sampler/code and campaign interpreter. The supplied log may be the full
endpoint journal; only inclusion of the actual prefix entries is required. -/
theorem prefix_same_at (exposed : ManySpend.AttSampler.Wire → List Bytes)
    (env : Environment AspisRR.Public (Witness F) ManySpend.AttSampler.Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)
    (k : Nat) (H : Bytes → State) (r : Request) (deliver : Bool)
    (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (reached : ((CampaignSplice.seek (RP exposed) env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom H OracleState.empty).result =
        .selected () r deliver next st ss k j o)
    (mode : Nat → World) (before : ∀ j, j < k → mode j = .real)
    (log : Log (Public := AspisRR.Public) (Request := Request) (Publication := ManySpend.AttSampler.Wire)
      (Q := Bytes) (A := State) (Ctx := Unit))
    (included : ∀ e ∈ entries ((CampaignSplice.seek (RP exposed) env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom H OracleState.empty).journal, e ∈ log)
    (off : ¬ HonestCall.RevPublic.KeyClash
      (AttPublicKeys.batch pivot g base words layout tower ext terminal queryPoint foldPoint mode)
      (AttPublicKeys.initial pivot g base words layout tower ext terminal queryPoint foldPoint initial simInitial) k d log) :
    SameAt (SelectedKeys (AttPublicKeys.coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d k))
      st.nonces ss.nonces := by
  obtain ⟨owned,sim⟩ := prefix_owned pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed env d C k H
    r deliver next st ss j o reached
  have requests := PrefixRequests.seek_requests (RP exposed) env (fun _ => .real) k d H C
    () initial simInitial 0 0 0 OracleState.empty
  dsimp only at requests
  rw [reached] at requests
  apply AttPublicKeys.prefix_same_at pivot g base words layout tower ext terminal queryPoint foldPoint
    mode d k initial simInitial st ss log before owned sim
  · intro a ha
    obtain ⟨r,x,req⟩ := requests a (Nat.zero_le _) ha
    exact ⟨r,x,included _ req⟩
  · exact off

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.prefix_same_at
