/- Attempt-count port of PublicNativePrefixOwnership.lean at b9abdd62844.
Source SHA-256: 4b2e35a2d55b51725843f25190bdf4c2e30b0b6e7e09df2e9c5366cda2867bc5.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicNativePrefixOwnership
import AttPublicCheckedNativeProvenance
import PublicCheckedNativeProvenance
import ProgrammedPrefixInvariant
import NativePrefixOwnership

noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native checked_real_owned nativeCode nativeCode_owned nativeCode_programmed_owned nativeCode_run nativeReply native_phase_trace prefix_owned provider provider_coherent publicPhases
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

/-- Reservation provenance through the actual all-real campaign prefix.
The simulator's nonce store remains its initial store. Native additions are
owned by earlier real sampler coordinates; no fresh/accepting premise. -/
theorem prefix_owned (exposed : ManySpend.AttSampler.Wire → List Bytes)
    (env : Environment AspisRR.Public (Witness F) ManySpend.AttSampler.Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)
    (k : Nat) (H : Bytes → State) (r : Request) (deliver : Bool)
    (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (reached : ((CampaignSplice.seek (RP exposed) env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom H OracleState.empty).result =
        .selected () r deliver next st ss k j o) :
    OwnedExtension (EarlierKeys (fun j => (d.samplerCoins j).realCoins) k) initial.nonces st.nonces ∧
      ss.nonces = simInitial.nonces := by
  let Inv := fun i (st ss : WalletStore) =>
    OwnedExtension (EarlierKeys (fun j => (d.samplerCoins j).realCoins) i) initial.nonces st.nonces ∧
      ss.nonces = simInitial.nonces
  have read : ∀ i q a st ss, Inv i st ss →
      Inv i ((RP exposed).base.observeRead q a st) ((RP exposed).base.simObserveRead q a ss) := by
    intros
    assumption
  have call : ∀ i c r st ss H state, Inv i st ss →
      Inv (i+1) ((pcheckedCall (RP exposed) .real d i c r st ss).runFrom H state).result.2.1
        ((pcheckedCall (RP exposed) .real d i c r st ss).runFrom H state).result.2.2 := by
    intro i c r st ss H state hi
    obtain ⟨own,sim⟩ := hi
    have hc : c = () := Subsingleton.elim _ _
    subst c
    constructor
    · exact earlier_extension_step (fun j => (d.samplerCoins j).realCoins) i _ _ _ own
        (checked_real_owned pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
          family policy familyTyped familyValid allocation initial simInitial cost charges exposed
          d i r st ss H state)
    · rw [PrefixInvariant.real_simStore]
      exact sim
  have h := PrefixInvariant.seek_preserves (RP exposed) env d Inv read call k H C
    () initial simInitial 0 0 0 OracleState.empty (Nat.zero_le _) ⟨extension_refl _ _,rfl⟩
  rw [reached] at h
  exact h.2

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.prefix_owned
