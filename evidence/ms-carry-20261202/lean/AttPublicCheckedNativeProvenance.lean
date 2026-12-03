/- Attempt-count port of PublicCheckedNativeProvenance.lean at b9abdd62844.
Source SHA-256: 8bd34e5ecc3dbed1b329b2decc71b6ca306e57226cd30b04d13bdbf5961b544f.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicCheckedNativeProvenance
import AttPublicNativeProvenance
import PublicNativeProvenance

noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native checked_real_owned nativeCode nativeCode_owned nativeCode_programmed_owned nativeCode_run nativeReply native_phase_trace provider provider_coherent publicPhases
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

/-- The actual real sampler is read-free and forwards exactly realCoins. -/
theorem native_phase_trace (exposed : ManySpend.AttSampler.Wire → List Bytes) (i : Nat) (r : Request)
    (x : AspisRR.Public) (st : WalletStore)
    (sc cc : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    phaseCall ((RP exposed).base.honest ()) (.sampler i) (.code i) i () r x st sc cc =
      .mark (.samplerStarts i) (.mark (.codeStarts i)
        (HonestCall.lift (.code i)
          (nativeCode pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize
            i () r x (family r.note) sc.realCoins st cc))) := rfl

/-- Native reservations are owned by the actual sampled wallet coordinates,
inside a checked call and under an arbitrary current programmed oracle state.
A denied request retains its original store. No validity or no-bad premise. -/
theorem checked_real_owned (exposed : ManySpend.AttSampler.Wire → List Bytes)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (i : Nat) (r : Request) (st ss : WalletStore) (H : Bytes → State) (state : OracleState Bytes State) :
    OwnedExtension (SelectedKeys (d.samplerCoins i).realCoins) st.nonces
      ((pcheckedCall (RP exposed) .real d i () r st ss).runFrom H state).result.2.1.nonces := by
  rw [pcheckedCall,(runFrom_embed_effective H _ state).1]
  simp only [checkedCall,Trace.run]
  split
  · simp only [Trace.run,run_bind]
    rw [show d.family = () from Subsingleton.elim _ _,native_phase_trace]
    simp only [Trace.run]
    exact nativeCode_owned pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize
      i r r.publicInput (family r.note) (d.samplerCoins i).realCoins st (d.codeCoins i) _
  · exact extension_refl _ _

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.native_phase_trace
#print axioms ManySpend.AttProvider.checked_real_owned
