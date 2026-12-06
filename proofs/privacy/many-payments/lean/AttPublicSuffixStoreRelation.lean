/- Attempt-count port of PublicSuffixStoreRelation.lean at b9abdd62844.
Source SHA-256: 7a7562d9b011127afd2277d141ab77d68181d69efbf986a2a49178f0ba603a76.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicSuffixStoreRelation
import AttPublicSimPhaseRelation
import AttPublicSuffixKeys
import PublicSimPhaseRelation
import PublicSuffixKeys
import ProgrammedSuffixRelation

noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native nativeCode nativeCode_run nativeReply provider provider_coherent publicPhases simPhase_relation simPhase_trace suffix_same_at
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

open ManySpend.PublicSampler hiding adapterResult adapterResult_visible adapter_common_extension adapter_relation adapter_reply_patch_law adapter_visible_same_at callDraw_wire_observed observedWireReply simulateP wireReply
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

open ManySpend.LocalReservation

/-- Whole simulated continuation from an actual endpoint log. No journal
or oracle projection is erased; only the dormant native store may differ. -/
theorem suffix_same_at (exposed : ManySpend.AttSampler.Wire → List Bytes)
    (env : Environment AspisRR.Public (Witness F) ManySpend.AttSampler.Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (mode : Nat → World) (k : Nat) (after : ∀ i, k < i → mode i = .simulated)
    (log : Log (Public := AspisRR.Public) (Request := Request) (Publication := ManySpend.AttSampler.Wire)
      (Q := Bytes) (A := State) (Ctx := Unit))
    (off : ¬ HonestCall.RevPublic.KeyClash
      (AttPublicKeys.batch pivot g base words layout tower ext terminal queryPoint foldPoint mode)
      (AttPublicKeys.initial pivot g base words layout tower ext terminal queryPoint foldPoint initial simInitial) k d log)
    (hav : ∀ i r st ss, k < i → Entry.event (.request i r r.publicInput) ∈ log →
      SameAt (fun n => ¬ SelectedKeys (AttPublicKeys.coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d k) n)
        st.nonces ss.nonces → available r.publicInput st = available r.publicInput ss)
    (C : Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)
    (st st' ss tt : WalletStore) (i j o : Nat) (H : Bytes → State) (state : OracleState Bytes State)
    (hi : k < i)
    (same : SameAt (fun n => ¬ SelectedKeys (AttPublicKeys.coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d k) n)
      ss.nonces tt.nonces)
    (incl : ∀ e ∈ entries ((pscheduled (RP exposed) env (fun _ => .simulated) d C () st ss i j o).runFrom H state).journal, e ∈ log) :
    StoreRelation.Agree
      (fun a b => SameAt (fun n => ¬ SelectedKeys (AttPublicKeys.coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d k) n)
        a.nonces b.nonces)
      ((pscheduled (RP exposed) env (fun _ => .simulated) d C () st ss i j o).runFrom H state)
      ((pscheduled (RP exposed) env (fun _ => .simulated) d C () st' tt i j o).runFrom H state) := by
  apply StoreRelation.simulated_suffix (RP exposed) _ (fun _ _ _ _ h => h) env d (k+1) H log
    ?_ C () st st' ss tt i j o state (by omega) same incl
  intro i c r ss tt state hi req same
  have later : k < i := by omega
  exact simPhase_relation pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed i r r.publicInput
    ss tt (d.simSamplerCoins i) (d.simCodeCoins i) H state _ same
    (AttPublicKeys.later_keys_disjoint pivot g base words layout tower ext terminal queryPoint foldPoint
      mode d k i initial simInitial log r r.publicInput (by omega) req (after i later) off)
    (hav i r ss tt later req same)

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.suffix_same_at
