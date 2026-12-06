/- Attempt-count port of PublicEndpointReference.lean at b9abdd62844.
Source SHA-256: c842d49ee7c60c512fe273349081128b7b9b5812c90953b1725793dc5eb39b9b.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicEndpointReference
import AttPublicEndpointSuffixReference
import PublicEndpointSuffixReference
import ProgrammedEndpointOracle

noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native checked_frame endpoint_reference endpoint_suffix_reference nativeCode nativeCode_run nativeReply provider provider_coherent publicPhases simPhase_frame simPhase_relation simPhase_trace suffix_same_at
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

open ManySpend.PublicSampler hiding adapterResult adapterResult_reservations adapterResult_visible adapter_common_extension adapter_relation adapter_reply_patch_law adapter_visible_same_at callDraw_wire_observed callStore_extension observedWireReply simulateP wireReply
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

/-- Actual endpoint continuation versus the observer reference: pre-call
stores and oracle state, with the selected installed patches in the base table.
Only the existing endpoint KeyClash and ProgrammingBad are excluded. -/
theorem endpoint_reference (exposed : ManySpend.AttSampler.Wire → List Bytes)
    (env : Environment AspisRR.Public (Witness F) ManySpend.AttSampler.Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)
    (mode : Nat → World) (k : Nat)
    (before : ∀ i, i < k → mode i = .real)
    (after : ∀ i, k < i → mode i = .simulated)
    (r : Request) (deliver : Bool)
    (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (reached : ((CampaignSplice.seek (RP exposed) env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom d.oracle OracleState.empty).result =
        .selected () r deliver next st ss k j o)
    (off : ¬ HonestCall.RevPublic.KeyClash
      (AttPublicKeys.batch pivot g base words layout tower ext terminal queryPoint foldPoint mode)
      (AttPublicKeys.initial pivot g base words layout tower ext terminal queryPoint foldPoint initial simInitial) k d
      (entries (HonestCall.RevPublic.canonicalExecution (RP exposed) env mode () C d).journal))
    (good : ¬ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution (RP exposed) env mode () C d).journal))
    (hav : ∀ i r a b, k < i → Entry.event (.request i r r.publicInput) ∈
      entries (HonestCall.RevPublic.canonicalExecution (RP exposed) env mode () C d).journal →
      SameAt (fun n => ¬ SelectedKeys (AttPublicKeys.coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d k) n)
        a.nonces b.nonces → available r.publicInput a = available r.publicInput b) :
    let front := (CampaignSplice.seek (RP exposed) env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom d.oracle OracleState.empty
    let call := (pcheckedCall (RP exposed) (mode k) d k () r st ss).runFrom d.oracle front.final
    let tail := next (if deliver then some call.result.1 else none)
    let actual := (pscheduled (RP exposed) env (fun _ => .simulated) d tail () call.result.2.1 call.result.2.2
      (k+1) j o).runFrom d.oracle call.final
    let reference := (pscheduled (RP exposed) env (fun _ => .simulated) d tail () st ss
      (k+1) j o).runFrom (effective call.final.patches d.oracle) front.final
    actual.result.1 = reference.result.1 ∧ entries actual.journal = entries reference.journal := by
  let front := (CampaignSplice.seek (RP exposed) env (fun _ => .real) k d C ()
    initial simInitial 0 0 0).runFrom d.oracle OracleState.empty
  let call := (pcheckedCall (RP exposed) (mode k) d k () r st ss).runFrom d.oracle front.final
  let tail := next (if deliver then some call.result.1 else none)
  have horacle := OracleRelation.endpoint_oracle_transport (RP exposed) env mode k before after d C () ()
    r deliver next st ss j o reached good
  have hstore := suffix_same_at pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed env d mode k after
    _ off hav tail call.result.2.1 st call.result.2.2 ss (k+1) j o
    (effective call.final.patches d.oracle) front.final (by omega)
    (checked_frame pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed mode d k r st ss d.oracle front.final)
    (by
      intro e he
      apply CampaignSplice.suffix_entries_in_canonical (RP exposed) env mode k before after d C () ()
        r deliver next st ss j o reached e
      rw [horacle.2]
      exact he)
  exact ⟨(congrArg Prod.fst horacle.1).trans hstore.1,
    horacle.2.trans (congrArg entries hstore.2.1)⟩

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.endpoint_reference
