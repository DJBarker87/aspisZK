/- Attempt-count port of AspisCampaignCall.lean at b9abdd62844.
Source SHA-256: da6b29e2f0142e266008efef76015c69d044c242e104e79a46bd2e3b669e289a.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AspisCampaignCall
import AttAspisPublicPhaseCapacity
import CampaignBound
import AspisPublicPhaseCapacity

/-! Item D: the premises capacity / afterNative / afterSim in their generic
form for a CBounded campaign, and the per-call read envelope of the Aspis
public provider in BOTH worlds (real: the native cap; simulated: one read). -/
set_option autoImplicit false
noncomputable section
open Classical

namespace ManySpend.AttCampaignBound
open ManySpend.CampaignBound hiding after_capacity prefix_capacity
open ManySpend.AttCampaignBound
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.CampaignSplice ManySpend.FiniteTree

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample Pi : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable (V Pw N : Nat)

/-- capacity, generic: every read of the all-real prefix to ordinal k, on every table. -/
theorem prefix_capacity
    (hV : ∀ (pub : Publication) (H' : Q → A), queries H' (E.verify pub) ≤ V)
    (hP : ∀ (x : Ctx) (pub : Public) (w : Witness) (seed : Seed) (H' : Q → A),
      queries H' (E.ownProve x pub w seed) ≤ Pw)
    (hCall : ∀ (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (x : Ctx) (r : Request)
      (st : Store) (ss : SimStore) (H' : Q → A) (s : OracleState Q A),
      readCount (entries ((pcheckedCall RP world d i x r st ss).runFrom H' s).journal) ≤ N)
    (k : Nat) (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (r s cc p : Nat) (hB : CBounded C r s cc p) (H : Q → A) :
    readsFrom (entries (evalProgram H (prefixProgram RP E k d C c)).journal) (fun _ => true) ≤
      bnd V Pw N r s cc p := by
  unfold prefixProgram
  rw [fold_run, ← readCount_eq]
  exact seek_reads RP E V Pw N hV hP hCall (fun _ => .real) k d H C r s cc p hB c _ _ 0 0 0 OracleState.empty

/-- afterNative / afterSim, generic: the all-simulated continuation after the
cut, on every table (any oracle H' for the continuation). -/
theorem after_capacity
    (hV : ∀ (pub : Publication) (H' : Q → A), queries H' (E.verify pub) ≤ V)
    (hP : ∀ (x : Ctx) (pub : Public) (w : Witness) (seed : Seed) (H' : Q → A),
      queries H' (E.ownProve x pub w seed) ≤ Pw)
    (hCall : ∀ (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (x : Ctx) (r : Request)
      (st : Store) (ss : SimStore) (H' : Q → A) (s : OracleState Q A),
      readCount (entries ((pcheckedCall RP world d i x r st ss).runFrom H' s).journal) ≤ N)
    (k : Nat) (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (r s cc p : Nat) (hB : CBounded C r s cc p) (H H' : Q → A)
    (replyOf : Request → Pi → Reply Publication)
    (test : CutObserver.Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool) (obs : Pi) :
    queries H' (CutObserver.after RP E d replyOf test obs (evalProgram H (prefixProgram RP E k d C c))) ≤
      bnd V Pw N r s cc p := by
  have hc := seek_cut (dq := inferInstance) RP E (fun _ => .real) k d H C r s cc p hB c RP.base.initial RP.base.simInitial 0 0 0
    OracleState.empty
  have he : evalProgram H (prefixProgram RP E k d C c) =
      (seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom H OracleState.empty := by
    unfold prefixProgram
    exact fold_run _ _ _
  rw [he]
  generalize (seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom H
    OracleState.empty = z at hc ⊢
  unfold CutObserver.after
  split
  · exact Nat.zero_le _
  · rename_i x req del next st ss i j o hres
    rw [hres] at hc
    rw [queries_map]
    exact (fold_queries_le H' _ _).trans
      (bounded_reads RP E V Pw N hV hP hCall (fun _ => .simulated) d H' _ r s cc p (hc _) _ _ _ _ _ _ _)

end ManySpend.AttCampaignBound

namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native aspis_call_reads nativeCode nativeCode_read_bound nativeCode_run nativeReply phase_embed provider provider_coherent publicPhases simPhase_installed simPhase_read_count simPhase_trace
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

open ManySpend.FiniteTree HonestCall.RevPublic
open ManySpend.CampaignBound hiding after_capacity prefix_capacity
open ManySpend.AttCampaignBound

theorem phase_embed (exposed : ManySpend.AttSampler.Wire → List Bytes)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (i : Nat) (r : Request) (x : AspisRR.Public) (st : WalletStore)
    (sc cc : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    embed (phaseCall ((RP exposed).base.honest d.family) (.sampler i) (.code i) i () r x st sc cc) =
      PTrace.mark (.samplerStarts i) (PTrace.mark (.codeStarts i)
        (embed (HonestCall.lift (Public := AspisRR.Public) (Request := Request) (Publication := ManySpend.AttSampler.Wire)
          (Ctx := Unit) (.code i)
          (nativeCode pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize
            i () r x (family r.note) sc.realCoins st cc)))) := rfl

/-- Per-call read envelope of the Aspis public provider, both worlds, every
draw, oracle, oracle state and stores: at most providerReadCap reads. -/
theorem aspis_call_reads (exposed : ManySpend.AttSampler.Wire → List Bytes) {dq : DecidableEq Bytes} (world : World)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (i : Nat) (x : Unit) (r : Request) (st ss : WalletStore) (H : Bytes → State)
    (s : OracleState Bytes State) :
    readCount (entries ((pcheckedCall (RP exposed) world d i x r st ss).runFrom H s).journal) ≤
      ManySpend.Capacity.providerReadCap := by
  obtain rfl : dq = (instDecidableEqList : DecidableEq Bytes) := Subsingleton.elim _ _
  cases x
  have cap1 : 1 ≤ ManySpend.Capacity.providerReadCap := by
    rw [ManySpend.Capacity.providerReadCap_eq]; omega
  cases world
  · simp only [pcheckedCall, checkedCall, embed, entries_mark_run, readCount_cons_event]
    split
    · simp only [embed, entries_mark_run, readCount_cons_event, embed_bind, entries_bind_run, readCount_app,
        phase_embed]
      have nb := nativeCode_read_bound pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize
      simp only [entries_mark_run, readCount_cons_event, embed, PTrace.runFrom, entries_nil, readCount,
        Nat.add_zero]
      exact nb _ _ _ _ _ _ _ _ _
    · simp only [embed, entries_mark_run, readCount_cons_event, PTrace.runFrom, entries_nil, readCount]
      exact Nat.zero_le _
  · simp only [pcheckedCall, entries_mark_run, readCount_cons_event]
    split
    · simp only [entries_mark_run, readCount_cons_event, entries_bind_run, readCount_app]
      rw [simPhase_read_count]
      simp only [PTrace.runFrom, entries_nil, readCount, Nat.add_zero]
      exact cap1
    · simp only [PTrace.runFrom, entries_nil, readCount]
      exact Nat.zero_le _

end Simulator
end ManySpend.AttProvider
end

#print axioms ManySpend.AttCampaignBound.prefix_capacity
#print axioms ManySpend.AttCampaignBound.after_capacity
#print axioms ManySpend.AttProvider.aspis_call_reads
