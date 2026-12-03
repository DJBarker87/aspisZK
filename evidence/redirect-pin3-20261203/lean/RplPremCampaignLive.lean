import RplPremCampaignReads
import RplPremLive

/-! Native-carrier campaign core of SimLiveBelow: only the anchor can cost a
nonnative simulator read. The soundness coupled-program adapter is separate. -/
noncomputable section
open Classical HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealNativeDead
namespace ManySpend.RplPrem.CampaignLive
open ManySpend.RplPrem.CampaignReads
variable {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
def liveFrom (log : List (Entry Public Request Publication Bytes State Ctx)) (test : Origin → Bool) : Nat :=
  (log.filter fun | .read o q _ => test o && !decide (NativeShape q) | _ => false).length
@[simp] theorem lf_nil (test : Origin → Bool) :
    liveFrom ([] : List (Entry Public Request Publication Bytes State Ctx)) test = 0 := rfl
@[simp] theorem lf_append (l k : List (Entry Public Request Publication Bytes State Ctx)) (test : Origin → Bool) :
    liveFrom (l++k) test = liveFrom l test + liveFrom k test := by
  simp only [liveFrom, List.filter_append, List.length_append]
@[simp] theorem lf_event (e : Event Public Request Publication Ctx)
    (l : List (Entry Public Request Publication Bytes State Ctx)) (test : Origin → Bool) :
    liveFrom (.event e :: l) test = liveFrom l test := rfl
@[simp] theorem lf_read_false (o : Origin) (q : Bytes) (a : State)
    (l : List (Entry Public Request Publication Bytes State Ctx)) (test : Origin → Bool) (h : test o = false) :
    liveFrom (.read o q a :: l) test = liveFrom l test := by simp [liveFrom,h]

variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Bytes State Ctx Seed)

theorem external_live_zero {R : Type} (o : Origin) (p : Program Bytes State R) (ho : simSide o = false) :
    ∀ st ss H s, liveFrom (entries ((embed (external RP.base o p st ss)).runFrom H s).journal) simSide = 0 := by
  induction p with
  | done r => intros; rfl
  | ask q next ih =>
    intro st ss H s
    rw [show embed (external RP.base o (.ask q next) st ss) =
      PTrace.read o q (fun a => embed (external RP.base o (next a)
        (RP.base.observeRead q a st) (RP.base.simObserveRead q a ss))) from rfl]
    rw [Alignment.entries_runFrom_read, lf_read_false _ _ _ _ _ ho]
    exact ih _ _ _ _ _

theorem checked_live_bound (K : Nat)
    (hphase : ∀ i c r x ss sc cc H s,
      liveFrom (entries ((simPhaseCall RP i c r x ss sc cc).runFrom H s).journal) simSide ≤ K)
    (d : Draw Secrets Bytes State Seed) (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore)
    (H : Bytes → State) (s : OracleState Bytes State) :
    liveFrom (entries ((pcheckedCall RP .simulated d i c r st ss).runFrom H s).journal) simSide ≤ K := by
  simp only [pcheckedCall]
  split
  · simpa only [PTrace.runFrom, runFrom_bind, entries_inl, entries_append, lf_event, lf_append,
      entries_nil, lf_nil, Nat.add_zero] using
      hphase i c r (RP.base.publicOf d.family c r) ss (d.simSamplerCoins i) (d.simCodeCoins i) H s
  · exact Nat.zero_le K

theorem scheduled_live_bound (K : Nat)
    (hphase : ∀ i c r x ss sc cc H s,
      liveFrom (entries ((simPhaseCall RP i c r x ss sc cc).runFrom H s).journal) simSide ≤ K)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (n : Nat)
    (C : Campaign Public Witness Request Publication Bytes State Ctx) :
    ∀ c st ss i j o s, i ≤ n → CallsOK (fun k => k < n) C i →
      liveFrom (entries ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal) simSide
        + i*K ≤ n*K := by
  induction C with
  | stop b =>
    intro c st ss i j o s hi _
    simpa only [pscheduled, PTrace.runFrom, entries_nil, lf_nil, Nat.zero_add] using Nat.mul_le_mul_right K hi
  | ask q next ih =>
    intro c st ss i j o s hi hc
    simpa only [pscheduled, Alignment.entries_runFrom_read, lf_read_false _ _ _ _ _ (show simSide .requester = false from rfl)]
      using ih _ _ _ _ i j o _ hi (hc _)
  | call r deliver next ih =>
    intro c st ss i j o s _ hc
    have hi : i < n := hc.1
    let a := (pcheckedCall RP .simulated d i c r st ss).runFrom H s
    have hn := ih (if deliver then some a.result.1 else none) c a.result.2.1 a.result.2.2
      (i+1) j o a.final (by omega) (hc.2 _)
    have ha := checked_live_bound RP K hphase d i c r st ss H s
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl, lf_append, lf_event]
    dsimp only [a] at hn
    nlinarith
  | prove x w next ih =>
    intro c st ss i j o s hi hc
    let a := (embed (external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
      then E.ownProve c x w (d.ownCoins o) else .done none) st ss)).runFrom H s
    have hn := ih a.result.1 c a.result.2.1 a.result.2.2 i j (o+1) a.final hi (hc _)
    simpa only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl, lf_append, lf_event,
      external_live_zero RP _ _ (show simSide (.ownProver o) = false from rfl), Nat.zero_add] using hn
  | submit code next ih =>
    intro c st ss i j o s hi hc
    let a := (embed (external RP.base .requester code st ss)).runFrom H s
    let b := (embed (external RP.base (.verifier j) (E.verify a.result.1) a.result.2.1 a.result.2.2)).runFrom H a.final
    have hn := ih b.result.1 c b.result.2.1 b.result.2.2 i (j+1) o b.final hi (hc _)
    simpa only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl, lf_append, lf_event,
      external_live_zero RP _ _ (show simSide .requester = false from rfl),
      external_live_zero RP _ _ (show simSide (.verifier j) = false from rfl), Nat.zero_add] using hn
  | advance proposed next ih =>
    intro c st ss i j o s hi hc
    simpa only [pscheduled, PTrace.runFrom, entries_inl, lf_event] using ih _ st ss i j o s hi hc

theorem liveBound_journal {R : Type} (p : Program Bytes State R) (n : Nat)
    (h : LiveBound n p) (o : Origin) (ho : simSide o = true) (H : Bytes → State) (s : OracleState Bytes State) :
    liveFrom (entries ((plift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) o p).runFrom H s).journal) simSide ≤ n := by
  induction p generalizing n s with
  | done _ => exact Nat.zero_le _
  | ask q next ih =>
    obtain ⟨m,hm,ha⟩ := h
    have ht := ih (effective s.patches H q) m (ha _) {s with reads := (q,o)::s.reads}
    rw [show plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      o (.ask q next) = PTrace.read o q (fun a => plift o (next a)) from rfl,
      Alignment.entries_runFrom_read]
    by_cases hq : NativeShape q
    · simpa [liveFrom, ho, hq] using ht.trans (by simpa [hq] using hm)
    · have hm' : m+1 ≤ n := by simpa [hq, Nat.add_comm] using hm
      have hr : liveFrom (entries ((plift (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) o (next (effective s.patches H q))).runFrom H
          {s with reads := (q,o)::s.reads}).journal) simSide + 1 ≤ n := by omega
      simpa [liveFrom, ho, hq] using hr
end ManySpend.RplPrem.CampaignLive
end

noncomputable section
open Classical
namespace ManySpend.RplPrem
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

open ManySpend.PublicSampler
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

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "RP" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges


open ManySpend.PublicProvider
open PTOP.ComposeFactor33P


open ManySpend.Rpl


open CampaignReads CampaignLive

theorem simPhase_live (exposed : Wire → List Bytes) (i : Nat) (c : Unit) (r : Request)
    (x : AspisRR.Public) (ss : WalletStore)
    (sc cc : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) (s : OracleState Bytes State) :
    liveFrom (entries ((simPhaseCall (RP exposed) i c r x ss sc cc).runFrom H s).journal) simSide ≤ 1 := by
  have hcode := hLive_per_call pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 serialize variant available i c r x (sc.simCoins,sc.publicTape) ss cc
  have h := liveBound_journal (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
    _ 1 hcode (.simulator i .code) rfl H s
  simpa only [simPhaseCall, ManySpend.Rpl.provider, ManySpend.Rpl.phases, plift, HonestCall.lift,
    embed, PTrace.bind, PTrace.runFrom, runFrom_bind, entries_inl, entries_append, entries_map_inr,
    lf_append, lf_event, entries_nil, lf_nil, Nat.add_zero, Nat.zero_add, List.append_nil, List.nil_append] using h

theorem hLive_campaign_native (exposed : Wire → List Bytes)
    (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (n : Nat) (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (hCalls : CallsBelow n C)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) :
    liveFrom (entries (pexecution (RP exposed) env .simulated () C d).journal) simSide ≤ n := by
  have h := scheduled_live_bound (RP exposed) env 1
    (simPhase_live pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed)
    d d.oracle n C () initial simInitial 0 0 0 OracleState.empty (Nat.zero_le _) hCalls
  have hi : (RP exposed).base.initial = initial := rfl
  have hs : (RP exposed).base.simInitial = simInitial := rfl
  simpa only [pexecution, pscheduledExecution, hi, hs, Nat.zero_mul, Nat.add_zero, Nat.mul_one] using h
end Simulator
end ManySpend.RplPrem
end
#print axioms ManySpend.RplPrem.CampaignLive.scheduled_live_bound
#print axioms ManySpend.RplPrem.CampaignLive.liveBound_journal
#print axioms ManySpend.RplPrem.hLive_campaign_native
