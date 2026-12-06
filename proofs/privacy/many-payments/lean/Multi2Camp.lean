import Multi2Cover
import MultiPrivacyFinal
import CampaignFootprint
import AspisCampaignCall
import ReplayLogLength
import CampaignHorizon
import FootprintTDef
import CampEnvironment
import CampEndpoints
import CampArithmetic
import CampMetricArithmetic

/-! Discharge all campaign premises of `ManySpend.MultiCut.privacy_unrounded`
and `ManySpend.MultiCut.privacy_contract` (`capacity`, `afterNative`,
`coverSim`, `afterSim`, `horizon`, `budget`, `logHorizon`, `prefixFootprint`
with explicit `T = footprintT 1111 0 0 b`, `prefixQuerySum`,
`continuationQuerySum`, `callsCeiling`, `countedCalls`, `arith`) for the
statement-indexed Multi provider, the campaign class `ManySpend.Camp.Class`,
and the model-verifier environment `ManySpend.Camp.environment`. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq

noncomputable section
open Classical

namespace ManySpend.Multi2

open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.TraceFold ManySpend.CampaignBound
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.AspisPrivacyCertificate55fP
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP

local notation "Wire" => ManySpend2.AspisPublication.Publication

section MultiProviderBounds

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : Wire → List Bytes)

set_option hygiene false in
local notation "RP" => MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
set_option hygiene false in
local notation "Seed" => MultiTable.Seed rows

theorem multi_phase_embed
    (d : Draw Unit Bytes State Seed) (i : Nat) (r : ManySpend.Request) (x : AspisRR.Public)
    (st : WalletStore) (sc cc : Seed) :
    embed (phaseCall ((RP).base.honest d.family) (.sampler i) (.code i) i () r x st sc cc) =
      PTrace.mark (.samplerStarts i) (PTrace.mark (.codeStarts i)
        (embed (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Ctx := Unit) (.code i)
          (let j := Multi.lookup rows fallback x
           let row := rows j
           let P := row.protocol
           PublicProvider.nativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
             P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae serialize
             i () r x (Multi.scheduleFamily rows entry r.note) sc.realCoins st
             (Multi.projectSeed (MultiTable.protocols rows) j cc))))) := rfl

theorem multi_simPhase_read_count
    (i : Nat) (r : ManySpend.Request) (x : AspisRR.Public) (st : WalletStore) (sc cc : Seed)
    (H : Bytes → State) (state : OracleState Bytes State) :
    readCount (entries ((simPhaseCall RP i () r x st sc cc).runFrom H state).journal) = 1 := by
  rw [MultiTable.simPhase_trace]
  cases hp : findPatch state.patches x.pubBytes <;>
    simp only [PTrace.runFrom, hp, entries_inl, entries_inr, entries_append,
      entries_map_inr, entries_nil, List.nil_append, List.append_nil, readCount]

/-- Per-call read envelope of the statement-indexed Multi provider in both worlds. -/
theorem multi_call_reads {dq : DecidableEq Bytes} (world : World)
    (d : Draw Unit Bytes State Seed) (i : Nat) (x : Unit) (r : ManySpend.Request)
    (st ss : WalletStore) (H : Bytes → State) (s : OracleState Bytes State) :
    readCount (entries ((pcheckedCall RP world d i x r st ss).runFrom H s).journal) ≤
      ManySpend.Capacity.providerReadCap := by
  obtain rfl : dq = (instDecidableEqList : DecidableEq Bytes) := Subsingleton.elim _ _
  cases x
  have cap1 : 1 ≤ ManySpend.Capacity.providerReadCap := by
    rw [ManySpend.Capacity.providerReadCap_eq]; omega
  cases world
  · simp only [pcheckedCall, checkedCall, embed, entries_mark_run, readCount_cons_event]
    split
    · simp only [embed, entries_mark_run, readCount_cons_event, embed_bind, entries_bind_run, readCount_app,
        multi_phase_embed]
      simp only [readCount_cons_event, embed, PTrace.runFrom, entries_nil, readCount,
        Nat.add_zero]
      let j := Multi.lookup rows fallback r.publicInput
      let row := rows j
      let P := row.protocol
      exact PublicProvider.nativeCode_read_bound pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae serialize
        _ _ _ _ _ _ _ _ _
    · simp only [embed, entries_mark_run, readCount_cons_event, PTrace.runFrom, entries_nil, readCount]
      exact Nat.zero_le _
  · simp only [pcheckedCall, entries_mark_run, readCount_cons_event]
    split
    · simp only [entries_mark_run, readCount_cons_event, entries_bind_run, readCount_app]
      rw [multi_simPhase_read_count]
      simp only [PTrace.runFrom, entries_nil, readCount, Nat.add_zero]
      exact cap1
    · simp only [PTrace.runFrom, entries_nil, readCount]
      exact Nat.zero_le _

theorem multi_simPhase_pb
    (i : Nat) (r : ManySpend.Request) (x : AspisRR.Public) (st : WalletStore) (sc cc : Seed) :
    ManySpend.CampaignBound.PB (simPhaseCall RP i () r x st sc cc) 1437 := by
  rw [MultiTable.simPhase_trace]
  simp only [ManySpend.CampaignBound.PB]
  intro dig
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  exact ⟨PublicCampaign.drawPatches_length pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
    P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 _ _ _ _, trivial⟩

/-- Per-call programmed-point envelope of the statement-indexed Multi provider in both worlds. -/
theorem multi_call_pb (world : World)
    (d : Draw Unit Bytes State Seed) (i : Nat) (x : Unit) (r : ManySpend.Request)
    (st ss : WalletStore) :
    ManySpend.CampaignBound.PB (pcheckedCall RP world d i x r st ss) 1437 := by
  cases x
  cases world
  · exact ManySpend.CampaignBound.PB_mono _ 0 1437 (ManySpend.CampaignBound.PB_embed _) (by omega)
  · simp only [pcheckedCall, ManySpend.CampaignBound.PB]
    split
    · simp only [ManySpend.CampaignBound.PB]
      refine ManySpend.CampaignBound.PB_bind _ _ 1437 0 1437
        (multi_simPhase_pb rows fallback entry side initial simInitial cost charges serialize exposed _ _ _ _ _ _)
        ?_ rfl
      intro z
      simp only [ManySpend.CampaignBound.PB]
    · simp only [ManySpend.CampaignBound.PB]

/-- Prefix footprint bound for `MultiProg.front` on any `CBounded` campaign. -/
theorem multi_front_footprint
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit Seed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (V Pw : Nat)
    (verifyReads : ∀ (pub : Wire) (H : Bytes → State), ManySpend.FiniteTree.queries H (env.verify pub) ≤ V)
    (ownReads : ∀ (x : Unit) (pub : AspisRR.Public) (w : ManySpend.Witness F) (seed : Seed) (H : Bytes → State),
      ManySpend.FiniteTree.queries H (env.ownProve x pub w seed) ≤ Pw)
    (r s c p : Nat) (hB : ManySpend.CampaignBound.CBounded C r s c p)
    (mode : Nat → World) (j : Nat) (d : Draw Unit Bytes State Seed) :
    (ManySpend.ProgBad.footprint (MultiProg.front rows fallback entry side initial simInitial cost charges
      serialize exposed env C mode j d).final).length ≤
      ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap r s c p + c * 1437 := by
  have h := ManySpend.CampaignBound.seek_footprint RP env (dq := inferInstance)
    V Pw ManySpend.Capacity.providerReadCap verifyReads ownReads
    (fun world d i x r st ss H s => multi_call_reads rows fallback entry side initial simInitial cost charges
      serialize exposed (dq := inferInstance) world d i x r st ss H s)
    1437
    (fun world d i x r st ss => multi_call_pb rows fallback entry side initial simInitial cost charges
      serialize exposed world d i x r st ss)
    mode j d d.oracle C r s c p hB ()
  unfold MultiProg.front
  simp only [ManySpend.ProgBad.footprint, List.length_append, List.length_map]
  exact h

end MultiProviderBounds

section MultiCampDischarge

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : Wire → List Bytes)
variable (D : AspisR1.LiteralByteProtocol.Decoder) (q k n : Nat)
variable (rest : MultiCampaign.Rest (MultiTable.protocols rows))
variable (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)

set_option hygiene false in
local notation "RP" => MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
set_option hygiene false in
local notation "Seed" => MultiTable.Seed rows
set_option hygiene false in
local notation "env" => @ManySpend.Camp.environment (ManySpend.Witness F) Seed D
set_option hygiene false in
local notation "b" => ManySpend.Camp.budget q k n
set_option hygiene false in
local notation "MC" => ManySpend.CampaignBound.monitorC q k n 0 (ManySpend.CampaignBound.inline C)
set_option hygiene false in
local notation "L" => MultiCut.campaignLaw rows fallback entry side initial simInitial cost charges serialize exposed env n rest MC (PublicCampaign.walletLaw mu nu side.keys)

/-- All four fields of `ManySpend.MultiCut.Applicability` (`capacity`,
`afterNative`, `coverSim`, `afterSim`) discharged for the monitored campaign
`MC` under the Multi provider and model-verifier environment. -/
theorem multi_applicability
    (distinct : Function.Injective (fun i => (rows i).publicInput)) :
    MultiCut.Applicability rows fallback entry side initial simInitial cost charges serialize exposed
      env n rest MC (ManySpend.CampMetric.phase q k n) (ManySpend.CampMetric.phase q k n) := by
  have hB : ManySpend.CampaignBound.CBounded MC q k n 0 :=
    ManySpend.CampaignBound.monitor_bounded _ _ _ _ _ (ManySpend.CampaignBound.inline_inlined C)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro kF test other outside h
    exact ManySpend.CampaignBound.prefix_capacity RP env 1111 0 ManySpend.Capacity.providerReadCap
      (ManySpend.Camp.verifyReads D) (ManySpend.Camp.ownReads D)
      (fun world d i x r st ss H s => multi_call_reads rows fallback entry side initial simInitial
        cost charges serialize exposed world d i x r st ss H s)
      _ _ _ _ _ _ _ _ hB _
  · intro kF test other outside h obs
    exact ManySpend.CampaignBound.after_capacity RP env 1111 0 ManySpend.Capacity.providerReadCap
      (ManySpend.Camp.verifyReads D) (ManySpend.Camp.ownReads D)
      (fun world d i x r st ss H s => multi_call_reads rows fallback entry side initial simInitial
        cost charges serialize exposed world d i x r st ss H s)
      _ _ _ _ _ _ _ _ hB _ _ _ _ _
  · exact multi_coverSim rows fallback entry side initial simInitial cost charges serialize exposed
      env n rest MC distinct
  · intro kF test other outside h r deliver next st ss j o _ σ tape
    exact ManySpend.CampaignBound.after_capacity RP env 1111 0 ManySpend.Capacity.providerReadCap
      (ManySpend.Camp.verifyReads D) (ManySpend.Camp.ownReads D)
      (fun world d i x r st ss H s => multi_call_reads rows fallback entry side initial simInitial
        cost charges serialize exposed world d i x r st ss H s)
      _ _ _ _ _ _ _ _ hB _ _ _ _ _

/-- Exact execution equivalence between the monitored campaign `MC` and `C`
on the support of `L` in both worlds, for every `C` in `ManySpend.Camp.Class C q k n`. -/
theorem multi_monitor_exact (hclass : ManySpend.Camp.Class C q k n) :
    ∀ (world : World), ∀ d ∈ (L).weights.map Prod.fst,
      pexecution RP env world () MC d = pexecution RP env world () C d := by
  have budgets := ManySpend.Camp.endpoint_budgets RP env () L C q k n hclass
  intro world d hd
  have hbud : Budgeted b (entries (pexecution RP env world () C d).journal) := by
    cases world
    · rw [(pexecution_real RP env () C d).2.1]
      exact budgets.1 d hd
    · exact budgets.2.1 d hd
  obtain ⟨h1, h2, h3⟩ := ManySpend.CampaignBound.budgeted_counts b _ hbud
  exact ManySpend.CampaignBound.endpoint_exact RP env world () C d _ _ _ _ h1 h2 h3
    (by rw [ManySpend.CampaignBound.prove_count]; exact budgets.2.2 world d)

/-- Real-world `CampaignBudget` for the monitored campaign `MC`. -/
theorem multi_budget (hclass : ManySpend.Camp.Class C q k n) :
    CampaignBudget (RP).base env () L b .real MC := by
  have budgets := ManySpend.Camp.endpoint_budgets RP env () L C q k n hclass
  have hexact := multi_monitor_exact rows fallback entry side initial simInitial cost charges serialize exposed
    D q k n rest C hclass .real
  intro d hd
  have hre : Budgeted b (entries (pexecution RP env .real () C d).journal) := by
    rw [(pexecution_real RP env () C d).2.1]
    exact budgets.1 d hd
  rw [← (pexecution_real RP env () MC d).2.1, hexact d hd]
  exact hre

/-- `logHorizon` for the monitored campaign `MC`. -/
theorem multi_logHorizon :
    ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () MC d).journal →
        j < n := by
  have hB : ManySpend.CampaignBound.CBounded MC q k n 0 :=
    ManySpend.CampaignBound.monitor_bounded _ _ _ _ _ (ManySpend.CampaignBound.inline_inlined C)
  intro mode d j r x hm
  exact ManySpend.CampaignBound.bounded_horizon RP env mode () MC d _ _ _ _ hB j r x hm

/-- `prefixFootprint` for the monitored campaign `MC` with explicit `T = footprintT 1111 0 0 b` (no free `T`). -/
theorem multi_prefixFootprint :
    ∀ (m j : Nat) (d : Draw Unit Bytes State Seed),
      ((ManySpend.ProgBad.footprint (MultiProg.front rows fallback entry side initial simInitial cost charges
        serialize exposed env MC (cutoff m) j d).final).length : ℚ) + 1 ≤
        ManySpend.CampaignBound.footprintT 1111 0 0 b := by
  have hB : ManySpend.CampaignBound.CBounded MC q k n 0 :=
    ManySpend.CampaignBound.monitor_bounded _ _ _ _ _ (ManySpend.CampaignBound.inline_inlined C)
  intro m j d
  have h := multi_front_footprint rows fallback entry side initial simInitial cost charges serialize exposed
    env MC 1111 0 (ManySpend.Camp.verifyReads D) (ManySpend.Camp.ownReads D)
    q k n 0 hB (cutoff m) j d
  have h1 := Nat.succ_le_succ h
  unfold ManySpend.CampaignBound.footprintT
  exact_mod_cast h1

/-- Both `prefixQuerySum` and `continuationQuerySum` for `MultiCut.privacy_contract`
at `W = ManySpend.Camp.work q k n = q + k * 1111 + n`. -/
theorem multi_querySum (q k n : Nat) :
    ((ManySpend.Camp.budget q k n).calls : ℚ) * (ManySpend.CampMetric.phase q k n : ℚ) ≤
      ManySpend.Arithmetic.repeatedBudget (ManySpend.Camp.budget q k n).calls (ManySpend.Camp.work q k n) := by
  have hq : ManySpend.CampMetric.phase q k n ≤
      ManySpend.Camp.work q k n + ManySpend.Capacity.providerReadCap * (ManySpend.Camp.budget q k n).calls := by
    simp only [ManySpend.CampMetric.phase, ManySpend.CampaignBound.bnd, ManySpend.Camp.budget, ManySpend.Camp.work,
      Nat.zero_mul, Nat.add_zero]
    have := Nat.mul_comm n ManySpend.Capacity.providerReadCap
    omega
  have hq' : ((ManySpend.CampMetric.phase q k n : Nat) : ℚ) ≤
      (ManySpend.Camp.work q k n : ℚ) +
        (ManySpend.Capacity.providerReadCap : ℚ) * ((ManySpend.Camp.budget q k n).calls : ℚ) := by
    exact_mod_cast hq
  unfold ManySpend.Arithmetic.repeatedBudget ManySpend.Arithmetic.phaseBudget
  exact mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg _)

/-- Distinct-statement many-payment privacy theorem at `(q + k + n) / 2^100`
for any schedule `rows` with distinct public inputs, `epsChk = 0`, empty
initial/simInitial wallets, and any campaign `C` in `ManySpend.Camp.Class C q k n`. -/
theorem multi_privacy_class
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side0 : Multi.ScheduleSide rows fallback entry mu nu 0)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (hinit : initial.nonces.length = 0) (hsim : simInitial.nonces.length = 0)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (hclass : ManySpend.Camp.Class C q k n)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let RP0 := MultiTable.provider rows fallback entry side0 initial simInitial cost charges serialize exposed
    let L0 := MultiCut.campaignLaw rows fallback entry side0 initial simInitial cost charges serialize exposed
      env n rest MC (PublicCampaign.walletLaw mu nu side0.keys)
    distributionDistance
      (L0.mass (fun d => test (pobservation (pexecution RP0 env .real () C d))))
      (L0.mass (fun d => test (pobservation (pexecution RP0 env .simulated () C d)))) ≤
      ((q + k + n : Nat) : ℚ) / 2^100 := by
  intro RP0 L0
  have app := multi_applicability rows fallback entry side0 initial simInitial cost charges serialize exposed
    D q k n rest C distinct
  have hbud := multi_budget rows fallback entry side0 initial simInitial cost charges serialize exposed
    D q k n rest C hclass
  have hlog := multi_logHorizon rows fallback entry side0 initial simInitial cost charges serialize exposed
    D q k n C
  have hfp := multi_prefixFootprint rows fallback entry side0 initial simInitial cost charges serialize exposed
    D q k n C
  have hkey := MultiCut.privacy_unrounded rows fallback entry side0 initial simInitial cost charges serialize exposed
    env n rest MC (ManySpend.CampMetric.phase q k n) (ManySpend.CampMetric.phase q k n)
    distinct app b (Nat.le_refl n) hbud hlog (ManySpend.CampaignBound.footprintT 1111 0 0 b) hfp test
  have hexact := multi_monitor_exact rows fallback entry side0 initial simInitial cost charges serialize exposed
    D q k n rest C hclass
  have htransfer :
      distributionDistance
        (L0.mass (fun d => test (pobservation (pexecution RP0 env .real () C d))))
        (L0.mass (fun d => test (pobservation (pexecution RP0 env .simulated () C d)))) ≤
      ManySpend.Arithmetic.manyPaymentBound (b).calls n PTOP.CallLawPivot.K
        (initial.nonces.length + simInitial.nonces.length)
        (ManySpend.CampMetric.phase q k n) (ManySpend.CampMetric.phase q k n) 0
        ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
        (ManySpend.CampaignBound.footprintT 1111 0 0 b) := by
    convert hkey using 2
    · exact ManySpend.CampaignBound.mass_congr _ _ _ (fun d hd => by simp only [RP0, hexact .real d hd])
    · exact ManySpend.CampaignBound.mass_congr _ _ _ (fun d hd => by simp only [RP0, hexact .simulated d hd])
  have harith := ManySpend.CampMetric.arithmetic q k n hn1 hn
  have harith' :
      ManySpend.Arithmetic.manyPaymentBound (b).calls n PTOP.CallLawPivot.K
        (initial.nonces.length + simInitial.nonces.length)
        (ManySpend.CampMetric.phase q k n) (ManySpend.CampMetric.phase q k n) 0
        ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
        (ManySpend.CampaignBound.footprintT 1111 0 0 b) ≤ ((q + k + n : Nat) : ℚ) / 2^100 := by
    simpa only [hinit, hsim, Nat.zero_add, ManySpend.Camp.budget, ManySpend.CampMetric.work] using harith
  exact htransfer.trans harith'

end MultiCampDischarge

end ManySpend.Multi2
end
#print axioms ManySpend.Multi2.multi_call_reads
#print axioms ManySpend.Multi2.multi_call_pb
#print axioms ManySpend.Multi2.multi_applicability
#print axioms ManySpend.Multi2.multi_budget
#print axioms ManySpend.Multi2.multi_logHorizon
#print axioms ManySpend.Multi2.multi_prefixFootprint
#print axioms ManySpend.Multi2.multi_querySum
#print axioms ManySpend.Multi2.multi_privacy_class
