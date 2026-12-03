import MultiRplB4Guarded
import MultiRplLaw
import MultiRplPrem
import MultiRplOpenBridge
import AspisRRTableGlueBundle
import AspisRRTableAbsCap
import AspisRRTableEnv
import AspisRRFixEFinal

/-! No open premise: discharge of `hEarlier` (`AspisRR.MergeA.EarlierBelowRootPatchBoundD` at
`tableCallS` with `B4 = B4Prime b.calls (Nr b) 120`) using the soundness-lane table B4
slot-facts bundle `AspisRR.TableGlue.table_slot_facts_120` and the privacy-lane per-row
openings bridge `ManySpend.MultiRpl.OpenBridge`.

No `TableSlotFacts` structure argument remains. Also provides `modelEnvT_verifyReads` (`≤ 1111`)
and `modelEnvT_noOwn` (`= .done none`) for `AspisRR.TableEnv.modelEnvT`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.RrFinalM2

open Classical V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.AdaptivePublic ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.MultiRpl.OpenBridge
open ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.Rpl.Root2 ManySpend.Rpl.Root3
open ManySpend.Rpl.B4 ManySpend.MultiRpl.B4.Guarded ManySpend.Rpl.Openings
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealReuseKS AspisRR.RealKSBridge AspisRR.RealSwap
open AspisRR.BlitzAll4 AspisRR.BlitzAll5 AspisRR.BlitzAll7 AspisRR.SplitA AspisRR.MergeA
open AspisRR.FixD AspisRR.Table AspisRR.TableB4 AspisRR.TableEnv AspisRR.TablePrefix
open AspisRR.TableGlue AspisRREnv
open AspisR1.OraclePortStoredExperimentC4 (Input)

private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- Bridge between `ManySpend.FiniteTree.queries` and `(progRun H p).2.length`. -/
theorem queries_eq_progRun_length {Q A R : Type} (H : Q → A) :
    ∀ (p : Program Q A R),
      ManySpend.FiniteTree.queries H p = (AspisRR.RealCoupling.progRun H p).2.length
  | .done _ => rfl
  | .ask q next => by
      simp only [ManySpend.FiniteTree.queries, AspisRR.RealCoupling.progRun, List.length_cons]
      rw [queries_eq_progRun_length H (next (H q))]
      omega

/-- `modelEnvT` verifier performs at most `1111` oracle queries. -/
theorem modelEnvT_verifyReads {F : Type} (TSeed : Type)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) :
    ∀ (pub : RplWire) (H : Bytes → State),
      ManySpend.FiniteTree.queries H
        ((modelEnvT (F := F) TSeed D parse).verify pub) ≤ 1111 := by
  intro pub H
  rw [queries_eq_progRun_length]
  exact AspisRREnv.verifyI_reads_le_1111 D (ManySpend.RplPrem.toInput parse pub) H

/-- `modelEnvT` performs no own proving (`ownProve = .done none`). -/
theorem modelEnvT_noOwn {F : Type} (TSeed : Type)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) :
    ∀ (x : Unit) (pub : AspisRR.Public) (w : ManySpend.Witness F) (seed : TSeed),
      (modelEnvT (F := F) TSeed D parse).ownProve x pub w seed = .done none :=
  fun _ _ _ _ => rfl

private theorem simSide_eq_rplPrem :
    ManySpend.RplPrem.CampaignReads.simSide = AspisRR.RealCoupling.simSide := by
  funext o; cases o <;> rfl

private theorem callsOK_to_rplPrem {Public Witness Request Publication Q A Ctx : Type}
    {ok : Nat → Prop} : ∀ (C : Campaign Public Witness Request Publication Q A Ctx) (i : Nat),
    AspisRR.RealSwap.CallsOK ok C i → ManySpend.RplPrem.CampaignReads.CallsOK ok C i
  | .stop _, _, _ => trivial
  | .ask _ next, i, h => fun a => callsOK_to_rplPrem (next a) i (h a)
  | .call _ _ next, i, h => ⟨h.1, fun y => callsOK_to_rplPrem (next y) (i + 1) (h.2 y)⟩
  | .prove _ _ next, i, h => fun y => callsOK_to_rplPrem (next y) i (h y)
  | .submit _ next, i, h => fun y => callsOK_to_rplPrem (next y) i (h y)
  | .advance _ next, i, h => callsOK_to_rplPrem next i h

private theorem callsBelow_to_rplPrem {Public Witness Request Publication Q A Ctx : Type}
    {n : Nat} {C : Campaign Public Witness Request Publication Q A Ctx}
    (h : CallsBelow n C) : ManySpend.RplPrem.CampaignReads.CallsBelow n C :=
  callsOK_to_rplPrem C 0 h

section EarlierDischarge

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- `TableDraw` instance for `ManySpend.MultiRpl.B4.Guarded.drawOfInd`: every field is `rfl`. -/
def multiTableDraw
    (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (calls : Nat) (rest : MultiCampaign.Rest P) :
    TableDraw D calls (MultiCampaign.Seed P) where
  draw := ManySpend.MultiRpl.B4.Guarded.drawOfInd P D calls rest
  outside := rest.outside
  tailSeed := rest.tailSeed
  oracle_eq := fun _ _ _ _ => rfl
  draw_table_eq := fun _ _ _ _ => rfl
  family_eq := fun _ _ _ => rfl
  ownCoins_indep := fun _ _ _ _ _ _ => rfl
  simSamplerCoins_eq := fun _ _ _ _ => rfl
  simCodeCoins_eq := fun _ _ _ _ => rfl

private theorem simPhase_reads_multi_any
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (i : Nat) (c : Unit) (r : ManySpend.Request)
    (x : AspisRR.Public) (ss : WalletStore)
    (sc cc : MultiTable.Seed rows)
    (H : Bytes → State) (s : OracleState Bytes State) :
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    readsFrom
      (entries ((simPhaseCall RPL i c r x ss sc cc).runFrom H s).journal)
      ManySpend.RplPrem.CampaignReads.simSide ≤ 1252 := by
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  have hcode := ManySpend.RplPrem.hReads_per_call pivot P.g P.base P.words (protocolLayout P)
    P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
    serialize (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
    (fun x _ => row.ready x) i c r x (sc.simCoins, sc.tapes j) ss
    (Multi.projectSeed (MultiTable.protocols rows) j cc)
  have hn := ManySpend.RplPrem.readsBound_journal
    (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := RplWire) (Ctx := Unit)
    _ 1252 hcode (.simulator i .code) H s
  have h : readsFrom
      (entries ((plift (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := RplWire) (Ctx := Unit) (.simulator i .code)
        ((ManySpend.Rpl.phases pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 serialize
          (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
          (fun x _ => row.ready x)).code i c r x (sc.simCoins, sc.tapes j) ss
            (Multi.projectSeed (MultiTable.protocols rows) j cc))).runFrom H s).journal)
      ManySpend.RplPrem.CampaignReads.simSide ≤ 1252 := by
    unfold readsFrom
    exact (List.length_filter_le _ _).trans hn
  simpa only [simPhaseCall, ManySpend.MultiRpl.provider, ManySpend.MultiRpl.phases, ManySpend.Rpl.phases,
    plift, HonestCall.lift, embed, PTrace.bind, PTrace.runFrom, runFrom_bind, entries_inl,
    entries_append, entries_map_inr, ManySpend.RplPrem.CampaignReads.rf_append,
    ManySpend.RplPrem.CampaignReads.rf_event, entries_nil, ManySpend.RplPrem.CampaignReads.rf_nil,
    Nat.add_zero, Nat.zero_add, List.append_nil, List.nil_append] using h

/-- Simulator-side and verifier-side read bounds at EVERY draw `d` (not only on the law support),
needed by `AspisRR.TableGlue.table_slot_facts_120`. -/
theorem table_hReads_all_draws
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C) (hCalls : CallsBelow b.calls C)
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows)) :
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    readsFrom (entries (simJournal RPL Env () C d)) simSide ≤ 1252 * b.calls ∧
    readsFrom (entries (simJournal RPL Env () C d)) verOrigin ≤ 1111 * b.submissions := by
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  have hsim0 := ManySpend.RplPrem.CampaignReads.scheduled_sim_bound RPL Env 1252
    (simPhase_reads_multi_any rows fallback entry side initial simInitial cost charges serialize exposed)
    d d.oracle b.calls C () initial simInitial 0 0 0 OracleState.empty (Nat.zero_le _)
    (callsBelow_to_rplPrem hCalls)
  have hi : RPL.base.initial = initial := rfl
  have hs : RPL.base.simInitial = simInitial := rfl
  have hsim : readsFrom (entries (simJournal RPL Env () C d)) simSide ≤ 1252 * b.calls := by
    rw [← simSide_eq_rplPrem]
    simpa only [simJournal, pexecution, pscheduledExecution, hi, hs,
      Nat.zero_mul, Nat.add_zero, Nat.mul_comm] using hsim0
  have hbud : Budgeted b (entries (simJournal RPL Env () C { d with oracle := d.oracle })) :=
    inClass_budgeted_sim RPL Env () b C hC d d.oracle
  have hver := simJournal_verOrigin_le_of_budgeted RPL Env
    D (ManySpend.RplPrem.toInput parse) (modelEnvT_hver (F := F) (MultiTable.Seed rows) D parse)
    () C b d d.oracle hbud
  exact ⟨hsim, hver⟩

/-- No open premise: discharge of FixE's `hEarlier` (`AspisRR.MergeA.EarlierBelowRootPatchBoundD`
at `tableCallS`) via `AspisRR.TableGlue.table_slot_facts_120` and `ManySpend.MultiRpl.OpenBridge`. -/
theorem table_hEarlier
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (extra dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hC : InClass b C) (hCalls : CallsBelow b.calls C)
    (hdom : tableFullCarrier (multiRowParams rows serialize) extra ⊆ dom) :
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    let callS := tableCallS (multiRowParams rows serialize) RPL
      (multiRowDispatch rows fallback entry side initial simInitial cost charges serialize exposed) Env C
    AspisRR.MergeA.EarlierBelowRootPatchBoundD RPL Env () lawB C callS
      (B4Prime b.calls (b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111) 120) := by
  let prm := multiRowParams rows serialize
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let rd := multiRowDispatch rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let td := multiTableDraw (MultiTable.protocols rows) dom b.calls rest
  let defaultView : PublicView := ⟨(rows fallback).publicInput, 0, ⟨fun _ _ => false, [], initial.history⟩⟩
  let Nr : Nat := b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111
  have hCardLt : Nr + b.calls * 120 < 2 ^ 512 := by
    dsimp only [Nr]
    omega
  have hSlots := table_slot_facts_120 prm RPL rd
    state_bytes_injective card_state_eq_two_pow_256
    Env C extra dom b.calls Nr (0 : State) td fallback defaultView
    b (1252 * b.calls) (1111 * b.submissions)
    hdom hCardLt (le_refl Nr) hCalls
    (fun table real sim => inClass_budgeted_sim RPL Env () b C hC (td.draw table real sim) (td.draw table real sim).oracle)
    (fun table real sim => table_hReads_all_draws rows fallback entry side initial simInitial cost charges
      serialize exposed D parse b C hC hCalls (td.draw table real sim))
    (abs_providerPatchCapBelow_120 prm RPL rd b.calls)
    (fun row => multiRow_hOpenLen rows serialize row)
    (fun row => multiRow_callDrawOpeningsMatch rows serialize row)
    table_executeReceiptsMatchTreeValOn
    (fun row => multiRow_leafAddrsInAttemptCarrier rows serialize row)
  have hN : ManySpend.SimFresh.NonceAtom wallet :=
    ManySpend.SimFresh.nonceAtom_walletLaw mu nu side.keys
  have hMain := earlier_below_root_patch_boundD_guarded_lawInd
    (P := MultiTable.protocols rows)
    state_bytes_injective dom b.calls Nr 120 (0 : State) rest wallet hN
    (fun d o => ShownByD (simJournal RPL Env () C d) o)
    (fun d o a => InstalledBy (simJournal RPL Env () C d) o a)
    RootShape
    (fun d o => patchesBeforeCall (simJournal RPL Env () C d) o)
    (tableCall prm RPL rd Env C)
    hSlots.hCallsBelow
    hSlots.slotSys hSlots.hAdaptive
    hSlots.rowOf hSlots.viewOf hSlots.digOf hSlots.priorReadsOf hSlots.earlierPatchesOf
    hSlots.hPriorLen hSlots.hPatchLen hSlots.hOwnerCausal
    hSlots.leafCoord hSlots.hLeafSelfColl hSlots.hHitCover
  refine le_trans (AspisRR.RealComposition.mass_mono _ _ _ (fun d hd => ?_)) hMain
  rcases hd with ⟨owner, addr, hsh, hins, hrt, hno⟩
  exact ⟨owner, addr, hsh, hins, hrt, fun h' => hno (fun p hp a ha => h' p hp a ha)⟩

end EarlierDischarge

end ManySpend.RrFinalM2
end

#print axioms ManySpend.RrFinalM2.modelEnvT_verifyReads
#print axioms ManySpend.RrFinalM2.modelEnvT_noOwn
#print axioms ManySpend.RrFinalM2.table_hReads_all_draws
#print axioms ManySpend.RrFinalM2.table_hEarlier
