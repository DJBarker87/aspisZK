import MultiRpl
import MultiRplLaw
import MultiRplSwap
import RplPremFixBBasic
import RplPremCampaignLive
import AspisRRRealAssemble
import AspisRRRealKSBridge2
import AspisRRBlitzBoundaryMap

/-! Remaining privacy-lane premises of
`AspisRR.FixE.rr_contract_generic_final_fixE_of_withheld` (`AspisRRFixEFinal.lean:343`)
for `ManySpend.MultiRpl.provider` and `ManySpend.MultiRpl.lawInd`:
- `inst_hstmt`   (`hstmt`):   `∀ p, RPL.base.publicationStatement p = (toInput parse p).statement`
- `inst_hReads`  (`hReads`):  `simSide ≤ 1252 * calls ∧ verOrigin ≤ I` (0 `m`-dependence)
- `inst_hLive`   (`hLive`):   `SimLiveBelow D (mapProg toIn (coupledOf RPL E () C d)) calls` (0 `m`-dependence)
- `inst_hI`      (`hI`):      `OracleResample law olaw`
- `inst_hC`      (`hC`):      `CoinResampleBelow law calls slaw`
- `inst_hStmtOK` (`hStmtOK`): `HonestStatementsOK RPL.base law (fun x => x.tag = 2)`
- `inst_hGram`   (`hGram`):   `DeliveredPatchGrammarOK RPL (toInput parse) (fun x => x.tag = 2) calls`
- `inst_hNoFail` (`hNoFail`): `NoPatchOnFailure RPL StmtOK calls`

Every campaign premise is parameterized over an arbitrary `Env` (specializing directly
to `AspisRR.TableEnv.modelEnvT` via `modelEnvT_hver` and `table_hVerifierReads`) and has
0 `m`-dependence. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.MultiRpl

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
open HonestCall HonestCall.Rev2 ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open PTOP.AspisPrivacyCertificate62
open AspisRR.RealStatement AspisRR.RealAssemble AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealSwap AspisRR.RealKSBridge AspisRR.RealKSBridge2 AspisRR.RealNativeDead
open AspisRR.BlitzBoundary AspisRR.FixB AspisRR.FixB.Swap
open AspisR1.OraclePortStoredExperimentC4 (Input)

private abbrev Wire := ManySpend2.AspisPublication.Publication

/-! ### Bridge helpers between `RplPrem` and `AspisRR` campaign predicates -/

private theorem simOff_map_ver_zero (toIn : Wire → Input) (cur : List (Bytes × State)) :
    simOff ((cur.map (fun z => CEntry.read (Publication := Wire) .verifier z.1 z.2)).map (mapEntry toIn)) = 0 := by
  induction cur with
  | nil => rfl
  | cons z cur ih =>
    simp only [List.map_cons, mapEntry, simOff, reduceCtorEq, false_and, ↓reduceIte, zero_add]
    exact ih

private theorem simOff_cpEv_emitC_zero {Public Request Ctx : Type} (toIn : Wire → Input)
    (e : Event Public Request Wire Ctx) (h : List Nat) (cur : List (Bytes × State)) :
    simOff ((cpEv emitC e h cur).1.map (mapEntry toIn)) = 0 := by
  cases e with
  | submitted j pub v =>
    simp only [cpEv]
    split
    · rfl
    · simp only [emitC, List.map_append, List.map_cons, List.map_nil, simOff_append,
        simOff_map_ver_zero, mapEntry, simOff]
  | request _ _ _ => rfl
  | checked _ _ _ => rfl
  | samplerStarts _ => rfl
  | codeStarts _ => rfl
  | replyReturned _ _ _ => rfl
  | ownReply _ _ => rfl
  | contextChanged _ => rfl

private theorem segOf_toSeg_sim_iff (o : Origin) :
    (segOf o).toSeg = .sim ↔ simSide o = true := by
  cases o <;> simp [segOf, CASeg.toSeg, simSide]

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

private theorem simOff_cjour_emitC_le_liveFrom {Public Request Ctx : Type} (toIn : Wire → Input)
    (M : List (Entry Public Request Wire Bytes State Ctx × Option Nat))
    (h : List Nat) (cur : List (Bytes × State)) :
    simOff ((cjour emitC M h cur).1.map (mapEntry toIn)) ≤
      ManySpend.RplPrem.CampaignLive.liveFrom (M.map Prod.fst) simSide := by
  induction M generalizing h cur with
  | nil => simp [cjour, simOff, ManySpend.RplPrem.CampaignLive.liveFrom]
  | cons x M ih =>
    obtain ⟨e, k⟩ := x
    cases e with
    | read o q a =>
      cases k with
      | some k' =>
        simp only [cjour, List.map_cons]
        refine le_trans (ih (addHit o h) cur) ?_
        unfold ManySpend.RplPrem.CampaignLive.liveFrom
        simp only [List.filter_cons]
        split <;> simp
      | none =>
        simp only [cjour, List.map_cons, mapEntry, simOff]
        have hih := ih h (pushVer o q a cur)
        unfold ManySpend.RplPrem.CampaignLive.liveFrom at hih ⊢
        simp only [List.filter_cons]
        by_cases hs : simSide o = true
        · have hseg : (segOf o).toSeg = .sim := (segOf_toSeg_sim_iff o).mpr hs
          by_cases hn : NativeShape q
          · simp [hseg, hn]
            exact hih
          · simp [hseg, hn, hs]
            omega
        · have hsf : simSide o = false := Bool.eq_false_iff.mpr hs
          have hseg : (segOf o).toSeg ≠ .sim := fun hc => hs ((segOf_toSeg_sim_iff o).mp hc)
          simp [hseg, hsf]
          exact hih
    | event ev =>
      simp only [cjour, List.map_append, simOff_append, simOff_cpEv_emitC_zero, zero_add,
        List.map_cons, ManySpend.RplPrem.CampaignLive.lf_event]
      exact ih h (cpEv emitC ev h cur).2

private theorem marked_map_fst_eq_entries {Public Request Publication Q A Ctx : Type}
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    (AspisRR.RealSimSplit.marked J).map Prod.fst = entries J := by
  induction J with
  | nil => rfl
  | cons x J ih =>
    cases x with
    | inl e =>
      cases e with
      | read o q a => simp only [AspisRR.RealSimSplit.marked, entries, List.map_cons, ih]
      | event ev => simp only [AspisRR.RealSimSplit.marked, entries, List.map_cons, ih]
    | inr a => exact ih

private theorem pscheduled_oracle_irrel
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (sched : Nat → World) (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o,
      pscheduled RP E sched { d with oracle := H } C c st ss i j o =
        pscheduled RP E sched d C c st ss i j o := by
  induction C with
  | stop _ => intro _ _ _ _ _ _; rfl
  | ask _ _ ih => intro c st ss i j o; simp only [pscheduled, ih]
  | call _ _ _ ih => intro c st ss i j o; cases sched i <;> simp only [pscheduled, pcheckedCall, checkedCall, ih]
  | prove _ _ _ ih => intro c st ss i j o; simp only [pscheduled, ih]
  | submit _ _ ih => intro c st ss i j o; simp only [pscheduled, ih]
  | advance _ _ ih => intro c st ss i j o; simp only [pscheduled, ih]

private theorem coupledOf_oracle_irrel
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) (H : Q → A) :
    coupledOf RP E ctx C { d with oracle := H } = coupledOf RP E ctx C d := by
  unfold coupledOf
  rw [pscheduled_oracle_irrel]

/-! ### Table-provider FixE premises (`MultiRpl.provider`, `MultiRpl.lawInd`) -/

section MultiPrem

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : Wire → List Bytes)

set_option hygiene false in
local notation "P_all" => MultiTable.protocols rows

set_option hygiene false in
local notation "RPL_multi" => ManySpend.MultiRpl.provider rows fallback entry side
  initial simInitial cost charges serialize exposed

private theorem simPhase_reads_multi (i : Nat) (c : Unit) (r : ManySpend.Request)
    (x : AspisRR.Public) (ss : WalletStore)
    (sc cc : MultiTable.Seed rows)
    (H : Bytes → State) (s : OracleState Bytes State) :
    readsFrom
      (entries ((simPhaseCall RPL_multi i c r x ss sc cc).runFrom H s).journal)
      ManySpend.RplPrem.CampaignReads.simSide ≤ 1252 := by
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  have hcode := ManySpend.RplPrem.hReads_per_call pivot P.g P.base P.words (protocolLayout P)
    P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
    serialize (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
    (fun x _ => row.ready x) i c r x (sc.simCoins, sc.tapes j) ss (Multi.projectSeed (P_all) j cc)
  have hn := ManySpend.RplPrem.readsBound_journal
    (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
    _ 1252 hcode (.simulator i .code) H s
  have h : readsFrom
      (entries ((plift (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := Wire) (Ctx := Unit) (.simulator i .code)
        ((ManySpend.Rpl.phases pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 serialize
          (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
          (fun x _ => row.ready x)).code i c r x (sc.simCoins, sc.tapes j) ss
            (Multi.projectSeed (P_all) j cc))).runFrom H s).journal)
      ManySpend.RplPrem.CampaignReads.simSide ≤ 1252 := by
    unfold readsFrom
    exact (List.length_filter_le _ _).trans hn
  simpa only [simPhaseCall, ManySpend.MultiRpl.provider, ManySpend.MultiRpl.phases, ManySpend.Rpl.phases,
    plift, HonestCall.lift, embed, PTrace.bind, PTrace.runFrom, runFrom_bind, entries_inl,
    entries_append, entries_map_inr, ManySpend.RplPrem.CampaignReads.rf_append,
    ManySpend.RplPrem.CampaignReads.rf_event, entries_nil, ManySpend.RplPrem.CampaignReads.rf_nil,
    Nat.add_zero, Nat.zero_add, List.append_nil, List.nil_append] using h

private theorem simPhase_live_multi (i : Nat) (c : Unit) (r : ManySpend.Request)
    (x : AspisRR.Public) (ss : WalletStore)
    (sc cc : MultiTable.Seed rows)
    (H : Bytes → State) (s : OracleState Bytes State) :
    ManySpend.RplPrem.CampaignLive.liveFrom
      (entries ((simPhaseCall RPL_multi i c r x ss sc cc).runFrom H s).journal)
      ManySpend.RplPrem.CampaignReads.simSide ≤ 1 := by
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  have hcode := ManySpend.RplPrem.hLive_per_call pivot P.g P.base P.words (protocolLayout P)
    P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
    serialize (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
    (fun x _ => row.ready x) i c r x (sc.simCoins, sc.tapes j) ss (Multi.projectSeed (P_all) j cc)
  have h := ManySpend.RplPrem.CampaignLive.liveBound_journal
    (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
    _ 1 hcode (.simulator i .code) rfl H s
  simpa only [simPhaseCall, ManySpend.MultiRpl.provider, ManySpend.MultiRpl.phases, ManySpend.Rpl.phases,
    plift, HonestCall.lift, embed, PTrace.bind, PTrace.runFrom, runFrom_bind, entries_inl,
    entries_append, entries_map_inr, ManySpend.RplPrem.CampaignLive.lf_append,
    ManySpend.RplPrem.CampaignLive.lf_event, entries_nil, ManySpend.RplPrem.CampaignLive.lf_nil,
    Nat.add_zero, Nat.zero_add, List.append_nil, List.nil_append] using h

/-- FixE premise `hstmt`: `RPL_multi.base.publicationStatement p = (toInput parse p).statement`. -/
theorem inst_hstmt (parse : ManySpend2.AspisPublication.FullProofParser) :
    ∀ p, (RPL_multi).base.publicationStatement p = (ManySpend.RplPrem.toInput parse p).statement :=
  fun _ => rfl

/-- FixE premise `hReads`: simulator-side reads `≤ 1252 * calls` (0 `m`-dependence)
and verifier-side reads `≤ I` (from `hVerifierReads`, e.g. `AspisRR.TableEnv.table_hVerifierReads`). -/
theorem inst_hReads
    (dom : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest (P_all)) (wallet : HonestCall.Law PC50)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (MultiTable.Seed rows))
    (calls I : Nat)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hCalls : CallsBelow calls C)
    (hVerifierReads : ∀ d ∈ (lawInd (P_all) dom n rest wallet).weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL_multi Env () C { d with oracle := H })) verOrigin ≤ I) :
    ∀ d ∈ (lawInd (P_all) dom n rest wallet).weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL_multi Env () C { d with oracle := H })) simSide ≤ 1252 * calls ∧
      readsFrom (entries (simJournal RPL_multi Env () C { d with oracle := H })) verOrigin ≤ I := by
  intro d hd H
  have h := ManySpend.RplPrem.CampaignReads.scheduled_sim_bound RPL_multi Env 1252
    (simPhase_reads_multi rows fallback entry side initial simInitial cost charges serialize exposed)
    { d with oracle := H } H calls C () initial simInitial 0 0 0 OracleState.empty (Nat.zero_le _)
    (callsBelow_to_rplPrem hCalls)
  have hi : (RPL_multi).base.initial = initial := rfl
  have hs : (RPL_multi).base.simInitial = simInitial := rfl
  have hsim : readsFrom
      (entries (simJournal RPL_multi Env () C { d with oracle := H }))
      ManySpend.RplPrem.CampaignReads.simSide ≤ 1252 * calls := by
    simpa only [simJournal, pexecution, pscheduledExecution, hi, hs, Nat.zero_mul, Nat.add_zero, Nat.mul_comm] using h
  refine ⟨?_, hVerifierReads d hd H⟩
  rw [← simSide_eq_rplPrem]
  exact hsim

/-- FixE premise `hLive`: `SimLiveBelow D (mapProg toIn (coupledOf RPL_multi Env () C d)) calls`
(0 `m`-dependence; specializes to `modelEnvT` via `modelEnvT_hver`). -/
theorem inst_hLive
    (dom : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest (P_all)) (wallet : HonestCall.Law PC50)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (MultiTable.Seed rows))
    (D : Decoder) (toIn : Wire → Input)
    (hver : ∀ p, Env.verify p = verifyI D (toIn p))
    (calls : Nat)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hCalls : CallsBelow calls C) :
    ∀ d ∈ (lawInd (P_all) dom n rest wallet).weights.map Prod.fst,
      SimLiveBelow D (mapProg toIn (coupledOf RPL_multi Env () C d)) calls := by
  intro d _ H
  refine le_trans (simLive_le_simOff _) ?_
  rw [AspisRR.BlitzBoundary.run_map toIn Env.verify (verifyI D) hver H (coupledOf RPL_multi Env () C d)]
  rw [← coupledOf_oracle_irrel RPL_multi Env () C d H]
  have hlog := AspisRR.RealCoupling.coupled_log RPL_multi Env () C { d with oracle := H }
  dsimp only at hlog
  rw [hlog]
  refine le_trans (simOff_cjour_emitC_le_liveFrom toIn _ [] []) ?_
  rw [marked_map_fst_eq_entries, ← simSide_eq_rplPrem]
  have h := ManySpend.RplPrem.CampaignLive.scheduled_live_bound RPL_multi Env 1
    (simPhase_live_multi rows fallback entry side initial simInitial cost charges serialize exposed)
    { d with oracle := H } H calls C () initial simInitial 0 0 0 OracleState.empty (Nat.zero_le _)
    (callsBelow_to_rplPrem hCalls)
  have hi : (RPL_multi).base.initial = initial := rfl
  have hs : (RPL_multi).base.simInitial = simInitial := rfl
  simpa only [simJournal, pexecution, pscheduledExecution, hi, hs, Nat.zero_mul, Nat.add_zero, Nat.mul_one] using h

/-- FixE premise `hI`: `OracleResample lawInd oracleLawInd`. -/
theorem inst_hI
    (dom : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest (P_all)) (wallet : HonestCall.Law PC50) :
    OracleResample (lawInd (P_all) dom n rest wallet) (oracleLawInd (P_all) dom rest) :=
  inst_oracleResample rows dom n rest wallet

/-- FixE premise `hC`: `CoinResampleBelow lawInd calls coinsLawInd`. -/
theorem inst_hC
    (dom : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest (P_all)) (wallet : HonestCall.Law PC50)
    (calls : Nat) :
    CoinResampleBelow (lawInd (P_all) dom n rest wallet) calls (coinsLawInd (P_all) n rest wallet) :=
  inst_coinResampleBelow rows dom n rest wallet calls

/-- FixE premise `hStmtOK`: `HonestStatementsOK RPL_multi.base lawInd (fun x => x.tag = 2)`
under `hrowsTag : ∀ j, (rows j).publicInput.tag = 2` (satisfied by every real payment row
via `source_public_tag`). -/
theorem inst_hStmtOK
    (dom : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest (P_all)) (wallet : HonestCall.Law PC50)
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2) :
    HonestStatementsOK (RPL_multi).base (lawInd (P_all) dom n rest wallet) (fun x => x.tag = 2) := by
  intro d _ c r hall
  change r.publicInput.tag = 2
  rw [hall.2]
  exact hrowsTag (entry r.note)

/-- FixE premise `hGram`: `DeliveredPatchGrammarOK RPL_multi (toInput parse) (fun x => x.tag = 2) calls`
(unconditional, per-row via `phases_code_eq_row`). -/
theorem inst_hGram
    (parse : ManySpend2.AspisPublication.FullProofParser) (calls : Nat) :
    DeliveredPatchGrammarOK RPL_multi (ManySpend.RplPrem.toInput parse) (fun x => x.tag = 2) calls := by
  intro i hi c r x htag sm ss cc
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  exact ManySpend.RplPrem.FixB.deliveredPatchGrammarOK pivot P.g P.base P.words (protocolLayout P)
    P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain
    row.aw row.ae serialize
    (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
    (fun x _ => row.ready x) (fun _ => row.witness) (fun _ => False)
    (fun _ h => False.elim h.2) (fun _ h => False.elim h.2) (fun _ h => False.elim h.2)
    initial simInitial cost charges exposed parse calls
    i hi c r x htag (sm.1, sm.2 j) ss (Multi.projectSeed (P_all) j cc)

/-- FixE premise `hNoFail`: `NoPatchOnFailure RPL_multi StmtOK calls`
(unconditional, per-row via `phases_code_eq_row`). -/
theorem inst_hNoFail (StmtOK : AspisRR.Public → Prop) (calls : Nat) :
    NoPatchOnFailure RPL_multi StmtOK calls := by
  intro i hi c r x hok sm ss cc
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  exact ManySpend.RplPrem.FixB.noPatchOnFailure pivot P.g P.base P.words (protocolLayout P)
    P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain
    row.aw row.ae serialize
    (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
    (fun x _ => row.ready x) (fun _ => row.witness) (fun _ => False)
    (fun _ h => False.elim h.2) (fun _ h => False.elim h.2) (fun _ h => False.elim h.2)
    initial simInitial cost charges exposed StmtOK calls
    i hi c r x hok (sm.1, sm.2 j) ss (Multi.projectSeed (P_all) j cc)

end MultiPrem
end ManySpend.MultiRpl
end

#print axioms ManySpend.MultiRpl.inst_hstmt
#print axioms ManySpend.MultiRpl.inst_hReads
#print axioms ManySpend.MultiRpl.inst_hLive
#print axioms ManySpend.MultiRpl.inst_hI
#print axioms ManySpend.MultiRpl.inst_hC
#print axioms ManySpend.MultiRpl.inst_hStmtOK
#print axioms ManySpend.MultiRpl.inst_hGram
#print axioms ManySpend.MultiRpl.inst_hNoFail
