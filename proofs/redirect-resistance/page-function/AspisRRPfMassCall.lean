import AspisRRPfMassLocal
import AspisRRPfMassCoin
import AspisRRPfMassTop
import RrFinalM2Earlier

/-! # AspisRRPfMassCall — Full per-call and union-over-calls `ProgrammingFailure` mass bound

Assembles the exact bound on
`(MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet).mass (fun d => ProgrammingFailure (simJournal RPL Env () C d))`
for any budget `b` with `b.work ≤ 2^100`, `b.submissions ≤ 2^100`, `b.calls ≤ 2^20`, `InClass b C`,
`CallsBelow b.calls C`, and `tableFullCarrier (multiRowParams rows serialize) extra ⊆ dom`:
- `pfNr b := b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111`
- `pfMassRaw b`: explicit closed rational formula summing the 5 per-call pieces over `owner : Fin b.calls`:
  1. Coin-derived patch hits on `priorSeen`: `(Nr + 120 * calls) * epsPProved`
  2. Coin-derived patch self-duplicates: `epsCProved`
  3. Tree `SlotStale` (levels `0 .. 16`): `(Nr + 120 * calls) * epsPProved + 1122 * (Nr + 120 * calls + 1122) / 2^256`
  4. Level-17 staleness off `SlotStale`: `66 * (Nr + 120 * calls + 1188) / 2^256`
  5. Top-3 patch hit/collision off `SlotStale ∪ Level17Stale`: `3 * (Nr + 120 * calls + 1190) / 2^256`

No Aeneas imports; keeps memory footprint minimal. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRR.PfMass.Call

open Classical
open scoped BigOperators
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1.LiteralByteProtocol (Decoder)
open HonestCall HonestCall.Rev2
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealHidden AspisRR.RealSwap AspisRR.Seam.Generic AspisRR.Seam3.Generic
open AspisRR.Table AspisRR.TableB4 AspisRR.TableCore AspisRR.TablePrefix AspisRR.TableGlue
open AspisRR.TableEnv AspisRREnv
open ManySpend ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.PublicCampaign
open ManySpend.SimFresh ManySpend.SimCons ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4 ManySpend.Rpl.Openings
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiRpl.B4.Guarded
open ManySpend.MultiRpl.OpenBridge ManySpend.RrFinalM2
open AspisRR.PfMass.Local AspisRR.PfMass.Coin AspisRR.PfMass.Top

attribute [local irreducible] callDraw callStore tapeExpect simLaw execute treeTasks

private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- Prior-read upper bound `Nr` matching `table_slot_facts_120` / `RrFinalM2Earlier`. -/
def pfNr (b : HonestCall.Budget) : Nat :=
  b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111

/-- Explicit closed-form programming-failure mass bound for a campaign of budget `b`. -/
def pfMassRaw (b : HonestCall.Budget) : ℚ :=
  let Nr := pfNr b
  (b.calls : ℚ) *
    (2 * (((Nr + b.calls * 120 : Nat) : ℚ) * epsPProved) +
     epsCProved +
     (1122 : ℚ) * (((Nr + b.calls * 120 + 1122 : Nat) : ℚ) / (2 : ℚ) ^ 256) +
     (66 : ℚ) * (((Nr + b.calls * 120 + 1188 : Nat) : ℚ) / (2 : ℚ) ^ 256) +
     (3 : ℚ) * (((Nr + b.calls * 120 + 1190 : Nat) : ℚ) / (2 : ℚ) ^ 256))

/-! ### 1. Program-evaluation helpers for `readTasks` and `MultiRpl.phases` -/

private theorem progEval_bind {Q A R S : Type} (O : Q → A)
    (p : HonestCall.Program Q A R) (f : R → HonestCall.Program Q A S) :
    progEval O (p.bind f) =
      let z := progEval O p
      let w := progEval O (f z.2)
      (z.1 ++ w.1, w.2) := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [HonestCall.Program.bind, progEval, ih (O q), List.cons_append]

private theorem progEval_readTasks (O : Bytes → State) :
    ∀ (tasks : List Task) (tr : TreeReader),
      progEval O (readTasks tasks tr) = ((execute O tasks tr).2.map Prod.snd, (execute O tasks tr).1)
  | [], tr => by simp only [readTasks, progEval, execute, List.map_nil]
  | task :: rest, tr => by
    simp only [readTasks, progEval, execute, List.map_cons,
      progEval_readTasks O rest (setLabel tr task.target (O (task.address tr)))]

private theorem effective_eq_oracle_of_not_mem
    (ps : List (Bytes × State × Nat)) (O : Bytes → State) (a : Bytes)
    (hna : a ∉ ps.map Prod.fst) :
    effective ps O a = O a := by
  have hnone : findPatch ps a = none := by
    induction ps with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hna
      simp only [findPatch, Ne.symm hna.1, ↓reduceIte]
      exact ih hna.2
  simp only [effective, hnone]

private theorem indicator_le_sum5 (p1 p2 p3 p4 p5 : Prop) :
    PTOP.T1AssemblyPivot.indicator (p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5) ≤
      PTOP.T1AssemblyPivot.indicator p1 + PTOP.T1AssemblyPivot.indicator p2 +
      PTOP.T1AssemblyPivot.indicator p3 + PTOP.T1AssemblyPivot.indicator p4 +
      PTOP.T1AssemblyPivot.indicator p5 := by
  unfold PTOP.T1AssemblyPivot.indicator
  by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;> by_cases h4 : p4 <;> by_cases h5 : p5 <;>
    simp [h1, h2, h3, h4, h5] <;> norm_num

private theorem expectation_comm_local {A B : Type} (LA : HonestCall.Law A) (LB : HonestCall.Law B) (f : A → B → ℚ) :
    expectation LA (fun a => expectation LB (fun b => f a b)) =
    expectation LB (fun b => expectation LA (fun a => f a b)) := by
  have hlist : ∀ (xs : List (A × ℚ)) (ys : List (B × ℚ)),
      listExpect xs (fun a => listExpect ys (fun b => f a b)) =
      listExpect ys (fun b => listExpect xs (fun a => f a b)) := by
    intro xs
    induction xs with
    | nil =>
      intro ys; induction ys with
      | nil => simp [listExpect]
      | cons y ytl ihy =>
        simp only [listExpect, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, mul_zero, zero_add] at ihy ⊢
        exact ihy
    | cons x xtl ihx =>
      intro ys; induction ys with
      | nil =>
        have h0 := ihx []
        simp only [listExpect, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, mul_zero, zero_add] at h0 ⊢
        exact h0
      | cons y ytl ihy =>
        have h1 := ihx (y :: ytl)
        have h2 := ihy
        have h3 := ihx ytl
        simp only [listExpect, List.map_cons, List.sum_cons] at h1 h2 h3 ⊢
        linarith
  exact hlist LA.weights LB.weights

/-! ### 2. Main theorem for arbitrary budget `b` -/

theorem pfMass_lawInd_le
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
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
    (hw : b.work ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100) (hc : b.calls ≤ 2 ^ 20)
    (hC : InClass b C) (hCalls : CallsBelow b.calls C)
    (hdom : tableFullCarrier (multiRowParams rows serialize) extra ⊆ dom) :
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => ProgrammingFailure (simJournal RPL Env () C d)) ≤ pfMassRaw b := by
  let P := MultiTable.protocols rows
  let prm := multiRowParams rows serialize
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let rd := multiRowDispatch rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let lawB := MultiRpl.lawInd P dom b.calls rest wallet
  let td := multiTableDraw P dom b.calls rest
  let defaultView : PublicView := ⟨(rows fallback).publicInput, 0, ⟨fun _ _ => false, [], initial.history⟩⟩
  let Nr : Nat := pfNr b
  have hCardLt : Nr + b.calls * 120 < 2 ^ 512 := by
    dsimp only [Nr, pfNr]; omega
  have hBudgetAll : ∀ table real sim,
      Budgeted b (entries (simJournal RPL Env () C (td.draw table real sim))) :=
    fun table real sim => inClass_budgeted_sim RPL Env () b C hC (td.draw table real sim) (td.draw table real sim).oracle
  have hReadsAll : ∀ table real sim,
      readsFrom (entries (simJournal RPL Env () C (td.draw table real sim))) simSide ≤ 1252 * b.calls ∧
      readsFrom (entries (simJournal RPL Env () C (td.draw table real sim))) verOrigin ≤ 1111 * b.submissions :=
    fun table real sim => table_hReads_all_draws rows fallback entry side initial simInitial cost charges
      serialize exposed D parse b C hC hCalls (td.draw table real sim)
  let hSlots := table_slot_facts_120 prm RPL rd
    state_bytes_injective card_state_eq_two_pow_256
    Env C extra dom b.calls Nr (0 : State) td fallback defaultView
    b (1252 * b.calls) (1111 * b.submissions)
    hdom hCardLt (le_refl Nr) hCalls
    hBudgetAll hReadsAll
    (abs_providerPatchCapBelow_120 prm RPL rd b.calls)
    (fun row => multiRow_hOpenLen rows serialize row)
    (fun row => multiRow_callDrawOpeningsMatch rows serialize row)
    table_executeReceiptsMatchTreeValOn
    (fun row => multiRow_leafAddrsInAttemptCarrier rows serialize row)
  have hN : NonceAtom wallet := nonceAtom_walletLaw mu nu side.keys
  have hD_nodes : ∀ l r : State, AspisRR.BlitzB2cW2.node l r ∈ dom :=
    hD_nodes_of_tableFullCarrier prm extra dom hdom
  have hD_leaves : ∀ (row : Fin m) v pc dig tape j pub replay,
      rowCallDraw (prm row) v pc dig tape = .inr (some (j, pub, replay)) →
      ∀ q ∈ pub.openings, ∀ t : Fin 3,
        AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
          (opening q t).leaf.payload (opening q t).leaf.salt ∈ dom :=
    hD_leaves_of_tableFullCarrier prm extra dom hdom
      (fun row => multiRow_leafAddrsInAttemptCarrier rows serialize row)
  have hD_card : Nr + b.calls * 120 < dom.card :=
    hD_card_of_tableFullCarrier prm state_bytes_injective card_state_eq_two_pow_256 extra dom hdom Nr b.calls 120 hCardLt
  -- Define the 5 per-call bad events on `(table, real, sim)`
  let infoOf : Fin b.calls → (Fin b.calls → MultiRpl.Seed P) → (Fin b.calls → MultiRpl.Seed P) →
      (↥dom → State) → Option CoreInfo :=
    fun owner real sim table => tablePubInfo prm RPL rd Env C td owner table real sim
  let priorOf : Fin b.calls → (Fin b.calls → MultiRpl.Seed P) → (Fin b.calls → MultiRpl.Seed P) →
      (↥dom → State) → List Bytes :=
    fun owner real sim table => tablePriorReadsOf RPL Env C td owner table real sim
  let earlierOf : Fin b.calls → (Fin b.calls → MultiRpl.Seed P) → (Fin b.calls → MultiRpl.Seed P) →
      (↥dom → State) → List Bytes :=
    fun owner real sim table => tableEarlierPatchesOf RPL Env C td owner table real sim
  let sysOf : Fin b.calls → (Fin b.calls → MultiRpl.Seed P) → (Fin b.calls → MultiRpl.Seed P) → CallSlotSystem dom :=
    fun owner real sim => tableSlotSys prm RPL rd Env C dom b.calls (0 : State) td owner real sim
  have hPriorLen : ∀ owner table real sim, (priorOf owner real sim table).length ≤ Nr :=
    fun owner table real sim =>
      table_hPriorLen prm RPL rd Env C b (1252 * b.calls) (1111 * b.submissions) td
        hBudgetAll hReadsAll owner table real sim
  have hPatchLen : ∀ owner table real sim, (earlierOf owner real sim table).length ≤ b.calls * 120 :=
    table_hPatchLen RPL Env C 120 td (abs_providerPatchCapBelow_120 prm RPL rd b.calls)
  let EvCoinHit : Fin b.calls → (↥dom → State) → (Fin b.calls → MultiRpl.Seed P) → (Fin b.calls → MultiRpl.Seed P) → Prop :=
    fun owner table real sim =>
      let row := tableRowOf prm RPL rd Env C td fallback owner table real sim
      let Pj := P row
      ∃ z ∈ outputReads62 (callDraw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext
        Pj.terminal Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
        (tableViewOf prm RPL rd Env C td defaultView owner table real sim)
        (sim owner).simCoins (tableDigOf RPL Env C td owner table real sim) id ((sim owner).tapes row)),
        z.1 ∈ priorOf owner real sim table ++ earlierOf owner real sim table
  let EvCoinDup : Fin b.calls → (↥dom → State) → (Fin b.calls → MultiRpl.Seed P) → (Fin b.calls → MultiRpl.Seed P) → Prop :=
    fun owner table real sim =>
      let row := tableRowOf prm RPL rd Env C td fallback owner table real sim
      let Pj := P row
      ∃ k : Fin PTOP.CallLawPivot.K,
        AttemptBad pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
          Pj.queryPoint Pj.foldPoint ((sim owner).tapes row k)
          (preWord (tableViewOf prm RPL rd Env C td defaultView owner table real sim)
            (tableDigOf RPL Env C td owner table real sim) (publicCoins (sim owner).simCoins k.val).1)
  let EvSlotStale : Fin b.calls → (↥dom → State) → (Fin b.calls → MultiRpl.Seed P) → (Fin b.calls → MultiRpl.Seed P) → Prop :=
    fun owner table real sim => SlotStale (sysOf owner real sim) table
  let EvL17Stale : Fin b.calls → (↥dom → State) → (Fin b.calls → MultiRpl.Seed P) → (Fin b.calls → MultiRpl.Seed P) → Prop :=
    fun owner table real sim =>
      ¬ SlotStale (sysOf owner real sim) table ∧
      Level17Stale (infoOf owner real sim) (sysOf owner real sim) (0 : State) table
  let EvTopBad : Fin b.calls → (↥dom → State) → (Fin b.calls → MultiRpl.Seed P) → (Fin b.calls → MultiRpl.Seed P) → Prop :=
    fun owner table real sim =>
      AllTreeFresh (infoOf owner real sim) (sysOf owner real sim) (0 : State) table ∧
      TopBad (infoOf owner real sim) (sysOf owner real sim) (0 : State) table
  -- Pointwise cover: `ProgrammingFailure` implies one of the 5 events for some `owner : Fin b.calls`
  have hcover : ∀ (table : ↥dom → State) (real sim : Fin b.calls → MultiRpl.Seed P),
      ProgrammingFailure (simJournal RPL Env () C (MultiRpl.drawOfInd P dom b.calls rest table real sim)) →
      ∃ owner : Fin b.calls,
        EvCoinHit owner table real sim ∨ EvCoinDup owner table real sim ∨
        EvSlotStale owner table real sim ∨ EvL17Stale owner table real sim ∨
        EvTopBad owner table real sim := by
    intro table real sim hpf
    have htd_eq : MultiRpl.drawOfInd P dom b.calls rest table real sim = td.draw table real sim := rfl
    rw [htd_eq] at hpf
    obtain ⟨owner, h, hres, hal, hdrop⟩ := pf_localize_raw RPL Env () b.calls C hCalls (td.draw table real sim) hpf
    refine ⟨owner, ?_⟩
    let d := td.draw table real sim
    let z := callPrefixRun RPL Env () C owner.val d
    let x := RPL.base.publicOf d.family h.c h.r
    let row := rd.lookup x
    let Pj := P row
    let v := adapterView (prm row).variant (prm row).available x h.ss
    let O := effective z.final.patches d.oracle
    let dig := O x.pubBytes
    have hseed_eq : d.simSamplerCoins owner.val = sim owner := by
      dsimp only [d]; rw [td.simSamplerCoins_eq]; simp only [owner.isLt, ↓reduceDIte]
    -- Unfold `zPre` for `MultiRpl.phases`
    let zPre := (preTrace RPL owner.val h.c h.r x h.ss (d.simSamplerCoins owner.val)
      (d.simCodeCoins owner.val)).runFrom d.oracle z.final
    have hzPre_patches : zPre.final.patches = z.final.patches := by
      dsimp only [zPre, preTrace]
      simp only [PTrace.runFrom, runFrom_bind]
      rw [runFrom_plift_patches_eq, runFrom_plift_patches_eq]
    have hcode_res : zPre.result =
        (progEval O (RPL.simulateP.code owner.val h.c h.r x ((sim owner).simCoins, (sim owner).tapes) h.ss
          (d.simCodeCoins owner.val))).2 := by
      dsimp only [zPre, preTrace]
      simp only [PTrace.runFrom, runFrom_bind, runFrom_plift_result_eq, runFrom_plift_patches_eq]
      have hsam : (progEval O (RPL.simulateP.sampler owner.val h.c h.r x h.ss (d.simSamplerCoins owner.val))).2 =
          (((sim owner).simCoins, (sim owner).tapes), h.ss) := by
        rw [hseed_eq]; rfl
      rw [hsam]
    have hcode_reads : ∀ q, q ∈ zPre.final.reads.map Prod.fst ↔
        q ∈ (progEval O (RPL.simulateP.code owner.val h.c h.r x ((sim owner).simCoins, (sim owner).tapes) h.ss
          (d.simCodeCoins owner.val))).1.map Prod.fst ∨ q ∈ z.final.reads.map Prod.fst := by
      intro q
      dsimp only [zPre, preTrace]
      simp only [PTrace.runFrom, runFrom_bind]
      have hsam_r : ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := RplWire)
          (Ctx := Unit) (.simulator owner.val .sampler)
          (RPL.simulateP.sampler owner.val h.c h.r x h.ss (d.simSamplerCoins owner.val))).runFrom d.oracle z.final).final =
          z.final := rfl
      have hsam_v : ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := RplWire)
          (Ctx := Unit) (.simulator owner.val .sampler)
          (RPL.simulateP.sampler owner.val h.c h.r x h.ss (d.simSamplerCoins owner.val))).runFrom d.oracle z.final).result =
          (((sim owner).simCoins, (sim owner).tapes), h.ss) := by
        rw [hseed_eq]; rfl
      rw [hsam_v, hsam_r]
      exact runFrom_plift_reads_mem _ _ _ _ q
    -- Evaluate `RPL.simulateP.code`
    let obs := callDraw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
      Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
      v (sim owner).simCoins dig id ((sim owner).tapes row)
    cases hobs : obs with
    | inl tag =>
      have hobs' : callDraw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
          Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
          (adapterView (prm row).variant (prm row).available x h.ss) (sim owner).simCoins (O x.pubBytes) id
          ((sim owner).tapes row) = .inl tag := hobs
      have hpts_nil : zPre.result.1.2 = [] := by
        rw [hcode_res]
        change (progEval O (.ask x.pubBytes fun dig' =>
          ManySpend.Rpl.adapterProgram pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
            Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4 serialize
            (prm row).variant (prm row).available x h.ss (sim owner).simCoins ((sim owner).tapes row) dig')).2.1.2 = []
        simp only [progEval, ManySpend.Rpl.adapterProgram, hobs', adapterResult, outputReads62]
      rw [hpts_nil] at hdrop
      rcases hdrop with ⟨e, he, _⟩ | hnd
      · cases he
      · exact absurd List.nodup_nil hnd
    | inr op =>
      cases op with
      | none =>
        have hobs' : callDraw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
            Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
            (adapterView (prm row).variant (prm row).available x h.ss) (sim owner).simCoins (O x.pubBytes) id
            ((sim owner).tapes row) = .inr none := hobs
        have hpts_nil : zPre.result.1.2 = [] := by
          rw [hcode_res]
          change (progEval O (.ask x.pubBytes fun dig' =>
            ManySpend.Rpl.adapterProgram pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
              Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4 serialize
              (prm row).variant (prm row).available x h.ss (sim owner).simCoins ((sim owner).tapes row) dig')).2.1.2 = []
          simp only [progEval, ManySpend.Rpl.adapterProgram, hobs', adapterResult, outputReads62]
        rw [hpts_nil] at hdrop
        rcases hdrop with ⟨e, he, _⟩ | hnd
        · cases he
        · exact absurd List.nodup_nil hnd
      | some triple =>
        rcases triple with ⟨j, pub, replay⟩
        have hobs' : callDraw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
            Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
            (adapterView (prm row).variant (prm row).available x h.ss) (sim owner).simCoins (O x.pubBytes) id
            ((sim owner).tapes row) = .inr (some (j, pub, replay)) := hobs
        let tc := publicTCReader ((sim owner).tapes row j).tc
        let qs := (decodePublic40 tc).queries
        let before := finiteReader (publicTRPositions qs) ((sim owner).tapes row j).tr
        let nonce := (publicCoins (sim owner).simCoins j.val).1
        let after := (execute O (treeTasks pub) before).1
        let C_part := transcriptLogX x pub tc ++ headReadsX x v.variant dig nonce before
        let Top_part := topPatches after
        have hrow_eq : tableRowOf prm RPL rd Env C td fallback owner table real sim = row := by
          unfold tableRowOf; dsimp only; rw [hres]
        have hview_eq : tableViewOf prm RPL rd Env C td defaultView owner table real sim = v := by
          unfold tableViewOf; dsimp only; rw [hres]
        have hdig_eq : tableDigOf RPL Env C td owner table real sim = dig := by
          unfold tableDigOf; dsimp only; rw [hres]; dsimp only; rw [hal]; simp only [↓reduceIte]; rfl
        have hinfo_eq : infoOf owner real sim table = some (j, pub, replay, before) := by
          unfold infoOf tablePubInfo; dsimp only; rw [hres]; dsimp only; rw [hal]; simp only [↓reduceIte]
          have hobs_r : rowCallDraw (prm (rd.lookup (RPL.base.publicOf (td.draw table real sim).family h.c h.r)))
              (adapterView (prm (rd.lookup (RPL.base.publicOf (td.draw table real sim).family h.c h.r))).variant
                (prm (rd.lookup (RPL.base.publicOf (td.draw table real sim).family h.c h.r))).available
                (RPL.base.publicOf (td.draw table real sim).family h.c h.r) h.ss)
              (rd.proj (rd.lookup (RPL.base.publicOf (td.draw table real sim).family h.c h.r)) (sim owner)).simCoins
              (effective (callPrefixRun RPL Env () C (↑owner) (td.draw table real sim)).final.patches
                (td.draw table real sim).oracle (RPL.base.publicOf (td.draw table real sim).family h.c h.r).pubBytes)
              (rd.proj (rd.lookup (RPL.base.publicOf (td.draw table real sim).family h.c h.r)) (sim owner)).publicTape =
              .inr (some (j, pub, replay)) := hobs
          rw [hobs_r]; rfl
        have hpts_eq : zPre.result.1.2 = C_part ++ Top_part := by
          rw [hcode_res]
          change (progEval O (.ask x.pubBytes fun dig' =>
            ManySpend.Rpl.adapterProgram pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
              Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4 serialize
              (prm row).variant (prm row).available x h.ss (sim owner).simCoins ((sim owner).tapes row) dig')).2.1.2 = _
          simp only [progEval, ManySpend.Rpl.adapterProgram, hobs', progEval_bind, progEval_readTasks]
          dsimp only [C_part, Top_part, after]
          rw [transcriptLogX_replacePublication, headReadsX_execute_treeTasks]
        have hreads_sub : ∀ q, q ∈ zPre.final.reads.map Prod.fst ∨ q ∈ zPre.final.patches.map Prod.fst →
            q ∈ (sysOf owner real sim).priorSeen table ∨
            q ∈ ((execute O (treeTasks pub) before).2.map Prod.snd).map Prod.fst := by
          intro q hq
          rcases hq with hr | hp
          · rcases (hcode_reads q).mp hr with hcode_q | hz_q
            · have hcode_list : (progEval O (RPL.simulateP.code owner.val h.c h.r x
                  ((sim owner).simCoins, (sim owner).tapes) h.ss (d.simCodeCoins owner.val))).1 =
                  (x.pubBytes, dig) :: (execute O (treeTasks pub) before).2.map Prod.snd := by
                change (progEval O (.ask x.pubBytes fun dig' =>
                  ManySpend.Rpl.adapterProgram pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
                    Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4 serialize
                    (prm row).variant (prm row).available x h.ss (sim owner).simCoins ((sim owner).tapes row) dig')).1 = _
                simp only [progEval, ManySpend.Rpl.adapterProgram, hobs', progEval_bind, progEval_readTasks, List.append_nil]
                rfl
              rw [hcode_list, List.map_cons, List.mem_cons] at hcode_q
              rcases hcode_q with rfl | htree_q
              · left
                exact List.mem_append_left _ (anchor_mem_tablePriorReadsOf RPL Env C td owner table real sim h hres hal)
              · exact Or.inr htree_q
            · left
              rcases callPrefixRun_reads_subset_raw_or_patches RPL Env () C owner.val d q hz_q with hraw | hpat
              · exact List.mem_append_left _ (callPrefixRawReads_subset_tablePriorReadsOf RPL Env C td owner table real sim q hraw)
              · exact List.mem_append_right _ hpat
          · left
            rw [hzPre_patches] at hp
            exact List.mem_append_right _ hp
        -- Extract coin-patch facts and bounded/coherent facts from `hobs`
        obtain ⟨hC_sub, hC_disj, hC_nd⟩ :=
          callDraw_coinPatches_facts pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
            Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
            v (sim owner).simCoins dig ((sim owner).tapes row) j pub replay hobs
        have hBounded : ∀ t k, k ∈ positions pub t → k < 2 ^ treeHeightX :=
          callDraw_bounded pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
            Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
            v (sim owner).simCoins dig ((sim owner).tapes row) j pub replay hobs
        have hCoh : LeafCoherent pub :=
          callDraw_leaf_coherent pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
            Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
            v (sim owner).simCoins dig ((sim owner).tapes row) j pub replay hobs
        have hOpenEq22 : pub.openings.length = 22 :=
          multiRow_openings_length_eq_22 rows serialize row v (sim owner).simCoins dig ((sim owner).tapes row)
            j pub replay hobs
        have hpos : 0 < pub.openings.length := by omega
        -- Check whether a drop came from `C_part` or `Top_part`
        rw [hpts_eq] at hdrop
        have hC_not_tree : ∀ e ∈ C_part, e.1 ∉ ((execute O (treeTasks pub) before).2.map Prod.snd).map Prod.fst := by
          intro e he hmem
          obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
          obtain ⟨rec, hrec, rfl⟩ := List.mem_map.mp hp
          rcases execute_receipt_addr_mem O before pub hBounded hCoh rec hrec with
            ⟨q, hq, t, hleaf, _⟩ | ⟨_, _, _, _, ⟨l, r, hnode⟩, _⟩
          · exact (hC_disj e he).2 q hq t (hpe.symm.trans hleaf)
          · exact (hC_disj e he).1 l r (hpe.symm.trans hnode)
        have hC_not_top : ∀ e ∈ C_part, ∀ f ∈ Top_part, e.1 ≠ f.1 := by
          intro e he f hf
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
          exact (hC_disj e he).1 _ _
        have hsplit :
            (∃ e ∈ C_part, e.1 ∈ (sysOf owner real sim).priorSeen table) ∨
            ¬ (C_part.map Prod.fst).Nodup ∨
            ((∃ z ∈ Top_part, z.1 ∈ (sysOf owner real sim).priorSeen table ∨
                z.1 ∈ ((execute O (treeTasks pub) before).2.map Prod.snd).map Prod.fst) ∨
              ¬ (Top_part.map Prod.fst).Nodup) := by
          rcases hdrop with ⟨e, he, hhit⟩ | hnd
          · rcases List.mem_append.mp he with heC | heT
            · rcases hreads_sub e.1 hhit with hp | ht
              · exact Or.inl ⟨e, heC, hp⟩
              · exact absurd ht (hC_not_tree e heC)
            · exact Or.inr (Or.inr (Or.inl ⟨e, heT, hreads_sub e.1 hhit⟩))
          · rw [List.map_append, List.nodup_append] at hnd
            by_cases hndC : (C_part.map Prod.fst).Nodup
            · by_cases hndT : (Top_part.map Prod.fst).Nodup
              · exfalso; apply hnd; refine ⟨hndC, hndT, ?_⟩
                intro a ha b hb heq
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
                obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
                exact hC_not_top e he f hf heq
              · exact Or.inr (Or.inr (Or.inr hndT))
            · exact Or.inr (Or.inl hndC)
        rcases hsplit with ⟨e, heC, heSeen⟩ | hndC | htopDrop
        · left
          dsimp only [EvCoinHit]
          rw [hrow_eq, hview_eq, hdig_eq]
          exact ⟨e, hC_sub e heC, heSeen⟩
        · right; left
          dsimp only [EvCoinDup]
          rw [hrow_eq, hview_eq, hdig_eq]
          exact hC_nd hndC
        · by_cases hst : SlotStale (sysOf owner real sim) table
          · exact Or.inr (Or.inr (Or.inl hst))
          · by_cases hl17 : Level17Stale (infoOf owner real sim) (sysOf owner real sim) (0 : State) table
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hst, hl17⟩)))
            · right; right; right; right
              refine ⟨⟨hst, hl17⟩, ?_⟩
              have hK_agree : ∀ a ∈ dom, a ∉ earlierOf owner real sim table →
                  O a = ManySpend.Rpl.B4.tableLookup (0 : State) table a := by
                intro a haD hna
                dsimp only [O]
                rw [effective_eq_oracle_of_not_mem z.final.patches d.oracle a hna]
                dsimp only [d]
                rw [td.oracle_eq]
                simp only [haD, ↓reduceDIte, ManySpend.Rpl.B4.tableLookup]
              exact topPatches_drop_implies_topBad dom (0 : State)
                (infoOf owner real sim) (priorOf owner real sim) (earlierOf owner real sim)
                table j pub replay before hinfo_eq hpos hD_nodes
                (hD_leaves row v (sim owner).simCoins dig ((sim owner).tapes row) j pub replay hobs)
                hBounded hCoh (by omega) O hK_agree ⟨hst, hl17⟩ htopDrop
  -- Bound each of the 5 events per call `owner : Fin b.calls`
  let SL := Multi.tableSeedLaw P wallet
  let TL := tapeLaw SL b.calls
  let U := uniformLaw (↥dom → State)
  have hperCall : ∀ owner : Fin b.calls,
      expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
        PTOP.T1AssemblyPivot.indicator
          (EvCoinHit owner table real sim ∨ EvCoinDup owner table real sim ∨
           EvSlotStale owner table real sim ∨ EvL17Stale owner table real sim ∨
           EvTopBad owner table real sim)))) ≤
      2 * (((Nr + b.calls * 120 : Nat) : ℚ) * epsPProved) +
      epsCProved +
      (1122 : ℚ) * (((Nr + b.calls * 120 + 1122 : Nat) : ℚ) / (2 : ℚ) ^ 256) +
      (66 : ℚ) * (((Nr + b.calls * 120 + 1188 : Nat) : ℚ) / (2 : ℚ) ^ 256) +
      (3 : ℚ) * (((Nr + b.calls * 120 + 1190 : Nat) : ℚ) / (2 : ℚ) ^ 256) := by
    intro owner
    -- (1) CoinHit
    have h1 : expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
        PTOP.T1AssemblyPivot.indicator (EvCoinHit owner table real sim)))) ≤
        ((Nr + b.calls * 120 : Nat) : ℚ) * epsPProved := by
      refine lawInd_coin_hit_le P dom b.calls (Nr + b.calls * 120) rest wallet hN owner
        (tableRowOf prm RPL rd Env C td fallback owner)
        (tableViewOf prm RPL rd Env C td defaultView owner)
        (tableDigOf RPL Env C td owner)
        (fun table real simRest =>
          tablePriorReadsOf RPL Env C td owner table real simRest ++
          tableEarlierPatchesOf RPL Env C td owner table real simRest)
        (fun table real simRest => by
          rw [List.length_append]
          exact Nat.add_le_add (hPriorLen owner table real simRest)
            (hPatchLen owner table real simRest))
        (EvCoinHit owner) ?_
      intro table real simRest seed
      dsimp only [EvCoinHit, priorOf, earlierOf]
      intro he
      rw [tableRowOf_replaceSeed prm RPL rd Env C td fallback owner table real simRest seed,
          tableViewOf_replaceSeed prm RPL rd Env C td defaultView owner table real simRest seed,
          tableDigOf_replaceSeed RPL Env C td owner table real simRest seed,
          tablePriorReadsOf_replaceSeed RPL Env C td owner table real simRest seed,
          tableEarlierPatchesOf_replaceSeed RPL Env C td owner table real simRest seed] at he
      simpa only [replaceSeed, ↓reduceIte] using he
    -- (2) CoinDup
    have h2 : expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
        PTOP.T1AssemblyPivot.indicator (EvCoinDup owner table real sim)))) ≤ epsCProved := by
      refine lawInd_coin_dup_le P dom b.calls rest wallet owner
        (tableRowOf prm RPL rd Env C td fallback owner)
        (tableViewOf prm RPL rd Env C td defaultView owner)
        (tableDigOf RPL Env C td owner)
        (EvCoinDup owner) ?_
      intro table real simRest seed
      dsimp only [EvCoinDup]
      intro he
      rw [tableRowOf_replaceSeed prm RPL rd Env C td fallback owner table real simRest seed,
          tableViewOf_replaceSeed prm RPL rd Env C td defaultView owner table real simRest seed,
          tableDigOf_replaceSeed RPL Env C td owner table real simRest seed] at he
      simpa only [replaceSeed, ↓reduceIte] using he
    -- (3) SlotStale
    have h3 : expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
        PTOP.T1AssemblyPivot.indicator (EvSlotStale owner table real sim)))) ≤
        ((Nr + b.calls * 120 : Nat) : ℚ) * epsPProved +
        (1122 : ℚ) * (((Nr + b.calls * 120 + 1122 : Nat) : ℚ) / (2 : ℚ) ^ 256) := by
      have hst := ManySpend.MultiRpl.B4.Guarded.lawInd_slotStale_bound P state_bytes_injective dom b.calls Nr 120 (0 : State)
        rest wallet hN owner (hSlots.slotSys owner) (hSlots.hAdaptive owner)
        (hSlots.rowOf owner) (hSlots.viewOf owner) (hSlots.digOf owner)
        (hSlots.priorReadsOf owner) (hSlots.earlierPatchesOf owner)
        (hSlots.hPriorLen owner) (hSlots.hPatchLen owner)
        (fun table real simRest seed => ⟨(hSlots.hOwnerCausal owner table real simRest seed).1,
          (hSlots.hOwnerCausal owner table real simRest seed).2.1⟩)
        (fun table real simRest seed => (hSlots.hOwnerCausal owner table real simRest seed).2.2)
        hSlots.leafCoord (hSlots.hLeafSelfColl owner)
      have h1122 : ManySpend.Rpl.Root3.internalNodesPerCall = 1122 := rfl
      dsimp only [EvSlotStale, sysOf, hSlots, table_slot_facts_120, table_slot_facts, U, TL] at hst ⊢
      simpa only [h1122, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hst
    -- Helper: core_adaptiveSound hypotheses for fixed `(real, sim)`
    have hCoreHyps : ∀ real sim,
        (∀ table, (priorOf owner real sim table).length ≤ Nr) ∧
        (∀ table, (earlierOf owner real sim table).length ≤ b.calls * 120) ∧
        (∀ table j pub replay before, infoOf owner real sim table = some (j, pub, replay, before) →
          ∀ q ∈ pub.openings, ∀ t : Fin 3,
            AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
              (opening q t).leaf.payload (opening q t).leaf.salt ∈ dom) ∧
        (∀ table j pub replay before, infoOf owner real sim table = some (j, pub, replay, before) →
          ∀ t k, k ∈ positions pub t → k < 2 ^ treeHeightX) ∧
        (∀ table j pub replay before, infoOf owner real sim table = some (j, pub, replay, before) →
          LeafCoherent pub) ∧
        (∀ table j pub replay before, infoOf owner real sim table = some (j, pub, replay, before) →
          pub.openings.length ≤ 22) := by
      intro real sim
      refine ⟨fun table => hPriorLen owner table real sim,
        fun table => hPatchLen owner table real sim, ?_, ?_, ?_, ?_⟩
      · intro table j pub replay before hinfo
        obtain ⟨_, _, _, hcd, _⟩ := tablePubInfo_extract prm RPL rd Env C td owner table real sim j pub replay before hinfo
        exact hD_leaves _ _ _ _ _ j pub replay hcd
      · intro table j pub replay before hinfo
        obtain ⟨h, _, _, hcd, _⟩ := tablePubInfo_extract prm RPL rd Env C td owner table real sim j pub replay before hinfo
        let d0 := td.draw table real sim
        let x0 := RPL.base.publicOf d0.family h.c h.r
        let p0 := prm (rd.lookup x0)
        exact callDraw_bounded pivot p0.g p0.base p0.words p0.layout p0.tower p0.ext p0.terminal
          p0.queryPoint p0.foldPoint p0.earlyGuard p0.traceGuard p0.guard4
          _ _ _ _ j pub replay hcd
      · intro table j pub replay before hinfo
        obtain ⟨h, _, _, hcd, _⟩ := tablePubInfo_extract prm RPL rd Env C td owner table real sim j pub replay before hinfo
        let d0 := td.draw table real sim
        let x0 := RPL.base.publicOf d0.family h.c h.r
        let p0 := prm (rd.lookup x0)
        exact callDraw_leaf_coherent pivot p0.g p0.base p0.words p0.layout p0.tower p0.ext p0.terminal
          p0.queryPoint p0.foldPoint p0.earlyGuard p0.traceGuard p0.guard4
          _ _ _ _ j pub replay hcd
      · intro table j pub replay before hinfo
        obtain ⟨_, _, _, hcd, _⟩ := tablePubInfo_extract prm RPL rd Env C td owner table real sim j pub replay before hinfo
        exact multiRow_hOpenLen rows serialize _ _ _ _ _ j pub replay hcd
    -- (4) Level17Stale off SlotStale
    have h4 : expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
        PTOP.T1AssemblyPivot.indicator (EvL17Stale owner table real sim)))) ≤
        (66 : ℚ) * (((Nr + b.calls * 120 + 1188 : Nat) : ℚ) / (2 : ℚ) ^ 256) := by
      have hcomm :
          expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
            PTOP.T1AssemblyPivot.indicator (EvL17Stale owner table real sim)))) =
          expectation TL (fun real => expectation TL (fun sim => expectation U (fun table =>
            PTOP.T1AssemblyPivot.indicator (EvL17Stale owner table real sim)))) := by
        rw [expectation_comm_local U TL]
        apply congrArg (expectation TL); funext real
        exact expectation_comm_local U TL _
      rw [hcomm]
      calc _ ≤ expectation TL (fun _ => expectation TL (fun _ =>
            (66 : ℚ) * (((Nr + b.calls * 120 + 1188 : Nat) : ℚ) / (2 : ℚ) ^ 256))) := by
            apply ManySpend.FiniteLaw.expectation_mono; intro real
            apply ManySpend.FiniteLaw.expectation_mono; intro sim
            obtain ⟨hp, he, hdl, _, hcoh, hol⟩ := hCoreHyps real sim
            have hb := uniformLaw_offStale_level17Stale_le state_bytes_injective dom Nr b.calls 120 (0 : State)
              (infoOf owner real sim) (priorOf owner real sim) (earlierOf owner real sim)
              hp he hD_card hD_nodes hdl hcoh hol
              (fun table a w ha => tablePriorReadsOf_update RPL Env C td owner table a w real sim ha)
              (fun table a w ha => tableEarlierPatchesOf_update RPL Env C td owner table a w real sim ha)
              (fun table a w ha => tablePubInfo_update prm RPL rd Env C td owner table a w real sim ha)
            dsimp only [EvL17Stale, sysOf, tableSlotSys, infoOf, priorOf, earlierOf, U]
            simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hb
        _ = (66 : ℚ) * (((Nr + b.calls * 120 + 1188 : Nat) : ℚ) / (2 : ℚ) ^ 256) := by
            simp [ManySpend.FiniteLaw.expectation_const]
    -- (5) TopBad off SlotStale ∪ Level17Stale
    have h5 : expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
        PTOP.T1AssemblyPivot.indicator (EvTopBad owner table real sim)))) ≤
        (3 : ℚ) * (((Nr + b.calls * 120 + 1190 : Nat) : ℚ) / (2 : ℚ) ^ 256) := by
      have hcomm :
          expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
            PTOP.T1AssemblyPivot.indicator (EvTopBad owner table real sim)))) =
          expectation TL (fun real => expectation TL (fun sim => expectation U (fun table =>
            PTOP.T1AssemblyPivot.indicator (EvTopBad owner table real sim)))) := by
        rw [expectation_comm_local U TL]
        apply congrArg (expectation TL); funext real
        exact expectation_comm_local U TL _
      rw [hcomm]
      calc _ ≤ expectation TL (fun _ => expectation TL (fun _ =>
            (3 : ℚ) * (((Nr + b.calls * 120 + 1190 : Nat) : ℚ) / (2 : ℚ) ^ 256))) := by
            apply ManySpend.FiniteLaw.expectation_mono; intro real
            apply ManySpend.FiniteLaw.expectation_mono; intro sim
            obtain ⟨hp, he, hdl, hbd, hcoh, hol⟩ := hCoreHyps real sim
            have hb := uniformLaw_allTreeFresh_topBad_le state_bytes_injective dom Nr b.calls 120 (0 : State)
              (infoOf owner real sim) (priorOf owner real sim) (earlierOf owner real sim)
              hp he hD_card hD_nodes hdl hbd hcoh hol
              (fun table a w ha => tablePriorReadsOf_update RPL Env C td owner table a w real sim ha)
              (fun table a w ha => tableEarlierPatchesOf_update RPL Env C td owner table a w real sim ha)
              (fun table a w ha => tablePubInfo_update prm RPL rd Env C td owner table a w real sim ha)
            dsimp only [EvTopBad, sysOf, tableSlotSys, infoOf, priorOf, earlierOf, U]
            simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hb
        _ = (3 : ℚ) * (((Nr + b.calls * 120 + 1190 : Nat) : ℚ) / (2 : ℚ) ^ 256) := by
            simp [ManySpend.FiniteLaw.expectation_const]
    -- Combine the 5 expectations linearly
    have hsplit_exp :
        expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
          PTOP.T1AssemblyPivot.indicator
            (EvCoinHit owner table real sim ∨ EvCoinDup owner table real sim ∨
             EvSlotStale owner table real sim ∨ EvL17Stale owner table real sim ∨
             EvTopBad owner table real sim)))) ≤
        expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
          PTOP.T1AssemblyPivot.indicator (EvCoinHit owner table real sim)))) +
        expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
          PTOP.T1AssemblyPivot.indicator (EvCoinDup owner table real sim)))) +
        expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
          PTOP.T1AssemblyPivot.indicator (EvSlotStale owner table real sim)))) +
        expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
          PTOP.T1AssemblyPivot.indicator (EvL17Stale owner table real sim)))) +
        expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
          PTOP.T1AssemblyPivot.indicator (EvTopBad owner table real sim)))) := by
      have hmono :
          expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
            PTOP.T1AssemblyPivot.indicator
              (EvCoinHit owner table real sim ∨ EvCoinDup owner table real sim ∨
               EvSlotStale owner table real sim ∨ EvL17Stale owner table real sim ∨
               EvTopBad owner table real sim)))) ≤
          expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
            PTOP.T1AssemblyPivot.indicator (EvCoinHit owner table real sim) +
            PTOP.T1AssemblyPivot.indicator (EvCoinDup owner table real sim) +
            PTOP.T1AssemblyPivot.indicator (EvSlotStale owner table real sim) +
            PTOP.T1AssemblyPivot.indicator (EvL17Stale owner table real sim) +
            PTOP.T1AssemblyPivot.indicator (EvTopBad owner table real sim)))) := by
        apply ManySpend.FiniteLaw.expectation_mono; intro table
        apply ManySpend.FiniteLaw.expectation_mono; intro real
        apply ManySpend.FiniteLaw.expectation_mono; intro sim
        exact indicator_le_sum5 _ _ _ _ _
      refine le_trans hmono ?_
      simp only [ManySpend.FiniteLaw.expectation_add]
      exact le_refl _
    linarith
  -- Union bound over `owner : Fin b.calls`
  dsimp only
  rw [mass_expectation, MultiRpl.lawInd_expectation]
  calc expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
          PTOP.T1AssemblyPivot.indicator
            (ProgrammingFailure (simJournal RPL Env () C (MultiRpl.drawOfInd P dom b.calls rest table real sim))))))
      ≤ expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
          ∑ owner : Fin b.calls, PTOP.T1AssemblyPivot.indicator
            (EvCoinHit owner table real sim ∨ EvCoinDup owner table real sim ∨
             EvSlotStale owner table real sim ∨ EvL17Stale owner table real sim ∨
             EvTopBad owner table real sim)))) := by
        apply ManySpend.FiniteLaw.expectation_mono; intro table
        apply ManySpend.FiniteLaw.expectation_mono; intro real
        apply ManySpend.FiniteLaw.expectation_mono; intro sim
        refine le_trans (by
          unfold PTOP.T1AssemblyPivot.indicator
          by_cases hpf : ProgrammingFailure (simJournal RPL Env () C (MultiRpl.drawOfInd P dom b.calls rest table real sim))
          · rw [if_pos hpf, if_pos (hcover table real sim hpf)]
          · rw [if_neg hpf]; split_ifs <;> norm_num) (ind_exists_sum _)
    _ = ∑ owner : Fin b.calls,
          expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
            PTOP.T1AssemblyPivot.indicator
              (EvCoinHit owner table real sim ∨ EvCoinDup owner table real sim ∨
               EvSlotStale owner table real sim ∨ EvL17Stale owner table real sim ∨
               EvTopBad owner table real sim)))) := by
        simp only [expectation_fin_sum]
    _ ≤ ∑ _owner : Fin b.calls,
          (2 * (((Nr + b.calls * 120 : Nat) : ℚ) * epsPProved) +
           epsCProved +
           (1122 : ℚ) * (((Nr + b.calls * 120 + 1122 : Nat) : ℚ) / (2 : ℚ) ^ 256) +
           (66 : ℚ) * (((Nr + b.calls * 120 + 1188 : Nat) : ℚ) / (2 : ℚ) ^ 256) +
           (3 : ℚ) * (((Nr + b.calls * 120 + 1190 : Nat) : ℚ) / (2 : ℚ) ^ 256)) :=
        Finset.sum_le_sum (fun owner _ => hperCall owner)
    _ = pfMassRaw b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl

end AspisRR.PfMass.Call

#check @AspisRR.PfMass.Call.pfMassRaw
#check @AspisRR.PfMass.Call.pfMass_lawInd_le
#print axioms AspisRR.PfMass.Call.pfMass_lawInd_le
