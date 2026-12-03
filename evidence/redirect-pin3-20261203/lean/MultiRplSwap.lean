import MultiRpl
import MultiRplLaw
import RplInstSwap

/-! Table-provider swap, patch-cap, and resampling premises (`SimSwapCloseBelowRP`,
`ProviderPatchCapBelow`, `OracleResample`, `CoinResampleBelow`) for `MultiTable.provider`
and `MultiRpl.provider` under `MultiRpl.lawInd`.

Crucially, `m` (the number of table rows) does NOT enter `rplEpsRead`, `rplDelta0`, or
the per-call patch cap (`120 ≤ 10464`): each call `(i, c, r, x)` fixes its row
`j := Multi.lookup rows fallback x` and lifts row `j`'s single-payment swap bijection
to `Multi.TableSeed` by leaving all coordinates `k ≠ j` untouched. -/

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
open HonestCall HonestCall.Rev2 ManySpend.FiniteLaw ManySpend.RplInst
open ManySpend.AdaptivePublic ManySpend.PrefixCandidates PTOP.AspisPrivacyCertificate62
open AspisRR.RealCoupling AspisRR.RealHidden AspisRR.RealSwap
open AspisRR.BlitzGlue AspisRR.FixB.Swap AspisRR.FixC.Swap

private theorem ws_eq_listExpect {X : Type} (xs : List (X × ℚ)) (f : X → ℚ) :
    ws xs f = listExpect xs f := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    simp only [ws, listExpect, List.map_cons, List.sum_cons, ih]

private theorem ind_eq_indicator {X : Type} (P : X → Prop) (x : X) :
    AspisRR.BlitzGlue.ind (P x) = indicator (P x) := by
  by_cases h : P x <;> simp [AspisRR.BlitzGlue.ind, indicator, h]

private theorem pairLaw_mass_eq {X Y : Type} (l : HonestCall.Law X) (r : HonestCall.Law Y)
    (ev : X × Y → Prop) :
    (pairLaw l r).mass ev =
      expectation l (fun x => expectation r (fun y => indicator (ev (x, y)))) := by
  rw [mass_ws, pairLaw, ws_pair, ws_eq_listExpect]
  change expectation l (fun x => ws r.weights (fun y => AspisRR.BlitzGlue.ind (ev (x, y)))) = _
  apply congrArg (expectation l); funext x
  rw [ws_eq_listExpect]
  change expectation r (fun y => AspisRR.BlitzGlue.ind (ev (x, y))) = _
  apply congrArg (expectation r); funext y
  exact ind_eq_indicator ev (x, y)

section MultiSwap
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
variable (dom : Finset Bytes) (n : Nat)
variable (rest : MultiCampaign.Rest (MultiTable.protocols rows))
variable (wallet : HonestCall.Law PC50)

local notation "P_all" => MultiTable.protocols rows

def projectCallDraw (j : Fin m) (u : CallDraw Bytes State (MultiTable.Seed rows)) :
    CallDraw Bytes State (Multi.LocalSeed (P_all) j) :=
  (u.1, (Multi.projectSeed (P_all) j u.2.1, Multi.projectSeed (P_all) j u.2.2))

def liftCallSwap (j : Fin m)
    (φ_j : CallDraw Bytes State (Multi.LocalSeed (P_all) j) →
           CallDraw Bytes State (Multi.LocalSeed (P_all) j))
    (u : CallDraw Bytes State (MultiTable.Seed rows)) :
    CallDraw Bytes State (MultiTable.Seed rows) :=
  let v := φ_j (projectCallDraw rows j u)
  (v.1, (updateSeed (P_all) j u.2.1 v.2.1, updateSeed (P_all) j u.2.2 v.2.2))

theorem projectCallDraw_liftCallSwap (j : Fin m)
    (φ_j : CallDraw Bytes State (Multi.LocalSeed (P_all) j) →
           CallDraw Bytes State (Multi.LocalSeed (P_all) j))
    (u : CallDraw Bytes State (MultiTable.Seed rows)) :
    projectCallDraw rows j (liftCallSwap rows j φ_j u) = φ_j (projectCallDraw rows j u) := by
  dsimp only [projectCallDraw, liftCallSwap]
  rw [projectSeed_updateSeed, projectSeed_updateSeed]

def restRow (j : Fin m) :
    PublicCampaign.Rest pivot (P_all j).g (P_all j).base (P_all j).words
      (protocolLayout (P_all j)) (P_all j).tower (P_all j).ext
      (P_all j).terminal (P_all j).queryPoint (P_all j).foldPoint where
  outside := rest.outside
  own := fun k => Multi.projectSeed (P_all) j (rest.own k)
  tailSeed := Multi.projectSeed (P_all) j rest.tailSeed

def rowRP (j : Fin m) :=
  let row := rows j
  let P := P_all j
  ManySpend.PublicProvider.provider pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
    P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae serialize
    (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
    (fun x _ => row.ready x) (fun _ => row.witness) (fun _ => False)
    (fun _ h => False.elim h.2) (fun _ h => False.elim h.2) (fun _ h => False.elim h.2)
    initial simInitial cost charges exposed

def rowRPL (j : Fin m) :=
  let row := rows j
  let P := P_all j
  ManySpend.Rpl.provider pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
    P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae serialize
    (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
    (fun x _ => row.ready x) (fun _ => row.witness) (fun _ => False)
    (fun _ h => False.elim h.2) (fun _ h => False.elim h.2) (fun _ h => False.elim h.2)
    initial simInitial cost charges exposed

set_option hygiene false in
local notation "RP_multi" => MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed

set_option hygiene false in
local notation "RPL_multi" => MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed

set_option hygiene false in
local notation "law_multi" => MultiRpl.lawInd (P_all) dom n rest wallet

set_option hygiene false in
local notation "olaw_multi" => MultiRpl.oracleLawInd (P_all) dom rest

set_option hygiene false in
local notation "slaw_multi" => MultiRpl.coinsLawInd (P_all) n rest wallet

private theorem simPhaseCall_RP_eq_row (i : Nat) (c : Unit) (r : ManySpend.Request)
    (x : AspisRR.Public) (ss : WalletStore) (s1 s2 : MultiTable.Seed rows) :
    let j := Multi.lookup rows fallback x
    simPhaseCall RP_multi i c r x ss s1 s2 =
      simPhaseCall (rowRP rows initial simInitial cost charges serialize exposed j) i c r x ss
        (Multi.projectSeed (P_all) j s1) (Multi.projectSeed (P_all) j s2) := rfl

private theorem simPhaseCall_RPL_eq_row (i : Nat) (c : Unit) (r : ManySpend.Request)
    (x : AspisRR.Public) (ss : WalletStore) (s1 s2 : MultiTable.Seed rows) :
    let j := Multi.lookup rows fallback x
    simPhaseCall RPL_multi i c r x ss s1 s2 =
      simPhaseCall (rowRPL rows initial simInitial cost charges serialize exposed j) i c r x ss
        (Multi.projectSeed (P_all) j s1) (Multi.projectSeed (P_all) j s2) := rfl

private theorem swapClose_iff_row (i : Nat) (c : Unit) (r : ManySpend.Request)
    (x : AspisRR.Public) (ss : WalletStore) (s : OracleState Bytes State)
    (u v : CallDraw Bytes State (MultiTable.Seed rows)) :
    SwapClose RP_multi RPL_multi i c r x ss s u v ↔
      SwapClose (rowRP rows initial simInitial cost charges serialize exposed (Multi.lookup rows fallback x))
        (rowRPL rows initial simInitial cost charges serialize exposed (Multi.lookup rows fallback x)) i c r x ss s
        (projectCallDraw rows (Multi.lookup rows fallback x) u)
        (projectCallDraw rows (Multi.lookup rows fallback x) v) := by
  dsimp only [SwapClose, projectCallDraw]
  rw [simPhaseCall_RP_eq_row, simPhaseCall_RPL_eq_row]

theorem inst_simSwapCloseBelowRP
    (hcover : ∀ j : Fin m,
      let P := (rows j).protocol
      ManySpend.Rpl.attemptAddressCarrier pivot P.g P.base P.words P.tower P.ext P.terminal
        P.queryPoint P.foldPoint ⊆ dom)
    (hN : ManySpend.SimFresh.NonceAtom wallet)
    (calls : Nat) (hcalls : calls ≤ n) :
    SimSwapCloseBelowRP RP_multi RPL_multi calls (fun i => pairLaw olaw_multi (slaw_multi i))
      rplEpsRead rplDelta0 := by
  refine ⟨MultiRpl.base_eq rows fallback entry side initial simInitial cost charges serialize exposed,
    fun i hi c r x ss s => ?_⟩
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := P_all j
  let rj := restRow rows rest j
  have hi_n : i < n := lt_of_lt_of_le hi hcalls
  let kFin : Fin n := ⟨i, hi_n⟩
  have hRow := ManySpend.RplInst.inst_simSwapCloseBelowRP
    pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
    P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae serialize
    (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
    (fun x => row.ready x)
    (fun _ => row.witness) (fun _ => False)
    (fun _ h => False.elim h.2) (fun _ h => False.elim h.2) (fun _ h => False.elim h.2)
    initial simInitial cost charges exposed dom n rj wallet (hcover j) hN calls hcalls
  obtain ⟨φ_j, hreads_j, hmass_j, hbound_j⟩ := hRow.2 i hi c r x ss s
  let φ := liftCallSwap rows j φ_j
  have hpair_multi : ∀ ev : CallDraw Bytes State (MultiTable.Seed rows) → Prop,
      (pairLaw olaw_multi (slaw_multi i)).mass ev =
        expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
          expectation (Multi.tableSeedLaw (P_all) wallet) (fun seed =>
            indicator (ev (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (seed, seed))))) := by
    intro ev
    rw [pairLaw_mass_eq]
    rw [← jlawInd_product_expectation (P_all) dom n rest wallet i (fun u => indicator (ev u))]
    exact jlawInd_below_expectation (P_all) dom n rest wallet kFin (fun u => indicator (ev u))
  have hpair_row : ∀ ev : CallDraw Bytes State (Multi.LocalSeed (P_all) j) → Prop,
      (pairLaw (PublicCampaign.oracleLawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint dom rj)
        (PublicCampaign.coinsLawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint n rj wallet i)).mass ev =
        expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
          expectation (PublicCampaign.seedLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
            P.terminal P.queryPoint P.foldPoint wallet) (fun seed =>
            indicator (ev (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (seed, seed))))) := by
    intro ev
    rw [pairLaw_mass_eq]
    rw [← PublicCampaign.jlawInd_product_expectation pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint dom n rj wallet i (fun u => indicator (ev u))]
    have hb := PublicCampaign.jlawInd_below_expectation pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint dom n rj wallet kFin (fun u => indicator (ev u))
    refine hb.trans ?_
    apply congrArg (expectation (FiniteLaw.uniformLaw (↥dom → State)))
    funext table
    have hext : ManySpend.FiniteTree.extendTable dom rj.outside table =
        fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q := by
      funext q; by_cases hq : q ∈ dom <;> simp [ManySpend.FiniteTree.extendTable, rj, restRow, hq]
    simp only [hext]
  refine ⟨φ, fun u q o hqo => hreads_j (projectCallDraw rows j u) q o hqo, ?_, ?_⟩
  · intro ev
    rw [hpair_multi, hpair_multi]
    have hL : expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
        expectation (Multi.tableSeedLaw (P_all) wallet) (fun seed =>
          indicator (ev (φ (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (seed, seed)))))) =
      expectation (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))) (fun other =>
        expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
          expectation (PublicCampaign.seedLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
            P.terminal P.queryPoint P.foldPoint wallet) (fun sj =>
            indicator (ev (φ (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q,
              (embedSeed (P_all) j other sj, embedSeed (P_all) j other sj))))))) := by
      have hstep (table : ↥dom → State) :=
        tableSeedLaw_embed_expectation (P_all) wallet j (fun seed =>
          indicator (ev (φ (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (seed, seed)))))
      simp only [hstep]
      exact expectation_comm (FiniteLaw.uniformLaw (↥dom → State))
        (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))) _
    have hR : expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
        expectation (Multi.tableSeedLaw (P_all) wallet) (fun seed =>
          indicator (ev (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (seed, seed))))) =
      expectation (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))) (fun other =>
        expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
          expectation (PublicCampaign.seedLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
            P.terminal P.queryPoint P.foldPoint wallet) (fun sj =>
            indicator (ev (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q,
              (embedSeed (P_all) j other sj, embedSeed (P_all) j other sj)))))) := by
      have hstep (table : ↥dom → State) :=
        tableSeedLaw_embed_expectation (P_all) wallet j (fun seed =>
          indicator (ev (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (seed, seed))))
      simp only [hstep]
      exact expectation_comm (FiniteLaw.uniformLaw (↥dom → State))
        (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))) _
    rw [hL, hR]
    apply congrArg (expectation (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))))
    funext other
    let ev_j : CallDraw Bytes State (Multi.LocalSeed (P_all) j) → Prop :=
      fun w => ev (w.1, (embedSeed (P_all) j other w.2.1, embedSeed (P_all) j other w.2.2))
    have hφ_emb (table : ↥dom → State) (sj : Multi.LocalSeed (P_all) j) :
        ev (φ (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q,
          (embedSeed (P_all) j other sj, embedSeed (P_all) j other sj))) =
        ev_j (φ_j (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (sj, sj))) := by
      dsimp only [φ, liftCallSwap, projectCallDraw, ev_j]
      rw [projectSeed_embedSeed, updateSeed_embedSeed, updateSeed_embedSeed]
    have hL2 : (fun table : ↥dom → State => expectation (PublicCampaign.seedLaw pivot P.g P.base P.words (protocolLayout P)
        P.tower P.ext P.terminal P.queryPoint P.foldPoint wallet) (fun sj =>
        indicator (ev (φ (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q,
          (embedSeed (P_all) j other sj, embedSeed (P_all) j other sj)))))) =
      (fun table : ↥dom → State => expectation (PublicCampaign.seedLaw pivot P.g P.base P.words (protocolLayout P)
        P.tower P.ext P.terminal P.queryPoint P.foldPoint wallet) (fun sj =>
        indicator (ev_j (φ_j (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (sj, sj)))))) := by
      funext table; apply congrArg (expectation _); funext sj; rw [hφ_emb]
    rw [hL2, ← hpair_row (fun w => ev_j (φ_j w)), ← hpair_row ev_j]
    exact hmass_j ev_j
  · intro G hG
    let G_j : CallDraw Bytes State (Multi.LocalSeed (P_all) j) → Prop :=
      fun w => G (w.1, (rest.tailSeed, rest.tailSeed))
    have hG_j : ReadDetermined s G_j := fun u v huv =>
      hG (u.1, (rest.tailSeed, rest.tailSeed)) (v.1, (rest.tailSeed, rest.tailSeed)) huv
    have hG_iff : ∀ u : CallDraw Bytes State (MultiTable.Seed rows),
        G u ↔ G_j (projectCallDraw rows j u) :=
      fun u => hG u (u.1, (rest.tailSeed, rest.tailSeed)) (fun _ _ _ => rfl)
    have hSC_iff : ∀ u : CallDraw Bytes State (MultiTable.Seed rows),
        SwapClose RP_multi RPL_multi i c r x ss s u (φ u) ↔
        SwapClose (rowRP rows initial simInitial cost charges serialize exposed j)
          (rowRPL rows initial simInitial cost charges serialize exposed j)
          i c r x ss s (projectCallDraw rows j u) (φ_j (projectCallDraw rows j u)) := by
      intro u
      rw [swapClose_iff_row, projectCallDraw_liftCallSwap]
    rw [hpair_multi, hpair_multi]
    have hL : expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
        expectation (Multi.tableSeedLaw (P_all) wallet) (fun seed =>
          indicator (G (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (seed, seed)) ∧
            ¬ SwapClose RP_multi RPL_multi i c r x ss s
                (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (seed, seed))
                (φ (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (seed, seed)))))) =
      (pairLaw (PublicCampaign.oracleLawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint dom rj)
        (PublicCampaign.coinsLawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint n rj wallet i)).mass
        (fun w => G_j w ∧ ¬ SwapClose (rowRP rows initial simInitial cost charges serialize exposed j)
          (rowRPL rows initial simInitial cost charges serialize exposed j) i c r x ss s w (φ_j w)) := by
      rw [hpair_row]
      apply congrArg (expectation (FiniteLaw.uniformLaw (↥dom → State)))
      funext table
      let f : Multi.LocalSeed (P_all) j → ℚ := fun sj =>
        indicator (G_j (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (sj, sj)) ∧
          ¬ SwapClose (rowRP rows initial simInitial cost charges serialize exposed j)
            (rowRPL rows initial simInitial cost charges serialize exposed j) i c r x ss s
            (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (sj, sj))
            (φ_j (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (sj, sj))))
      have hind : (fun seed : MultiTable.Seed rows =>
          indicator (G (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (seed, seed)) ∧
            ¬ SwapClose RP_multi RPL_multi i c r x ss s
                (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (seed, seed))
                (φ (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (seed, seed))))) =
          (fun seed => f (Multi.projectSeed (P_all) j seed)) := by
        funext seed
        exact congrArg indicator (propext (and_congr (hG_iff _) (not_congr (hSC_iff _))))
      rw [hind]
      exact Multi.tableSeedLaw_coordinate (P_all) wallet j f
    have hR : expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
        expectation (Multi.tableSeedLaw (P_all) wallet) (fun seed =>
          indicator (G (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (seed, seed))))) =
      (pairLaw (PublicCampaign.oracleLawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint dom rj)
        (PublicCampaign.coinsLawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint n rj wallet i)).mass G_j := by
      rw [hpair_row]
      apply congrArg (expectation (FiniteLaw.uniformLaw (↥dom → State)))
      funext table
      let f : Multi.LocalSeed (P_all) j → ℚ := fun sj =>
        indicator (G_j (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (sj, sj)))
      have hind : (fun seed : MultiTable.Seed rows =>
          indicator (G (fun q => if hq : q ∈ dom then table ⟨q, hq⟩ else rest.outside q, (seed, seed)))) =
          (fun seed => f (Multi.projectSeed (P_all) j seed)) := by
        funext seed; exact congrArg indicator (propext (hG_iff _))
      rw [hind]
      exact Multi.tableSeedLaw_coordinate (P_all) wallet j f
    rw [hL, hR]
    exact hbound_j G_j hG_j

theorem inst_providerPatchCapBelow_120 (calls : Nat) :
    ProviderPatchCapBelow RPL_multi calls 120 := by
  intro i _ a
  let j := Multi.lookup rows fallback a.statement
  let row := rows j
  let P := P_all j
  exact ManySpend.RplPrem.hPatchCap pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
    P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae serialize
    (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
    (fun x _ => row.ready x) (fun _ => row.witness) (fun _ => False)
    (fun _ h => False.elim h.2) (fun _ h => False.elim h.2) (fun _ h => False.elim h.2)
    initial simInitial cost charges exposed i
    ⟨a.context, a.request, a.statement, a.store,
      Multi.projectSeed (P_all) j a.samplerCoins, Multi.projectSeed (P_all) j a.codeCoins,
      a.oracle, a.state⟩

theorem inst_providerPatchCapBelow_10464 (calls : Nat) :
    ProviderPatchCapBelow RPL_multi calls 10464 :=
  fun i hi a => le_trans (inst_providerPatchCapBelow_120 rows fallback entry side initial simInitial
    cost charges serialize exposed calls i hi a) (by norm_num)

theorem inst_oracleResample :
    OracleResample law_multi olaw_multi :=
  lawInd_oracleResample (P_all) dom n rest wallet

theorem inst_coinResampleBelow (calls : Nat) :
    CoinResampleBelow law_multi calls slaw_multi :=
  coinResampleBelow_of_coinResample law_multi calls slaw_multi
    (lawInd_coinResample (P_all) dom n rest wallet)

end MultiSwap
end ManySpend.MultiRpl
end
#print axioms ManySpend.MultiRpl.inst_simSwapCloseBelowRP
#print axioms ManySpend.MultiRpl.inst_providerPatchCapBelow_120
#print axioms ManySpend.MultiRpl.inst_providerPatchCapBelow_10464
#print axioms ManySpend.MultiRpl.inst_oracleResample
#print axioms ManySpend.MultiRpl.inst_coinResampleBelow
