import R2LPAllPoleSplit
import AspisRRAvgDomTable

/-! Step (1a) of job jn1: Per-call adaptive all-slots pole mass bound (`tablePoleAt_mass_le`,
`tablePole_union_mass_le`) for `MultiTable.provider` and `modelEnvT` under `MultiRpl.lawInd`
at any carrier `dom ⊇ rrTableCarrier ...`, reusing `R2LPAllPoleSplit.inner_pole_average_le`
and `MultiCampaign.law_selected_oracle_split`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRREmit

open Classical V1Close
open scoped BigOperators
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.Satisfier
open PTOP.ComposeArithmetic22P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.ComposeReadback50P PTOP.ComposeStaged32P PTOP.ComposeReplayX
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive PTOP.T1AssemblyPivot
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.FiniteLaw ManySpend.FiniteTree ManySpend.PublicProvider
open ManySpend.PublicCampaign ManySpend.PublicSampler ManySpend.PublicCut ManySpend.AdaptivePublic
open ManySpend.PrefixCandidates ManySpend.CampaignSplice ManySpend.TraceFold
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiCut
open ManySpend.RrFinalM2
open ManySpend.Quick.AllSlots
open AspisRR.RealStatement AspisRR.RealKSBridge AspisRR.Table AspisRR.TableRoot AspisRR.TableGlue
open AspisRR.TableEnv AspisRREnv
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRRAvgDom

attribute [-instance] Subtype.instDecidableEq

private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- Per-call adaptive all-slots pole bound for redirect budget `b` (`p = 0` own-prover calls
after `inlineFree`): `allSlotsCallExtra (phase b.work b.submissions b.calls 0)`. -/
def Kpole (b : HonestCall.Budget) : ℚ :=
  allSlotsCallExtra (ManySpend.CampOwn.phase b.work b.submissions b.calls 0 : ℚ)

theorem Kpole_nonneg (b : HonestCall.Budget) : 0 ≤ Kpole b := by
  unfold Kpole allSlotsCallExtra
  positivity

private theorem fold_run_dec {Public Request Publication Q A Ctx R : Type}
    (d1 d2 : DecidableEq Q) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    evalProgram H (@fold Public Request Publication Q A Ctx R d1 T s) =
      @PTrace.runFrom Public Request Publication Q A Ctx d2 R H T s := by
  have hd : d1 = d2 := Subsingleton.elim d1 d2
  subst hd
  exact @fold_run Public Request Publication Q A Ctx R d1 H T s

private theorem average_le_const_inst {X : Type} (instF : Fintype X) [Nonempty X]
    (f : X → ℚ) (B : ℚ) (h : ∀ x, f x ≤ B) : @average X instF f ≤ B := by
  let _ := instF
  exact @average_le_const X instF _ f B h

private theorem average_mono_inst {X : Type} (instF : Fintype X)
    (f g : X → ℚ) (h : ∀ x, f x ≤ g x) : @average X instF f ≤ @average X instF g := by
  let _ := instF
  unfold average
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum (fun x _ => h x)

section TablePole

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Per-call all-slots pole event for `MultiTable.provider` at honest call index `kF`. -/
def TablePoleAt
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : RplWire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit (MultiTable.Seed rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    {n : Nat} (kF : Fin n) (d : Draw Unit Bytes State (MultiTable.Seed rows)) : Prop :=
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  ∃ r deliver next st' ss' j' o',
    ((seek RP env (fun _ => .real) kF.val d C () initial simInitial 0 0 0).runFrom
      d.oracle OracleState.empty).result = .selected () r deliver next st' ss' kF.val j' o' ∧
    Allowed (Multi.schedulePolicy rows entry) r ∧
    let s := MultiCandidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩
    hasAllSlotsPoleTrace s.pre s.index s.variant (canonicalRep22 s.base s.words s.tower)
      (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s d.oracle)
        (guarded33 (withCoins50 s.s (d.samplerCoins kF.val).realCoins) s.store)) = true

private theorem seek_real_draw_congr
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    (P : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (k : Nat) (d1 d2 : Draw Secrets Q A Seed)
    (hfam : d1.family = d2.family)
    (hown : d1.ownCoins = d2.ownCoins)
    (hsam : d1.samplerCoins = d2.samplerCoins)
    (hcod : d1.codeCoins = d2.codeCoins) :
    ∀ (C : Campaign Public Witness Request Publication Q A Ctx)
      (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat),
      seek P E (fun _ => .real) k d1 C c st ss i j o =
      seek P E (fun _ => .real) k d2 C c st ss i j o := by
  intro C
  induction C with
  | stop b => intro c st ss i j o; rfl
  | ask q next ih =>
      intro c st ss i j o
      simp only [seek]
      congr 1; funext a
      exact ih a c (P.base.observeRead q a st) (P.base.simObserveRead q a ss) i j o
  | call r deliver next ih =>
      intro c st ss i j o
      simp only [seek]
      by_cases hlt : i = k
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte, pcheckedCall, checkedCall, hfam, hsam, hcod]
        congr 1; funext z; congr 1
        exact ih (if deliver then some z.1 else none) c z.2.1 z.2.2 (i + 1) j o
  | prove x w next ih =>
      intro c st ss i j o
      simp only [seek, hown]
      congr 1; funext z; congr 1
      exact ih z.1 c z.2.1 z.2.2 i j (o + 1)
  | submit code next ih =>
      intro c st ss i j o
      simp only [seek]
      congr 1; funext z
      congr 1; funext v; congr 1
      exact ih v.1 c v.2.1 v.2.2 i (j + 1) o
  | advance proposed next ih =>
      intro c st ss i j o
      simp only [seek]
      congr 1
      exact ih (E.contextStep c proposed) st ss i j o

private theorem lawInd_mass_tablePoleAt_eq_campaign
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : RplWire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit (MultiTable.Seed rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (Dbig : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (wallet : HonestCall.Law PC50) (kF : Fin n) :
    (MultiRpl.lawInd (MultiTable.protocols rows) Dbig n rest wallet).mass
      (TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed env C kF) =
    (MultiCampaign.law (MultiTable.protocols rows) Dbig n rest wallet).mass
      (TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed env C kF) := by
  let P := MultiTable.protocols rows
  let ev := TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed env C kF
  have hpt : ∀ table real sim,
      ev (MultiRpl.drawOfInd P Dbig n rest table real sim) ↔
      ev (MultiCampaign.drawOf P Dbig n rest table real) := by
    intro table real sim
    have hseek := seek_real_draw_congr
      (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed)
      env kF.val
      (MultiRpl.drawOfInd P Dbig n rest table real sim)
      (MultiCampaign.drawOf P Dbig n rest table real)
      rfl rfl rfl rfl C () initial simInitial 0 0 0
    unfold ev TablePoleAt
    dsimp only
    rw [hseek]
    rfl
  change (MultiRpl.lawInd P Dbig n rest wallet).mass ev =
    (MultiCampaign.law P Dbig n rest wallet).mass ev
  simp only [mass_expectation, MultiRpl.lawInd_expectation, MultiCampaign.law,
    expectation_bind, expectation_push]
  congr 1; funext table
  congr 1; funext real
  have hind : (fun sim => indicator (ev (MultiRpl.drawOfInd P Dbig n rest table real sim))) =
      fun _ => indicator (ev (MultiCampaign.drawOf P Dbig n rest table real)) := by
    funext sim
    exact congrArg indicator (propext (hpt table real sim))
  rw [hind, expectation_const]

private theorem tablePoleAt_pointwise_imp_trace
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : RplWire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit (MultiTable.Seed rows))
    (n Q1 : Nat) (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (kF : Fin n) (other : Fin n → MultiTable.Seed rows) (outFn : Bytes → State)
    (hcap : ∀ H, readsFrom (entries (evalProgram H
      (prefixProgram (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed)
        env kF.val (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest other rest.outside) C ())).journal)
      (fun _ => true) ≤ Q1) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let d0 := MultiCampaign.drawOracle (MultiTable.protocols rows) n rest other rest.outside
    let pProg := prefixProgram RP env kF.val d0 C ()
    let start := startRA RP env kF.val d0 C () (Multi.scheduleFamily rows entry)
      (MultiCandidates.fallbackStart rows fallback)
    let a : Candidate pProg → AspisData pivot F E :=
      fun i => MultiCandidates.dataAt rows fallback (start i)
    let dObs : TwoPhase (AU a) State Bool (Option (CutObserver.Receipt
        (Public := AspisRR.Public) (Witness := ManySpend.Witness F) (Request := ManySpend.Request)
        (Publication := RplWire) (Q := Bytes) (A := State) (Ctx := Unit)
        (Store := WalletStore) (SimStore := WalletStore))) Q1 0 :=
      { before := prefixTree RP env (addressUnion a) outFn Q1 kF.val d0 C ()
        after := fun o _ => .done o }
    ∀ (inside : AU a → State) (selected : MultiTable.Seed rows),
      TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed env C kF
        (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest
          (replaceSeed other kF selected) (extendTable (addressUnion a) outFn inside)) →
      let i := stmtOf (select pProg) dObs inside
      let s := withCoins50 (a i).s selected.realCoins
      let H : Hash := fun b => inside (addressIn a i (enc57 (a i).s (a i).store b))
      hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
        (canonicalRep22 (a i).base (a i).words (a i).tower)
        (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true := by
  intro RP d0 pProg start a dObs inside selected hP
  let dDraw := MultiCampaign.drawOracle (MultiTable.protocols rows) n rest
    (replaceSeed other kF selected) (extendTable (addressUnion a) outFn inside)
  obtain ⟨r, deliver, next, st', ss', j', o', hsel, hall, hpole⟩ := hP
  have hsameP : prefixProgram RP env kF.val dDraw C () = pProg :=
    MultiCampaign.prefixProgram_independent (MultiTable.protocols rows) RP env n rest other kF
      selected C (extendTable (addressUnion a) outFn inside)
  have hevalF : evalProgram dDraw.oracle pProg =
      (seek RP env (fun _ => .real) kF.val dDraw C () initial simInitial 0 0 0).runFrom
        dDraw.oracle OracleState.empty := by
    rw [← hsameP]
    exact fold_run_dec _ _ dDraw.oracle
      (seek RP env (fun _ => .real) kF.val dDraw C () initial simInitial 0 0 0) OracleState.empty
  have hseek0 : (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial 0 0 0).runFrom
      dDraw.oracle OracleState.empty =
      (seek RP env (fun _ => .real) kF.val dDraw C () initial simInitial 0 0 0).runFrom
        dDraw.oracle OracleState.empty := by
    rw [← hevalF]
    exact (fold_run_dec _ _ dDraw.oracle
      (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial 0 0 0) OracleState.empty).symm
  have hbudget : readsFrom (entries ((seek RP env (fun _ => .real) kF.val d0 C () initial simInitial 0 0 0).runFrom
      dDraw.oracle OracleState.empty).journal) (fun _ => true) ≤ Q1 := by
    rw [hseek0, ← hevalF]
    exact hcap dDraw.oracle
  have hagree : ∀ q, q ∉ addressUnion a → outFn q = dDraw.oracle q := by
    intro q hq
    show outFn q = extendTable (addressUnion a) outFn inside q
    simp only [extendTable, hq, ↓reduceDIte]
  have htable : (fun q : AU a => dDraw.oracle q.val) = inside := by
    funext q; exact extendTable_inside (addressUnion a) outFn inside q
  have hbefore : real dObs.before inside =
      some ((seek RP env (fun _ => .real) kF.val dDraw C () initial simInitial 0 0 0).runFrom
        dDraw.oracle OracleState.empty) := by
    rw [← htable]
    dsimp only [dObs, prefixTree, prefixProgram]
    rw [← hseek0]
    exact capped_fold_exact (addressUnion a) outFn dDraw.oracle hagree Q1
      (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial 0 0 0) OracleState.empty hbudget
  have hstartEq : start (stmtOf (select pProg) dObs inside) =
      ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩ := by
    unfold stmtOf
    rw [hbefore]
    have selEv := select_eval pProg dDraw.oracle
    rw [hevalF] at selEv
    cases hs : select pProg (some ((seek RP env (fun _ => .real) kF.val dDraw C () initial simInitial 0 0 0).runFrom
        dDraw.oracle OracleState.empty)) with
    | none => rw [hs] at selEv; simp [candidateValue] at selEv
    | some z =>
      rw [hs] at selEv
      simp only [candidateValue, Option.some.injEq] at selEv
      show startOfCutRA RP (Multi.scheduleFamily rows entry)
        (MultiCandidates.fallbackStart rows fallback) z.val.result = _
      rw [selEv, hsel]
      dsimp only [startOfCutRA]
      have hallRP : RP.base.allowed () r := hall
      simp only [hallRP, ↓reduceIte]
  have haEq : a (stmtOf (select pProg) dObs inside) =
      MultiCandidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩ := by
    dsimp only [a]; rw [hstartEq]
  have hcoins : (dDraw.samplerCoins kF.val).realCoins = selected.realCoins :=
    congrArg Multi.TableSeed.realCoins
      (MultiCampaign.cut_selected_real (MultiTable.protocols rows) n rest other kF selected
        (extendTable (addressUnion a) outFn inside))
  set i := stmtOf (select pProg) dObs inside
  have horacle_agree : ∀ q ∈ AD57 (a i).s (a i).store,
      dDraw.oracle q = inside (addressIn a i (enc57 (a i).s (a i).store q)) := by
    intro q hq
    rw [← htable]
    dsimp only
    rw [address_val, enc57_val (a i).s (a i).store q hq]
  have hevEq := guarded33_eval_congr (a i).s (a i).store selected.realCoins
    dDraw.oracle (fun b => inside (addressIn a i (enc57 (a i).s (a i).store b))) horacle_agree
  change hasAllSlotsPoleTrace
    (MultiCandidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).pre
    (MultiCandidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).index
    (MultiCandidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).variant
    (canonicalRep22
      (MultiCandidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).base
      (MultiCandidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).words
      (MultiCandidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).tower)
    (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s dDraw.oracle)
      (guarded33 (withCoins50
        (MultiCandidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).s
        (dDraw.samplerCoins kF.val).realCoins)
        (MultiCandidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).store)) = true at hpole
  rw [← haEq, hcoins, hevEq] at hpole
  exact hpole

/-- Per-call adaptive all-slots pole mass bound on `MultiRpl.lawInd` at any carrier `dom`
covering `rrTableCarrier ... C`. -/
theorem tablePoleAt_mass_le
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C ⊆ dom)
    (kF : Fin b.calls) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed Env C kF) ≤
      Kpole b := by
  intro RP Env wallet lawB
  let P := MultiTable.protocols rows
  let prm := multiRowParams rows serialize
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let L := tableLawSpecInd P b.calls rest wallet
  let extra :=
    tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b C ∪
    MultiCampaign.commonCarrier P RP Env b.calls rest wallet
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b.calls rest C) C
  have hExtra : extra ⊆ dom := extra_subset_of_tableFullCarrier prm extra dom hdom
  have hcommon : MultiCampaign.commonCarrier P RP Env b.calls rest wallet
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b.calls rest C) C ⊆ dom :=
    Finset.Subset.trans Finset.subset_union_right hExtra
  have hcover : ∀ other ∈ support (tapeLaw (Multi.tableSeedLaw P wallet) b.calls),
      MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b.calls rest C
        kF.castSucc other ⊆ dom := fun other ho =>
    Finset.Subset.trans
      (CampaignCarrier.hybridCarrier_source RP Env _
        (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b.calls rest C)
        _ _ C () other ho kF.castSucc)
      hcommon
  rw [lawInd_mass_tablePoleAt_eq_campaign]
  have hwalletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63
      (fun c => wallet.mass (· = c)) 190 nu := by
    rw [PublicCut.walletLaw_points]
    exact side.keys
  have hB : ManySpend.CampaignBound.CBounded C b.work b.submissions b.calls 0 :=
    AspisRREnv.inClass_cBounded b C hC
  have hV : ∀ pub H, ManySpend.FiniteTree.queries H (Env.verify pub) ≤ 1111 :=
    modelEnvT_verifyReads (F := F) (MultiTable.Seed rows) D parse
  have hO : ∀ ctx pub w seed H, ManySpend.FiniteTree.queries H (Env.ownProve ctx pub w seed) ≤
      ManySpend.Capacity.providerReadCap := fun _ _ _ _ _ => Nat.zero_le _
  rw [MultiCampaign.law_selected_oracle_split P dom b.calls rest wallet kF
    (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b.calls rest C kF.castSucc)
    hcover]
  apply expectation_le_const
  intro other
  refine average_le_const_inst _ _ _ (fun outsideVal => ?_)
  let d0 := MultiCampaign.drawOracle P b.calls rest other rest.outside
  let pProg := prefixProgram RP Env kF.val d0 C ()
  let start := startRA RP Env kF.val d0 C () (Multi.scheduleFamily rows entry)
    (MultiCandidates.fallbackStart rows fallback)
  let a : Candidate pProg → AspisData pivot F E :=
    fun i => MultiCandidates.dataAt rows fallback (start i)
  let outFn : Bytes → State := outsideTable dom (addressUnion a) rest.outside outsideVal
  let Q1 := ManySpend.CampOwn.phase b.work b.submissions b.calls 0
  let dObs : TwoPhase (AU a) State Bool (Option (CutObserver.Receipt
      (Public := AspisRR.Public) (Witness := ManySpend.Witness F) (Request := ManySpend.Request)
      (Publication := RplWire) (Q := Bytes) (A := State) (Ctx := Unit)
      (Store := WalletStore) (SimStore := WalletStore))) Q1 0 :=
    { before := prefixTree RP Env (addressUnion a) outFn Q1 kF.val d0 C ()
      after := fun o _ => .done o }
  have hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf (select pProg) dObs h)) 0 :=
    fun h => MultiCandidates.prefix_hypotheses rows fallback entry distinct side
      initial simInitial cost charges serialize exposed Env kF.val d0 C (stmtOf (select pProg) dObs h)
  have hcap : ∀ H, readsFrom (entries (evalProgram H pProg).journal) (fun _ => true) ≤ Q1 := by
    intro H
    have hq := ManySpend.CampaignBound.prefix_capacity RP Env 1111
      ManySpend.Capacity.providerReadCap ManySpend.Capacity.providerReadCap hV hO
      (fun world d i x r st ss H' s => ManySpend.Multi2.multi_call_reads rows fallback entry side
        initial simInitial cost charges serialize exposed world d i x r st ss H' s)
      kF.val d0 C () b.work b.submissions b.calls 0 hB H
    simpa only [Q1, ManySpend.CampOwn.phase, ManySpend.CampaignBound.bnd, Nat.zero_mul, Nat.add_zero] using hq
  refine (average_mono_inst _ _
      (fun inside : AU a → State =>
        expectation wallet (fun c => indicator
          (let i := stmtOf (select pProg) dObs inside
           let s := withCoins50 (a i).s c
           let H : Hash := fun b => inside (addressIn a i (enc57 (a i).s (a i).store b))
           hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
             (canonicalRep22 (a i).base (a i).words (a i).tower)
             (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true)))
      (fun inside => ?_)).trans
    (inner_pole_average_le a (select pProg) dObs (fun _ _ => rfl) hyp wallet nu hwalletKeys _)
  have hpt : ∀ selected : MultiTable.Seed rows,
      indicator (TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed Env C kF
        (MultiCampaign.drawOracle P b.calls rest
          (replaceSeed other kF selected) (extendTable (addressUnion a) outFn inside))) ≤
      indicator (let i := stmtOf (select pProg) dObs inside
        let s := withCoins50 (a i).s selected.realCoins
        let H : Hash := fun b => inside (addressIn a i (enc57 (a i).s (a i).store b))
        hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
          (canonicalRep22 (a i).base (a i).words (a i).tower)
          (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true) := by
    intro selected
    unfold indicator
    split_ifs with hP hQ
    · exact le_rfl
    · exact absurd (tablePoleAt_pointwise_imp_trace rows fallback entry side initial simInitial
        cost charges serialize exposed Env b.calls Q1 rest C kF other outFn hcap inside selected hP) hQ
    · exact zero_le_one
    · exact le_rfl
  calc expectation (Multi.tableSeedLaw P wallet)
          (fun selected => indicator (TablePoleAt rows fallback entry side initial simInitial
            cost charges serialize exposed Env C kF
            (MultiCampaign.drawOracle P b.calls rest
              (replaceSeed other kF selected) (extendTable (addressUnion a) outFn inside))))
      ≤ expectation (Multi.tableSeedLaw P wallet)
          (fun selected => indicator (let i := stmtOf (select pProg) dObs inside
            let s := withCoins50 (a i).s selected.realCoins
            let H : Hash := fun b => inside (addressIn a i (enc57 (a i).s (a i).store b))
            hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
              (canonicalRep22 (a i).base (a i).words (a i).tower)
              (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true)) :=
        expectation_mono (Multi.tableSeedLaw P wallet) _ _ hpt
    _ = expectation wallet (fun c => indicator
          (let i := stmtOf (select pProg) dObs inside
           let s := withCoins50 (a i).s c
           let H : Hash := fun b => inside (addressIn a i (enc57 (a i).s (a i).store b))
           hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
             (canonicalRep22 (a i).base (a i).words (a i).tower)
             (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true)) :=
        expectation_tableSeedLaw_realCoins P wallet
          (fun c => indicator
            (let i := stmtOf (select pProg) dObs inside
             let s := withCoins50 (a i).s c
             let H : Hash := fun b => inside (addressIn a i (enc57 (a i).s (a i).store b))
             hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
               (canonicalRep22 (a i).base (a i).words (a i).tower)
               (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true))

/-- Union bound over all `b.calls` honest calls: the probability that any honest call hits an
added all-slots pole is at most `b.calls * Kpole b`. -/
theorem tablePole_union_mass_le
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => ∃ kF : Fin b.calls,
      TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed Env C kF d) ≤
      (b.calls : ℚ) * Kpole b := by
  intro RP Env wallet lawB
  calc lawB.mass (fun d => ∃ kF : Fin b.calls,
          TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed Env C kF d)
      ≤ ∑ kF : Fin b.calls, lawB.mass
          (TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed Env C kF) :=
        law_mass_exists_fin_le lawB _
    _ ≤ ∑ _kF : Fin b.calls, Kpole b :=
        Finset.sum_le_sum (fun kF _ =>
          tablePoleAt_mass_le rows fallback entry distinct side initial simInitial cost charges
            serialize exposed D parse pad rest b dom C hC hdom kF)
    _ = (b.calls : ℚ) * Kpole b := by
        simp [Finset.sum_const, nsmul_eq_mul]

end TablePole

#check @Kpole
#check @TablePoleAt
#check @tablePoleAt_mass_le
#check @tablePole_union_mass_le
#print axioms tablePoleAt_mass_le
#print axioms tablePole_union_mass_le

end AspisRREmit
