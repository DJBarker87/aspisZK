import R2LPAllArith
import R2LPAllOneCall
import R2LPAllDiverge
import MsFinalCandidates
import MsFinalCamp
import WireMultiCarrier
import ProgramFoldBudget
import ProgrammedMaskedObserver

/-! Per-call adaptive all-slots pole mass bound `one_call_poleAt_mass_le` on
`MultiCampaign.law ... Dbig n rest wallet` for any carrier `Dbig` covering
the adaptive prefix candidate unions. Does not import `MsFinalRand` / `MsFinalCore`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical
open scoped BigOperators

attribute [-instance] Subtype.instDecidableEq

namespace ManySpend.Quick.AllSlots

open PTOP PTOP.Quick PTOP.R2L PTOP.R2L.Repair PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.MsFinal
open ManySpend.FiniteLaw ManySpend.FiniteTree ManySpend.PublicSampler ManySpend.CampaignSplice
open ManySpend.PrefixCandidates ManySpend.TraceFold
open V1Close
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.T1AssemblyPivot (indicator)
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider

local notation "Pw" => ManySpend.Capacity.providerReadCap

/-! ## 1. Inner Average Bound via `R2LPAllOneCall.oneCall_allSlots_pole_mass` -/

theorem inner_pole_average_le
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
    (a : I → AspisData pivot F E) {R : Type} {Q1 : Nat}
    (sel : R → I) (d : TwoPhase (AU a) State Bool R Q1 0)
    (hafter : ∀ o r, d.after o r = .done o)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf sel d h)) 0)
    (wallet : HonestCall.Law PC50) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63
      (fun c => wallet.mass (· = c)) 190 nu)
    (instF : Fintype (AU a → State)) :
    @average (AU a → State) instF (fun inside : AU a → State =>
      expectation wallet (fun c => indicator
        (let i := stmtOf sel d inside
         let s := withCoins50 (a i).s c
         let H : Hash := fun b => inside (addressIn a i (enc57 (a i).s (a i).store b))
         hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
           (canonicalRep22 (a i).base (a i).words (a i).tower)
           (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true))) ≤
      allSlotsCallExtra Q1 := by
  let _ : DecidableEq (AU a) := Classical.decEq _
  have h1 :
      @mass ((AU a → State) × PC50)
        (@instFintypeProd (AU a → State) PC50
          (@Pi.instFintype (AU a) (fun _ => State) (Classical.decEq (AU a))
            (Finset.Subtype.fintype (addressUnion a)) (fun _ => Pi.instFintype)) _)
        (fun hc => (@uniform (AU a → State)
          (@Pi.instFintype (AU a) (fun _ => State) (Classical.decEq (AU a))
            (Finset.Subtype.fintype (addressUnion a)) (fun _ => Pi.instFintype)) hc.1) *
          wallet.mass (· = hc.2))
        (fun hc =>
          let i := stmtOf sel d hc.1
          let s := withCoins50 (a i).s hc.2
          let H : Hash := fun b => hc.1 (addressIn a i (enc57 (a i).s (a i).store b))
          hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
            (canonicalRep22 (a i).base (a i).words (a i).tower)
            (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true) ≤
      allSlotsCallExtra Q1 := by
    unfold allSlotsCallExtra
    exact oneCall_allSlots_pole_mass a sel d hafter hyp
      (fun c => wallet.mass (· = c)) nu walletKeys
  have hInst : instF = @Pi.instFintype (AU a) (fun _ => State) (Classical.decEq (AU a))
      (Finset.Subtype.fintype (addressUnion a)) (fun _ => Pi.instFintype) :=
    Subsingleton.elim _ _
  subst hInst
  refine Eq.trans_le ?_ h1
  unfold average mass uniform
  rw [Fintype.sum_prod_type, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro inside _
  rw [expectation_points wallet]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  unfold indicator
  split_ifs <;> ring

/-! ## 2. Per-Call `PoleAt` Event and Pointwise Reduction -/

def PoleAt (W : ManySpend.WireMulti.OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry)
    (st0 simStart : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : W.Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Unit (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit)
    {n : Nat} (kF : Fin n) (d : Draw Unit Bytes State (WireMulti.Seed rows)) : Prop :=
  let RPd := MsFinal.provider W rows fallback entry side rel st0 simStart cost charges serialize exposed
  ∃ r deliver next st' ss' j' o',
    ((seek RPd env (fun _ => .real) kF.val d C () st0 simStart 0 0 0).runFrom
      d.oracle OracleState.empty).result = .selected () r deliver next st' ss' kF.val j' o' ∧
    Allowed (Multi.schedulePolicy rows entry) r ∧
    let s := MsFinal.Candidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩
    hasAllSlotsPoleTrace s.pre s.index s.variant (canonicalRep22 s.base s.words s.tower)
      (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s d.oracle)
        (guarded33 (withCoins50 s.s (d.samplerCoins kF.val).realCoins) s.store)) = true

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

private theorem poleAt_pointwise_imp_trace
    (W : ManySpend.WireMulti.OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry)
    (st0 simStart : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : W.Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Unit (WireMulti.Seed rows))
    (n Q1 : Nat) (rest : MultiCampaign.Rest (WireMulti.protocols rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit)
    (kF : Fin n) (other : Fin n → WireMulti.Seed rows) (outFn : Bytes → State)
    (hcap : ∀ H, readsFrom (entries (evalProgram H
      (prefixProgram (MsFinal.provider W rows fallback entry side rel st0 simStart cost charges serialize exposed)
        env kF.val (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside) C ())).journal)
      (fun _ => true) ≤ Q1) :
    let RPd := MsFinal.provider W rows fallback entry side rel st0 simStart cost charges serialize exposed
    let d0 := MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside
    let pProg := prefixProgram RPd env kF.val d0 C ()
    let start := startRA RPd env kF.val d0 C () (Multi.scheduleFamily rows entry)
      (MsFinal.Candidates.fallbackStart rows fallback)
    let a : Candidate pProg → AspisData pivot F E :=
      fun i => MsFinal.Candidates.dataAt rows fallback (start i)
    let dObs : TwoPhase (AU a) State Bool (Option (CutObserver.Receipt
        (Public := AspisRR.Public) (Witness := ManySpend.Witness F) (Request := ManySpend.Request)
        (Publication := W.Wire) (Q := Bytes) (A := State) (Ctx := Unit)
        (Store := WalletStore) (SimStore := WalletStore))) Q1 0 :=
      { before := prefixTree RPd env (addressUnion a) outFn Q1 kF.val d0 C ()
        after := fun o _ => .done o }
    ∀ (inside : AU a → State) (selected : WireMulti.Seed rows),
      PoleAt W rows fallback entry side rel st0 simStart cost charges serialize exposed env C kF
        (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest
          (replaceSeed other kF selected) (extendTable (addressUnion a) outFn inside)) →
      let i := stmtOf (select pProg) dObs inside
      let s := withCoins50 (a i).s selected.realCoins
      let H : Hash := fun b => inside (addressIn a i (enc57 (a i).s (a i).store b))
      hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
        (canonicalRep22 (a i).base (a i).words (a i).tower)
        (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true := by
  intro RPd d0 pProg start a dObs inside selected hP
  let dDraw := MultiCampaign.drawOracle (WireMulti.protocols rows) n rest
    (replaceSeed other kF selected) (extendTable (addressUnion a) outFn inside)
  obtain ⟨r, deliver, next, st', ss', j', o', hsel, hall, hpole⟩ := hP
  have hsameP : prefixProgram RPd env kF.val dDraw C () = pProg :=
    WireMulti.Campaign.prefixProgram_independent (WireMulti.protocols rows) RPd env n rest other kF
      selected C (extendTable (addressUnion a) outFn inside)
  have hevalF : evalProgram dDraw.oracle pProg =
      (seek RPd env (fun _ => .real) kF.val dDraw C () st0 simStart 0 0 0).runFrom
        dDraw.oracle OracleState.empty := by
    rw [← hsameP]
    exact fold_run_dec _ _ dDraw.oracle
      (seek RPd env (fun _ => .real) kF.val dDraw C () st0 simStart 0 0 0) OracleState.empty
  have hseek0 : (seek RPd env (fun _ => .real) kF.val d0 C () st0 simStart 0 0 0).runFrom
      dDraw.oracle OracleState.empty =
      (seek RPd env (fun _ => .real) kF.val dDraw C () st0 simStart 0 0 0).runFrom
        dDraw.oracle OracleState.empty := by
    rw [← hevalF]
    exact (fold_run_dec _ _ dDraw.oracle
      (seek RPd env (fun _ => .real) kF.val d0 C () st0 simStart 0 0 0) OracleState.empty).symm
  have hbudget : readsFrom (entries ((seek RPd env (fun _ => .real) kF.val d0 C () st0 simStart 0 0 0).runFrom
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
      some ((seek RPd env (fun _ => .real) kF.val dDraw C () st0 simStart 0 0 0).runFrom
        dDraw.oracle OracleState.empty) := by
    rw [← htable]
    dsimp only [dObs, prefixTree, prefixProgram]
    rw [← hseek0]
    exact capped_fold_exact (addressUnion a) outFn dDraw.oracle hagree Q1
      (seek RPd env (fun _ => .real) kF.val d0 C () st0 simStart 0 0 0) OracleState.empty hbudget
  have hstartEq : start (stmtOf (select pProg) dObs inside) =
      ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩ := by
    unfold stmtOf
    rw [hbefore]
    have selEv := select_eval pProg dDraw.oracle
    rw [hevalF] at selEv
    cases hs : select pProg (some ((seek RPd env (fun _ => .real) kF.val dDraw C () st0 simStart 0 0 0).runFrom
        dDraw.oracle OracleState.empty)) with
    | none => rw [hs] at selEv; simp [candidateValue] at selEv
    | some z =>
      rw [hs] at selEv
      simp only [candidateValue, Option.some.injEq] at selEv
      show startOfCutRA RPd (Multi.scheduleFamily rows entry)
        (MsFinal.Candidates.fallbackStart rows fallback) z.val.result = _
      rw [selEv, hsel]
      dsimp only [startOfCutRA]
      have hallRP : RPd.base.allowed () r := hall
      simp only [hallRP, ↓reduceIte]
  have haEq : a (stmtOf (select pProg) dObs inside) =
      MsFinal.Candidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩ := by
    dsimp only [a]; rw [hstartEq]
  have hcoins : (dDraw.samplerCoins kF.val).realCoins = selected.realCoins :=
    congrArg Multi.TableSeed.realCoins
      (MultiCampaign.cut_selected_real (WireMulti.protocols rows) n rest other kF selected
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
    (MsFinal.Candidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).pre
    (MsFinal.Candidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).index
    (MsFinal.Candidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).variant
    (canonicalRep22
      (MsFinal.Candidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).base
      (MsFinal.Candidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).words
      (MsFinal.Candidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).tower)
    (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s dDraw.oracle)
      (guarded33 (withCoins50
        (MsFinal.Candidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).s
        (dDraw.samplerCoins kF.val).realCoins)
        (MsFinal.Candidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩).store)) = true at hpole
  rw [← haEq, hcoins, hevEq] at hpole
  exact hpole

/-! ## 3. Per-Call `PoleAt` Mass Bound on Any Covering Carrier `Dbig` -/

theorem one_call_poleAt_mass_le
    (W : ManySpend.WireMulti.OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry)
    (st0 simStart : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : W.Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Unit (WireMulti.Seed rows))
    (q k n p : Nat) (rest : MultiCampaign.Rest (WireMulti.protocols rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit)
    (hV : ∀ pub H, ManySpend.FiniteTree.queries H (env.verify pub) ≤ 1111)
    (hO : ∀ ctx pub w seed H, ManySpend.FiniteTree.queries H (env.ownProve ctx pub w seed) ≤ Pw)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (Dbig : Finset Bytes) (kF : Fin n)
    (hcover :
      let RPd := MsFinal.provider W rows fallback entry side rel st0 simStart cost charges serialize exposed
      let wallet := PublicCampaign.walletLaw mu nu side.keys
      ∀ other ∈ support (tapeLaw (Multi.tableSeedLaw (WireMulti.protocols rows) wallet) n),
        addressUnion (fun i : Candidate (prefixProgram RPd env kF.val
            (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside) C ()) =>
          MsFinal.Candidates.dataAt rows fallback
            (startRA RPd env kF.val
              (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside) C ()
              (Multi.scheduleFamily rows entry) (MsFinal.Candidates.fallbackStart rows fallback) i)) ⊆ Dbig) :
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    (MultiCampaign.law (WireMulti.protocols rows) Dbig n rest wallet).mass
      (PoleAt W rows fallback entry side rel st0 simStart cost charges serialize exposed env C kF) ≤
      allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) := by
  intro wallet
  let RPd := MsFinal.provider W rows fallback entry side rel st0 simStart cost charges serialize exposed
  have hB : ManySpend.CampaignBound.CBounded C (q + p * Pw) k n p :=
    ManySpend.CampaignBound.cbounded_mono C q k n p (q + p * Pw) k n p hclass
      (Nat.le_add_right q (p * Pw)) le_rfl le_rfl le_rfl
  have hwalletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63
      (fun c => wallet.mass (· = c)) 190 nu := by
    rw [PublicCut.walletLaw_points]
    exact side.keys
  let Ucand : (Fin n → WireMulti.Seed rows) → Finset Bytes := fun other =>
    addressUnion (fun i : Candidate (prefixProgram RPd env kF.val
        (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside) C ()) =>
      MsFinal.Candidates.dataAt rows fallback
        (startRA RPd env kF.val
          (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside) C ()
          (Multi.scheduleFamily rows entry) (MsFinal.Candidates.fallbackStart rows fallback) i))
  rw [MultiCampaign.law_selected_oracle_split (WireMulti.protocols rows) Dbig n rest wallet kF Ucand hcover]
  apply expectation_le_const
  intro other
  refine average_le_const_inst _ _ _ (fun outsideVal => ?_)
  let d0 := MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside
  let pProg := prefixProgram RPd env kF.val d0 C ()
  let start := startRA RPd env kF.val d0 C () (Multi.scheduleFamily rows entry)
    (MsFinal.Candidates.fallbackStart rows fallback)
  let a : Candidate pProg → AspisData pivot F E :=
    fun i => MsFinal.Candidates.dataAt rows fallback (start i)
  let outFn : Bytes → State := outsideTable Dbig (addressUnion a) rest.outside outsideVal
  let Q1 := ManySpend.CampOwn.phase q k n p
  let dObs : TwoPhase (AU a) State Bool (Option (CutObserver.Receipt
      (Public := AspisRR.Public) (Witness := ManySpend.Witness F) (Request := ManySpend.Request)
      (Publication := W.Wire) (Q := Bytes) (A := State) (Ctx := Unit)
      (Store := WalletStore) (SimStore := WalletStore))) Q1 0 :=
    { before := prefixTree RPd env (addressUnion a) outFn Q1 kF.val d0 C ()
      after := fun o _ => .done o }
  have hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf (select pProg) dObs h)) 0 :=
    fun h => MsFinal.Candidates.prefix_hypotheses W rows fallback entry distinct side rel
      st0 simStart cost charges serialize exposed env kF.val d0 C (stmtOf (select pProg) dObs h)
  have hcap : ∀ H, readsFrom (entries (evalProgram H pProg).journal) (fun _ => true) ≤ Q1 := by
    intro H
    exact ManySpend.CampaignBound.prefix_capacity RPd env 1111 Pw Pw hV hO
      (fun world d i x r st ss H' s => ManySpend.MsFinal.Multi2.multi_call_reads W rows fallback entry side rel
        st0 simStart cost charges serialize exposed world d i x r st ss H' s)
      _ _ _ _ _ _ _ _ hB H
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
  have hpt : ∀ selected : WireMulti.Seed rows,
      indicator (PoleAt W rows fallback entry side rel st0 simStart cost charges serialize exposed env C kF
        (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest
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
    · exact absurd (poleAt_pointwise_imp_trace W rows fallback entry side rel st0 simStart cost charges
        serialize exposed env n Q1 rest C kF other outFn hcap inside selected hP) hQ
    · exact zero_le_one
    · exact le_rfl
  calc expectation (Multi.tableSeedLaw (WireMulti.protocols rows) wallet)
          (fun selected => indicator (PoleAt W rows fallback entry side rel st0 simStart cost charges serialize exposed env C kF
            (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest
              (replaceSeed other kF selected) (extendTable (addressUnion a) outFn inside))))
      ≤ expectation (Multi.tableSeedLaw (WireMulti.protocols rows) wallet)
          (fun selected => indicator
            (let i := stmtOf (select pProg) dObs inside
             let s := withCoins50 (a i).s selected.realCoins
             let H : Hash := fun b => inside (addressIn a i (enc57 (a i).s (a i).store b))
             hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
               (canonicalRep22 (a i).base (a i).words (a i).tower)
               (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true)) :=
        expectation_mono _ _ _ hpt
    _ = expectation wallet (fun c => indicator
          (let i := stmtOf (select pProg) dObs inside
           let s := withCoins50 (a i).s c
           let H : Hash := fun b => inside (addressIn a i (enc57 (a i).s (a i).store b))
           hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
             (canonicalRep22 (a i).base (a i).words (a i).tower)
             (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true)) :=
        expectation_tableSeedLaw_realCoins (WireMulti.protocols rows) wallet
          (fun c => indicator
            (let i := stmtOf (select pProg) dObs inside
             let s := withCoins50 (a i).s c
             let H : Hash := fun b => inside (addressIn a i (enc57 (a i).s (a i).store b))
             hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
               (canonicalRep22 (a i).base (a i).words (a i).tower)
               (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true))

#print axioms inner_pole_average_le
#print axioms one_call_poleAt_mass_le

end ManySpend.Quick.AllSlots
end
