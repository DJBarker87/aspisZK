import AspisRRPageOut2QClass
import AspisRRAvgDomTable

/-!
# AspisRRPageOut2Sim — Dead-Caller Retagging (`retagDeadCProg`) and Parameterized `kLive`
Table Theorem (`redirect_resistance_table_pageout2_of_kLive`)

Core observation:
In `AspisRRBlitzLevelBridge.ksbridge_route` / `AspisRRBlitzBoundary.ksbridge_level`,
`advOf pad P` and `CFail` depend on a coupled program `P : CProg Input Bytes State`
ONLY through its oracle queries and submissions — NOT on whether a dead query
(`DeadAddr NodeDec q`) is tagged `.caller` or `.sim`.

1. `retagDeadCProg` changes `.ask .caller q next` to `.ask .sim q next` whenever
   `DeadAddr NodeDec q`, leaving `advOf pad`, `ctable`, `CFail`, `ownReads`,
   `subCount`, `simLive`, and `ownCost` IDENTICAL, while reducing `segCount .caller`
   to `callerLive` (non-dead `.caller` reads only).
2. `hK_level_callerLive` yields `Klevel Z N (Qh + S + I) k` where `Z` bounds
   `callerLive` (`b.work + kLive * b.calls`) and `Qh` (`b.work + 1526 * b.calls`)
   appears ONLY in the `1 / 2^256` collision term `Qh + S + I`.
3. `rr_contract_generic_final_fixE_of_withheld_first_avg_callerLive` combines
   `hK_level_callerLive` with `AspisRRPageOut2Parse`'s separate-parser bridge.
4. `redirect_resistance_table_pageout2_of_kLive` reuses all `AspisRRTable*` premises
   at `pageOutBudget b` and carries `(kLive * b.calls : ℚ) * capMax` as its own
   SEPARATE term in the bound.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut2Sim

open Classical
open scoped BigOperators
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll5 AspisRR.BlitzAll6 AspisRR.BlitzAll7 AspisRR.FixE
open AspisRR.BlitzEvent AspisRR.BlitzB3fix
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open AspisRR.BlitzBoundary (mapProg extPub run_map fail_map seg_map sub_map ownCost_map simLive_map)
open AspisRR.BlitzB2aW2 (ParserByBytes)
open AspisRR.BlitzB2d (TranscriptShape BindingShape)
open AspisRR.BlitzAll4
open AspisRR.RoundKS14 (decision separatedNode)
open FS (emptyTable)
open AspisRR.BlitzGlue
open AspisRR.BlitzLevel (ownCost)
open AspisRR.BlitzLevelBridge (Klevel Kroute advO eraseAdv_advO reads2_le asks_le ksbridge_route)
open AspisRR.BlitzLevelReplay (campaign_route_le_cost)
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealSwap AspisRR.RealKSBridge
open AspisRR.RealReuseKS AspisRR.BlitzB2a
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisV8R19.OracleResampling (mean)
open AspisV8PairedCommitment (Table)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealNativeDead (DeadAddr)
open AspisRR.RoundKSW4 (NodeDec)
open AspisRR.RoundKSC2 (campOrigins)
open AspisRR.RoundKSC3 (segmentRouteDec routeMassDec)
open AspisRR.RealKSBridge2 (Ksplit SimLiveBelow simLive hK_split)
open AspisRR.RealCaseR (Req ValidReq kernelC)
open AspisR1.BinCombinedMerkleCollision (kappa)
open AspisPerStep.RowStarts (capMax capMax_nonneg)
open AspisRowStarts40 (verifierCharge40)
open AspisRR.FixB AspisRR.FixB.Swap AspisRR.FixC.Swap AspisRR.FixD
open AspisR1
open AspisWX (Dominates candidatesFirst witnessAdversaryFirst winAnyFirst_reduction)
open AspisRRAvgDom (AvgDominates)
open AspisRRPageOut2Parse (deliveredPatchGrammarOK_congr_stmt deliveredTranscriptPred_congr_stmt)
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiRplTr
open ManySpend.MultiRpl.RowPred ManySpend.RplCarrier ManySpend.RplBound ManySpend.MultiRplBound
open ManySpend.RrFinalM ManySpend.RrFinalM2
open AspisRR.Table AspisRR.TableB4 AspisRR.TableRoot AspisRR.TableEnv AspisRR.TableGlue AspisRREnv

local notation "Pub" => AspisRR.Public
local notation "dsep" => decision separatedNode

/-! ## 1. Dead-Caller Retagging (`retagDeadCProg`) -/

/-- Non-dead caller-segment reads in a coupled log. -/
def callerLive {Publication : Type} : List (CEntry Publication Bytes State) → Nat
  | [] => 0
  | .read g q _ :: R => (if g = .caller ∧ ¬ DeadAddr NodeDec q then 1 else 0) + callerLive R
  | .submitted _ _ :: R => callerLive R

/-- Live caller-read bound on a coupled program (analogous to `SimLiveBelow`). -/
def CallerLiveBelow (D : AspisR1.LiteralByteProtocol.Decoder) (P : CProg Input Bytes State) (Z : Nat) : Prop :=
  ∀ H : Bytes → State, callerLive (P.run (verifyI D) H) ≤ Z

/-- Retag a single log entry: change dead `.caller` reads to `.sim`. -/
def retagDeadEntry {Publication : Type} : CEntry Publication Bytes State → CEntry Publication Bytes State
  | .read g q a => .read (if g = .caller ∧ DeadAddr NodeDec q then .sim else g) q a
  | .submitted pub v => .submitted pub v

/-- Retag a `CProg`: change dead `.caller` reads to `.sim`. -/
def retagDeadCProg {Publication : Type} : CProg Publication Bytes State → CProg Publication Bytes State
  | .stop => .stop
  | .ask g q next =>
      .ask (if g = .caller ∧ DeadAddr NodeDec q then .sim else g) q (fun a => retagDeadCProg (next a))
  | .submit pub next => .submit pub (fun b => retagDeadCProg (next b))

theorem retagDeadCProg_run {Publication : Type} (v : Publication → Program Bytes State Bool)
    (H : Bytes → State) (P : CProg Publication Bytes State) :
    (retagDeadCProg P).run v H = (P.run v H).map retagDeadEntry := by
  induction P with
  | stop => rfl
  | ask g q next ih =>
    simp only [retagDeadCProg, CProg.run, List.map_cons, ih (H q)]
    congr 1
    cases g <;> by_cases hd : DeadAddr NodeDec q <;> simp [CASeg.toSeg, retagDeadEntry, hd]
  | submit pub next ih =>
    simp only [retagDeadCProg, CProg.run, List.map_append, List.map_cons, List.map_map, ih]
    rfl

theorem ctable_map_retagDead {Publication : Type} (L : List (CEntry Publication Bytes State)) :
    ctable (L.map retagDeadEntry) = ctable L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | read g q a =>
      simp only [List.map_cons, retagDeadEntry, ctable, List.filterMap_cons]
      exact congrArg (List.cons (q, a)) ih
    | submitted pub v =>
      simp only [List.map_cons, retagDeadEntry, ctable, List.filterMap_cons]
      exact ih

private theorem map_take_local {α β : Type} (f : α → β) (n : Nat) (L : List α) :
    (L.map f).take n = (L.take n).map f := by
  induction L generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k => simp only [List.map_cons, List.take_succ_cons, ih]

theorem CFail_map_retagDead {Publication W' : Type} (stmt : Publication → Pub)
    (Rel : Pub → W' → Prop)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Bytes) (A := State))
    (L : List (CEntry Publication Bytes State)) :
    CFail stmt Rel extract (L.map retagDeadEntry) ↔ CFail stmt Rel extract L := by
  unfold CFail
  constructor
  · rintro ⟨pos, pub, hget, hfail⟩
    rw [List.getElem?_map] at hget
    cases h0 : L[pos]? with
    | none => simp [h0] at hget
    | some e =>
      rw [h0] at hget
      cases e with
      | read _ _ _ => simp [retagDeadEntry] at hget
      | submitted pub' v' =>
        simp only [retagDeadEntry, Option.map_some, Option.some.injEq,
          CEntry.submitted.injEq] at hget
        rcases hget with ⟨rfl, rfl⟩
        refine ⟨pos, pub', h0, fun ⟨w, hw1, hw2⟩ => hfail ⟨w, ?_, hw2⟩⟩
        rw [map_take_local, ctable_map_retagDead]
        exact hw1
  · rintro ⟨pos, pub, hget, hfail⟩
    refine ⟨pos, pub, ?_, fun ⟨w, hw1, hw2⟩ => hfail ⟨w, ?_, hw2⟩⟩
    · rw [List.getElem?_map, hget]; rfl
    · rw [map_take_local, ctable_map_retagDead] at hw1
      exact hw1

theorem liveSeg_retagDead (pad : Input) (P : CProg Input Bytes State) :
    liveSeg pad (retagDeadCProg P) = liveSeg pad P := by
  induction P with
  | stop => rfl
  | ask g q next ih => simp only [retagDeadCProg, liveSeg, ih]
  | submit pub next _ => rfl

theorem replay_retagDead (f : Bytes → State) (P : CProg Input Bytes State) (hs : List Bool) :
    replay f (retagDeadCProg P) hs = retagDeadCProg (replay f P hs) := by
  induction P generalizing hs with
  | stop => cases hs <;> rfl
  | ask g q next ih =>
    cases hs with
    | nil => rfl
    | cons v vs => exact ih (f q) (v :: vs)
  | submit pub next ih =>
    cases hs with
    | nil => rfl
    | cons b bs => exact ih b bs

theorem advOf_retagDeadCProg (pad : Input) (P : CProg Input Bytes State) :
    advOf pad (retagDeadCProg P) = advOf pad P := by
  funext L h
  unfold advOf
  rw [replay_retagDead, liveSeg_retagDead]

theorem segCount_caller_map_retagDead {Publication : Type} (L : List (CEntry Publication Bytes State)) :
    segCount .caller (L.map retagDeadEntry) = callerLive L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | read g q a =>
      cases g <;> by_cases hd : DeadAddr NodeDec q <;>
        simp [retagDeadEntry, segCount, callerLive, hd, ih]
    | submitted pub v => simp [retagDeadEntry, segCount, callerLive, ih]

theorem subCount_map_retagDead {Publication : Type} (L : List (CEntry Publication Bytes State)) :
    subCount (L.map retagDeadEntry) = subCount L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | read g q a =>
      cases g <;> by_cases hd : DeadAddr NodeDec q <;>
        simp [retagDeadEntry, subCount, hd, ih]
    | submitted pub v => simp [retagDeadEntry, subCount, ih]

theorem ownReads_map_retagDead (L : List (CEntry Input Bytes State)) :
    ownReads (L.map retagDeadEntry) = ownReads L := by
  have h1 : ∀ (L : List (CEntry Input Bytes State)),
      segCount .caller (L.map retagDeadEntry) + segCount .sim (L.map retagDeadEntry) =
      segCount .caller L + segCount .sim L := by
    intro L; induction L with
    | nil => rfl
    | cons x xs ih =>
      cases x with
      | read g q a =>
        cases g <;> by_cases hd : DeadAddr NodeDec q <;>
          simp [retagDeadEntry, segCount, hd] <;> omega
      | submitted _ _ => simp [retagDeadEntry, segCount]; exact ih
  have h2 : ∀ (L : List (CEntry Input Bytes State)),
      segCount .iv (L.map retagDeadEntry) = segCount .iv L := by
    intro L; induction L with
    | nil => rfl
    | cons x xs ih =>
      cases x with
      | read g q a =>
        cases g <;> by_cases hd : DeadAddr NodeDec q <;>
          simp [retagDeadEntry, segCount, hd, ih]
      | submitted _ _ => simp [retagDeadEntry, segCount, ih]
  unfold ownReads
  have a := h1 L; have b := h2 L
  omega

theorem ownCost_map_retagDead (T : Table Bytes State) (L : List (CEntry Input Bytes State)) :
    ownCost T (L.map retagDeadEntry) = ownCost T L := by
  induction L generalizing T with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | read g q a =>
      cases g with
      | caller =>
        by_cases hd : DeadAddr NodeDec q
        · have hnd : NodeDec q T = none := hd T
          change (if ((if CSeg.caller = CSeg.caller ∧ DeadAddr NodeDec q then CSeg.sim else CSeg.caller) = CSeg.sim ∨
              (if CSeg.caller = CSeg.caller ∧ DeadAddr NodeDec q then CSeg.sim else CSeg.caller) = CSeg.iv) ∧
              T q = none ∧ NodeDec q T ≠ none then AspisCharge40.charge40 q T else 0) +
              ownCost (AspisV8PairedCommitment.put T q a) (xs.map retagDeadEntry) =
            (if (CSeg.caller = CSeg.sim ∨ CSeg.caller = CSeg.iv) ∧ T q = none ∧ NodeDec q T ≠ none
              then AspisCharge40.charge40 q T else 0) +
              ownCost (AspisV8PairedCommitment.put T q a) xs
          simp [hd, hnd, ih]
        · change (if ((if CSeg.caller = CSeg.caller ∧ DeadAddr NodeDec q then CSeg.sim else CSeg.caller) = CSeg.sim ∨
              (if CSeg.caller = CSeg.caller ∧ DeadAddr NodeDec q then CSeg.sim else CSeg.caller) = CSeg.iv) ∧
              T q = none ∧ NodeDec q T ≠ none then AspisCharge40.charge40 q T else 0) +
              ownCost (AspisV8PairedCommitment.put T q a) (xs.map retagDeadEntry) =
            (if (CSeg.caller = CSeg.sim ∨ CSeg.caller = CSeg.iv) ∧ T q = none ∧ NodeDec q T ≠ none
              then AspisCharge40.charge40 q T else 0) +
              ownCost (AspisV8PairedCommitment.put T q a) xs
          simp [hd, ih]
      | sim =>
        simp only [List.map_cons, retagDeadEntry, reduceCtorEq, false_and, ↓reduceIte, ownCost, ih]
      | iv =>
        simp only [List.map_cons, retagDeadEntry, reduceCtorEq, false_and, ↓reduceIte, ownCost, ih]
      | verifier =>
        simp only [List.map_cons, retagDeadEntry, reduceCtorEq, false_and, ↓reduceIte, ownCost, ih]
    | submitted pub v =>
      simp only [List.map_cons, retagDeadEntry, ownCost, ih]

/-! ## 2. Sharpened Level Bridge with `CallerLiveBelow` (`hK_level_callerLive`) -/

/-- Exact bridge replacing `Qh` in `Klevel` by the live caller-read bound `Z`, while keeping
the total read count `Qh + S + I` in the collision terms. -/
theorem ksbridge_level_callerLive
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (olaw : HonestCall.Law (Bytes → State))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) (d : Draw Secrets Bytes State Seed)
    (pad : Input) (Qh Z S N I k : Nat) (toIn : Publication → Input)
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hG : RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] []))
    (hb : ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k)
    (hCallerLive : CallerLiveBelow D (mapProg toIn (coupledOf RP E ctx C d)) Z)
    (hLive : SimLiveBelow D (mapProg toIn (coupledOf RP E ctx C d)) N) :
    mean (fun c : Coins => olaw.mass (fun H =>
      CFail Input.statement RelS (extF D c) ((mapProg toIn (coupledOf RP E ctx C d)).run (verifyI D) H))) ≤
      Klevel Z N (Qh + S + I) k := by
  let P := mapProg toIn (coupledOf RP E ctx C d)
  let P' := retagDeadCProg P
  have hadv : advOf pad P' = advOf pad P := advOf_retagDeadCProg pad P
  have hG' : RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad P') k [] []) := by
    rw [hadv]; exact hG
  have hcf : ∀ c H,
      CFail Input.statement RelS (extF D c) (P.run (verifyI D) H) ↔
      CFail Input.statement RelS (extF D c) (P'.run (verifyI D) H) := fun c H => by
    rw [retagDeadCProg_run]
    exact (CFail_map_retagDead Input.statement RelS (extF D c) _).symm
  have hmean_eq :
      mean (fun c : Coins => olaw.mass (fun H =>
        CFail Input.statement RelS (extF D c) (P.run (verifyI D) H))) =
      mean (fun c : Coins => olaw.mass (fun H =>
        CFail Input.statement RelS (extF D c) (P'.run (verifyI D) H))) := by
    congr 1; funext c; congr 1; funext H; exact propext (hcf c H)
  rw [hmean_eq]
  have hsub' : ∀ H, subCount (P'.run (verifyI D) H) ≤ k := by
    intro H
    rw [retagDeadCProg_run, subCount_map_retagDead]
    obtain ⟨_, _, _, _, r5⟩ := coupled_reads_le RP E ctx C { d with oracle := H }
    rw [coupledOf_oracle] at r5
    dsimp only [P]
    rw [run_map toIn E.verify (verifyI D) hver, sub_map]
    exact r5.trans (hb H).2.2.2
  have h1 := bridge_le D olaw pad P' k hG' hsub'
  rw [← eraseAdv_advO pad P'] at h1
  have h2 := AspisRR.RoundKSC5.campaign_split_final D (advO pad P') k (Qh + S + I) Z
    (fun H => by
      have hr := reads2_le D pad P' H k
      rw [retagDeadCProg_run, ownReads_map_retagDead] at hr
      obtain ⟨r1, r2, r3, _, _⟩ := coupled_reads_le RP E ctx C { d with oracle := H }
      obtain ⟨b1, b2, b3, _⟩ := hb H
      rw [coupledOf_oracle] at r1 r2 r3
      dsimp only at r1 r2 r3
      have hown : ownReads (P.run (verifyI D) H) ≤ Qh + S + I := by
        dsimp only [P]
        rw [run_map toIn E.verify (verifyI D) hver]
        unfold ownReads
        rw [seg_map, seg_map, seg_map]
        omega
      exact hr.trans hown)
    (fun H => by
      have ha := asks_le D pad P' H k
      rw [retagDeadCProg_run, segCount_caller_map_retagDead] at ha
      exact ha.trans (hCallerLive H))
  have hroute : routeMassDec NodeDec D (advO pad P') k ≤
      (N : ℚ) * capMax + (k : ℚ) * verifierCharge40 := by
    have pointwise : ∀ H : Bytes → State,
        segmentRouteDec NodeDec (fun _ => none)
          (eval H (campOrigins D (advO pad P') k [] [])).2.2 ≤
            (N : ℚ) * capMax + (k : ℚ) * verifierCharge40 := by
      intro H
      have hr1 := campaign_route_le_cost D pad P' H k
      rw [retagDeadCProg_run, ownCost_map_retagDead] at hr1
      have hr2 := AspisRR.BlitzBoundary.coupled_cost RP E ctx D C { d with oracle := H } toIn hver (fun _ => none)
      rw [coupledOf_oracle] at hr2
      have hcap := mul_le_mul_of_nonneg_right
        (show (simLive (P.run (verifyI D) H) : ℚ) ≤ N from by exact_mod_cast hLive H) capMax_nonneg
      have hvc : (0 : ℚ) ≤ verifierCharge40 := le_trans (by positivity) AspisNumeric.verifierCharge40_ge
      have hpass := mul_le_mul_of_nonneg_right
        (show (subEvents (entries (simJournal RP E ctx C { d with oracle := H })) : ℚ) ≤ k from by
          exact_mod_cast (hb H).2.2.2) hvc
      exact hr1.trans (hr2.trans (add_le_add hcap hpass))
    unfold routeMassDec
    have h := OracleProgramLawExt.lazyMean_le_of_eval
      (campOrigins D (advO pad P') k [] [])
      (AspisV8R19.MemoizedProgramLaw.Program.done () : AspisV8R19.MemoizedProgramLaw.Program Bytes State Unit)
      (fun v => segmentRouteDec NodeDec (fun _ => none) v.2.2)
      (fun _ => (N : ℚ) * capMax + (k : ℚ) * verifierCharge40) pointwise
    exact h.trans (le_of_eq rfl)
  have hfinal := h1.trans h2
  unfold Klevel
  nlinarith [hroute]

theorem hK_level_callerLive
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) (Qh Z S N I k : Nat)
    (toIn : Publication → Input) (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (hG : ∀ d ∈ law.weights.map Prod.fst, ∃ pad : Input,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] []))
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k)
    (hCallerLive : ∀ d ∈ law.weights.map Prod.fst,
      CallerLiveBelow D (mapProg toIn (coupledOf RP E ctx C d)) Z)
    (hLive : ∀ d ∈ law.weights.map Prod.fst,
      SimLiveBelow D (mapProg toIn (coupledOf RP E ctx C d)) N) :
    ∀ d ∈ law.weights.map Prod.fst, cmean (fun c : Coins => olaw.mass (fun H =>
      CFail RP.base.publicationStatement RelS (extPub toIn D c)
        ((coupledOf RP E ctx C d).run E.verify H))) ≤ Klevel Z N (Qh + S + I) k := by
  intro d hd
  obtain ⟨pad, hGp⟩ := hG d hd
  have h := ksbridge_level_callerLive RP E ctx D olaw C d pad Qh Z S N I k toIn hver hGp
    (hb d hd) (hCallerLive d hd) (hLive d hd)
  have he : RP.base.publicationStatement = fun p => (toIn p).statement := funext hstmt
  simpa only [run_map toIn E.verify (verifyI D) hver, ← fail_map, he, extPub, cmean_eq_mean] using h

/-! ## 3. Generic FixE Chain with `CallerLiveBelow` and Separate Parsers -/

theorem rr_contract_generic_final_fixE_of_withheld_first_avg_callerLive
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample
      Statement Nullifier Coins' : Type}
    [Fintype Coins'] [Nonempty Coins']
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : AspisR1.LiteralByteProtocol.Decoder)
    (toInSub toInDel : Publication → Input)
    (hDelStmt : ∀ p, (toInDel p).statement = (toInSub p).statement)
    (x0 : Pub)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := Publication) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates toInSub D X' δ)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 epsRead delta0 B3 B4 : ℚ) (b : HonestCall.Budget) (Z S I N P m K : Nat)
    (StmtOK : Pub → Prop)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin m → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toInSub (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toInSub p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toInSub p).statement)
    (hOwnAligned : OwnProveAligned RPL.base E)
    (hTransport : FamilyVisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowRP RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    (hRealAligned : ∀ d ∈ law.weights.map Prod.fst, DeliveredAligned RPL.base V (realLog RPL E ctx C d))
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    (hCallerLive : ∀ d ∈ law.weights.map Prod.fst,
      CallerLiveBelow D (mapProg toInSub (coupledOf RPL E ctx C d)) Z)
    (hLive : ∀ d ∈ law.weights.map Prod.fst,
      SimLiveBelow D (mapProg toInSub (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law b.calls slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toInDel StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toInDel StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanS RPL E ctx D toInSub law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDKT RPL E ctx law C b.calls m K call invOf)
    (hWithheld : law.mass (fun d => WithheldOnlyPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel Z N (b.work + S + I) b.submissions +
      (((b.calls * m * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base V RelS law
          (witnessAdversaryFirst RPL E V ctx x0 C (X' c'))) +
      δ +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
  intro Nr M prog tgt hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls
    hBudget hReads hCallerLive hLive hI hC hGp hStmtOK hVsrc parser hGramDel hNoFail hPatchCap
    hCoin hPredDel hProv hEarlier hInv hWithheld
  have hGram : DeliveredPatchGrammarOK RPL toInSub StmtOK b.calls :=
    (deliveredPatchGrammarOK_congr_stmt RPL toInDel toInSub StmtOK b.calls hDelStmt).mp hGramDel
  have hPred : DeliveredTranscriptPred RPL toInSub StmtOK b.calls labels extra :=
    (deliveredTranscriptPred_congr_stmt RPL toInDel toInSub StmtOK b.calls labels extra hDelStmt).mp hPredDel
  have parser' : ParserByBytes V := by rw [hVsrc]; exact parser
  have hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) callerOrigin ≤ b.work ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ b.submissions := by
    intro d hd H
    exact ⟨(hBudget d hd H).1, (hReads d hd H).1, (hReads d hd H).2,
      budget_submissions b _ (hBudget d hd H)⟩
  have hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Nr := by
    intro d hd H
    have h1 := readsFrom_all_le_split (entries (simJournal RPL E ctx C { d with oracle := H }))
    exact Nat.le_trans h1 (Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (hBudget d hd H).1 (hReads d hd H).1) (hReads d hd H).2)
      (Nat.le_add_right _ _))
  have hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ Nr := by
    intro d hd
    exact AspisRR.BlitzBoundary.mapped_reads_of_budget RPL E ctx D C d pad b.work S I b.submissions toInSub hver
      (fun H => ⟨(hb d hd H).1, (hb d hd H).2.1, (hb d hd H).2.2.1⟩)
  have hRt := rootInclusion_fixE RPL E V ctx D toInSub law C pad b.submissions iv Nr
    StmtOK b.calls m P K labels extra hver hstmt parser' hCalls hStmtOK hGram hNoFail hCoin hPred
    (fun d hd H => (hb d hd H).2.2.2)
    (fun d hd H => (firstReads_le_len emptyTable _).trans (hcount d hd H))
    call invOf hProv hInv
  have hTarget := targetHitBound_of_coinOnly law prog Nr b.calls P labels hCoin.1 extra hcount
  have hTransport' := family_transport_swap_RP RP RPL E ctx b.calls Nr P (fun i => pairLaw olaw (slaw i))
    epsRead delta0 hEpsRead hDelta0 hSwap hPatchCap law
    (swapResampleBelow_of law olaw b.calls slaw hI hC) C hCalls hQ eps0 hTransport
  have hK := hK_level_callerLive RPL E ctx D law olaw C b.work Z S N I b.submissions toInSub hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hCallerLive hLive
  have hHidden := hiddenReadBoundW_of_withheldOnly RPL E V ctx toInSub StmtOK b.calls P labels extra
    (extPub toInSub D) law C hCalls hStmtOK hGram hNoFail hCoin hPred B3 hWithheld
  have h3 : cmean (fun c : Coins => law.mass (fun d =>
      WithheldPatchFailureC RPL V RelS (extPub toInSub D c) (simJournal RPL E ctx C d))) ≤ B3 := by
    rw [cmean_eq_mean]; exact hHidden
  have hv := vpfC_avg_le RPL E V ctx RelS (extPub toInSub D) law olaw hI C _ hK
  have hfresh := third_wave_fresh_bound_fixE RPL E V ctx D toInSub law C pad b.submissions iv Nr
    StmtOK b.calls m P K labels extra hver hstmt parser' hCalls hStmtOK hGram hNoFail hCoin hPred olaw
    (fun d hd H => (hb d hd H).2.2.2)
    call (fun d owner row k => checkedSelectorK K (rawDecoderAtFixE RPL E V ctx D toInSub law C pad b.submissions iv Nr
      tgt b.calls m call invOf d owner row k))
    _ _ _ _ hI hGp hcount
    (fun d owner row k log a g h => checkedSelectorK_valid K _ log a g h)
    hTarget hRt hEarlier hv h3
  have hc := AspisRRAvgDom.contract_real_bound_own_familyFirst_avg RPL E V ctx law toInSub D hstmt x0 C X' δ hδ hDom
    (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0))
    hOwnAligned hTransport' hRealAligned
  have hdomMass : ∀ c : Coins,
      law.mass (fun d => ∀ c0 : Coins,
        FreshFailureC RPL V RelS (extPub toInSub D c0) (simJournal RPL E ctx C d)) ≤
      law.mass (fun d => FreshFailureC RPL V RelS (extPub toInSub D c) (simJournal RPL E ctx C d)) :=
    fun c => mass_mono law _ _ (fun d hd => hd c)
  have hmean := cmean_mono hdomMass
  rw [cmean_const] at hmean
  change law.mass (fun d => ∀ c0 : Coins,
      FreshExtractionFailureG RPL.base V RelS (extPub toInSub D c0)
        (simLog RPL E ctx C d) (cTbl (simJournal RPL E ctx C d))) ≤ _ at hmean
  have e : (fun d => RedirectContract RPL.base V (realLog RPL E ctx C d)) =
      (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) := by
    funext d; unfold realLog; rw [hSwap.1]
  rw [← e]
  linarith

/-! ## 4. Parameterized `kLive` Table Theorem (`redirect_resistance_table_pageout2_of_kLive`) -/

/-- Explicit base bound at budget `b` (post-processing work `1526 * b.calls` in collision/transport
terms, with ONLY `b.work + b.calls` in `Klevel`'s `capMax` term). -/
def B_pageout2_base (b : HonestCall.Budget) (m initLen : Nat) : ℚ :=
  let b' := AspisRRPageOut.pageOutBudget b
  Klevel b.work b.calls (b'.work + 1252 * b.calls + 1111 * b.submissions) b.submissions +
    term2RootMulti b' m +
    ManySpend.Rpl.B4.B4Prime b.calls (Nr b') 120 +
    term4B3w b' +
    term5SwapMulti b' m +
    term6Eps0 b' initLen

/-- Explicit bound carrying `(kLive * b.calls) * capMax` as its OWN SEPARATE TERM. -/
def B_pageout2_explicit (b : HonestCall.Budget) (m initLen kLive : Nat) : ℚ :=
  B_pageout2_base b m initLen + ((kLive * b.calls : Nat) : ℚ) * capMax

theorem Klevel_split_kLive (work kLive calls Qt k : Nat) :
    Klevel (work + kLive * calls) calls Qt k =
      Klevel work calls Qt k + ((kLive * calls : Nat) : ℚ) * capMax := by
  unfold Klevel
  push_cast
  ring

/-- Abstract-table redirect resistance parameterized by `kLive : Nat`:
reuses ALL `AspisRRTable*` premises verbatim at `b' = pageOutBudget b` and charges ONLY
`(kLive * b.calls) * capMax` as its own SEPARATE term. -/
theorem redirect_resistance_table_pageout2_of_kLive
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    {Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PTOP.AspisPrivacyCertificate50P.PC50 → ℚ}
    {nu : PTOP.AspisPrivacyCertificate50P.CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : Pub)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := ManySpend2.AspisPublication.Publication) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput parse) D X' δ)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (kLive : Nat) (dom : Finset Bytes)
    (C : Campaign Pub (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hw : b.work + 1526 * b.calls ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hC : InClass (AspisRRPageOut.pageOutBudget b) C)
    (hCallerLive : ∀ d ∈ (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      CallerLiveBelow D
        (mapProg (ManySpend.RplPrem.toInput parse)
          (coupledOf (MultiRpl.provider rows fallback entry side initial simInitial
            cost charges serialize exposed)
            (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C d))
        (b.work + kLive * b.calls))
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges
      serialize exposed D parse pad rest (AspisRRPageOut.pageOutBudget b) C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      B_pageout2_explicit b m (initial.nonces.length + simInitial.nonces.length) kLive +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 C (X' c'))) +
      δ := by
  let b' := AspisRRPageOut.pageOutBudget b
  let P := MultiTable.protocols rows
  let prm := multiRowParams rows serialize
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let rd := multiRowDispatch rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let L := tableLawSpecInd P b'.calls rest wallet
  let lawB := MultiRpl.lawInd P dom b'.calls rest wallet
  let olawB := MultiRpl.oracleLawInd P dom rest
  let slawB := MultiRpl.coinsLawInd P b'.calls rest wallet
  let labelsB := absLabels prm RPL rd
  let callS := tableCallS prm RPL rd Env C
  let invB := tableInvOf1408 prm RPL rd b'.calls
  let extra :=
    tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b' C ∪
    MultiCampaign.commonCarrier P RP Env b'.calls rest wallet
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b'.calls rest C) C
  have hExtra : extra ⊆ dom := extra_subset_of_tableFullCarrier prm extra dom hdom
  have hcar : tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b' C ⊆ dom :=
    Finset.Subset.trans Finset.subset_union_left hExtra
  have hcommon : MultiCampaign.commonCarrier P RP Env b'.calls rest wallet
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b'.calls rest C) C ⊆ dom :=
    Finset.Subset.trans Finset.subset_union_right hExtra
  have hcover : ∀ j : Fin m,
      let Pj := (rows j).protocol
      ManySpend.Rpl.attemptAddressCarrier pivot Pj.g Pj.base Pj.words Pj.tower Pj.ext Pj.terminal
        Pj.queryPoint Pj.foldPoint ⊆ dom :=
    fun j => attemptAddressCarrier_subset_of_tableFullCarrier prm extra dom hdom j
  have hN : ManySpend.SimFresh.NonceAtom wallet :=
    ManySpend.SimFresh.nonceAtom_walletLaw mu nu side.keys
  have hBundle := table_soundness_premises_bundle (MultiTable.Seed rows) RPL L D parse pad b' dom C hC hcar
  have hver := hBundle.1
  have hOwnAligned := hBundle.2.1
  have hVerReads := hBundle.2.2.1
  have hVsrc := hBundle.2.2.2.1
  have hParser := hBundle.2.2.2.2.1
  have hGp := hBundle.2.2.2.2.2.2.2.1
  have hCalls := hBundle.2.2.2.2.2.2.2.2.1
  have hBudget := hBundle.2.2.2.2.2.2.2.2.2
  have hReadsAll := MultiRpl.inst_hReads rows fallback entry side initial simInitial cost charges
    serialize exposed dom b'.calls rest wallet Env b'.calls (1111 * b'.submissions) C hCalls hVerReads
  have hCB := inClass_cBounded b' C hC
  have hTransport := familyVisibleTransport_lawInd_unrounded_noOwn_of_superset
    rows fallback entry side initial simInitial cost charges serialize exposed Env b'.calls rest C
    distinct b' (le_refl _) 1111
    (modelEnvT_verifyReads (F := F) (MultiTable.Seed rows) D parse)
    (modelEnvT_noOwn (F := F) (MultiTable.Seed rows) D parse)
    dom hcommon
    (cbounded_realBudget RP Env () lawB b' C hCB)
    (cbounded_simBudget RP Env () lawB b' C hCB)
    (fun world d _ => by
      rw [← ManySpend.CampaignBound.prove_count]
      exact cbounded_proveCount_zero RP Env () b' C hCB world d)
  have hEarlier := table_hEarlier rows fallback entry side initial simInitial cost charges
    serialize exposed D parse rest b' extra dom C hw hs hc hC hCalls hdom
  have hFixE := rr_contract_generic_final_fixE_of_withheld_first_avg_callerLive
    RP RPL Env realSourceParser () D
    (ManySpend.RplPrem.toInput parse) (ManySpend.RplPrem.toInput parse) (fun _ => rfl)
    x0 X' δ hδ hDom
    lawB olawB slawB C
    (tableEps0Unrounded b'.calls 1111 0 0 (initial.nonces.length + simInitial.nonces.length) 0 b')
    ManySpend.RplInst.rplEpsRead ManySpend.RplInst.rplDelta0
    (ManySpend.RplHiddenW.B3w b' (1252 * b'.calls) (1111 * b'.submissions))
    (ManySpend.Rpl.B4.B4Prime b'.calls
      (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120)
    b' (b.work + kLive * b.calls) (1252 * b'.calls) (1111 * b'.submissions) b'.calls (m * 10464) m 1408
    (fun x => x.tag = 2) labelsB [] pad callS invB (0 : State) realSourceParser
    hver
    (MultiRpl.inst_hstmt rows fallback entry side initial simInitial cost charges serialize exposed parse)
    hOwnAligned
    hTransport
    ManySpend.RplInst.rplEpsRead_nonneg
    ManySpend.RplInst.rplDelta0_nonneg
    (MultiRpl.inst_simSwapCloseBelowRP rows fallback entry side initial simInitial cost charges
      serialize exposed dom b'.calls rest wallet hcover hN b'.calls (le_refl _))
    (multiTable_hRealAligned_of_base_eq rows fallback entry side initial simInitial cost charges
      serialize exposed RPL (MultiRpl.base_eq rows fallback entry side initial simInitial cost charges
        serialize exposed) Env realSourceParser () lawB C)
    hCalls
    hBudget
    hReadsAll
    hCallerLive
    (MultiRpl.inst_hLive rows fallback entry side initial simInitial cost charges serialize exposed
      dom b'.calls rest wallet Env D (ManySpend.RplPrem.toInput parse) hver b'.calls C hCalls)
    (MultiRpl.inst_hI rows dom b'.calls rest wallet)
    (MultiRpl.inst_hC rows dom b'.calls rest wallet b'.calls)
    hGp
    (MultiRpl.inst_hStmtOK rows fallback entry side initial simInitial cost charges serialize exposed
      dom b'.calls rest wallet hrowsTag)
    hVsrc
    hParser
    (MultiRpl.inst_hGram rows fallback entry side initial simInitial cost charges serialize exposed
      parse b'.calls)
    (MultiRpl.inst_hNoFail rows fallback entry side initial simInitial cost charges serialize exposed
      (fun x => x.tag = 2) b'.calls)
    (abs_providerPatchCapBelow_mul prm RPL rd b'.calls)
    (abs_patchAnswersCoinOnly prm RPL rd b'.calls)
    (multiRpl_deliveredTranscriptPred rows fallback entry side initial simInitial cost charges
      serialize exposed parse (fun x => x.tag = 2) b'.calls [])
    (table_providerRootDataCleanS prm RPL rd Env D (ManySpend.RplPrem.toInput parse)
      hver lawB C pad b'.submissions b'.calls hCalls)
    hEarlier
    (table_providerCallInventoryDKT_1408 prm RPL rd Env lawB C b'.calls)
    (MultiRpl.inst_hWithheld rows fallback entry side initial simInitial cost charges serialize exposed
      dom b'.calls rest wallet hN hcover Env C b' (1252 * b'.calls) (1111 * b'.submissions)
      (le_refl _) hCalls hBudget hReadsAll)
  have hOwnZero := table_modelEnvT_ownWitnessAdversary_advantage_zero
    (MultiTable.Seed rows) RPL realSourceParser RPL.base.relation D parse lawB x0 C
  have hcard : Fintype.card State = 2 ^ 256 := by
    simp [State]
  have hReorg := fixE_rhs_reorg b' m (initial.nonces.length + simInitial.nonces.length) hcard
  have hEps0 : tableEps0Unrounded b'.calls 1111 0 0
        (initial.nonces.length + simInitial.nonces.length) 0 b' =
      eps0Unrounded b'.calls 1111 0 0
        (initial.nonces.length + simInitial.nonces.length) 0 b' :=
    tableEps0Unrounded_eq_eps0Unrounded b'.calls 1111 0 0
      (initial.nonces.length + simInitial.nonces.length) 0 b'
  dsimp only [ManySpend.RplInst.rplEpsRead, ManySpend.RplInst.rplDelta0, List.length_nil] at hFixE
  rw [hEps0, hOwnZero, add_zero] at hFixE
  have hKeq :
      Klevel (b.work + kLive * b.calls) b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b'.submissions =
      Klevel b'.work b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b'.submissions -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((kLive * b.calls : Nat) : ℚ) * capMax := by
    change Klevel (b.work + kLive * b.calls) b.calls (b'.work + 1252 * b.calls + 1111 * b.submissions) b.submissions =
      Klevel (b.work + 1526 * b.calls) b.calls (b'.work + 1252 * b.calls + 1111 * b.submissions) b.submissions -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((kLive * b.calls : Nat) : ℚ) * capMax
    rw [Klevel_split_kLive b.work kLive b.calls, Klevel_split_kLive b.work 1526 b.calls]
    ring
  have hBaseEq :
      B_pageout2_base b m (initial.nonces.length + simInitial.nonces.length) =
      B_explicit_multi_nr b' m (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax := by
    unfold B_pageout2_base B_explicit_multi_nr
    change Klevel b.work b.calls (b'.work + 1252 * b.calls + 1111 * b.submissions) b.submissions +
        term2RootMulti b' m + ManySpend.Rpl.B4.B4Prime b.calls (Nr b') 120 +
        term4B3w b' + term5SwapMulti b' m + term6Eps0 b' (initial.nonces.length + simInitial.nonces.length) =
      term1Klevel b' + term2RootMulti b' m + ManySpend.Rpl.B4.B4Prime b'.calls (Nr b') 120 +
        term4B3w b' + term5SwapMulti b' m + term6Eps0 b' (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax
    have hK0 : Klevel b.work b.calls (b'.work + 1252 * b.calls + 1111 * b.submissions) b.submissions =
        term1Klevel b' - ((1526 * b.calls : Nat) : ℚ) * capMax := by
      change Klevel b.work b.calls (b'.work + 1252 * b.calls + 1111 * b.submissions) b.submissions =
        Klevel (b.work + 1526 * b.calls) b.calls (b'.work + 1252 * b.calls + 1111 * b.submissions) b.submissions -
          ((1526 * b.calls : Nat) : ℚ) * capMax
      rw [Klevel_split_kLive b.work 1526 b.calls]
      ring
    have h4 : ManySpend.Rpl.B4.B4Prime b.calls (Nr b') 120 = ManySpend.Rpl.B4.B4Prime b'.calls (Nr b') 120 := rfl
    rw [hK0, h4]
    ring
  have hFixE' :
      lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      B_explicit_multi_nr b' m (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((kLive * b.calls : Nat) : ℚ) * capMax +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 C (X' c'))) + δ := by
    rw [hKeq] at hFixE
    linarith [hFixE, hReorg]
  unfold B_pageout2_explicit
  rw [hBaseEq]
  exact hFixE'

end AspisRRPageOut2Sim

#check @AspisRRPageOut2Sim.hK_level_callerLive
#check @AspisRRPageOut2Sim.rr_contract_generic_final_fixE_of_withheld_first_avg_callerLive
#check @AspisRRPageOut2Sim.redirect_resistance_table_pageout2_of_kLive
#print axioms AspisRRPageOut2Sim.hK_level_callerLive
#print axioms AspisRRPageOut2Sim.redirect_resistance_table_pageout2_of_kLive
