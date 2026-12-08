import AspisRRPageOut3RecordsOK
import AspisRRPageOut3Addrs

/-!
# AspisRRPageOut3Sim7 — `kLive = 7` Simulator Bridge with Explicit `ProgrammingFailure` Term

Reduces `CallerFreshLiveBelow` from `b.work + 42 * b.calls` to `b.work + 7 * b.calls`
under `¬ ProgrammingFailure`, charging `ProgrammingFailure` as its OWN explicit separate term
`((35 * b.calls : Nat) : ℚ) * capMax * lawB.mass (fun d => ProgrammingFailure (simJournal RPL Env () C d))`
(never dropped or absorbed):
1. `retagOverZ Z S P`: retags dead, already-seen, and excess (`> Z`) `.caller` reads to `.sim`,
   preserving `advOf`, `CFail`, `subCount`, `ownReads`, and `addrs (campOrigins ...)`, while
   enforcing `segCount .caller ≤ Z` unconditionally and charging at most `(E : ℚ) * capMax`
   to `ownCost` on runs where `callerFreshLive > Z` (bounded by `Z + E` everywhere).
2. `ksbridge_level_callerFreshLive_with_pf`, `vpfC_avg_le_with_pf`, and
   `redirect_resistance_table_wallet_7_of_pf`: abstract-table redirect resistance at `kLive = 7`
   with the explicit separate `ProgrammingFailure` term.
3. `walletPostProg7_freshNonDead_le_42` & `callerFreshLive_pageOutMaskWrap2_7_of_no_pf`:
   wires `AspisRRPageOut3RecordsOK.compactPrepRecordsOK_of_callDraw`,
   `AspisRRPageOut3PrepParse.viewMatchesPub_of_preparePackedParse`, and
   `AspisRRPageOut3PrepProg.walletPostProg7_freshNonDead_le_7` so that whenever
   `¬ ProgrammingFailure (simJournal RPL Env () C { d with oracle := H })`,
   every simulated call's `transcriptLogX` is installed in `s.patches`, dropping the 35
   `prepare_packed` reads (`42 → 7`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut3Sim7

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std ProverAspis
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll5 AspisRR.BlitzAll6 AspisRR.BlitzAll7 AspisRR.FixE
open AspisRR.BlitzEvent AspisRR.BlitzB3fix
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open AspisRR.BlitzBoundary (mapProg mapEntry extPub run_map fail_map seg_map sub_map ownCost_map simLive_map)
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
open AspisV8R19.MemoizedProgramLaw (eval lazyMean)
open AspisV8R19.OracleResampling (mean)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisV8PairedCommitment (Table)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealNativeDead (DeadAddr)
open AspisRR.RoundKSW4 (NodeDec)
open AspisRR.RoundKSC2 (OriginProgram OriginAdv eraseAdv eraseOrigin recordOrigin campOrigins Segments)
open AspisRRPageOut3Addrs (addrs_campOrigins_eq_camp)
open AspisRR.RoundKSC3 (segmentRouteDec routeMassDec)
open AspisRR.RealKSBridge2 (Ksplit SimLiveBelow simLive hK_split)
open AspisRR.RealCaseR (Req ValidReq kernelC)
open AspisR1.BinCombinedMerkleCollision (kappa)
open AspisPerStep.RowStarts (capMax capMax_nonneg)
open AspisCharge40 (charge40)
open AspisRowStarts40 (verifierCharge40 charge40_le_capMax)
open AspisRR.FixB AspisRR.FixB.Swap AspisRR.FixC.Swap AspisRR.FixD
open AspisR1
open AspisWX (Dominates candidatesFirst witnessAdversaryFirst winAnyFirst_reduction)
open AspisRRAvgDom (AvgDominates)
open AspisRRPageOut2Parse (deliveredPatchGrammarOK_congr_stmt deliveredTranscriptPred_congr_stmt)
open AspisRRPageOut2Sim (B_pageout2_base B_pageout2_explicit Klevel_split_kLive)
open AspisRRPageOut2FreshSim (callerFreshLive CallerFreshLiveBelow retagSeenLog retagSeenCProg
  retagSeenCProg_run ownCost_retagSeenLog)
open AspisRRPageOut2Call (pageOutMaskWrap2 campInlineProgFuel ctxInlineProgFuel)
open AspisRRPageOut3Call (freshNonDeadPairs pairsAddrSet walletPostProg walletPackProg walletVerifyProg
  evalProgram_walletPackProg walletVerifyProg_reads_prefix_append_dead)
open AspisRRPageOut3PrepProg (walletPostProg7 prepareViewProgTracked evalProgram_prepareViewProgTracked
  freshNonDeadPairs_prepareViewProgTracked_le_35 walletPostProg7_freshNonDead_le_7
  AgreesWithTranscriptLog ViewMatchesPub)
open AspisRRPageOut3PrepParse (CompactPrepRecordsOK viewMatchesPub_of_preparePackedParse)
open AspisRRPageOut3RecordsOK (compactPrepRecordsOK_of_callDraw bytesToSlice_map_sourceByte
  findPatch_install_of_some install_append_fst)
open AspisRRPageOut3FreshSim (patchAddrSet findPatch_isSome_iff_mem_patchAddrSet
  umFreshLive umFreshLive_mono umFreshLive_append callerFreshLive_cjour_emitC
  callerFreshLive_map_mapEntry callerFreshLive_mono callerFreshLive_append
  progReadPairsFuel freshNonDeadPairs_fuel_le hitOwner_runFrom_none
  marked_hitList_append hitOwner_hitList_append)
open AspisRR.RustGame AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRPageOut
open AspisRefine.Stage2 (EntryContext)
open PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Asm PTOP.R2L.Fix32Core PTOP.R2L.WrapDCore
open PTOP.ComposeReplayX PTOP.ComposeChallenge40P
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiRplTr
open ManySpend.MultiRpl.RowPred ManySpend.RplCarrier ManySpend.RplBound ManySpend.MultiRplBound
open ManySpend.RrFinalM ManySpend.RrFinalM2
open AspisRR.Table AspisRR.TableB4 AspisRR.TableRoot AspisRR.TableEnv AspisRR.TableGlue AspisRREnv

local notation "Pub" => AspisRR.Public
local notation "dsep" => decision separatedNode
private abbrev RplWire := ManySpend2.AspisPublication.Publication

attribute [local irreducible] Finset.univ

/-! ## 1. `retagOverZ`: Retagging Dead, Seen, and Excess (`> Z`) `.caller` Reads to `.sim` -/

def retagOverZLog {Publication : Type} :
    Nat → Finset Bytes → List (CEntry Publication Bytes State) → List (CEntry Publication Bytes State)
  | _, _, [] => []
  | 0, S, .read .caller q a :: xs => .read .sim q a :: retagOverZLog 0 (insert q S) xs
  | Z' + 1, S, .read .caller q a :: xs =>
    if ¬ DeadAddr NodeDec q ∧ q ∉ S then
      .read .caller q a :: retagOverZLog Z' (insert q S) xs
    else
      .read .sim q a :: retagOverZLog (Z' + 1) (insert q S) xs
  | Z, S, .read .sim q a :: xs => .read .sim q a :: retagOverZLog Z (insert q S) xs
  | Z, S, .read .verifier q a :: xs => .read .verifier q a :: retagOverZLog Z S xs
  | Z, S, .read .iv q a :: xs => .read .iv q a :: retagOverZLog Z (insert q S) xs
  | Z, S, .submitted p v :: xs => .submitted p v :: retagOverZLog Z S xs

def retagOverZ {Publication : Type} :
    Nat → Finset Bytes → CProg Publication Bytes State → CProg Publication Bytes State
  | _, _, .stop => .stop
  | 0, S, .ask .caller q next => .ask .sim q (fun a => retagOverZ 0 (insert q S) (next a))
  | Z' + 1, S, .ask .caller q next =>
    if ¬ DeadAddr NodeDec q ∧ q ∉ S then
      .ask .caller q (fun a => retagOverZ Z' (insert q S) (next a))
    else
      .ask .sim q (fun a => retagOverZ (Z' + 1) (insert q S) (next a))
  | Z, S, .ask .sim q next => .ask .sim q (fun a => retagOverZ Z (insert q S) (next a))
  | Z, S, .ask .iv q next => .ask .iv q (fun a => retagOverZ Z (insert q S) (next a))
  | Z, S, .submit p next => .submit p (fun v => retagOverZ Z S (next v))

private theorem retagOverZLog_append_ver {Publication : Type} (Z : Nat) (S : Finset Bytes)
    (L : List (Bytes × State)) (R : List (CEntry Publication Bytes State)) :
    retagOverZLog Z S (L.map (fun e => CEntry.read .verifier e.1 e.2) ++ R) =
    L.map (fun e => CEntry.read .verifier e.1 e.2) ++ retagOverZLog Z S R := by
  induction L with
  | nil => rfl
  | cons e xs ih => simp only [List.map_cons, List.cons_append, retagOverZLog, ih]

theorem retagOverZ_run {Publication : Type} (v : Publication → Program Bytes State Bool)
    (H : Bytes → State) (Z : Nat) (S : Finset Bytes) (P : CProg Publication Bytes State) :
    (retagOverZ Z S P).run v H = retagOverZLog Z S (P.run v H) := by
  induction P generalizing Z S with
  | stop => rfl
  | ask g q next ih =>
    cases g with
    | sim => simp only [retagOverZ, CProg.run, retagOverZLog, CASeg.toSeg, ih]
    | iv => simp only [retagOverZ, CProg.run, retagOverZLog, CASeg.toSeg, ih]
    | caller =>
      cases Z with
      | zero => simp only [retagOverZ, CProg.run, retagOverZLog, CASeg.toSeg, ih]
      | succ Z' =>
        by_cases hc : ¬ DeadAddr NodeDec q ∧ q ∉ S
        · simp only [retagOverZ, CProg.run, retagOverZLog, CASeg.toSeg]
          rw [if_pos hc, if_pos hc]; simp only [CProg.run, CASeg.toSeg, ih]
        · simp only [retagOverZ, CProg.run, retagOverZLog, CASeg.toSeg]
          rw [if_neg hc, if_neg hc]; simp only [CProg.run, CASeg.toSeg, ih]
  | submit p next ih =>
    simp only [retagOverZ, CProg.run]
    rw [retagOverZLog_append_ver]
    simp only [retagOverZLog, ih]

theorem ctable_retagOverZLog {Publication : Type} (Z : Nat) (S : Finset Bytes)
    (L : List (CEntry Publication Bytes State)) :
    ctable (retagOverZLog Z S L) = ctable L := by
  induction L generalizing Z S with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | submitted p v => exact ih Z S
    | read g q a =>
      cases g with
      | sim => exact congrArg (List.cons (q, a)) (ih Z (insert q S))
      | verifier => exact congrArg (List.cons (q, a)) (ih Z S)
      | iv => exact congrArg (List.cons (q, a)) (ih Z (insert q S))
      | caller =>
        cases Z with
        | zero => exact congrArg (List.cons (q, a)) (ih 0 (insert q S))
        | succ Z' =>
          by_cases hc : ¬ DeadAddr NodeDec q ∧ q ∉ S
          · simp only [retagOverZLog]; rw [if_pos hc]; exact congrArg (List.cons (q, a)) (ih Z' (insert q S))
          · simp only [retagOverZLog]; rw [if_neg hc]; exact congrArg (List.cons (q, a)) (ih (Z' + 1) (insert q S))

theorem take_retagOverZLog {Publication : Type} (Z : Nat) (S : Finset Bytes) (n : Nat)
    (L : List (CEntry Publication Bytes State)) :
    (retagOverZLog Z S L).take n = retagOverZLog Z S (L.take n) := by
  induction L generalizing Z S n with
  | nil => simp [retagOverZLog]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k =>
      cases x with
      | submitted p v => simp only [List.take_succ_cons, retagOverZLog, ih]
      | read g q a =>
        cases g with
        | sim => simp only [List.take_succ_cons, retagOverZLog, ih]
        | verifier => simp only [List.take_succ_cons, retagOverZLog, ih]
        | iv => simp only [List.take_succ_cons, retagOverZLog, ih]
        | caller =>
          cases Z with
          | zero => simp only [List.take_succ_cons, retagOverZLog, ih]
          | succ Z' =>
            by_cases hc : ¬ DeadAddr NodeDec q ∧ q ∉ S
            · simp only [List.take_succ_cons, retagOverZLog]; rw [if_pos hc, if_pos hc]; simp only [List.take_succ_cons, ih]
            · simp only [List.take_succ_cons, retagOverZLog]; rw [if_neg hc, if_neg hc]; simp only [List.take_succ_cons, ih]

theorem getElem?_retagOverZLog_submitted {Publication : Type} (Z : Nat) (S : Finset Bytes)
    (pos : Nat) (pub : Publication) (v : Bool) (L : List (CEntry Publication Bytes State)) :
    ((retagOverZLog Z S L)[pos]? = some (.submitted pub v)) ↔ (L[pos]? = some (.submitted pub v)) := by
  induction L generalizing Z S pos with
  | nil => simp [retagOverZLog]
  | cons x xs ih =>
    cases pos with
    | zero =>
      cases x with
      | submitted p b => simp [retagOverZLog]
      | read g q a =>
        cases g with
        | caller =>
          cases Z with
          | zero => simp [retagOverZLog]
          | succ Z' => by_cases hc : ¬ DeadAddr NodeDec q ∧ q ∉ S <;> simp [retagOverZLog, hc]
        | sim => simp [retagOverZLog]
        | verifier => simp [retagOverZLog]
        | iv => simp [retagOverZLog]
    | succ k =>
      cases x with
      | submitted p b => simp only [retagOverZLog, List.getElem?_cons_succ, ih]
      | read g q a =>
        cases g with
        | caller =>
          cases Z with
          | zero => simp only [retagOverZLog, List.getElem?_cons_succ, ih]
          | succ Z' =>
            by_cases hc : ¬ DeadAddr NodeDec q ∧ q ∉ S
            · simp only [retagOverZLog]; rw [if_pos hc]; exact ih Z' (insert q S) k
            · simp only [retagOverZLog]; rw [if_neg hc]; exact ih (Z' + 1) (insert q S) k
        | sim => simp only [retagOverZLog, List.getElem?_cons_succ, ih]
        | verifier => simp only [retagOverZLog, List.getElem?_cons_succ, ih]
        | iv => simp only [retagOverZLog, List.getElem?_cons_succ, ih]

theorem CFail_retagOverZLog {Publication Statement Witness : Type}
    (stmt : Publication → Statement) (Rel : Statement → Witness → Prop)
    (ext : Extractor (Witness := Witness) (Publication := Publication) (Q := Bytes) (A := State))
    (Z : Nat) (S : Finset Bytes) (L : List (CEntry Publication Bytes State)) :
    CFail stmt Rel ext (retagOverZLog Z S L) ↔ CFail stmt Rel ext L := by
  unfold CFail
  constructor
  · rintro ⟨pos, pub, hget, hfail⟩
    rw [getElem?_retagOverZLog_submitted] at hget
    refine ⟨pos, pub, hget, fun ⟨w, hw1, hw2⟩ => hfail ⟨w, ?_, hw2⟩⟩
    rw [take_retagOverZLog, ctable_retagOverZLog]; exact hw1
  · rintro ⟨pos, pub, hget, hfail⟩
    refine ⟨pos, pub, (getElem?_retagOverZLog_submitted Z S pos pub true L).mpr hget,
      fun ⟨w, hw1, hw2⟩ => hfail ⟨w, ?_, hw2⟩⟩
    rw [take_retagOverZLog, ctable_retagOverZLog] at hw1; exact hw1

theorem subCount_retagOverZLog {Publication : Type} (Z : Nat) (S : Finset Bytes)
    (L : List (CEntry Publication Bytes State)) :
    subCount (retagOverZLog Z S L) = subCount L := by
  induction L generalizing Z S with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | submitted p v => simp only [retagOverZLog, subCount, ih]
    | read g q a =>
      cases g with
      | caller =>
        cases Z with
        | zero => simp only [retagOverZLog, subCount, ih]
        | succ Z' =>
          by_cases hc : ¬ DeadAddr NodeDec q ∧ q ∉ S
          · simp only [retagOverZLog]; rw [if_pos hc]; simp only [subCount, ih]
          · simp only [retagOverZLog]; rw [if_neg hc]; simp only [subCount, ih]
      | sim => simp only [retagOverZLog, subCount, ih]
      | verifier => simp only [retagOverZLog, subCount, ih]
      | iv => simp only [retagOverZLog, subCount, ih]

theorem ownReads_retagOverZLog (Z : Nat) (S : Finset Bytes)
    (L : List (CEntry Input Bytes State)) :
    ownReads (retagOverZLog Z S L) = ownReads L := by
  induction L generalizing Z S with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | submitted p v =>
      simp only [retagOverZLog, ownReads, segCount]; exact ih Z S
    | read g q a =>
      cases g with
      | caller =>
        cases Z with
        | zero =>
          simp only [retagOverZLog, ownReads, segCount, reduceCtorEq, ↓reduceIte, zero_add]
          have := ih 0 (insert q S); simp only [ownReads] at this; omega
        | succ Z' =>
          by_cases hc : ¬ DeadAddr NodeDec q ∧ q ∉ S
          · simp only [retagOverZLog]; rw [if_pos hc]
            simp only [ownReads, segCount, reduceCtorEq, ↓reduceIte, zero_add]
            have := ih Z' (insert q S); simp only [ownReads] at this; omega
          · simp only [retagOverZLog]; rw [if_neg hc]
            simp only [ownReads, segCount, reduceCtorEq, ↓reduceIte, zero_add]
            have := ih (Z' + 1) (insert q S); simp only [ownReads] at this; omega
      | sim =>
        simp only [retagOverZLog, ownReads, segCount, reduceCtorEq, ↓reduceIte, zero_add]
        have := ih Z (insert q S); simp only [ownReads] at this; omega
      | verifier =>
        simp only [retagOverZLog, ownReads, segCount, reduceCtorEq, ↓reduceIte, zero_add]
        have := ih Z S; simp only [ownReads] at this; omega
      | iv =>
        simp only [retagOverZLog, ownReads, segCount, reduceCtorEq, ↓reduceIte, zero_add]
        have := ih Z (insert q S); simp only [ownReads] at this; omega

theorem segCount_caller_retagOverZLog_le {Publication : Type} (Z : Nat) (S : Finset Bytes)
    (L : List (CEntry Publication Bytes State)) :
    segCount .caller (retagOverZLog Z S L) ≤ Z := by
  induction L generalizing Z S with
  | nil => simp [retagOverZLog, segCount]
  | cons x xs ih =>
    cases x with
    | submitted p v => simpa [retagOverZLog, segCount] using ih Z S
    | read g q a =>
      cases g with
      | caller =>
        cases Z with
        | zero => simpa [retagOverZLog, segCount] using ih 0 (insert q S)
        | succ Z' =>
          by_cases hc : ¬ DeadAddr NodeDec q ∧ q ∉ S
          · simp only [retagOverZLog]; rw [if_pos hc]
            have hstep : segCount .caller (CEntry.read .caller q a :: retagOverZLog Z' (insert q S) xs) =
                1 + segCount .caller (retagOverZLog Z' (insert q S) xs) := by simp [segCount]
            rw [hstep]
            have := ih Z' (insert q S); omega
          · simp only [retagOverZLog]; rw [if_neg hc]
            simpa [segCount] using ih (Z' + 1) (insert q S)
      | sim => simpa [retagOverZLog, segCount] using ih Z (insert q S)
      | verifier => simpa [retagOverZLog, segCount] using ih Z S
      | iv => simpa [retagOverZLog, segCount] using ih Z (insert q S)

private theorem liveSeg_retagOverZ (pad : Input) (Z : Nat) (S : Finset Bytes) (P : CProg Input Bytes State) :
    liveSeg pad (retagOverZ Z S P) = liveSeg pad P := by
  induction P generalizing Z S with
  | stop => rfl
  | ask g q next ih =>
    cases g with
    | sim =>
      simp only [retagOverZ, liveSeg]
      congr 1; funext a; exact ih a Z (insert q S)
    | iv =>
      simp only [retagOverZ, liveSeg]
      congr 1; funext a; exact ih a Z (insert q S)
    | caller =>
      cases Z with
      | zero => simp only [retagOverZ, liveSeg]; congr 1; funext a; exact ih a 0 (insert q S)
      | succ Z' =>
        by_cases hc : ¬ DeadAddr NodeDec q ∧ q ∉ S
        · simp only [retagOverZ]; rw [if_pos hc]; simp only [liveSeg]; congr 1; funext a; exact ih a Z' (insert q S)
        · simp only [retagOverZ]; rw [if_neg hc]; simp only [liveSeg]; congr 1; funext a; exact ih a (Z' + 1) (insert q S)
  | submit p next _ => rfl

private theorem replay_retagOverZ (f : Bytes → State) (Z : Nat) (S : Finset Bytes)
    (P : CProg Input Bytes State) (hs : List Bool) :
    ∃ Z' S', replay f (retagOverZ Z S P) hs = retagOverZ Z' S' (replay f P hs) := by
  induction P generalizing Z S hs with
  | stop => exact ⟨Z, S, by cases hs <;> rfl⟩
  | ask g q next ih =>
    cases hs with
    | nil => exact ⟨Z, S, by simp [replay]⟩
    | cons v vs =>
      cases g with
      | sim => exact ih (f q) Z (insert q S) (v :: vs)
      | iv => exact ih (f q) Z (insert q S) (v :: vs)
      | caller =>
        cases Z with
        | zero => exact ih (f q) 0 (insert q S) (v :: vs)
        | succ Z' =>
          by_cases hc : ¬ DeadAddr NodeDec q ∧ q ∉ S
          · simp only [retagOverZ]; rw [if_pos hc]; exact ih (f q) Z' (insert q S) (v :: vs)
          · simp only [retagOverZ]; rw [if_neg hc]; exact ih (f q) (Z' + 1) (insert q S) (v :: vs)
  | submit p next ih =>
    cases hs with
    | nil => exact ⟨Z, S, rfl⟩
    | cons b bs => exact ih b Z S bs

theorem advOf_retagOverZ (pad : Input) (Z : Nat) (S : Finset Bytes) (P : CProg Input Bytes State) :
    advOf pad (retagOverZ Z S P) = advOf pad P := by
  funext L h
  unfold advOf
  obtain ⟨Z', S', hrep⟩ := replay_retagOverZ _ Z S P (h.map Prod.snd)
  rw [hrep, liveSeg_retagOverZ]

theorem ownCost_retagOverZLog_le_extra (T : Table Bytes State) (Z : Nat) (S : Finset Bytes)
    (hS : ∀ q ∈ S, T q ≠ none) (L : List (CEntry Input Bytes State)) :
    ownCost T (retagOverZLog Z S L) ≤
      ownCost T L + ((callerFreshLive S L - Z : Nat) : ℚ) * capMax := by
  induction L generalizing T Z S with
  | nil => simp [retagOverZLog, ownCost, callerFreshLive]
  | cons x xs ih =>
    cases x with
    | submitted p v =>
      simp only [retagOverZLog, ownCost, callerFreshLive]
      exact ih T Z S hS
    | read g q a =>
      have hS_ins : ∀ y ∈ insert q S, AspisV8PairedCommitment.put T q a y ≠ none := by
        intro y hy
        by_cases hyq : y = q
        · subst hyq; simp [AspisV8PairedCommitment.put]
        · exact by simp [AspisV8PairedCommitment.put, hyq, hS y ((Finset.mem_insert.mp hy).resolve_left hyq)]
      have hS_same : ∀ y ∈ S, AspisV8PairedCommitment.put T q a y ≠ none :=
        fun y hy => hS_ins y (Finset.mem_insert_of_mem hy)
      cases g with
      | sim =>
        simp only [retagOverZLog, ownCost, callerFreshLive, reduceCtorEq, false_and, ↓reduceIte, Nat.zero_add]
        have h1 := ih (AspisV8PairedCommitment.put T q a) Z (insert q S) hS_ins
        linarith
      | verifier =>
        simp only [retagOverZLog, ownCost, callerFreshLive, reduceCtorEq, false_and, ↓reduceIte, Nat.zero_add]
        have h1 := ih (AspisV8PairedCommitment.put T q a) Z S hS_same
        linarith
      | iv =>
        simp only [retagOverZLog, ownCost, callerFreshLive, reduceCtorEq, false_and, ↓reduceIte, Nat.zero_add]
        have h1 := ih (AspisV8PairedCommitment.put T q a) Z (insert q S) hS_ins
        linarith
      | caller =>
        cases Z with
        | zero =>
          by_cases hc : ¬ DeadAddr NodeDec q ∧ q ∉ S
          · simp only [retagOverZLog, callerFreshLive, true_and]
            rw [if_pos hc]
            simp only [ownCost, Nat.sub_zero, reduceCtorEq, false_or, false_and, true_or, true_and, zero_add]
            have h1 := ih (AspisV8PairedCommitment.put T q a) 0 (insert q S) hS_ins
            simp only [Nat.sub_zero] at h1
            have hc40 : (if T q = none ∧ NodeDec q T ≠ none then charge40 q T else 0) ≤ capMax := by
              split_ifs
              · exact charge40_le_capMax q T
              · exact capMax_nonneg
            push_cast
            linarith
          · have hdead_or : DeadAddr NodeDec q ∨ q ∈ S := by tauto
            have hzero : (if T q = none ∧ NodeDec q T ≠ none then charge40 q T else 0) = 0 := by
              rcases hdead_or with hd | hq
              · simp [hd T]
              · simp [hS q hq]
            simp only [retagOverZLog, callerFreshLive, true_and]
            rw [if_neg hc]
            simp only [ownCost, Nat.zero_add, reduceCtorEq, false_or, false_and, true_or, true_and,
              ↓reduceIte, hzero, zero_add]
            exact ih (AspisV8PairedCommitment.put T q a) 0 (insert q S) hS_ins
        | succ Z' =>
          by_cases hc : ¬ DeadAddr NodeDec q ∧ q ∉ S
          · simp only [retagOverZLog, callerFreshLive, true_and]
            rw [if_pos hc, if_pos hc]
            simp only [ownCost, reduceCtorEq, false_or, false_and, ↓reduceIte, zero_add]
            have h1 := ih (AspisV8PairedCommitment.put T q a) Z' (insert q S) hS_ins
            have hsub : (1 + callerFreshLive (insert q S) xs) - (Z' + 1) =
                callerFreshLive (insert q S) xs - Z' := by omega
            rw [hsub]
            exact h1
          · have hdead_or : DeadAddr NodeDec q ∨ q ∈ S := by tauto
            have hzero : (if T q = none ∧ NodeDec q T ≠ none then charge40 q T else 0) = 0 := by
              rcases hdead_or with hd | hq
              · simp [hd T]
              · simp [hS q hq]
            simp only [retagOverZLog, callerFreshLive, true_and]
            rw [if_neg hc, if_neg hc]
            simp only [ownCost, Nat.zero_add, reduceCtorEq, false_or, false_and, true_or, true_and,
              ↓reduceIte, hzero, zero_add]
            exact ih (AspisV8PairedCommitment.put T q a) (Z' + 1) (insert q S) hS_ins

/-! ## 2. `addrs_campOrigins_eq_camp` & Level/Table Bridges with Explicit `ProgrammingFailure` -/

private theorem bind_bind_lprog {O1 O2 O3 : Type} (p : LProgram Bytes State O1)
    (f : O1 → LProgram Bytes State O2) (g : O2 → LProgram Bytes State O3) :
    AspisV8R19.OracleProgramOps.bind (AspisV8R19.OracleProgramOps.bind p f) g =
      AspisV8R19.OracleProgramOps.bind p (fun x => AspisV8R19.OracleProgramOps.bind (f x) g) := by
  induction p with
  | done x => rfl
  | ask q next ih =>
    change AspisV8R19.MemoizedProgramLaw.Program.ask q
        (fun a => AspisV8R19.OracleProgramOps.bind (AspisV8R19.OracleProgramOps.bind (next a) f) g) =
      AspisV8R19.MemoizedProgramLaw.Program.ask q
        (fun a => AspisV8R19.OracleProgramOps.bind (next a) (fun x => AspisV8R19.OracleProgramOps.bind (f x) g))
    congr 1; funext a; exact ih a

private theorem eval_eq_of_eq_on_addrs_local {O : Type} (p : LProgram Bytes State O)
    (H₁ H₂ : Bytes → State) (heq : ∀ q ∈ addrs p, H₁ q = H₂ q) :
    eval H₁ p = eval H₂ p := by
  induction p with
  | done o => rfl
  | ask q next ih =>
    have hq : H₁ q = H₂ q := heq q (by rw [AspisRR.RealKSBridge.addrs_ask, Finset.mem_insert]; exact Or.inl rfl)
    have hnext : eval H₁ (next (H₂ q)) = eval H₂ (next (H₂ q)) :=
      ih (H₂ q) (fun r hr => heq r (by
        rw [AspisRR.RealKSBridge.addrs_ask, Finset.mem_insert, Finset.mem_biUnion]
        exact Or.inr ⟨H₂ q, Finset.mem_univ _, hr⟩))
    simp only [eval, hq, hnext]

private theorem lazyMean_le_of_uniformTableOracleLaw
    (dom : Finset Bytes) (outside : Bytes → State) {O : Type}
    (p : LProgram Bytes State O) (hsub : addrs p ⊆ dom)
    (f : LView Bytes State O → ℚ) (B1 B2 : ℚ) (hB2 : 0 ≤ B2)
    (Bad : (Bytes → State) → Prop)
    (hgood : ∀ H, ¬ Bad H → f (eval H p) ≤ B1)
    (hall : ∀ H, f (eval H p) ≤ B1 + B2) :
    lazyMean p (fun _ => none) f ≤ B1 + B2 * (uniformTableOracleLaw dom outside).mass Bad := by
  rw [← carrier_law dom p (fun _ => none) f hsub]
  rw [uniformTableOracleLaw_mass_eq_mean]
  have hpt : ∀ table : ↥dom → State,
      f (eval (AspisV8R19.MemoizedProgramLaw.complete (fun _ => none) (AspisRR.RealKSBridge.extC dom table)) p) ≤
        B1 + B2 * AspisV8R19.CausalFirstHitUnionBound.indicator
          (Bad (fun q => if h : q ∈ dom then table ⟨q, h⟩ else outside q)) := by
    intro table
    let H := fun q => if h : q ∈ dom then table ⟨q, h⟩ else outside q
    have hev : eval (AspisV8R19.MemoizedProgramLaw.complete (fun _ => none) (AspisRR.RealKSBridge.extC dom table)) p =
        eval H p := by
      apply eval_eq_of_eq_on_addrs_local
      intro q hq
      have hd : q ∈ dom := hsub hq
      simp [AspisV8R19.MemoizedProgramLaw.complete, AspisRR.RealKSBridge.extC, H, hd]
    rw [hev]
    by_cases hb : Bad H
    · have hi : AspisV8R19.CausalFirstHitUnionBound.indicator (Bad H) = 1 := by
        unfold AspisV8R19.CausalFirstHitUnionBound.indicator; rw [if_pos hb]
      rw [hi, mul_one]
      exact hall H
    · have hi : AspisV8R19.CausalFirstHitUnionBound.indicator (Bad H) = 0 := by
        unfold AspisV8R19.CausalFirstHitUnionBound.indicator; rw [if_neg hb]
      rw [hi, mul_zero, add_zero]
      exact hgood H hb
  have h1 := AspisRR.RealKSBridge.mean_mono2 hpt
  rw [AspisRR.RealKSBridge.mean_add2, AspisV8R19.OracleResampling.mean_const,
    AspisRR.RealKSBridge.mean_const_mul] at h1
  exact h1

theorem ksbridge_level_callerFreshLive_with_pf
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (dom : Finset Bytes) (outside : Bytes → State)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) (d : Draw Secrets Bytes State Seed)
    (pad : Input) (Qh Z E_extra S N I k : Nat) (toIn : Publication → Input)
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hsub_dom : addrs (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] []) ⊆ dom)
    (hb : ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k)
    (hCallerFreshAll : CallerFreshLiveBelow D (mapProg toIn (coupledOf RP E ctx C d)) (Z + E_extra))
    (hCallerFreshNoPF : ∀ H : Bytes → State,
      ¬ ProgrammingFailure (simJournal RP E ctx C { d with oracle := H }) →
      callerFreshLive ∅ ((mapProg toIn (coupledOf RP E ctx C d)).run (verifyI D) H) ≤ Z)
    (hLive : SimLiveBelow D (mapProg toIn (coupledOf RP E ctx C d)) N) :
    let olaw := uniformTableOracleLaw dom outside
    mean (fun c : Coins => olaw.mass (fun H =>
      CFail Input.statement RelS (extF D c) ((mapProg toIn (coupledOf RP E ctx C d)).run (verifyI D) H))) ≤
      Klevel Z N (Qh + S + I) k +
      (E_extra : ℚ) * capMax * olaw.mass (fun H => ProgrammingFailure (simJournal RP E ctx C { d with oracle := H })) := by
  intro olaw
  let P := mapProg toIn (coupledOf RP E ctx C d)
  let P' := retagOverZ Z ∅ P
  have hadv : advOf pad P' = advOf pad P := advOf_retagOverZ pad Z ∅ P
  have hG' : RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad P') k [] []) := by
    rw [hadv]; exact uniformTableOracleLaw_realizesLazyFor dom outside _ hsub_dom
  have hcf : ∀ c H,
      CFail Input.statement RelS (extF D c) (P.run (verifyI D) H) ↔
      CFail Input.statement RelS (extF D c) (P'.run (verifyI D) H) := fun c H => by
    rw [retagOverZ_run]; exact (CFail_retagOverZLog Input.statement RelS (extF D c) Z ∅ _).symm
  have hmean_eq :
      mean (fun c : Coins => olaw.mass (fun H =>
        CFail Input.statement RelS (extF D c) (P.run (verifyI D) H))) =
      mean (fun c : Coins => olaw.mass (fun H =>
        CFail Input.statement RelS (extF D c) (P'.run (verifyI D) H))) := by
    congr 1; funext c; congr 1; funext H; exact propext (hcf c H)
  rw [hmean_eq]
  have hsub' : ∀ H, subCount (P'.run (verifyI D) H) ≤ k := by
    intro H
    rw [retagOverZ_run, subCount_retagOverZLog]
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
      rw [retagOverZ_run, ownReads_retagOverZLog] at hr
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
      rw [retagOverZ_run] at ha
      exact ha.trans (segCount_caller_retagOverZLog_le Z ∅ _))
  have haddrs : addrs (campOrigins D (advO pad P') k [] []) ⊆ dom := by
    rw [addrs_campOrigins_eq_camp, eraseAdv_advO, hadv]
    exact hsub_dom
  have hvc : (0 : ℚ) ≤ verifierCharge40 := le_trans (by positivity) AspisNumeric.verifierCharge40_ge
  have hcost_base : ∀ H : Bytes → State,
      ownCost (fun _ => none) (P.run (verifyI D) H) ≤ (N : ℚ) * capMax + (k : ℚ) * verifierCharge40 := by
    intro H
    have hr2 := AspisRR.BlitzBoundary.coupled_cost RP E ctx D C { d with oracle := H } toIn hver (fun _ => none)
    rw [coupledOf_oracle] at hr2
    have hcap := mul_le_mul_of_nonneg_right
      (show (simLive (P.run (verifyI D) H) : ℚ) ≤ N from by exact_mod_cast hLive H) capMax_nonneg
    have hpass := mul_le_mul_of_nonneg_right
      (show (subEvents (entries (simJournal RP E ctx C { d with oracle := H })) : ℚ) ≤ k from by
        exact_mod_cast (hb H).2.2.2) hvc
    exact hr2.trans (add_le_add hcap hpass)
  have hroute : routeMassDec NodeDec D (advO pad P') k ≤
      (N : ℚ) * capMax + (k : ℚ) * verifierCharge40 +
      (E_extra : ℚ) * capMax * olaw.mass (fun H => ProgrammingFailure (simJournal RP E ctx C { d with oracle := H })) := by
    unfold routeMassDec
    apply lazyMean_le_of_uniformTableOracleLaw dom outside (campOrigins D (advO pad P') k [] []) haddrs
      (fun v => segmentRouteDec NodeDec (fun _ => none) v.2.2)
      ((N : ℚ) * capMax + (k : ℚ) * verifierCharge40)
      ((E_extra : ℚ) * capMax)
      (mul_nonneg (Nat.cast_nonneg _) capMax_nonneg)
      (fun H => ProgrammingFailure (simJournal RP E ctx C { d with oracle := H }))
    · intro H hnopf
      have hr1 := campaign_route_le_cost D pad P' H k
      rw [retagOverZ_run] at hr1
      have hoc := ownCost_retagOverZLog_le_extra (fun _ => none) Z ∅ (by simp) (P.run (verifyI D) H)
      have hsub0 : callerFreshLive ∅ (P.run (verifyI D) H) - Z = 0 := Nat.sub_eq_zero_of_le (hCallerFreshNoPF H hnopf)
      rw [hsub0, Nat.cast_zero, zero_mul, add_zero] at hoc
      exact hr1.trans (hoc.trans (hcost_base H))
    · intro H
      have hr1 := campaign_route_le_cost D pad P' H k
      rw [retagOverZ_run] at hr1
      have hoc := ownCost_retagOverZLog_le_extra (fun _ => none) Z ∅ (by simp) (P.run (verifyI D) H)
      have hsubE : ((callerFreshLive ∅ (P.run (verifyI D) H) - Z : Nat) : ℚ) ≤ E_extra := by
        exact_mod_cast Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact hCallerFreshAll H)
      have hmul := mul_le_mul_of_nonneg_right hsubE capMax_nonneg
      linarith [hcost_base H]
  have hfinal := h1.trans h2
  unfold Klevel
  linarith [hroute]

private theorem vpfC_avg_le_with_pf
    {Coins' : Type} [Fintype Coins']
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (Rel : Pub → AspisR1.SpendRelation.Wspend → Prop)
    (extract : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := Publication) (Q := Bytes) (A := State))
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (hI : OracleResample law olaw)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) (K1 cPF : ℚ) (hcPF : 0 ≤ cPF)
    (hK : ∀ d ∈ law.weights.map Prod.fst, cmean (fun c => olaw.mass (fun H =>
      CFail RP.base.publicationStatement Rel (extract c) ((coupledOf RP E ctx C d).run E.verify H))) ≤
      K1 + cPF * olaw.mass (fun H => ProgrammingFailure (simJournal RP E ctx C { d with oracle := H }))) :
    cmean (fun c => law.mass (fun d => VPFailC RP V Rel (extract c) (simJournal RP E ctx C d))) ≤
      K1 + cPF * law.mass (fun d => ProgrammingFailure (simJournal RP E ctx C d)) := by
  have inner : ∀ z ∈ law.weights, cmean (fun c => olaw.mass (fun H =>
      VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H }))) ≤
      K1 + cPF * olaw.mass (fun H => ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H })) := by
    intro z hz
    refine le_trans (cmean_mono (fun c => ?_)) (hK z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩))
    apply mass_mono
    intro H hpf
    have h1 := vpfC_cfail RP E V ctx Rel (extract c) C { z.1 with oracle := H } hpf
    rw [coupledOf_oracle] at h1
    exact h1
  have step : ∀ c, law.mass (fun d => VPFailC RP V Rel (extract c) (simJournal RP E ctx C d)) =
      (law.weights.map fun z => z.2 * olaw.mass (fun H =>
        VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H }))).sum :=
    fun c => hI _
  rw [cmean_congr step, cmean_wsum (fun c (d : Draw Secrets Bytes State Seed) => olaw.mass (fun H =>
    VPFailC RP V Rel (extract c) (simJournal RP E ctx C { d with oracle := H })))]
  have hpf_step : law.mass (fun d => ProgrammingFailure (simJournal RP E ctx C d)) =
      (law.weights.map fun z => z.2 * olaw.mass (fun H =>
        ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H }))).sum := hI _
  rw [hpf_step]
  have hsum_le : (law.weights.map fun z => z.2 * cmean (fun c => olaw.mass (fun H =>
        VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H })))).sum ≤
      (law.weights.map fun z => z.2 * (K1 + cPF * olaw.mass (fun H =>
        ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H })))).sum := by
    have hmem : ∀ z ∈ law.weights, z.2 * cmean (fun c => olaw.mass (fun H =>
          VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H }))) ≤
        z.2 * (K1 + cPF * olaw.mass (fun H =>
          ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H }))) :=
      fun z hz => mul_le_mul_of_nonneg_left (inner z hz) (law.nonnegative z hz)
    clear inner step hpf_step hK hI
    revert hmem
    induction law.weights with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hmem
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hmem a List.mem_cons_self) (ih (fun z hz => hmem z (List.mem_cons_of_mem a hz)))
  have hsplit : (law.weights.map fun z => z.2 * (K1 + cPF * olaw.mass (fun H =>
        ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H })))).sum =
      K1 * (law.weights.map Prod.snd).sum +
      cPF * (law.weights.map fun z => z.2 * olaw.mass (fun H =>
        ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H }))).sum := by
    clear hsum_le inner step hpf_step hK hI
    induction law.weights with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [hsplit, law.normalized, mul_one] at hsum_le
  exact hsum_le

theorem rr_contract_generic_final_fixE_of_withheld_first_avg_with_pf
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
    (eps0 epsRead delta0 B3 B4 K1 cPF : ℚ) (hcPF : 0 ≤ cPF)
    (b : HonestCall.Budget) (S I P m K : Nat)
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
    (hK : ∀ d ∈ law.weights.map Prod.fst,
      cmean (fun c : Coins => olaw.mass (fun H =>
        CFail RPL.base.publicationStatement RelS (extPub toInSub D c)
          ((coupledOf RPL E ctx C d).run E.verify H))) ≤
      K1 + cPF * olaw.mass (fun H => ProgrammingFailure (simJournal RPL E ctx C { d with oracle := H })))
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
      K1 + cPF * law.mass (fun d => ProgrammingFailure (simJournal RPL E ctx C d)) +
      (((b.calls * m * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base V RelS law
          (witnessAdversaryFirst RPL E V ctx x0 C (X' c'))) +
      δ +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
  intro Nr M prog tgt hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls
    hBudget hReads hK hI hC hGp hStmtOK hVsrc parser hGramDel hNoFail hPatchCap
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
  have hHidden := hiddenReadBoundW_of_withheldOnly RPL E V ctx toInSub StmtOK b.calls P labels extra
    (extPub toInSub D) law C hCalls hStmtOK hGram hNoFail hCoin hPred B3 hWithheld
  have h3 : cmean (fun c : Coins => law.mass (fun d =>
      WithheldPatchFailureC RPL V RelS (extPub toInSub D c) (simJournal RPL E ctx C d))) ≤ B3 := by
    rw [cmean_eq_mean]; exact hHidden
  have hv := vpfC_avg_le_with_pf RPL E V ctx RelS (extPub toInSub D) law olaw hI C K1 cPF hcPF hK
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

theorem redirect_resistance_table_wallet_7_of_pf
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
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign Pub (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hw : b.work + 1526 * b.calls ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hC : InClass (AspisRRPageOut.pageOutBudget b) C)
    (hCallerFreshAll : ∀ d ∈ (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      CallerFreshLiveBelow D
        (mapProg (ManySpend.RplPrem.toInput parse)
          (coupledOf (MultiRpl.provider rows fallback entry side initial simInitial
            cost charges serialize exposed)
            (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C d))
        (b.work + 42 * b.calls))
    (hCallerFreshNoPF : ∀ d ∈ (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      ∀ H : Bytes → State,
      ¬ ProgrammingFailure (simJournal (MultiRpl.provider rows fallback entry side initial simInitial
            cost charges serialize exposed)
          (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C { d with oracle := H }) →
      callerFreshLive ∅
        ((mapProg (ManySpend.RplPrem.toInput parse)
          (coupledOf (MultiRpl.provider rows fallback entry side initial simInitial
            cost charges serialize exposed)
            (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C d)).run (verifyI D) H) ≤
        b.work + 7 * b.calls)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges
      serialize exposed D parse pad rest (AspisRRPageOut.pageOutBudget b) C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      B_pageout2_explicit b m (initial.nonces.length + simInitial.nonces.length) 7 +
      ((35 * b.calls : Nat) : ℚ) * capMax *
        lawB.mass (fun d => ProgrammingFailure (simJournal RPL Env () C d)) +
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
  have hSwap := MultiRpl.inst_simSwapCloseBelowRP rows fallback entry side initial simInitial cost charges
    serialize exposed dom b'.calls rest wallet hcover hN b'.calls (le_refl _)
  have hRealAligned := multiTable_hRealAligned_of_base_eq rows fallback entry side initial simInitial cost charges
    serialize exposed RPL (MultiRpl.base_eq rows fallback entry side initial simInitial cost charges
      serialize exposed) Env realSourceParser () lawB C
  have hLive := MultiRpl.inst_hLive rows fallback entry side initial simInitial cost charges serialize exposed
    dom b'.calls rest wallet Env D (ManySpend.RplPrem.toInput parse) hver b'.calls C hCalls
  have hI := MultiRpl.inst_hI rows dom b'.calls rest wallet
  have hC_coin := MultiRpl.inst_hC rows dom b'.calls rest wallet b'.calls
  have hStmtOK := MultiRpl.inst_hStmtOK rows fallback entry side initial simInitial cost charges serialize exposed
    dom b'.calls rest wallet hrowsTag
  have hstmt := MultiRpl.inst_hstmt rows fallback entry side initial simInitial cost charges serialize exposed parse
  have hK : ∀ d ∈ lawB.weights.map Prod.fst,
      cmean (fun c : Coins => olawB.mass (fun H =>
        CFail RPL.base.publicationStatement RelS (extPub (ManySpend.RplPrem.toInput parse) D c)
          ((coupledOf RPL Env () C d).run Env.verify H))) ≤
      Klevel (b.work + 7 * b.calls) b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b'.submissions +
      ((35 * b.calls : Nat) : ℚ) * capMax *
        olawB.mass (fun H => ProgrammingFailure (simJournal RPL Env () C { d with oracle := H })) := by
    intro d hd
    have hsub_d : addrs (AspisRR.RoundKS2.camp D dsep
        (advOf pad (mapProg (ManySpend.RplPrem.toInput parse) (coupledOf RPL Env () C d)))
        b'.submissions [] []) ⊆ dom := by
      obtain ⟨d0, hd0, hs1, hs2, hown⟩ := L.support_covered dom d hd
      have hsub0 : addrs (AspisRR.RoundKS2.camp D dsep
          (advOf pad (mapProg (ManySpend.RplPrem.toInput parse) (coupledOf RPL Env () C d0)))
          b'.submissions [] []) ⊆
          tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b' C :=
        AspisRR.RealAssembleFinal.sub_carrierOf D pad b'.submissions _ _
          (List.mem_map.mpr ⟨d0, hd0, rfl⟩)
      have hceq : coupledOf RPL Env () C d = coupledOf RPL Env () C d0 :=
        coupledOf_congr RPL Env () C d d0 (Subsingleton.elim _ _) hs1 hs2 hown
      rw [hceq]
      exact Finset.Subset.trans hsub0 hcar
    have holaw_eq : olawB = uniformTableOracleLaw dom rest.outside :=
      MultiRpl.oracleLawInd_eq_uniformTableOracleLaw P rest dom
    have hbd : ∀ H : Bytes → State,
        readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) callerOrigin ≤ b'.work ∧
        readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) simSide ≤ 1252 * b'.calls ∧
        readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) verOrigin ≤ 1111 * b'.submissions ∧
        subEvents (entries (simJournal RPL Env () C { d with oracle := H })) ≤ b'.submissions :=
      fun H => ⟨(hBudget d hd H).1, (hReadsAll d hd H).1, (hReadsAll d hd H).2,
        budget_submissions b' _ (hBudget d hd H)⟩
    have hks := ksbridge_level_callerFreshLive_with_pf RPL Env () D dom rest.outside C d pad
      b'.work (b.work + 7 * b.calls) (35 * b.calls) (1252 * b'.calls) b'.calls (1111 * b'.submissions)
      b'.submissions (ManySpend.RplPrem.toInput parse) hver hsub_d hbd
      (by
        have h42 : b.work + 7 * b.calls + 35 * b.calls = b.work + 42 * b.calls := by omega
        rw [h42]; exact hCallerFreshAll d hd)
      (hCallerFreshNoPF d hd) (hLive d hd)
    have he : RPL.base.publicationStatement = fun p => (ManySpend.RplPrem.toInput parse p).statement := funext hstmt
    rw [holaw_eq]
    simpa only [run_map (ManySpend.RplPrem.toInput parse) Env.verify (verifyI D) hver,
      ← fail_map, he, extPub, cmean_eq_mean] using hks
  have hFixE := rr_contract_generic_final_fixE_of_withheld_first_avg_with_pf
    RP RPL Env realSourceParser () D
    (ManySpend.RplPrem.toInput parse) (ManySpend.RplPrem.toInput parse) (fun _ => rfl)
    x0 X' δ hδ hDom lawB olawB slawB C
    (tableEps0Unrounded b'.calls 1111 0 0 (initial.nonces.length + simInitial.nonces.length) 0 b')
    ManySpend.RplInst.rplEpsRead ManySpend.RplInst.rplDelta0
    (ManySpend.RplHiddenW.B3w b' (1252 * b'.calls) (1111 * b'.submissions))
    (ManySpend.Rpl.B4.B4Prime b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120)
    (Klevel (b.work + 7 * b.calls) b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b'.submissions)
    (((35 * b.calls : Nat) : ℚ) * capMax)
    (mul_nonneg (Nat.cast_nonneg _) capMax_nonneg)
    b' (1252 * b'.calls) (1111 * b'.submissions) (m * 10464) m 1408
    (fun x => x.tag = 2) labelsB [] pad callS invB (0 : State) realSourceParser
    hver hstmt hOwnAligned hTransport
    ManySpend.RplInst.rplEpsRead_nonneg ManySpend.RplInst.rplDelta0_nonneg
    hSwap hRealAligned hCalls hBudget hReadsAll hK hI hC_coin hGp hStmtOK hVsrc hParser
    (MultiRpl.inst_hGram rows fallback entry side initial simInitial cost charges serialize exposed parse b'.calls)
    (MultiRpl.inst_hNoFail rows fallback entry side initial simInitial cost charges serialize exposed (fun x => x.tag = 2) b'.calls)
    (abs_providerPatchCapBelow_mul prm RPL rd b'.calls)
    (abs_patchAnswersCoinOnly prm RPL rd b'.calls)
    (multiRpl_deliveredTranscriptPred rows fallback entry side initial simInitial cost charges
      serialize exposed parse (fun x => x.tag = 2) b'.calls [])
    (table_providerRootDataCleanS prm RPL rd Env D (ManySpend.RplPrem.toInput parse) hver lawB C pad b'.submissions b'.calls hCalls)
    hEarlier
    (table_providerCallInventoryDKT_1408 prm RPL rd Env lawB C b'.calls)
    (MultiRpl.inst_hWithheld rows fallback entry side initial simInitial cost charges serialize exposed
      dom b'.calls rest wallet hN hcover Env C b' (1252 * b'.calls) (1111 * b'.submissions)
      (le_refl _) hCalls hBudget hReadsAll)
  have hOwnZero := table_modelEnvT_ownWitnessAdversary_advantage_zero
    (MultiTable.Seed rows) RPL realSourceParser RPL.base.relation D parse lawB x0 C
  have hcard : Fintype.card State = 2 ^ 256 := by simp [State]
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
      Klevel (b.work + 7 * b.calls) b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b'.submissions =
      Klevel b'.work b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b'.submissions -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((7 * b.calls : Nat) : ℚ) * capMax := by
    change Klevel (b.work + 7 * b.calls) b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions =
      Klevel (b.work + 1526 * b.calls) b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((7 * b.calls : Nat) : ℚ) * capMax
    rw [Klevel_split_kLive b.work 7 b.calls, Klevel_split_kLive b.work 1526 b.calls]
    ring
  have hBaseEq :
      B_pageout2_base b m (initial.nonces.length + simInitial.nonces.length) =
      B_explicit_multi_nr b' m (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax := by
    unfold B_pageout2_base B_explicit_multi_nr
    change Klevel b.work b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions +
        term2RootMulti b' m + ManySpend.Rpl.B4.B4Prime b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120 +
        term4B3w b' + term5SwapMulti b' m + term6Eps0 b' (initial.nonces.length + simInitial.nonces.length) =
      term1Klevel b' + term2RootMulti b' m + ManySpend.Rpl.B4.B4Prime b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120 +
        term4B3w b' + term5SwapMulti b' m + term6Eps0 b' (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax
    have hK0 : Klevel b.work b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions =
        term1Klevel b' - ((1526 * b.calls : Nat) : ℚ) * capMax := by
      change Klevel b.work b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions =
        Klevel (b.work + 1526 * b.calls) b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions -
          ((1526 * b.calls : Nat) : ℚ) * capMax
      rw [Klevel_split_kLive b.work 1526 b.calls]
      ring
    have h4 : ManySpend.Rpl.B4.B4Prime b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120 =
        ManySpend.Rpl.B4.B4Prime b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120 := rfl
    rw [hK0, h4]
    ring
  have hFixE' :
      lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      B_explicit_multi_nr b' m (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((7 * b.calls : Nat) : ℚ) * capMax +
      ((35 * b.calls : Nat) : ℚ) * capMax *
        lawB.mass (fun d => ProgrammingFailure (simJournal RPL Env () C d)) +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 C (X' c'))) + δ := by
    rw [hKeq] at hFixE
    linarith [hFixE, hReorg]
  unfold B_pageout2_explicit
  rw [hBaseEq]
  exact hFixE'

theorem findPatch_install_all_installed (owner : Nat) :
    ∀ (pts : Patch Bytes State) (s : OracleState Bytes State),
      (∀ o q a out, Aux.patch o q a out ∈ (install owner pts s).2 → out = .installed) →
      ∀ qa ∈ pts, findPatch (install owner pts s).1.patches qa.1 = some (qa.2, owner)
  | [], _, _, _, h => nomatch h
  | (q0, a0) :: rest, s, hall, qa, hqa => by
    have h0 : classify s q0 = .installed :=
      hall owner q0 a0 (classify s q0) (by simp [install])
    have hrest : ∀ o q a out, Aux.patch o q a out ∈
        (install owner rest { s with patches := (q0, a0, owner) :: s.patches }).2 → out = .installed := by
      intro o q a out hmem
      exact hall o q a out (by simp [install, h0, hmem])
    have hstep : (install owner ((q0, a0) :: rest) s).1 =
        (install owner rest { s with patches := (q0, a0, owner) :: s.patches }).1 := by
      simp [install, h0]
    rw [hstep]
    rcases List.mem_cons.mp hqa with rfl | htl
    · exact findPatch_install_of_some owner rest { s with patches := (q0, a0, owner) :: s.patches }
        q0 (a0, owner) (by simp [findPatch])
    · exact findPatch_install_all_installed owner rest { s with patches := (q0, a0, owner) :: s.patches }
        hrest qa htl

end AspisRRPageOut3Sim7

#check @AspisRRPageOut3Sim7.redirect_resistance_table_wallet_7_of_pf
#print axioms AspisRRPageOut3Sim7.redirect_resistance_table_wallet_7_of_pf
end
