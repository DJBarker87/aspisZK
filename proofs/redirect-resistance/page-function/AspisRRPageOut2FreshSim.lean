import AspisRRPageOut2Sim

/-!
# AspisRRPageOut2FreshSim — Repeat-Read + Dead-Caller Retagging (`retagSeenCProg`)

Generalizes `AspisRRPageOut2Sim.retagDeadCProg` to retag `.ask .caller q next` to `.sim`
whenever `DeadAddr NodeDec q ∨ q ∈ S` (where `S : Finset Bytes` tracks every query already
asked by any non-verifier `.ask` earlier in the coupled program, including `.sim` queries
such as `transcriptLogX` and earlier `.caller` queries such as `pack` before `verify_unobserved`).

Because `ownCost T` charges `charge40 q T` ONLY when `T q = none ∧ NodeDec q T ≠ none`,
retagging a dead OR already-seen `.caller` query to `.sim` leaves `ctable`, `CFail`,
`advOf`, `subCount`, `ownReads`, and `ownCost` IDENTICAL, while replacing `CallerLiveBelow`
with `CallerFreshLiveBelow` (counting only fresh, non-dead `.caller` reads).

This gives `ksbridge_level_callerFreshLive` and `hK_level_callerFreshLive` with zero extra
axioms (`[propext, Classical.choice, Quot.sound]` only), ready to drop `prepare_packed`
queries in `transcriptLogX` (`84 → 14`) and any coinciding `D` queries (`14 → 7`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut2FreshSim

open Classical
open scoped BigOperators
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll5 AspisRR.BlitzAll6 AspisRR.BlitzAll7 AspisRR.FixE
open AspisRR.BlitzEvent AspisRR.BlitzB3fix
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open AspisRR.BlitzBoundary (mapProg extPub run_map fail_map seg_map sub_map ownCost_map simLive_map)
open AspisRR.BlitzAll4
open AspisRR.RoundKS14 (decision separatedNode)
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
open AspisPerStep.RowStarts (capMax capMax_nonneg)
open AspisRowStarts40 (verifierCharge40)
open AspisR1

local notation "Pub" => AspisRR.Public
local notation "dsep" => decision separatedNode

/-! ## 1. Fresh Live Caller-Read Counter and Retagging (`retagSeenCProg`) -/

/-- Fresh, non-dead caller-segment reads in a coupled log, tracking all queries
previously asked by non-verifier segments in `S`. -/
def callerFreshLive {Publication : Type} (S : Finset Bytes) :
    List (CEntry Publication Bytes State) → Nat
  | [] => 0
  | .read g q _ :: R =>
      (if g = .caller ∧ ¬ DeadAddr NodeDec q ∧ q ∉ S then 1 else 0) +
      callerFreshLive (if g = .verifier then S else insert q S) R
  | .submitted _ _ :: R => callerFreshLive S R

/-- Fresh live caller-read bound on a coupled program (generalizes `CallerLiveBelow`). -/
def CallerFreshLiveBelow (D : AspisR1.LiteralByteProtocol.Decoder)
    (P : CProg Input Bytes State) (Z : Nat) : Prop :=
  ∀ H : Bytes → State, callerFreshLive ∅ (P.run (verifyI D) H) ≤ Z

/-- Retag a coupled log: change dead or previously-seen `.caller` reads to `.sim`. -/
def retagSeenLog {Publication : Type} (S : Finset Bytes) :
    List (CEntry Publication Bytes State) → List (CEntry Publication Bytes State)
  | [] => []
  | .read g q a :: R =>
      .read (if g = .caller ∧ (DeadAddr NodeDec q ∨ q ∈ S) then .sim else g) q a ::
      retagSeenLog (if g = .verifier then S else insert q S) R
  | .submitted pub v :: R =>
      .submitted pub v :: retagSeenLog S R

/-- Retag a `CProg`: change dead or previously-seen `.caller` reads to `.sim`. -/
def retagSeenCProg {Publication : Type} (S : Finset Bytes) :
    CProg Publication Bytes State → CProg Publication Bytes State
  | .stop => .stop
  | .ask g q next =>
      .ask (if g = .caller ∧ (DeadAddr NodeDec q ∨ q ∈ S) then .sim else g) q
        (fun a => retagSeenCProg (insert q S) (next a))
  | .submit pub next =>
      .submit pub (fun b => retagSeenCProg S (next b))

theorem retagSeenLog_append_ver {Publication : Type} (S : Finset Bytes)
    (L : List (Bytes × State)) (R : List (CEntry Publication Bytes State)) :
    retagSeenLog S (L.map (fun e => CEntry.read .verifier e.1 e.2) ++ R) =
    L.map (fun e => CEntry.read .verifier e.1 e.2) ++ retagSeenLog S R := by
  induction L with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.map_cons, List.cons_append, retagSeenLog, reduceCtorEq, false_and,
      ↓reduceIte, ih]

theorem retagSeenCProg_run {Publication : Type} (v : Publication → Program Bytes State Bool)
    (H : Bytes → State) (S : Finset Bytes) (P : CProg Publication Bytes State) :
    (retagSeenCProg S P).run v H = retagSeenLog S (P.run v H) := by
  induction P generalizing S with
  | stop => rfl
  | ask g q next ih =>
    simp only [retagSeenCProg, CProg.run, retagSeenLog]
    cases g <;> by_cases hd : DeadAddr NodeDec q <;> by_cases hs : q ∈ S <;>
      simp [CASeg.toSeg, hd, hs, ih]
  | submit pub next ih =>
    simp only [retagSeenCProg, CProg.run]
    rw [retagSeenLog_append_ver]
    simp only [retagSeenLog, ih]

theorem ctable_retagSeenLog {Publication : Type} (S : Finset Bytes)
    (L : List (CEntry Publication Bytes State)) :
    ctable (retagSeenLog S L) = ctable L := by
  induction L generalizing S with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | read g q a =>
      simp only [retagSeenLog, ctable, List.filterMap_cons]
      exact congrArg (List.cons (q, a)) (ih _)
    | submitted pub v =>
      simp only [retagSeenLog, ctable, List.filterMap_cons]
      exact ih S

theorem take_retagSeenLog {Publication : Type} (S : Finset Bytes) (n : Nat)
    (L : List (CEntry Publication Bytes State)) :
    (retagSeenLog S L).take n = retagSeenLog S (L.take n) := by
  induction L generalizing S n with
  | nil => simp [retagSeenLog]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k =>
      cases x with
      | read g q a => simp only [retagSeenLog, List.take_succ_cons, ih]
      | submitted pub v => simp only [retagSeenLog, List.take_succ_cons, ih]

theorem getElem?_retagSeenLog_submitted {Publication : Type} (S : Finset Bytes) (pos : Nat)
    (pub : Publication) (v : Bool) (L : List (CEntry Publication Bytes State)) :
    ((retagSeenLog S L)[pos]? = some (.submitted pub v)) ↔ (L[pos]? = some (.submitted pub v)) := by
  induction L generalizing S pos with
  | nil => simp [retagSeenLog]
  | cons x xs ih =>
    cases pos with
    | zero =>
      cases x with
      | read g q a => simp [retagSeenLog]
      | submitted pub' v' => simp [retagSeenLog]
    | succ k =>
      cases x with
      | read g q a =>
        simp only [retagSeenLog, List.getElem?_cons_succ]
        exact ih _ k
      | submitted pub' v' =>
        simp only [retagSeenLog, List.getElem?_cons_succ]
        exact ih S k

theorem CFail_retagSeenLog {Publication W' : Type} (stmt : Publication → Pub)
    (Rel : Pub → W' → Prop)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Bytes) (A := State))
    (S : Finset Bytes) (L : List (CEntry Publication Bytes State)) :
    CFail stmt Rel extract (retagSeenLog S L) ↔ CFail stmt Rel extract L := by
  unfold CFail
  constructor
  · rintro ⟨pos, pub, hget, hfail⟩
    rw [getElem?_retagSeenLog_submitted] at hget
    refine ⟨pos, pub, hget, fun ⟨w, hw1, hw2⟩ => hfail ⟨w, ?_, hw2⟩⟩
    rw [take_retagSeenLog, ctable_retagSeenLog]
    exact hw1
  · rintro ⟨pos, pub, hget, hfail⟩
    refine ⟨pos, pub, (getElem?_retagSeenLog_submitted S pos pub true L).2 hget,
      fun ⟨w, hw1, hw2⟩ => hfail ⟨w, ?_, hw2⟩⟩
    rw [take_retagSeenLog, ctable_retagSeenLog] at hw1
    exact hw1

theorem liveSeg_retagSeen (pad : Input) (S : Finset Bytes) (P : CProg Input Bytes State) :
    liveSeg pad (retagSeenCProg S P) = liveSeg pad P := by
  induction P generalizing S with
  | stop => rfl
  | ask g q next ih =>
    simp only [retagSeenCProg, liveSeg]
    congr 1; funext a; exact ih a (insert q S)
  | submit pub next _ => rfl

theorem replay_retagSeen (f : Bytes → State) (S : Finset Bytes)
    (P : CProg Input Bytes State) (hs : List Bool) :
    ∃ S', replay f (retagSeenCProg S P) hs = retagSeenCProg S' (replay f P hs) := by
  induction P generalizing S hs with
  | stop => exact ⟨S, by cases hs <;> rfl⟩
  | ask g q next ih =>
    cases hs with
    | nil => exact ⟨S, rfl⟩
    | cons v vs => exact ih (f q) (insert q S) (v :: vs)
  | submit pub next ih =>
    cases hs with
    | nil => exact ⟨S, rfl⟩
    | cons b bs => exact ih b S bs

theorem advOf_retagSeenCProg (pad : Input) (S : Finset Bytes) (P : CProg Input Bytes State) :
    advOf pad (retagSeenCProg S P) = advOf pad P := by
  funext L h
  unfold advOf
  obtain ⟨S', hrep⟩ := replay_retagSeen _ S P (h.map Prod.snd)
  rw [hrep, liveSeg_retagSeen]

theorem segCount_caller_retagSeenLog {Publication : Type} (S : Finset Bytes)
    (L : List (CEntry Publication Bytes State)) :
    segCount .caller (retagSeenLog S L) = callerFreshLive S L := by
  induction L generalizing S with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | read g q a =>
      cases g <;> by_cases hd : DeadAddr NodeDec q <;> by_cases hs : q ∈ S <;>
        simp [retagSeenLog, segCount, callerFreshLive, hd, hs, ih]
    | submitted pub v => simp [retagSeenLog, segCount, callerFreshLive, ih]

theorem subCount_retagSeenLog {Publication : Type} (S : Finset Bytes)
    (L : List (CEntry Publication Bytes State)) :
    subCount (retagSeenLog S L) = subCount L := by
  induction L generalizing S with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | read g q a =>
      cases g <;> by_cases hd : DeadAddr NodeDec q <;> by_cases hs : q ∈ S <;>
        simp [retagSeenLog, subCount, hd, hs, ih]
    | submitted pub v => simp [retagSeenLog, subCount, ih]

theorem ownReads_retagSeenLog (S : Finset Bytes) (L : List (CEntry Input Bytes State)) :
    ownReads (retagSeenLog S L) = ownReads L := by
  have h1 : ∀ (S : Finset Bytes) (L : List (CEntry Input Bytes State)),
      segCount .caller (retagSeenLog S L) + segCount .sim (retagSeenLog S L) =
      segCount .caller L + segCount .sim L := by
    intro S L; induction L generalizing S with
    | nil => rfl
    | cons x xs ih =>
      cases x with
      | read g q a =>
        cases g
        · by_cases hd : DeadAddr NodeDec q <;> by_cases hs : q ∈ S
          · have hih := ih S
            simp [retagSeenLog, segCount, hd, hs, Finset.insert_eq_of_mem hs]
            omega
          · have hih := ih (insert q S)
            simp [retagSeenLog, segCount, hd, hs]
            omega
          · have hih := ih S
            simp [retagSeenLog, segCount, hd, hs, Finset.insert_eq_of_mem hs]
            omega
          · have hih := ih (insert q S)
            simp [retagSeenLog, segCount, hd, hs]
            omega
        · simp [retagSeenLog, segCount]
          have := ih (insert q S); omega
        · simp [retagSeenLog, segCount]
          have := ih (insert q S); omega
        · simp [retagSeenLog, segCount]
          have := ih S; omega
      | submitted _ _ => simp [retagSeenLog, segCount]; exact ih S
  have h2 : ∀ (S : Finset Bytes) (L : List (CEntry Input Bytes State)),
      segCount .iv (retagSeenLog S L) = segCount .iv L := by
    intro S L; induction L generalizing S with
    | nil => rfl
    | cons x xs ih =>
      cases x with
      | read g q a =>
        cases g <;> by_cases hd : DeadAddr NodeDec q <;> by_cases hs : q ∈ S <;>
          simp [retagSeenLog, segCount, hd, hs, ih]
      | submitted _ _ => simp [retagSeenLog, segCount, ih]
  unfold ownReads
  have a := h1 S L; have b := h2 S L
  omega

theorem ownCost_retagSeenLog (T : Table Bytes State) (S : Finset Bytes)
    (hS : ∀ q ∈ S, T q ≠ none) (L : List (CEntry Input Bytes State)) :
    ownCost T (retagSeenLog S L) = ownCost T L := by
  induction L generalizing T S with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | read g q a =>
      have hS' : ∀ x ∈ (if g = .verifier then S else insert q S),
          AspisV8PairedCommitment.put T q a x ≠ none := by
        intro x hx
        by_cases hxq : x = q
        · subst hxq; simp [AspisV8PairedCommitment.put]
        · have hxS : x ∈ S := by
            split at hx
            · exact hx
            · exact (Finset.mem_insert.mp hx).resolve_left hxq
          simp [AspisV8PairedCommitment.put, hxq, hS x hxS]
      cases g with
      | caller =>
        have hSc : ∀ x ∈ insert q S, AspisV8PairedCommitment.put T q a x ≠ none := by
          simpa using hS'
        by_cases hd : DeadAddr NodeDec q
        · have hnd : NodeDec q T = none := hd T
          change (if ((if CSeg.caller = CSeg.caller ∧ (DeadAddr NodeDec q ∨ q ∈ S) then CSeg.sim else CSeg.caller) = CSeg.sim ∨
              (if CSeg.caller = CSeg.caller ∧ (DeadAddr NodeDec q ∨ q ∈ S) then CSeg.sim else CSeg.caller) = CSeg.iv) ∧
              T q = none ∧ NodeDec q T ≠ none then AspisCharge40.charge40 q T else 0) +
              ownCost (AspisV8PairedCommitment.put T q a) (retagSeenLog (if CSeg.caller = .verifier then S else insert q S) xs) =
            (if (CSeg.caller = CSeg.sim ∨ CSeg.caller = CSeg.iv) ∧ T q = none ∧ NodeDec q T ≠ none
              then AspisCharge40.charge40 q T else 0) +
              ownCost (AspisV8PairedCommitment.put T q a) xs
          rw [if_neg (by decide : CSeg.caller ≠ CSeg.verifier),
            ih (AspisV8PairedCommitment.put T q a) (insert q S) hSc]
          simp [hd, hnd]
        · by_cases hq : q ∈ S
          · have hTq : T q ≠ none := hS q hq
            change (if ((if CSeg.caller = CSeg.caller ∧ (DeadAddr NodeDec q ∨ q ∈ S) then CSeg.sim else CSeg.caller) = CSeg.sim ∨
                (if CSeg.caller = CSeg.caller ∧ (DeadAddr NodeDec q ∨ q ∈ S) then CSeg.sim else CSeg.caller) = CSeg.iv) ∧
                T q = none ∧ NodeDec q T ≠ none then AspisCharge40.charge40 q T else 0) +
                ownCost (AspisV8PairedCommitment.put T q a) (retagSeenLog (if CSeg.caller = .verifier then S else insert q S) xs) =
              (if (CSeg.caller = CSeg.sim ∨ CSeg.caller = CSeg.iv) ∧ T q = none ∧ NodeDec q T ≠ none
                then AspisCharge40.charge40 q T else 0) +
                ownCost (AspisV8PairedCommitment.put T q a) xs
            rw [if_neg (by decide : CSeg.caller ≠ CSeg.verifier),
              ih (AspisV8PairedCommitment.put T q a) (insert q S) hSc]
            simp [hd, hq, hTq]
          · change (if ((if CSeg.caller = CSeg.caller ∧ (DeadAddr NodeDec q ∨ q ∈ S) then CSeg.sim else CSeg.caller) = CSeg.sim ∨
                (if CSeg.caller = CSeg.caller ∧ (DeadAddr NodeDec q ∨ q ∈ S) then CSeg.sim else CSeg.caller) = CSeg.iv) ∧
                T q = none ∧ NodeDec q T ≠ none then AspisCharge40.charge40 q T else 0) +
                ownCost (AspisV8PairedCommitment.put T q a) (retagSeenLog (if CSeg.caller = .verifier then S else insert q S) xs) =
              (if (CSeg.caller = CSeg.sim ∨ CSeg.caller = CSeg.iv) ∧ T q = none ∧ NodeDec q T ≠ none
                then AspisCharge40.charge40 q T else 0) +
                ownCost (AspisV8PairedCommitment.put T q a) xs
            rw [if_neg (by decide : CSeg.caller ≠ CSeg.verifier),
              ih (AspisV8PairedCommitment.put T q a) (insert q S) hSc]
            simp [hd, hq]
      | sim =>
        simp only [retagSeenLog, reduceCtorEq, false_and, ↓reduceIte, ownCost]
        exact congrArg (_ + ·) (ih (AspisV8PairedCommitment.put T q a) _ hS')
      | iv =>
        simp only [retagSeenLog, reduceCtorEq, false_and, ↓reduceIte, ownCost]
        exact congrArg (_ + ·) (ih (AspisV8PairedCommitment.put T q a) _ hS')
      | verifier =>
        simp only [retagSeenLog, reduceCtorEq, false_and, ↓reduceIte, ownCost]
        exact congrArg (_ + ·) (ih (AspisV8PairedCommitment.put T q a) _ hS')
    | submitted pub v =>
      simp only [retagSeenLog, ownCost]
      exact ih T S hS

/-! ## 2. Sharpened Level Bridge with `CallerFreshLiveBelow` -/

/-- Exact bridge replacing `CallerLiveBelow` by `CallerFreshLiveBelow`, dropping BOTH dead
queries AND repeat reads (queries already in `transcriptLogX` or previously asked by `.caller`). -/
theorem ksbridge_level_callerFreshLive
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
    (hCallerFresh : CallerFreshLiveBelow D (mapProg toIn (coupledOf RP E ctx C d)) Z)
    (hLive : SimLiveBelow D (mapProg toIn (coupledOf RP E ctx C d)) N) :
    mean (fun c : Coins => olaw.mass (fun H =>
      CFail Input.statement RelS (extF D c) ((mapProg toIn (coupledOf RP E ctx C d)).run (verifyI D) H))) ≤
      Klevel Z N (Qh + S + I) k := by
  let P := mapProg toIn (coupledOf RP E ctx C d)
  let P' := retagSeenCProg ∅ P
  have hadv : advOf pad P' = advOf pad P := advOf_retagSeenCProg pad ∅ P
  have hG' : RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad P') k [] []) := by
    rw [hadv]; exact hG
  have hcf : ∀ c H,
      CFail Input.statement RelS (extF D c) (P.run (verifyI D) H) ↔
      CFail Input.statement RelS (extF D c) (P'.run (verifyI D) H) := fun c H => by
    rw [retagSeenCProg_run]
    exact (CFail_retagSeenLog Input.statement RelS (extF D c) ∅ _).symm
  have hmean_eq :
      mean (fun c : Coins => olaw.mass (fun H =>
        CFail Input.statement RelS (extF D c) (P.run (verifyI D) H))) =
      mean (fun c : Coins => olaw.mass (fun H =>
        CFail Input.statement RelS (extF D c) (P'.run (verifyI D) H))) := by
    congr 1; funext c; congr 1; funext H; exact propext (hcf c H)
  rw [hmean_eq]
  have hsub' : ∀ H, subCount (P'.run (verifyI D) H) ≤ k := by
    intro H
    rw [retagSeenCProg_run, subCount_retagSeenLog]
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
      rw [retagSeenCProg_run, ownReads_retagSeenLog] at hr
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
      rw [retagSeenCProg_run, segCount_caller_retagSeenLog] at ha
      exact ha.trans (hCallerFresh H))
  have hroute : routeMassDec NodeDec D (advO pad P') k ≤
      (N : ℚ) * capMax + (k : ℚ) * verifierCharge40 := by
    have pointwise : ∀ H : Bytes → State,
        segmentRouteDec NodeDec (fun _ => none)
          (eval H (campOrigins D (advO pad P') k [] [])).2.2 ≤
            (N : ℚ) * capMax + (k : ℚ) * verifierCharge40 := by
      intro H
      have hr1 := campaign_route_le_cost D pad P' H k
      rw [retagSeenCProg_run, ownCost_retagSeenLog (fun _ => none) ∅ (by simp)] at hr1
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

end AspisRRPageOut2FreshSim

#check @AspisRRPageOut2FreshSim.ksbridge_level_callerFreshLive
#print axioms AspisRRPageOut2FreshSim.ksbridge_level_callerFreshLive
end
