import AspisRRRustMassStep
import RrFinalM2Core
import AspisRREnvGuard
import ProviderCapacity

/-! Step 3 of job rg4: the REAL run of a table campaign as ONE `LProgram`,
read-count bound `Ntot = b.work + b.calls * providerReadCap + b.submissions * 1111`
(`providerReadCap = 28423216`), carrier coverage by `rrTableCarrier` (via
`MultiCampaign.commonCarrier` at `j = ⟨b.calls, _⟩`, i.e. `cutoff b.calls`),
and transfer of `BinCombinedMerkleCollision.mass` and `circleStepHit_lazy`
(both total-read and squeeze-filtered) to `MultiRpl.lawInd.mass` on `realLog`. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace AspisRRRustMass

open Classical V1Close
open FS (emptyTable firstReads)
open AspisV8R19.DuplexFrames (Bytes squeeze advance)
open AspisV8R19.SourceDuplexStep (State bytes)
open AspisV8R19.OracleResampling (mean mean_congr)
open AspisV8R19.MemoizedProgramLaw (eval lazyMean)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisV8PairedCommitment (Table put)
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisBlitzRustBad (circleCeiling circleCeiling_nonneg)
open AspisRR.RealKSBridge (LProgram LView addrs addrs_ask carrierLaw extC RealizesLazyFor)
open AspisRR.RealAssembleFinal (realizesLazyFor_sub)
open AspisRR.TableEnv (modelEnvT)
open AspisRR.RealCoupling (progRun OracleResample)
open AspisRR.RealReuseKS (TblConsistent indicator_le_one lazyMean_le_one mass_le_lazy3 lazy_false)
open AspisRR.RealStatement (realLog)
open AspisRREnv (InClass CampBounded ProgReadsBounded inClass_callsBelow verifyI_reads_le_1111)
open HonestCall HonestCall.Rev2
open ManySpend
open ManySpend.FiniteTree ManySpend.TraceFold ManySpend.FiniteLaw ManySpend.CampaignCarrier
open ManySpend.Capacity (providerReadCap providerReadCap_eq native_read_envelope)
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiRplTr
open ManySpend.RrFinalM2 (rrTableCarrier)
open PTOP.AspisPrivacyCertificate50P (PC50 CoinCoord50)

abbrev RplWire := ManySpend2.AspisPublication.Publication

/-! ### 1. Chronological read pairs of a `HonestCall.Log` and `toLProg` -/

def logReads {Public Request Publication Ctx : Type}
    (log : HonestCall.Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Bytes) (A := State) (Ctx := Ctx)) :
    List (Bytes × State) :=
  log.filterMap fun
    | .read _ q a => some (q, a)
    | .event _ => none

theorem logReads_event {Public Request Publication Ctx : Type}
    {e} {l : HonestCall.Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Bytes) (A := State) (Ctx := Ctx)} :
    logReads (.event e :: l) = logReads l := rfl

theorem logReads_append {Public Request Publication Ctx : Type}
    (l1 l2 : HonestCall.Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Bytes) (A := State) (Ctx := Ctx)) :
    logReads (l1 ++ l2) = logReads l1 ++ logReads l2 := by
  simp [logReads, List.filterMap_append]

def toLProg {O : Type} : HonestCall.Program Bytes State O → LProgram Bytes State O
  | .done o => .done o
  | .ask q next => .ask q (fun a => toLProg (next a))

theorem eval_toLProg {O : Type} (H : Bytes → State) (p : HonestCall.Program Bytes State O) :
    (eval H (toLProg p)).1 = (progRun H p).2 ∧ (eval H (toLProg p)).2 = (progRun H p).1 := by
  induction p with
  | done o => exact ⟨rfl, rfl⟩
  | ask q next ih =>
    obtain ⟨h1, h2⟩ := ih (H q)
    exact ⟨by simp [toLProg, eval, progRun, h1], by simp [toLProg, eval, progRun, h2]⟩

theorem addrs_toLProg {O : Type} (p : HonestCall.Program Bytes State O) :
    addrs (toLProg p) = ManySpend.FiniteTree.addresses p := by
  induction p with
  | done o => rfl
  | ask q next ih =>
    simp only [toLProg, addrs_ask, ManySpend.FiniteTree.addresses]
    ext x
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨a, ha⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨a, by rwa [← ih a]⟩
    · rintro (rfl | ⟨a, ha⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨a, by rwa [ih a]⟩

theorem progRun_bind {R S : Type} (H : Bytes → State)
    (p : HonestCall.Program Bytes State R) (k : R → HonestCall.Program Bytes State S) :
    (progRun H (p.bind k)).1 = (progRun H (k (progRun H p).1)).1 ∧
    (progRun H (p.bind k)).2 = (progRun H p).2 ++ (progRun H (k (progRun H p).1)).2 := by
  induction p with
  | done r => simp [HonestCall.Program.bind, progRun]
  | ask q next ih =>
    obtain ⟨h1, h2⟩ := ih (H q)
    exact ⟨by simp [HonestCall.Program.bind, progRun, h1],
           by simp [HonestCall.Program.bind, progRun, h2]⟩

/-! ### 2. `fold` on an embedded real trace reproduces `logReads` -/

theorem fold_embed_reads {Public Request Publication Ctx R : Type}
    (H : Bytes → State) (t : Trace Public Request Publication Bytes State Ctx R)
    (s : OracleState Bytes State) (hno : s.patches = []) :
    (progRun H (fold (embed t) s)).2 = logReads (t.run H).2 := by
  induction t generalizing s with
  | done r =>
    simp [embed, fold, progRun, Trace.run, logReads]
  | mark e next ih =>
    simp only [embed, fold, Trace.run, logReads, List.filterMap_cons]
    have hb := progRun_bind H (fold (embed next) s) (fun z => .done (prepend [.inl (.event e)] z))
    rw [hb.2, progRun, List.append_nil]
    exact ih s hno
  | read o q next ih =>
    have hfp : findPatch s.patches q = none := by rw [hno]; rfl
    simp only [embed, fold, hfp, progRun, Trace.run, logReads, List.filterMap_cons]
    have hb := progRun_bind H (fold (embed (next (H q))) { s with reads := (q, o) :: s.reads })
      (fun z => .done (prepend (readJournal s o q (H q)) z))
    rw [hb.2, progRun, List.append_nil]
    congr 1
    exact ih (H q) { s with reads := (q, o) :: s.reads } hno

theorem trace_bind_reads {Public Request Publication Ctx R S : Type}
    (H : Bytes → State) (t : Trace Public Request Publication Bytes State Ctx R)
    (k : R → Trace Public Request Publication Bytes State Ctx S) :
    ((t.bind k).run H).2 = (t.run H).2 ++ ((k (t.run H).1).run H).2 ∧
    ((t.bind k).run H).1 = ((k (t.run H).1).run H).1 := by
  induction t with
  | done r => simp [Trace.bind, Trace.run]
  | mark e next ih =>
    obtain ⟨h1, h2⟩ := ih
    exact ⟨by simp [Trace.bind, Trace.run, h1], by simp [Trace.bind, Trace.run, h2]⟩
  | read o q next ih =>
    obtain ⟨h1, h2⟩ := ih (H q)
    exact ⟨by simp [Trace.bind, Trace.run, h1], by simp [Trace.bind, Trace.run, h2]⟩

theorem external_reads {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample R : Type}
    (P : Provider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (H : Bytes → State) (o : Origin) (p : HonestCall.Program Bytes State R)
    (st : Store) (ss : SimStore) :
    logReads ((external P o p st ss).run H).2 = (progRun H p).2 ∧
    ((external P o p st ss).run H).1.1 = (progRun H p).1 := by
  induction p generalizing st ss with
  | done r => simp [external, Trace.run, logReads, progRun]
  | ask q next ih =>
    obtain ⟨h1, h2⟩ := ih (H q) (P.observeRead q (H q) st) (P.simObserveRead q (H q) ss)
    simp only [external, Trace.run, progRun]
    exact ⟨by rw [show logReads (.read o q (H q) :: _) = (q, H q) :: logReads _ from rfl, h1], h2⟩

theorem lift_reads {Public Request Publication Ctx R : Type}
    (H : Bytes → State) (o : Origin) (p : HonestCall.Program Bytes State R) :
    logReads ((HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) o p).run H).2 = (progRun H p).2 ∧
    ((HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) o p).run H).1 = (progRun H p).1 := by
  induction p with
  | done r => simp [HonestCall.lift, Trace.run, logReads, progRun]
  | ask q next ih =>
    obtain ⟨h1, h2⟩ := ih (H q)
    simp only [HonestCall.lift, Trace.run, progRun]
    exact ⟨by rw [show logReads (.read o q (H q) :: _) = (q, H q) :: logReads _ from rfl, h1], h2⟩

/-! ### 3. `game .real` independence from `oracle` and `sim*Coins`, and equality with `pscheduled (cutoff n)` -/

theorem checkedCall_real_indep
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
    (P : Provider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (d1 d2 : Draw Secrets Bytes State Seed)
    (hfam : d1.family = d2.family)
    (hsc : d1.samplerCoins = d2.samplerCoins)
    (hcc : d1.codeCoins = d2.codeCoins)
    (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    checkedCall P .real d1 i c r st ss = checkedCall P .real d2 i c r st ss := by
  simp only [checkedCall, hfam, hsc, hcc]

theorem game_real_indep
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
    (P : Provider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Bytes State Ctx Seed)
    (d1 d2 : Draw Secrets Bytes State Seed)
    (hfam : d1.family = d2.family)
    (hsc : d1.samplerCoins = d2.samplerCoins)
    (hcc : d1.codeCoins = d2.codeCoins)
    (hoc : d1.ownCoins = d2.ownCoins)
    (C : Campaign Public Witness Request Publication Bytes State Ctx) :
    ∀ c st ss i j o,
      game P E .real d1 C c st ss i j o = game P E .real d2 C c st ss i j o := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih =>
    intro c st ss i j o
    simp only [game]
    congr 1; funext a; exact ih a c _ _ i j o
  | call r deliver next ih =>
    intro c st ss i j o
    simp only [game, checkedCall_real_indep P d1 d2 hfam hsc hcc]
    congr 1; funext z; congr 1; exact ih _ c z.2.1 z.2.2 (i + 1) j o
  | prove x w next ih =>
    intro c st ss i j o
    simp only [game, hoc]
    congr 1; funext z; congr 1; exact ih _ c z.2.1 z.2.2 i j (o + 1)
  | submit code next ih =>
    intro c st ss i j o
    simp only [game]
    congr 1; funext z; congr 1; funext v; congr 1; exact ih v.1 c v.2.1 v.2.2 i (j + 1) o
  | advance proposed next ih =>
    intro c st ss i j o
    simp only [game]
    congr 1; exact ih (E.contextStep c proposed) st ss i j o

theorem embed_bind {Public Request Publication Ctx R S : Type}
    (t : Trace Public Request Publication Bytes State Ctx R)
    (k : R → Trace Public Request Publication Bytes State Ctx S) :
    embed (t.bind k) = (embed t).bind (fun r => embed (k r)) := by
  induction t with
  | done r => rfl
  | mark e next ih => simp only [Trace.bind, embed, PTrace.bind, ih]
  | read o q next ih =>
    simp only [Trace.bind, embed, PTrace.bind]
    congr 1; funext a; exact ih a

theorem pscheduled_eq_embed_real
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Bytes State Ctx Seed)
    (mode : Nat → World) (d : Draw Secrets Bytes State Seed)
    (C : Campaign Public Witness Request Publication Bytes State Ctx) :
    ∀ q k n c st ss i j o,
      CampBounded q k n C →
      (∀ m, i ≤ m → m < i + n → mode m = .real) →
      pscheduled RP E mode d C c st ss i j o = embed (game RP.base E .real d C c st ss i j o) := by
  induction C with
  | stop b => intros; rfl
  | ask q0 next ih =>
    intro q k n c st ss i j o h hmode
    cases q with
    | zero => exact False.elim h
    | succ q' =>
      simp only [pscheduled, game, embed]
      congr 1; funext a; exact ih a q' k n c _ _ i j o (h a) hmode
  | call r deliver next ih =>
    intro q k n c st ss i j o h hmode
    cases n with
    | zero => exact False.elim h
    | succ n' =>
      have hmi : mode i = .real := hmode i (le_refl i) (by omega)
      simp only [pscheduled, game, embed_bind, embed, pcheckedCall, hmi]
      congr 1; funext z; congr 1
      exact ih _ q k n' c z.2.1 z.2.2 (i + 1) j o (h _) (fun m h1 h2 => hmode m (by omega) (by omega))
  | prove x w next _ =>
    intro q k n c st ss i j o h _
    exact False.elim h
  | submit code next ih =>
    intro q k n c st ss i j o h hmode
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      obtain ⟨q1, q2, _, _, hnext⟩ := h
      simp only [pscheduled, game, embed_bind, embed]
      congr 1; funext z; congr 1; funext v; congr 1
      exact ih v.1 q2 k' n c v.2.1 v.2.2 i (j + 1) o (hnext v.1) hmode
  | advance proposed next ih =>
    intro q k n c st ss i j o h hmode
    simp only [pscheduled, game, embed]
    congr 1; exact ih q k n (E.contextStep c proposed) st ss i j o h hmode

/-! ### 4. Squeeze-filtered `circleStepHit_lazy_sq` -/

def squeezeCount (tr : List (Bytes × State)) : Nat :=
  (tr.filter fun qa => decide (isSqueezeQuery qa.1)).length

private theorem classify_other_of_not_squeeze (t : Table Bytes State) (q : Bytes)
    (h : ¬ isSqueezeQuery q) : classify t q = .other := by
  unfold classify
  rw [if_neg h]

theorem circleStepHitFrom_lazy_sq {O : Type} (p : LProgram Bytes State O) :
    ∀ (Nsq : Nat) (t : Table Bytes State) (pending : List (State × CirclePoint))
      (f : LView Bytes State O → ℚ),
      (∀ H : Bytes → State, TblConsistent t H → squeezeCount (eval H p).1 ≤ Nsq) →
      (∀ u ∈ pending, u.2 ≠ R0P.SemSource.circleFallback0) →
      (∀ v, f v ≤ indicator (CircleStepHitFrom t pending v.1)) →
      lazyMean p t f ≤ ((2 * Nsq + pending.length : Nat) : ℚ) * circleCeiling := by
  induction p with
  | done o =>
    intro Nsq t pending f _ _ hf
    have h0 : indicator (CircleStepHitFrom t pending []) = 0 := by
      unfold CircleStepHitFrom indicator; simp
    have h1 : f ([], o) ≤ 0 := h0 ▸ hf ([], o)
    have h2 : (0 : ℚ) ≤ ((2 * Nsq + pending.length : Nat) : ℚ) * circleCeiling :=
      mul_nonneg (Nat.cast_nonneg _) circleCeiling_nonneg
    show f ([], o) ≤ _
    linarith
  | ask q next ih =>
    intro Nsq t pending f hc hpend hf
    by_cases hsqq : isSqueezeQuery q
    · -- `q` is a squeeze query: `Nsq` decreases by 1
      have hN : 1 ≤ Nsq := by
        have := hc (fun j => (t j).getD (Classical.arbitrary State))
          (fun j a h => by simp [h])
        simp only [eval, squeezeCount, List.filter_cons, decide_eq_true hsqq, ↓reduceIte,
          List.length_cons] at this
        omega
      have stepLen : ∀ a (H : Bytes → State), TblConsistent t H → H q = a →
          squeezeCount (eval H (next a)).1 ≤ Nsq - 1 := by
        intro a H hH hq
        have := hc H hH
        simp only [eval, hq, squeezeCount, List.filter_cons, decide_eq_true hsqq, ↓reduceIte,
          List.length_cons] at this ⊢
        omega
      cases ht : t q with
      | some a =>
        simp only [lazyMean, ht]
        have hih := ih a (Nsq - 1) t pending (fun r => f ((q, a) :: r.1, r.2))
          (fun H hH => stepLen a H hH (hH q a ht)) hpend
          (fun r => by
            have hr := hf ((q, a) :: r.1, r.2)
            simpa only [CircleStepHitFrom, ht] using hr)
        have hmono : ((2 * (Nsq - 1) + pending.length : Nat) : ℚ) ≤
            ((2 * Nsq + pending.length : Nat) : ℚ) := by
          exact_mod_cast (show 2 * (Nsq - 1) + pending.length ≤ 2 * Nsq + pending.length by omega)
        exact hih.trans (mul_le_mul_of_nonneg_right hmono circleCeiling_nonneg)
      | none =>
        -- Reuse `circleStepHitFrom_lazy` on a 1-step wrapper? Even simpler: identical 3-way split!
        -- Wait: we can delegate directly to the exact same step-by-step arithmetic.
        simp only [lazyMean, ht]
        have hconsPut : ∀ a (H : Bytes → State),
            TblConsistent (put t q a) H → TblConsistent t H ∧ H q = a := by
          intro a H hH
          refine ⟨fun j b hj => hH j b ?_, hH q a (by simp [put])⟩
          have hjne : j ≠ q := fun h => by subst h; rw [ht] at hj; cases hj
          simp [put, hjne, hj]
        have hnext_pend : ∀ a, ¬ stepHit t pending q a →
            ∀ u ∈ stepNextPending t pending q a, u.2 ≠ R0P.SemSource.circleFallback0 := by
          intro a hnot u hu
          unfold stepNextPending at hu
          unfold stepHit at hnot
          cases hcls : classify t q with
          | role25 a25 =>
            simp only [hcls] at hu
            exact hpend u (List.mem_filter.mp hu).1
          | role26 a25 =>
            simp only [hcls] at hu hnot
            cases hsq : t (squeeze (bytes a25)) with
            | some b25 =>
              simp only [hsq] at hu
              exact hpend u hu
            | none =>
              simp only [hsq] at hu hnot
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact hnot
              · exact hpend u hu'
          | other =>
            simp only [hcls] at hu
            exact hpend u hu
        have hih_nohit : ∀ a, ¬ stepHit t pending q a →
            lazyMean (next a) (put t q a) (fun r => f ((q, a) :: r.1, r.2)) ≤
              ((2 * (Nsq - 1) + (stepNextPending t pending q a).length : Nat) : ℚ) * circleCeiling := by
          intro a hnot
          refine ih a (Nsq - 1) (put t q a) (stepNextPending t pending q a)
            (fun r => f ((q, a) :: r.1, r.2)) ?_ (hnext_pend a hnot) ?_
          · intro H hH
            have ⟨hHt, hHq⟩ := hconsPut a H hH
            exact stepLen a H hHt hHq
          · intro r
            have hr := hf ((q, a) :: r.1, r.2)
            simp only [CircleStepHitFrom, ht, hnot, false_or] at hr
            exact hr
        have hle_one : ∀ a, lazyMean (next a) (put t q a) (fun r => f ((q, a) :: r.1, r.2)) ≤ 1 := by
          intro a
          exact lazyMean_le_one (next a) _ _ (fun r => (hf _).trans (indicator_le_one _))
        have hmean_ind : ∀ (P : State → Prop) (c : ℚ), 0 ≤ c → ∀ g : State → ℚ,
            (∀ a, g a ≤ if P a then 1 else c) →
            mean g ≤ mean (fun a => indicator (P a)) + c := by
          intro P c hc0 g hg
          have h1 : mean g ≤ mean (fun a => indicator (P a) + c) := by
            unfold mean
            apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
            have ha := hg a
            unfold indicator
            split_ifs at ha ⊢ <;> linarith
          have hadd : mean (fun a => indicator (P a) + c) =
              mean (fun a => indicator (P a)) + c := by
            unfold mean
            rw [Finset.sum_add_distrib, add_div]
            congr 1
            simp
          linarith
        cases hcls : classify t q with
        | role25 a25 =>
          let M := (pending.filter (fun u => decide (u.1 = a25))).length
          let R := (pending.filter (fun u => decide (u.1 ≠ a25))).length
          have hMR : R + M = pending.length := by
            dsimp only [R, M]
            clear * -
            induction pending with
            | nil => simp
            | cons u us ih =>
              rw [List.filter_cons, List.filter_cons]
              by_cases h : u.1 = a25
              · have h1 : decide (u.1 ≠ a25) = false := decide_eq_false (not_not.mpr h)
                have h2 : decide (u.1 = a25) = true := decide_eq_true h
                rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
              · have h1 : decide (u.1 ≠ a25) = true := decide_eq_true h
                have h2 : decide (u.1 = a25) = false := decide_eq_false h
                rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          let c : ℚ := ((2 * (Nsq - 1) + R : Nat) : ℚ) * circleCeiling
          have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) circleCeiling_nonneg
          have hbound : mean (fun a => lazyMean (next a) (put t q a)
              (fun r => f ((q, a) :: r.1, r.2))) ≤
              mean (fun a => indicator (stepHit t pending q a)) + c := by
            apply hmean_ind (stepHit t pending q) c hc0
            intro a
            split_ifs with hhit
            · exact hle_one a
            · have h1 := hih_nohit a hhit
              simpa only [stepNextPending, hcls, c, R] using h1
          have hmass : mean (fun a => indicator (stepHit t pending q a)) ≤
              (1 + (M : ℚ)) * circleCeiling := by
            have hind_iff : ∀ {P Q : Prop}, (P ↔ Q) → indicator P = indicator Q := by
              intro P Q h; unfold indicator
              by_cases hp : P
              · simp [hp, h.mp hp]
              · simp [hp, mt h.mpr hp]
            have heq : ∀ a : State, indicator (stepHit t pending q a) = indicator (
                R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1 ∨
                ∃ u ∈ pending, u.1 = a25 ∧ R0P.SemSource.circleSample0 a = u.2) := by
              intro a; exact hind_iff (by simp only [stepHit, hcls])
            rw [mean_congr heq]
            let matched := (pending.filter (fun u => decide (u.1 = a25))).map Prod.snd
            have hmatch_ne : ∀ z ∈ matched, z ≠ R0P.SemSource.circleFallback0 := by
              intro z hz
              rcases List.mem_map.mp hz with ⟨u, hu, rfl⟩
              exact hpend u (List.mem_filter.mp hu).1
            have hiff : ∀ a : State,
                (∃ u ∈ pending, u.1 = a25 ∧ R0P.SemSource.circleSample0 a = u.2) ↔
                (∃ z ∈ matched, R0P.SemSource.circleSample0 a = z) := by
              intro a
              constructor
              · rintro ⟨u, hu, heq1, heq2⟩
                exact ⟨u.2, List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, by simp [heq1]⟩, rfl⟩, heq2⟩
              · rintro ⟨z, hz, heq'⟩
                rcases List.mem_map.mp hz with ⟨u, hu, rfl⟩
                have huf := List.mem_filter.mp hu
                exact ⟨u, huf.1, of_decide_eq_true huf.2, heq'⟩
            have hind_or : ∀ (P Q : Prop), indicator (P ∨ Q) ≤ indicator P + indicator Q := by
              intro P Q; unfold indicator; by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]
            have hlist : ∀ (zs : List CirclePoint),
                (∀ z ∈ zs, z ≠ R0P.SemSource.circleFallback0) →
                mean (fun s : State => indicator (∃ z ∈ zs, R0P.SemSource.circleSample0 s = z)) ≤
                  (zs.length : ℚ) * circleCeiling := by
              intro zs
              induction zs with
              | nil =>
                intro _; unfold mean indicator; simp
              | cons z rest ihz =>
                intro hzs
                have h1 : mean (fun s : State => indicator (∃ w ∈ z :: rest, R0P.SemSource.circleSample0 s = w)) ≤
                    mean (fun s : State => indicator (R0P.SemSource.circleSample0 s = z) +
                      indicator (∃ w ∈ rest, R0P.SemSource.circleSample0 s = w)) := by
                  unfold mean
                  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => ?_) (Nat.cast_nonneg _)
                  have hmem : (∃ w ∈ z :: rest, R0P.SemSource.circleSample0 s = w) ↔
                      (R0P.SemSource.circleSample0 s = z ∨ ∃ w ∈ rest, R0P.SemSource.circleSample0 s = w) := by
                    simp
                  rw [hind_iff hmem]
                  exact hind_or _ _
                have hadd : mean (fun s : State => indicator (R0P.SemSource.circleSample0 s = z) +
                      indicator (∃ w ∈ rest, R0P.SemSource.circleSample0 s = w)) =
                    mean (fun s : State => indicator (R0P.SemSource.circleSample0 s = z)) +
                    mean (fun s : State => indicator (∃ w ∈ rest, R0P.SemSource.circleSample0 s = w)) := by
                  unfold mean; rw [Finset.sum_add_distrib, add_div]
                have ha := circleSample0_atom_le z (hzs z (List.mem_cons_self ..))
                have hb := ihz (fun w hw => hzs w (List.mem_cons_of_mem z hw))
                rw [hadd] at h1
                have hlen : ((z :: rest).length : ℚ) * circleCeiling =
                    circleCeiling + (rest.length : ℚ) * circleCeiling := by
                  simp [List.length_cons]; ring
                linarith
            have hsplit : mean (fun a : State => indicator (
                R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1 ∨
                ∃ u ∈ pending, u.1 = a25 ∧ R0P.SemSource.circleSample0 a = u.2)) ≤
                mean (fun a : State => indicator (R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1)) +
                mean (fun a : State => indicator (∃ z ∈ matched, R0P.SemSource.circleSample0 a = z)) := by
              have hle : mean (fun a : State => indicator (
                  R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1 ∨
                  ∃ u ∈ pending, u.1 = a25 ∧ R0P.SemSource.circleSample0 a = u.2)) ≤
                  mean (fun a : State =>
                    indicator (R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1) +
                    indicator (∃ z ∈ matched, R0P.SemSource.circleSample0 a = z)) := by
                unfold mean
                apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
                have hor : (R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1 ∨
                    ∃ u ∈ pending, u.1 = a25 ∧ R0P.SemSource.circleSample0 a = u.2) ↔
                    (R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1 ∨
                    ∃ z ∈ matched, R0P.SemSource.circleSample0 a = z) := or_congr_right (hiff a)
                rw [hind_iff hor]
                exact hind_or _ _
              have hadd : mean (fun a : State =>
                    indicator (R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1) +
                    indicator (∃ z ∈ matched, R0P.SemSource.circleSample0 a = z)) =
                  mean (fun a : State => indicator (R0P.SemSource.circleSample0 a = R0P.SemSource.circleFallback1)) +
                  mean (fun a : State => indicator (∃ z ∈ matched, R0P.SemSource.circleSample0 a = z)) := by
                unfold mean; rw [Finset.sum_add_distrib, add_div]
              linarith
            have h2 := circleSample0_atom_le R0P.SemSource.circleFallback1 (Ne.symm R0P.SemSource.circleFallback_ne)
            have h3 := hlist matched hmatch_ne
            have hmlen : (matched.length : ℚ) = (M : ℚ) := by simp [matched, M]
            rw [hmlen] at h3
            nlinarith
          have harith : (1 + (M : ℚ)) * circleCeiling + c ≤
              ((2 * Nsq + pending.length : Nat) : ℚ) * circleCeiling := by
            have hnat : 1 + M + (2 * (Nsq - 1) + R) ≤ 2 * Nsq + pending.length := by omega
            have hq : (1 : ℚ) + (M : ℚ) + ((2 * (Nsq - 1) + R : Nat) : ℚ) ≤
                ((2 * Nsq + pending.length : Nat) : ℚ) := by exact_mod_cast hnat
            have hadd : (1 + (M : ℚ)) * circleCeiling + ((2 * (Nsq - 1) + R : Nat) : ℚ) * circleCeiling =
                ((1 : ℚ) + (M : ℚ) + ((2 * (Nsq - 1) + R : Nat) : ℚ)) * circleCeiling := by ring
            change (1 + (M : ℚ)) * circleCeiling + ((2 * (Nsq - 1) + R : Nat) : ℚ) * circleCeiling ≤ _
            rw [hadd]
            exact mul_le_mul_of_nonneg_right hq circleCeiling_nonneg
          exact le_trans hbound (le_trans (add_le_add hmass (le_refl c)) harith)
        | role26 a25 =>
          cases hsq : t (squeeze (bytes a25)) with
          | some b25 =>
            let c : ℚ := ((2 * (Nsq - 1) + pending.length : Nat) : ℚ) * circleCeiling
            have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) circleCeiling_nonneg
            have hbound : mean (fun a => lazyMean (next a) (put t q a)
                (fun r => f ((q, a) :: r.1, r.2))) ≤
                mean (fun a => indicator (stepHit t pending q a)) + c := by
              apply hmean_ind (stepHit t pending q) c hc0
              intro a
              split_ifs with hhit
              · exact hle_one a
              · have h1 := hih_nohit a hhit
                simpa only [stepNextPending, hcls, hsq, c] using h1
            have hmass : mean (fun a => indicator (stepHit t pending q a)) ≤ circleCeiling := by
              simp only [stepHit, hcls, hsq]
              by_cases hne : R0P.SemSource.circleSample0 b25 = R0P.SemSource.circleFallback1
              · have h0 : (fun a : State => indicator (
                    R0P.SemSource.circleSample0 b25 ≠ R0P.SemSource.circleFallback1 ∧
                    R0P.SemSource.circleSample1 a = R0P.SemSource.circleSample0 b25)) = fun _ => 0 := by
                  funext a; unfold indicator; simp [hne]
                rw [h0]; unfold mean; simp [circleCeiling_nonneg]
              · have heq : ∀ a : State, indicator (
                    R0P.SemSource.circleSample0 b25 ≠ R0P.SemSource.circleFallback1 ∧
                    R0P.SemSource.circleSample1 a = R0P.SemSource.circleSample0 b25) =
                    indicator (R0P.SemSource.circleSample1 a = R0P.SemSource.circleSample0 b25) := by
                  intro a; unfold indicator; simp [hne]
                rw [mean_congr heq]
                exact circleSample1_atom_le _ hne
            have harith : circleCeiling + c ≤ ((2 * Nsq + pending.length : Nat) : ℚ) * circleCeiling := by
              have hnat : 1 + (2 * (Nsq - 1) + pending.length) ≤ 2 * Nsq + pending.length := by omega
              have hq : (1 : ℚ) + ((2 * (Nsq - 1) + pending.length : Nat) : ℚ) ≤
                  ((2 * Nsq + pending.length : Nat) : ℚ) := by exact_mod_cast hnat
              dsimp only [c]; nlinarith [circleCeiling_nonneg]
            linarith
          | none =>
            let c : ℚ := ((2 * (Nsq - 1) + (pending.length + 1) : Nat) : ℚ) * circleCeiling
            have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) circleCeiling_nonneg
            have hbound : mean (fun a => lazyMean (next a) (put t q a)
                (fun r => f ((q, a) :: r.1, r.2))) ≤
                mean (fun a => indicator (stepHit t pending q a)) + c := by
              apply hmean_ind (stepHit t pending q) c hc0
              intro a
              split_ifs with hhit
              · exact hle_one a
              · have h1 := hih_nohit a hhit
                simpa only [stepNextPending, hcls, hsq, List.length_cons, c] using h1
            have hmass : mean (fun a => indicator (stepHit t pending q a)) ≤ circleCeiling := by
              simp only [stepHit, hcls, hsq]
              exact circleSample1_atom_le R0P.SemSource.circleFallback0 R0P.SemSource.circleFallback_ne
            have harith : circleCeiling + c ≤ ((2 * Nsq + pending.length : Nat) : ℚ) * circleCeiling := by
              have hnat : 1 + (2 * (Nsq - 1) + (pending.length + 1)) = 2 * Nsq + pending.length := by omega
              have hq : (1 : ℚ) + ((2 * (Nsq - 1) + (pending.length + 1) : Nat) : ℚ) =
                  ((2 * Nsq + pending.length : Nat) : ℚ) := by exact_mod_cast hnat
              dsimp only [c]; nlinarith [circleCeiling_nonneg]
            linarith
        | other =>
          let c : ℚ := ((2 * (Nsq - 1) + pending.length : Nat) : ℚ) * circleCeiling
          have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) circleCeiling_nonneg
          have hbound : mean (fun a => lazyMean (next a) (put t q a)
              (fun r => f ((q, a) :: r.1, r.2))) ≤
              mean (fun a => indicator (stepHit t pending q a)) + c := by
            apply hmean_ind (stepHit t pending q) c hc0
            intro a
            split_ifs with hhit
            · exact hle_one a
            · have h1 := hih_nohit a hhit
              simpa only [stepNextPending, hcls, c] using h1
          have hmass : mean (fun a => indicator (stepHit t pending q a)) = 0 := by
            simp only [stepHit, hcls]; unfold mean indicator; simp
          have harith : c ≤ ((2 * Nsq + pending.length : Nat) : ℚ) * circleCeiling := by
            have hnat : 2 * (Nsq - 1) + pending.length ≤ 2 * Nsq + pending.length := by omega
            have hq : ((2 * (Nsq - 1) + pending.length : Nat) : ℚ) ≤
                ((2 * Nsq + pending.length : Nat) : ℚ) := by exact_mod_cast hnat
            dsimp only [c]; nlinarith [circleCeiling_nonneg]
          linarith
    · -- `q` is NOT a squeeze query: `classify t q = .other`, `stepHit = False`, `Nsq` unchanged!
      have stepLen : ∀ a (H : Bytes → State), TblConsistent t H → H q = a →
          squeezeCount (eval H (next a)).1 ≤ Nsq := by
        intro a H hH hq
        have := hc H hH
        simp only [eval, hq, squeezeCount, List.filter_cons, decide_eq_false hsqq,
          Bool.false_eq_true, ↓reduceIte] at this
        exact this
      cases ht : t q with
      | some a =>
        simp only [lazyMean, ht]
        exact ih a Nsq t pending (fun r => f ((q, a) :: r.1, r.2))
          (fun H hH => stepLen a H hH (hH q a ht)) hpend
          (fun r => by
            have hr := hf ((q, a) :: r.1, r.2)
            simpa only [CircleStepHitFrom, ht] using hr)
      | none =>
        simp only [lazyMean, ht]
        have hcls : classify t q = .other := classify_other_of_not_squeeze t q hsqq
        have hconsPut : ∀ a (H : Bytes → State),
            TblConsistent (put t q a) H → TblConsistent t H ∧ H q = a := by
          intro a H hH
          refine ⟨fun j b hj => hH j b ?_, hH q a (by simp [put])⟩
          have hjne : j ≠ q := fun h => by subst h; rw [ht] at hj; cases hj
          simp [put, hjne, hj]
        have hpt : ∀ a : State,
            lazyMean (next a) (put t q a) (fun r => f ((q, a) :: r.1, r.2)) ≤
              ((2 * Nsq + pending.length : Nat) : ℚ) * circleCeiling := by
          intro a
          refine ih a Nsq (put t q a) pending (fun r => f ((q, a) :: r.1, r.2)) ?_ hpend ?_
          · intro H hH
            have ⟨hHt, hHq⟩ := hconsPut a H hH
            exact stepLen a H hHt hHq
          · intro r
            have hr := hf ((q, a) :: r.1, r.2)
            simpa only [CircleStepHitFrom, ht, stepHit, stepNextPending, hcls, false_or] using hr
        unfold mean
        have hsum : ∑ a : State, lazyMean (next a) (put t q a) (fun r => f ((q, a) :: r.1, r.2)) ≤
            ∑ _a : State, (((2 * Nsq + pending.length : Nat) : ℚ) * circleCeiling) :=
          Finset.sum_le_sum fun a _ => hpt a
        have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (Fintype.card State))
        have hconst : (∑ _a : State, (((2 * Nsq + pending.length : Nat) : ℚ) * circleCeiling)) /
            (Fintype.card State : ℚ) = ((2 * Nsq + pending.length : Nat) : ℚ) * circleCeiling := by
          simp
        linarith

theorem circleStepHit_lazy_sq {O : Type} (p : LProgram Bytes State O) (Nsq : Nat)
    (hN : ∀ H : Bytes → State, squeezeCount (eval H p).1 ≤ Nsq) :
    lazyMean p emptyTable (fun v => indicator (CircleStepHit v.1)) ≤
      (Nsq : ℚ) * (2 * circleCeiling) := by
  have h := circleStepHitFrom_lazy_sq p Nsq emptyTable [] (fun v => indicator (CircleStepHit v.1))
    (fun H _ => hN H) (by simp) (fun _ => le_rfl)
  simp only [List.length_nil, add_zero, Nat.cast_mul, Nat.cast_ofNat] at h
  linarith

/-! ### 5. Real campaign as ONE `LProgram`, `Ntot` bound, carrier coverage, and `lawInd` transfer -/

section RealCampaign

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Total chronological read cap for a real campaign in `InClass b` using
`MultiTable.provider` (`providerReadCap = 28423216` reads per honest call)
and `modelEnvT` (`1111` reads per submission). -/
def realNtot (b : HonestCall.Budget) : Nat :=
  b.work + b.calls * providerReadCap + b.submissions * 1111

/-- The real run of a campaign `C` as ONE `LProgram Bytes State _` for fixed coins `d`. -/
def realProg
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (d : Draw Unit Bytes State (MultiTable.Seed rows)) :
    LProgram Bytes State
      (PRun AspisRR.Public ManySpend.Request RplWire Bytes State Unit (Bool × WalletStore × WalletStore)) :=
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  toLProg (fold (embed (game RP.base Env .real d C () RP.base.initial RP.base.simInitial 0 0 0))
    OracleState.empty)

theorem eval_realProg_reads
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (d : Draw Unit Bytes State (MultiTable.Seed rows)) (H : Bytes → State) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    (eval H (realProg rows fallback entry side initial simInitial cost charges serialize exposed
      D parse C d)).1 =
      logReads (realLog RP Env () C { d with oracle := H }) := by
  dsimp only [realProg, realLog, execution]
  rw [(eval_toLProg H _).1, fold_embed_reads H _ OracleState.empty rfl]
  rw [game_real_indep _ _ d { d with oracle := H } rfl rfl rfl rfl]

private theorem progReadsBounded_len {O : Type} (H : Bytes → State) :
    ∀ (q : Nat) (p : HonestCall.Program Bytes State O),
      ProgReadsBounded q p → (progRun H p).2.length ≤ q := by
  intro q p
  induction p generalizing q with
  | done o => intro _; simp [progRun]
  | ask a next ih =>
    intro h
    cases q with
    | zero => exact False.elim h
    | succ q' =>
      simp only [progRun, List.length_cons]
      have := ih (H a) q' (h (H a))
      omega

private theorem multiTable_checkedCall_real_len
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (d : Draw Unit Bytes State (MultiTable.Seed rows)) (H : Bytes → State)
    (i : Nat) (c : Unit) (r : ManySpend.Request) (st ss : WalletStore) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    (logReads ((checkedCall RP.base .real d i c r st ss).run H).2).length ≤ providerReadCap := by
  cases c
  dsimp only [checkedCall]
  split_ifs
  · simp only [Trace.run, logReads, List.filterMap_cons]
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    have hb1 := trace_bind_reads H (phaseCall (RP.base.honest d.family) (.sampler i) (.code i) i () r
      (RP.base.publicOf d.family () r) st (d.samplerCoins i) (d.codeCoins i)) (fun z => .done (z.1, z.2, ss))
    rw [hb1.1, Trace.run, List.append_nil]
    simp only [phaseCall, Trace.run, List.filterMap_cons]
    have hb2 := trace_bind_reads H
      (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := RplWire) (Ctx := Unit) (.sampler i)
        ((RP.base.honest d.family).sampler i () r (RP.base.publicOf d.family () r) st (d.samplerCoins i)))
      (fun z => .mark (.codeStarts i) (HonestCall.lift (Public := AspisRR.Public)
        (Request := ManySpend.Request) (Publication := RplWire) (Ctx := Unit) (.code i)
        ((RP.base.honest d.family).code i () r (RP.base.publicOf d.family () r) z.1 z.2 (d.codeCoins i))))
    rw [hb2.1]
    change (logReads (_ ++ _)).length ≤ providerReadCap
    rw [logReads_append]
    have hsamp : ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := RplWire) (Ctx := Unit) (.sampler i)
        (.done ((d.samplerCoins i).realCoins, st))).run H) =
        (((d.samplerCoins i).realCoins, st), []) := rfl
    simp only [RP, MultiTable.provider, HonestCall.Provider.honest, hsamp]
    rw [show logReads [] = [] from rfl, List.nil_append]
    simp only [Trace.run]
    change (logReads ((Trace.run H (HonestCall.lift (Public := AspisRR.Public)
      (Request := ManySpend.Request) (Publication := RplWire) (Ctx := Unit) (.code i) _)).2)).length ≤ providerReadCap
    erw [ManySpend.PublicProvider.nativeCode_run]
    have hmap : ∀ (l : List (Bytes × State)),
        (logReads (l.map (fun qa => HonestCall.Entry.read (Public := AspisRR.Public)
          (Request := ManySpend.Request) (Publication := RplWire) (Ctx := Unit)
          (.code i) qa.1 qa.2))).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons hd tl ih => simp [logReads, ih]
    rw [hmap]
    exact native_read_envelope H _ st.nonces
  · simp [Trace.run, logReads]

private theorem game_real_reads_le_campBounded
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (d : Draw Unit Bytes State (MultiTable.Seed rows)) (H : Bytes → State)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    ∀ q k n c st ss i j o, CampBounded q k n C →
      (logReads ((game RP.base Env .real d C c st ss i j o).run H).2).length ≤
        q + n * providerReadCap + k * 1111 := by
  dsimp only
  induction C with
  | stop b =>
    intro q k n c st ss i j o _
    simp [game, Trace.run, logReads]
  | ask q0 next ih =>
    intro q k n c st ss i j o h
    cases q with
    | zero => exact False.elim h
    | succ q' =>
      let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
      simp only [game, Trace.run]
      rw [show logReads (.read .requester q0 (H q0) :: _) = (q0, H q0) :: logReads _ from rfl,
        List.length_cons]
      have hrec := ih (H q0) q' k n c (RP.base.observeRead q0 (H q0) st)
        (RP.base.simObserveRead q0 (H q0) ss) i j o (h (H q0))
      dsimp only [RP] at hrec
      omega
  | call r deliver next ih =>
    intro q k n c st ss i j o h
    cases n with
    | zero => exact False.elim h
    | succ n' =>
      simp only [game]
      rw [(trace_bind_reads H _ _).1, logReads_append, List.length_append]
      have hc := multiTable_checkedCall_real_len rows fallback entry side initial simInitial
        cost charges serialize exposed d H i c r st ss
      dsimp only at hc
      simp only [Trace.run]
      rw [logReads_event]
      set z := (checkedCall (MultiTable.provider rows fallback entry side initial simInitial
        cost charges serialize exposed).base .real d i c r st ss).run H
      have hrec := ih (if deliver then some z.1.1 else none) q k n' c z.1.2.1 z.1.2.2
        (i + 1) j o (h (if deliver then some z.1.1 else none))
      have hmul : (n' + 1) * providerReadCap = providerReadCap + n' * providerReadCap := by ring
      exact le_trans (Nat.add_le_add hc hrec) (by omega)
  | prove x w next _ =>
    intro q k n c st ss i j o h
    exact False.elim h
  | submit code next ih =>
    intro q k n c st ss i j o h
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      obtain ⟨q1, q2, hq12, hcode, hnext⟩ := h
      simp only [game]
      rw [(trace_bind_reads H _ _).1, logReads_append, List.length_append]
      set z1 := (external (MultiTable.provider rows fallback entry side initial simInitial
        cost charges serialize exposed).base .requester code st ss).run H
      have h1 := external_reads (MultiTable.provider rows fallback entry side initial simInitial
        cost charges serialize exposed).base H .requester code st ss
      rw [h1.1]
      have hlen1 : (progRun H code).2.length ≤ q1 := progReadsBounded_len H q1 code hcode
      rw [(trace_bind_reads H _ _).1, logReads_append, List.length_append]
      set z2 := (external (MultiTable.provider rows fallback entry side initial simInitial
        cost charges serialize exposed).base (.verifier j)
        ((modelEnvT (F := F) (MultiTable.Seed rows) D parse).verify z1.1.1) z1.1.2.1 z1.1.2.2).run H
      have h2 := external_reads (MultiTable.provider rows fallback entry side initial simInitial
        cost charges serialize exposed).base H (.verifier j)
        ((modelEnvT (F := F) (MultiTable.Seed rows) D parse).verify z1.1.1) z1.1.2.1 z1.1.2.2
      rw [h2.1]
      have hlen2 : (progRun H ((modelEnvT (F := F) (MultiTable.Seed rows) D parse).verify z1.1.1)).2.length ≤ 1111 :=
        verifyI_reads_le_1111 D (ManySpend.RplPrem.toInput parse z1.1.1) H
      simp only [Trace.run]
      rw [logReads_event]
      have hrec := ih z2.1.1 q2 k' n c z2.1.2.1 z2.1.2.2 i (j + 1) o (hnext z2.1.1)
      have hmul : (k' + 1) * 1111 = 1111 + k' * 1111 := by ring
      exact le_trans (Nat.add_le_add hlen1 (Nat.add_le_add hlen2 hrec)) (by omega)
  | advance proposed next ih =>
    intro q k n c st ss i j o h
    simp only [game, Trace.run, logReads, List.filterMap_cons]
    exact ih q k n _ st ss i j o h

theorem realProg_reads_le
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C)
    (d : Draw Unit Bytes State (MultiTable.Seed rows)) (H : Bytes → State) :
    (eval H (realProg rows fallback entry side initial simInitial cost charges serialize exposed
      D parse C d)).1.length ≤ realNtot b := by
  rw [eval_realProg_reads]
  exact game_real_reads_le_campBounded rows fallback entry side initial simInitial cost charges
    serialize exposed D parse { d with oracle := H } H C b.work b.submissions b.calls ()
    initial simInitial 0 0 0 hC

/-! ### 6. `rrTableCarrier` covers `realProg` via `MultiCampaign.commonCarrier` at `j = b.calls` -/

private theorem mem_bind_fst' {α β : Type} (L : HonestCall.Law α) (f : α → HonestCall.Law β)
    (b : β) :
    b ∈ (ManySpend.FiniteLaw.bind L f).weights.map Prod.fst ↔
      ∃ a ∈ L.weights.map Prod.fst, b ∈ (f a).weights.map Prod.fst := by
  change b ∈ (L.weights.flatMap (fun z => (f z.1).weights.map (fun y => (y.1, z.2 * y.2)))).map Prod.fst ↔ _
  simp only [List.mem_map, List.mem_flatMap, Prod.exists]
  constructor
  · rintro ⟨_, w, ⟨x, wx, hx, y', wy, hy, hEq⟩, rfl⟩
    injection hEq with h1 _
    subst h1
    exact ⟨x, ⟨x, wx, hx, rfl⟩, y', wy, hy, rfl⟩
  · rintro ⟨_, ⟨x, wx, hx, rfl⟩, y', wy, hy, hEq⟩
    exact ⟨y', wx * wy, ⟨x, wx, hx, y', wy, hy, rfl⟩, hEq⟩

private theorem mem_push_fst' {α β : Type} (L : HonestCall.Law α) (f : α → β) (b : β) :
    b ∈ (ManySpend.FiniteLaw.push L f).weights.map Prod.fst ↔
      ∃ a ∈ L.weights.map Prod.fst, f a = b := by
  simp only [ManySpend.FiniteLaw.push, List.mem_map]
  constructor
  · rintro ⟨⟨b', w⟩, ⟨⟨a, wa⟩, ha, heq⟩, rfl⟩
    simp only [Prod.mk.injEq] at heq
    exact ⟨a, ⟨(a, wa), ha, rfl⟩, heq.1⟩
  · rintro ⟨a, ⟨⟨a', wa⟩, ha, rfl⟩, rfl⟩
    exact ⟨(f a', wa), ⟨(a', wa), ha, rfl⟩, rfl⟩

theorem addrs_realProg_subset_rrTableCarrier
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (pad : Input) (rest : ManySpend.MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C)
    (d : Draw Unit Bytes State (MultiTable.Seed rows))
    (hd : d ∈ (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
      (ManySpend.PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst) :
    addrs (realProg rows fallback entry side initial simInitial cost charges serialize exposed
      D parse C d) ⊆
      rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
        D parse pad rest b C := by
  let P := MultiTable.protocols rows
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
  rw [MultiRpl.lawInd, mem_bind_fst'] at hd
  obtain ⟨table, _, hd2⟩ := hd
  rw [mem_bind_fst'] at hd2
  obtain ⟨real, hreal, hd3⟩ := hd2
  rw [mem_push_fst'] at hd3
  obtain ⟨sim, _, rfl⟩ := hd3
  have hreal_supp : real ∈ support (ManySpend.PublicSampler.tapeLaw (Multi.tableSeedLaw P wallet) b.calls) := by
    simpa [support] using hreal
  -- `cutoff b.calls m = .real` whenever `m < b.calls`
  have hgame : game RP.base Env .real (MultiRpl.drawOfInd P dom b.calls rest table real sim)
      C () RP.base.initial RP.base.simInitial 0 0 0 =
      game RP.base Env .real (ManySpend.MultiCampaign.drawOracle P b.calls rest real rest.outside)
      C () RP.base.initial RP.base.simInitial 0 0 0 :=
    game_real_indep RP.base Env _ _
      (by simp [MultiRpl.drawOfInd, MultiCampaign.drawOf_oracle, MultiCampaign.drawOracle])
      (by simp [MultiRpl.drawOfInd, MultiCampaign.drawOf_oracle, MultiCampaign.drawOracle])
      (by simp [MultiRpl.drawOfInd, MultiCampaign.drawOf_oracle, MultiCampaign.drawOracle])
      (by simp [MultiRpl.drawOfInd, MultiCampaign.drawOf_oracle, MultiCampaign.drawOracle])
      C () _ _ 0 0 0
  have hpsch : pscheduled RP Env (HonestCall.cutoff b.calls)
      (ManySpend.MultiCampaign.drawOracle P b.calls rest real rest.outside)
      C () RP.base.initial RP.base.simInitial 0 0 0 =
      embed (game RP.base Env .real (ManySpend.MultiCampaign.drawOracle P b.calls rest real rest.outside)
        C () RP.base.initial RP.base.simInitial 0 0 0) :=
    pscheduled_eq_embed_real RP Env (HonestCall.cutoff b.calls) _ C
      b.work b.submissions b.calls () _ _ 0 0 0 hC
      (fun k _ hk => by unfold HonestCall.cutoff; simp [show k < b.calls by omega])
  have haddrs_eq : addrs (realProg rows fallback entry side initial simInitial cost charges serialize
      exposed D parse C (MultiRpl.drawOfInd P dom b.calls rest table real sim)) =
      ManySpend.FiniteTree.addresses (program RP Env (fun _ => HonestCall.cutoff b.calls)
        (fun other => ManySpend.MultiCampaign.drawOracle P b.calls rest other rest.outside) C () real) := by
    unfold realProg program
    dsimp only at hgame hpsch ⊢
    rw [addrs_toLProg, hgame, ← hpsch]
    have hdec : (fun a b : Bytes => instDecidableEqList a b) =
        (fun a b : Bytes => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
    exact congrArg ManySpend.FiniteTree.addresses
      (congrFun (congrFun (congrArg (@ManySpend.TraceFold.fold AspisRR.Public ManySpend.Request
        RplWire Bytes State Unit (Bool × WalletStore × WalletStore)) hdec) _) _)
  rw [haddrs_eq]
  have hsub1 : ManySpend.FiniteTree.addresses (program RP Env (fun _ => HonestCall.cutoff b.calls)
      (fun other => ManySpend.MultiCampaign.drawOracle P b.calls rest other rest.outside) C () real) ⊆
      ManySpend.MultiCampaign.commonCarrier P RP Env b.calls rest wallet
        (ManySpend.MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed
          Env b.calls rest C) C :=
    hybridCarrier_queries RP Env
      (ManySpend.PublicSampler.tapeLaw (Multi.tableSeedLaw P wallet) b.calls)
      (ManySpend.MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed
        Env b.calls rest C)
      (fun j : Fin (b.calls + 1) => HonestCall.cutoff j.val)
      (fun other => ManySpend.MultiCampaign.drawOracle P b.calls rest other rest.outside)
      C () real hreal_supp ⟨b.calls, Nat.lt_succ_self b.calls⟩
  have hsub2 : ManySpend.MultiCampaign.commonCarrier P RP Env b.calls rest wallet
      (ManySpend.MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed
        Env b.calls rest C) C ⊆
      rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
        D parse pad rest b C := by
    unfold rrTableCarrier
    exact Finset.Subset.trans Finset.subset_union_right
      (AspisRR.TableGlue.extra_subset_of_tableFullCarrier _ _ _ Finset.Subset.rfl)
  exact hsub1.trans hsub2

/-! ### 7. Transfer of `BinCombinedMerkleCollision.mass` and `circleStepHit_lazy` to `lawInd.mass` -/

private theorem oracleLawInd_realizesLazyFor_table
    (rows : Fin m → Multi.Row pivot F E)
    (dom : Finset Bytes) (rest : ManySpend.MultiCampaign.Rest (MultiTable.protocols rows))
    {O : Type} (p : LProgram Bytes State O) (hsub : addrs p ⊆ dom) :
    RealizesLazyFor (MultiRpl.oracleLawInd (MultiTable.protocols rows) dom rest) p := by
  rw [MultiRpl.oracleLawInd_eq_uniformTableOracleLaw (MultiTable.protocols rows) rest dom]
  exact AspisRR.TableEnv.uniformTableOracleLaw_realizesLazyFor dom rest.outside p hsub

private theorem firstReads_le_length' (t : Table Bytes State) (tr : List (Bytes × State)) :
    firstReads t tr ≤ tr.length := by
  induction tr generalizing t with
  | nil => simp [firstReads]
  | cons qa rest ih =>
    rcases qa with ⟨q, a⟩
    simp only [firstReads, List.length_cons]
    split_ifs
    · have := ih (put t q a); omega
    · have := ih (put t q a); omega

/-- Transfer of `BinCombinedMerkleCollision.mass` (`kappa Ntot`) to `lawInd.mass` on `realLog`. -/
theorem real_coll_mass
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (pad : Input) (rest : ManySpend.MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
      (realNtot b) (logReads (realLog RP Env () C d), ())) ≤
      BinCombinedMerkleCollision.kappa (realNtot b) := by
  dsimp only
  let P := MultiTable.protocols rows
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
  let lawB := MultiRpl.lawInd P dom b.calls rest wallet
  let olaw := MultiRpl.oracleLawInd P dom rest
  let prog := realProg rows fallback entry side initial simInitial cost charges serialize exposed D parse C
  have hres : OracleResample lawB olaw :=
    MultiRpl.lawInd_oracleResample P dom b.calls rest wallet
  have hreal : ∀ d ∈ lawB.weights.map Prod.fst, RealizesLazyFor olaw (prog d) := by
    intro d hd
    exact oracleLawInd_realizesLazyFor_table rows dom rest (prog d)
      ((addrs_realProg_subset_rrTableCarrier rows fallback entry side initial simInitial
        cost charges serialize exposed D parse pad rest b dom C hC d hd).trans hdom)
  have h := mass_le_lazy3 lawB olaw hres prog hreal
    (fun d => BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
      (realNtot b) (logReads (realLog RP Env () C d), ()))
    (fun _ v => BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b) (v.1, ()))
    (fun _ _ => False) (fun _ _ => False)
    (BinCombinedMerkleCollision.kappa (realNtot b)) 0 0
    (fun d _ H hev => Or.inl (by
      rwa [eval_realProg_reads rows fallback entry side initial simInitial cost charges serialize
        exposed D parse C d H]))
    (fun d _ => by
      have hlen : ∀ H, firstReads emptyTable (eval H (prog d)).1 ≤ realNtot b := fun H =>
        (firstReads_le_length' emptyTable _).trans
          (realProg_reads_le rows fallback entry side initial simInitial cost charges serialize
            exposed D parse b C hC d H)
      have hm := BinCombinedMerkleCollision.mass SelectedTranscriptParams.params.iv (realNtot b)
        (prog d) hlen
      exact hm)
    (fun d _ => lazy_false (prog d))
    (fun d _ => lazy_false (prog d))
  linarith

/-- Transfer of `circleStepHit_lazy` (`realNtot b * (2 * circleCeiling)`) to `lawInd.mass` on `realLog`. -/
theorem real_circleStepHit_mass
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (pad : Input) (rest : ManySpend.MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => CircleStepHit (logReads (realLog RP Env () C d))) ≤
      ((realNtot b : Nat) : ℚ) * (2 * circleCeiling) := by
  dsimp only
  let P := MultiTable.protocols rows
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
  let lawB := MultiRpl.lawInd P dom b.calls rest wallet
  let olaw := MultiRpl.oracleLawInd P dom rest
  let prog := realProg rows fallback entry side initial simInitial cost charges serialize exposed D parse C
  have hres : OracleResample lawB olaw :=
    MultiRpl.lawInd_oracleResample P dom b.calls rest wallet
  have hreal : ∀ d ∈ lawB.weights.map Prod.fst, RealizesLazyFor olaw (prog d) := by
    intro d hd
    exact oracleLawInd_realizesLazyFor_table rows dom rest (prog d)
      ((addrs_realProg_subset_rrTableCarrier rows fallback entry side initial simInitial
        cost charges serialize exposed D parse pad rest b dom C hC d hd).trans hdom)
  have h := mass_le_lazy3 lawB olaw hres prog hreal
    (fun d => CircleStepHit (logReads (realLog RP Env () C d)))
    (fun _ v => CircleStepHit v.1)
    (fun _ _ => False) (fun _ _ => False)
    ((realNtot b : ℚ) * (2 * circleCeiling)) 0 0
    (fun d _ H hev => Or.inl (by
      rwa [eval_realProg_reads rows fallback entry side initial simInitial cost charges serialize
        exposed D parse C d H]))
    (fun d _ => circleStepHit_lazy (prog d) (realNtot b)
      (realProg_reads_le rows fallback entry side initial simInitial cost charges serialize
        exposed D parse b C hC d))
    (fun d _ => lazy_false (prog d))
    (fun d _ => lazy_false (prog d))
  linarith

/-- Combined rare-event bound on `realLog` (squeeze-filtered version for Step 4):
given a uniform bound `Nsq` on `squeezeCount` of the real run,
`lawB.mass (Coll ∨ CircleStepHit) ≤ kappa (realNtot b) + Nsq * (2 * circleCeiling)`. -/
theorem real_rare_union_mass_sq
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (pad : Input) (rest : ManySpend.MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C ⊆ dom)
    (Nsq : Nat)
    (hNsq : ∀ d ∈ (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (ManySpend.PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      ∀ H : Bytes → State,
        squeezeCount (logReads (realLog
          (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed)
          (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C { d with oracle := H })) ≤ Nsq) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d =>
      BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
        (realNtot b) (logReads (realLog RP Env () C d), ()) ∨
      CircleStepHit (logReads (realLog RP Env () C d))) ≤
      BinCombinedMerkleCollision.kappa (realNtot b) + (Nsq : ℚ) * (2 * circleCeiling) := by
  dsimp only
  let P := MultiTable.protocols rows
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  let wallet := ManySpend.PublicCampaign.walletLaw mu nu side.keys
  let lawB := MultiRpl.lawInd P dom b.calls rest wallet
  let olaw := MultiRpl.oracleLawInd P dom rest
  let prog := realProg rows fallback entry side initial simInitial cost charges serialize exposed D parse C
  have hres : OracleResample lawB olaw :=
    MultiRpl.lawInd_oracleResample P dom b.calls rest wallet
  have hreal : ∀ d ∈ lawB.weights.map Prod.fst, RealizesLazyFor olaw (prog d) := by
    intro d hd
    exact oracleLawInd_realizesLazyFor_table rows dom rest (prog d)
      ((addrs_realProg_subset_rrTableCarrier rows fallback entry side initial simInitial
        cost charges serialize exposed D parse pad rest b dom C hC d hd).trans hdom)
  have h := mass_le_lazy3 lawB olaw hres prog hreal
    (fun d => BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
        (realNtot b) (logReads (realLog RP Env () C d), ()) ∨
      CircleStepHit (logReads (realLog RP Env () C d)))
    (fun _ v => BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b) (v.1, ()))
    (fun _ v => CircleStepHit v.1)
    (fun _ _ => False)
    (BinCombinedMerkleCollision.kappa (realNtot b)) ((Nsq : ℚ) * (2 * circleCeiling)) 0
    (fun d _ H hev => by
      rw [eval_realProg_reads rows fallback entry side initial simInitial cost charges serialize
        exposed D parse C d H]
      rcases hev with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2))
    (fun d _ => by
      have hlen : ∀ H, firstReads emptyTable (eval H (prog d)).1 ≤ realNtot b := fun H =>
        (firstReads_le_length' emptyTable _).trans
          (realProg_reads_le rows fallback entry side initial simInitial cost charges serialize
            exposed D parse b C hC d H)
      exact BinCombinedMerkleCollision.mass SelectedTranscriptParams.params.iv (realNtot b) (prog d) hlen)
    (fun d hd => circleStepHit_lazy_sq (prog d) Nsq (fun H => by
      rw [eval_realProg_reads rows fallback entry side initial simInitial cost charges serialize
        exposed D parse C d H]
      exact hNsq d hd H))
    (fun d _ => lazy_false (prog d))
  linarith

end RealCampaign

#check @realProg_reads_le
#print axioms realProg_reads_le
#check @addrs_realProg_subset_rrTableCarrier
#print axioms addrs_realProg_subset_rrTableCarrier
#check @real_coll_mass
#print axioms real_coll_mass
#check @real_circleStepHit_mass
#print axioms real_circleStepHit_mass
#check @real_rare_union_mass_sq
#print axioms real_rare_union_mass_sq

end AspisRRRustMass
end
