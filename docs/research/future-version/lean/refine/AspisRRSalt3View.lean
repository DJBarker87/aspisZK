import AspisRRSalt3Run
import AspisRR196_194Seed

/-! RR-SALT round 3, item 2 (seed independence, deterministic part), for the real run `genR`.

`viewR P acc tape H C k h m` is the adversary-visible prefix of the log of `genR`, with its
origin list, up to the start of the sampler segment of honest call `m`: a function of the tape
defined by recursion on the campaign `C` (route 1 of the round 193 ruling; no block
decomposition is used). The recursion follows the game: an adversary read contributes its entry;
an honest call `k < m` contributes its sampler segment (attempts of all three families), its
simulator segment and the rest; at `m <= k` the view stops.

* `view_prefix`: for every campaign, tape, acceptance function, oracle and history, the log and
  the origin list of the game are the view followed by a remainder. So the view is a genuine
  prefix of the real run's log, not a separate object.
* `viewR_congr`, `viewR_update`: tapes that agree on calls `j < m` give the same view; hence the
  view before call `m` is invariant under every seed of call `m` (all eight attempts), and a
  fortiori under the seed of any one attempt.

Both are deterministic statements for a fixed oracle; the product law is applied in
`AspisRRSalt3Seed`. The adversary is unrestricted; the budget of a later statement is a count. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt3
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-- The sampler run of honest call `k`. -/
def stepPR (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (k : Nat) :
    List (Bytes × State) × Public :=
  eval H (sampleR P acc tape k 0)

/-- The published code run on the history at the call. -/
def stepCR (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (hx : History) :
    List (Bytes × State) × JointCall SRun :=
  eval H (callCodeR P acc tape 0 Round155.fixedPublic hx)

/-- The history at the start of the code of call `k`, after the sampler segment. -/
def hxR (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (k : Nat) (h : History) :
    History :=
  stepHx (stepPR P acc tape H k) h

/-- The run of the code of call `k`. -/
def cR (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (k : Nat) (h : History) :
    List (Bytes × State) × JointCall SRun :=
  stepCR P acc tape H (hxR P acc tape H k h)

/-- The history after call `k`. -/
def hnR (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (k : Nat) (h : History) :
    History :=
  stepH' (hxR P acc tape H k h) (cR P acc tape H k h)

/-- The log and origin list of the real run before the start of call `m`'s sampler segment. -/
def viewR (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) :
    {n : Nat} → Nat → CampN n → History → Nat →
      List (Bytes × State) × List VisitTrace.Origin
  | _, _, .submit Q, _, _ =>
      ((eval H Q).1, List.replicate (eval H Q).1.length VisitTrace.Origin.adversary)
  | _, k, .ask a f, h, m =>
      ((a, H a) :: (viewR P acc tape H k (f (H a))
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ m).1,
        VisitTrace.Origin.adversary :: (viewR P acc tape H k (f (H a))
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ m).2)
  | _, k, .call f, h, m =>
      if m ≤ k then ([], []) else
      ((stepPR P acc tape H k).1 ++ ((cR P acc tape H k h).1 ++
          (viewR P acc tape H (k+1) (f (cR P acc tape H k h).2.reply)
            (hnR P acc tape H k h) m).1),
        List.replicate (stepPR P acc tape H k).1.length VisitTrace.Origin.sampler ++
          (List.replicate (cR P acc tape H k h).1.length VisitTrace.Origin.simulator ++
            (viewR P acc tape H (k+1) (f (cR P acc tape H k h).2.reply)
              (hnR P acc tape H k h) m).2))

theorem toAdv_call {n : Nat} (f : Reply → CampN n) (k : Nat) :
    (CampN.call f).toAdv k = Adversary.prove_h k (fun r => (f r).toAdv (k+1)) := rfl

/-- One honest call of the real game, in the step functions (no existential data). -/
theorem game_call_step (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    {n : Nat} (f : Reply → CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    run H (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape) Round155.tape
      Round155.tape (Adversary.prove_h k (fun r => (f r).toAdv (k+1))) j xs hs q h) =
    ((stepPR P acc tape H k).1 ++ ((cR P acc tape H k h).1 ++
      (run H (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape) Round155.tape
        Round155.tape ((f (cR P acc tape H k h).2.reply).toAdv (k+1)) (j+1)
        ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q
        (hnR P acc tape H k h))).1),
     (run H (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape) Round155.tape
        Round155.tape ((f (cR P acc tape H k h).2.reply).toAdv (k+1)) (j+1)
        ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q
        (hnR P acc tape H k h))).2.1,
     List.replicate (stepPR P acc tape H k).1.length VisitTrace.Origin.sampler ++
      (List.replicate (cR P acc tape H k h).1.length VisitTrace.Origin.simulator ++
        (run H (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape) Round155.tape
        Round155.tape ((f (cR P acc tape H k h).2.reply).toAdv (k+1)) (j+1)
        ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q
        (hnR P acc tape H k h))).2.2.1),
     ⟨(stepPR P acc tape H k).2, hxR P acc tape H k h, (cR P acc tape H k h).2,
       (run H (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape) Round155.tape
        Round155.tape ((f (cR P acc tape H k h).2.reply).toAdv (k+1)) (j+1)
        ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q
        (hnR P acc tape H k h))).1⟩ ::
      (run H (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape) Round155.tape
        Round155.tape ((f (cR P acc tape H k h).2.reply).toAdv (k+1)) (j+1)
        ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q
        (hnR P acc tape H k h))).2.2.2) := by
  obtain ⟨P1, hx, c, h', hP, hhx, hc, hh', e⟩ :=
    game_call_named (sampleR P acc tape) (callCodeR P acc tape) Round155.tape Round155.tape k
      (fun r => (f r).toAdv (k+1)) j xs hs q h H
  have hP' : P1 = stepPR P acc tape H k := by
    rw [hP]; unfold stepPR; rw [Subsingleton.elim (Round155.tape j) 0]
  have hP2 : P1.2 = Round155.fixedPublic := by
    rw [hP']; exact sampleR_public P acc tape H k 0
  have hhx' : hx = hxR P acc tape H k h := by
    rw [hhx, hP']; rfl
  have hc' : c = cR P acc tape H k h := by
    rw [hc]; unfold cR stepCR; rw [← hhx', hP2, Subsingleton.elim (Round155.tape j) 0]
  have hh'' : h' = hnR P acc tape H k h := by
    rw [hh']; unfold hnR; rw [← hhx', ← hc']; rfl
  rw [e, hP', hhx', hc', hh'']

/-- The view is a prefix of the log and of the origin list of the real game. -/
theorem view_prefix (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m : Nat) :
    ∀ {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      ∃ (R : List (Bytes × State)) (R' : List VisitTrace.Origin),
        (run H (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape) Round155.tape
          Round155.tape (C.toAdv k) j xs hs q h)).1 = (viewR P acc tape H k C h m).1 ++ R ∧
        (run H (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape) Round155.tape
          Round155.tape (C.toAdv k) j xs hs q h)).2.2.1 = (viewR P acc tape H k C h m).2 ++ R' := by
  intro n C
  induction C with
  | submit Q =>
    intro k j xs hs q h
    refine ⟨[], [], ?_, ?_⟩ <;>
      simp only [CampN.toAdv, Round188.game_advOf, Round188.run_advPart, viewR, List.append_nil]
  | ask a f ih =>
    intro k j xs hs q h
    obtain ⟨R, R', e1, e2⟩ := ih (H a) k j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩
    refine ⟨R, R', ?_, ?_⟩
    · simp only [CampN.toAdv]
      rw [game_hash_named, e1]
      simp only [viewR, List.cons_append]
    · simp only [CampN.toAdv]
      rw [game_hash_named, e2]
      simp only [viewR, List.cons_append]
  | call f ih =>
    intro k j xs hs q h
    by_cases hmk : m ≤ k
    · refine ⟨(run H (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape) Round155.tape
        Round155.tape ((CampN.call f).toAdv k) j xs hs q h)).1,
        (run H (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape) Round155.tape
        Round155.tape ((CampN.call f).toAdv k) j xs hs q h)).2.2.1, ?_, ?_⟩
      · simp only [viewR, if_pos hmk, List.nil_append]
      · simp only [viewR, if_pos hmk, List.nil_append]
    · obtain ⟨R, R', e1, e2⟩ := ih (cR P acc tape H k h).2.reply (k+1) (j+1)
        ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q (hnR P acc tape H k h)
      refine ⟨R, R', ?_, ?_⟩
      · rw [toAdv_call, game_call_step, e1]
        simp only [viewR, if_neg hmk, List.append_assoc]
      · rw [toAdv_call, game_call_step, e2]
        simp only [viewR, if_neg hmk, List.append_assoc]

/-- Tapes that agree on calls `j < m` give the same view before call `m`. -/
theorem viewR_congr (P : PubData) (acc : AccFn) (tape tape' : RTape) (H : Bytes → State)
    (m : Nat) (agree : ∀ j, j < m → tape j = tape' j) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History), h.replies.length = k →
      viewR P acc tape H k C h m = viewR P acc tape' H k C h m := by
  intro n C
  induction C with
  | submit Q => intro k h hk; rfl
  | ask a f ih =>
    intro k h hk
    simp only [viewR]
    rw [ih (H a) k ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ hk]
  | call f ih =>
    intro k h hk
    by_cases hmk : m ≤ k
    · simp only [viewR, if_pos hmk]
    · have lt : k < m := by omega
      have eP : stepPR P acc tape' H k = stepPR P acc tape H k := by
        unfold stepPR; rw [sampleR_congr P acc tape' tape k (agree k lt).symm]
      have hxe : hxR P acc tape' H k h = hxR P acc tape H k h := by
        unfold hxR; rw [eP]
      have hxr : (hxR P acc tape H k h).replies.length = k := by
        unfold hxR; rw [stepHx_replies]; exact hk
      have eC : cR P acc tape' H k h = cR P acc tape H k h := by
        unfold cR; rw [hxe]; unfold stepCR
        exact callCodeR_congr P acc tape' tape H 0 _ (by rw [hxr]; exact (agree k lt).symm)
      have hne : hnR P acc tape' H k h = hnR P acc tape H k h := by
        unfold hnR; rw [hxe, eC]
      have hr : (hnR P acc tape H k h).replies.length = k + 1 := by
        unfold hnR; rw [stepH'_replies]; unfold hxR; rw [stepHx_replies, hk]
      simp only [viewR, if_neg hmk, eP, eC, hne]
      rw [ih _ (k+1) _ hr]

/-- The view before call `m` is invariant under the whole seed vector of call `m`. -/
theorem viewR_update (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    {n : Nat} (C : CampN n) (m : Nat) (s : CallSeeds) :
    viewR P acc (Function.update tape m s) H 0 C Round168.Fixed.initial m =
      viewR P acc tape H 0 C Round168.Fixed.initial m :=
  viewR_congr P acc _ _ H m (fun j lt => by
    simp only [Function.update_apply, Nat.ne_of_lt lt, ite_false]) C 0 _ rfl

/-- The view of the whole experiment is a prefix of the log of the game inside `genR`. -/
theorem genR_view_prefix {n : Nat} (P : PubData) (acc : AccFn) (tape : RTape) (C : CampN n)
    (H : Bytes → State) (m : Nat) :
    ∃ (R : List (Bytes × State)) (R' : List VisitTrace.Origin),
      (run H (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape) Round155.tape
        Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).1 =
          (viewR P acc tape H 0 C Round168.Fixed.initial m).1 ++ R ∧
      (run H (VisitTrace.game (sampleR P acc tape) (callCodeR P acc tape) Round155.tape
        Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1 =
          (viewR P acc tape H 0 C Round168.Fixed.initial m).2 ++ R' :=
  view_prefix P acc tape H m C 0 0 [] [] 0 Round168.Fixed.initial

#print axioms view_prefix
#print axioms viewR_congr
#print axioms viewR_update
#print axioms genR_view_prefix
end AspisRR.RoundSalt3
end
