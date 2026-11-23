import AspisRRSalt4Code

/-! RR-SALT round 4, item 1 (re-proved results), seed independence for ANY published code
with the congruence property of round 3's `callCodeR_congr`.

Round 3's `viewR`, `view_prefix`, `viewR_congr`, `viewR_update` and `real_touch_arm` mention the
published code `callCodeR`. They use it in two ways only: the game's call step runs the code on
the history at the call, and the view is a function of the tape because the code of call `m`
reads the tape only at `m` (`callCodeR_congr`). This module states them for an arbitrary code
family `cc` with that congruence as the hypothesis `hcc`, and instantiates `cc := callCodeR2 P acc`
(round 4's code, where an exhausted call publishes nothing), for which `hcc` is
`callCodeR2_congr`. The sampler `sampleR`, its prefix functions `stepPR`, `hxR` and the tape of
the real run `tapeOf` are round 3's, unchanged (the sampler of an exhausted call is the sampler of
any call). The hypothesis `hcc` is proved, not assumed, for the instance. Nothing constrains the
adversary; the only budget is the count `K` of adversary entries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt4
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
open AspisRR.RoundSalt3
attribute [local instance] Classical.propDecidable

/-- The published code run on the history at the call. -/
def stepCG (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (tape : RTape) (H : Bytes → State) (hx : History) :
    List (Bytes × State) × JointCall SRun :=
  eval H (cc tape 0 Round155.fixedPublic hx)

/-- The run of the code of call `k`. -/
def cG (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (k : Nat) (h : History) :
    List (Bytes × State) × JointCall SRun :=
  stepCG cc tape H (hxR P acc tape H k h)

/-- The history after call `k`. -/
def hnG (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (k : Nat) (h : History) :
    History :=
  stepH' (hxR P acc tape H k h) (cG cc P acc tape H k h)

/-- The log and origin list of the run before the start of call `m`'s sampler segment. -/
def viewG (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) :
    {n : Nat} → Nat → CampN n → History → Nat →
      List (Bytes × State) × List VisitTrace.Origin
  | _, _, .submit Q, _, _ =>
      ((eval H Q).1, List.replicate (eval H Q).1.length VisitTrace.Origin.adversary)
  | _, k, .ask a f, h, m =>
      ((a, H a) :: (viewG cc P acc tape H k (f (H a))
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ m).1,
        VisitTrace.Origin.adversary :: (viewG cc P acc tape H k (f (H a))
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ m).2)
  | _, k, .call f, h, m =>
      if m ≤ k then ([], []) else
      ((stepPR P acc tape H k).1 ++ ((cG cc P acc tape H k h).1 ++
          (viewG cc P acc tape H (k+1) (f (cG cc P acc tape H k h).2.reply)
            (hnG cc P acc tape H k h) m).1),
        List.replicate (stepPR P acc tape H k).1.length VisitTrace.Origin.sampler ++
          (List.replicate (cG cc P acc tape H k h).1.length VisitTrace.Origin.simulator ++
            (viewG cc P acc tape H (k+1) (f (cG cc P acc tape H k h).2.reply)
              (hnG cc P acc tape H k h) m).2))

theorem toAdv_callG {n : Nat} (f : Reply → CampN n) (k : Nat) :
    (CampN.call f).toAdv k = Adversary.prove_h k (fun r => (f r).toAdv (k+1)) := rfl

/-- One honest call of the real game, in the step functions (no existential data). -/
theorem game_call_stepG (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    {n : Nat} (f : Reply → CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
      Round155.tape (Adversary.prove_h k (fun r => (f r).toAdv (k+1))) j xs hs q h) =
    ((stepPR P acc tape H k).1 ++ ((cG cc P acc tape H k h).1 ++
      (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
        Round155.tape ((f (cG cc P acc tape H k h).2.reply).toAdv (k+1)) (j+1)
        ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q
        (hnG cc P acc tape H k h))).1),
     (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
        Round155.tape ((f (cG cc P acc tape H k h).2.reply).toAdv (k+1)) (j+1)
        ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q
        (hnG cc P acc tape H k h))).2.1,
     List.replicate (stepPR P acc tape H k).1.length VisitTrace.Origin.sampler ++
      (List.replicate (cG cc P acc tape H k h).1.length VisitTrace.Origin.simulator ++
        (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
        Round155.tape ((f (cG cc P acc tape H k h).2.reply).toAdv (k+1)) (j+1)
        ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q
        (hnG cc P acc tape H k h))).2.2.1),
     ⟨(stepPR P acc tape H k).2, hxR P acc tape H k h, (cG cc P acc tape H k h).2,
       (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
        Round155.tape ((f (cG cc P acc tape H k h).2.reply).toAdv (k+1)) (j+1)
        ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q
        (hnG cc P acc tape H k h))).1⟩ ::
      (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
        Round155.tape ((f (cG cc P acc tape H k h).2.reply).toAdv (k+1)) (j+1)
        ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q
        (hnG cc P acc tape H k h))).2.2.2) := by
  obtain ⟨P1, hx, c, h', hP, hhx, hc, hh', e⟩ :=
    game_call_named (sampleR P acc tape) (cc tape) Round155.tape Round155.tape k
      (fun r => (f r).toAdv (k+1)) j xs hs q h H
  have hP' : P1 = stepPR P acc tape H k := by
    rw [hP]; unfold stepPR; rw [Subsingleton.elim (Round155.tape j) 0]
  have hP2 : P1.2 = Round155.fixedPublic := by
    rw [hP']; exact sampleR_public P acc tape H k 0
  have hhx' : hx = hxR P acc tape H k h := by
    rw [hhx, hP']; rfl
  have hc' : c = cG cc P acc tape H k h := by
    rw [hc]; unfold cG stepCG; rw [← hhx', hP2, Subsingleton.elim (Round155.tape j) 0]
  have hh'' : h' = hnG cc P acc tape H k h := by
    rw [hh']; unfold hnG; rw [← hhx', ← hc']; rfl
  rw [e, hP', hhx', hc', hh'']

/-- The view is a prefix of the log and of the origin list of the real game. -/
theorem view_prefixG (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m : Nat) :
    ∀ {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      ∃ (R : List (Bytes × State)) (R' : List VisitTrace.Origin),
        (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
          Round155.tape (C.toAdv k) j xs hs q h)).1 = (viewG cc P acc tape H k C h m).1 ++ R ∧
        (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
          Round155.tape (C.toAdv k) j xs hs q h)).2.2.1 = (viewG cc P acc tape H k C h m).2 ++ R' := by
  intro n C
  induction C with
  | submit Q =>
    intro k j xs hs q h
    refine ⟨[], [], ?_, ?_⟩ <;>
      simp only [CampN.toAdv, Round188.game_advOf, Round188.run_advPart, viewG, List.append_nil]
  | ask a f ih =>
    intro k j xs hs q h
    obtain ⟨R, R', e1, e2⟩ := ih (H a) k j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩
    refine ⟨R, R', ?_, ?_⟩
    · simp only [CampN.toAdv]
      rw [game_hash_named, e1]
      simp only [viewG, List.cons_append]
    · simp only [CampN.toAdv]
      rw [game_hash_named, e2]
      simp only [viewG, List.cons_append]
  | call f ih =>
    intro k j xs hs q h
    by_cases hmk : m ≤ k
    · refine ⟨(run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
        Round155.tape ((CampN.call f).toAdv k) j xs hs q h)).1,
        (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
        Round155.tape ((CampN.call f).toAdv k) j xs hs q h)).2.2.1, ?_, ?_⟩
      · simp only [viewG, if_pos hmk, List.nil_append]
      · simp only [viewG, if_pos hmk, List.nil_append]
    · obtain ⟨R, R', e1, e2⟩ := ih (cG cc P acc tape H k h).2.reply (k+1) (j+1)
        ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q (hnG cc P acc tape H k h)
      refine ⟨R, R', ?_, ?_⟩
      · rw [toAdv_callG, game_call_stepG, e1]
        simp only [viewG, if_neg hmk, List.append_assoc]
      · rw [toAdv_callG, game_call_stepG, e2]
        simp only [viewG, if_neg hmk, List.append_assoc]

/-- Tapes that agree on calls `j < m` give the same view before call `m`. -/
theorem viewG_congr (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (hcc : ∀ (tape tape' : RTape) (H : Bytes → State) (seed : Fin 1) (hx : History),
      tape hx.replies.length = tape' hx.replies.length →
      eval H (cc tape seed Round155.fixedPublic hx) =
        eval H (cc tape' seed Round155.fixedPublic hx))
    (P : PubData) (acc : AccFn) (tape tape' : RTape) (H : Bytes → State)
    (m : Nat) (agree : ∀ j, j < m → tape j = tape' j) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History), h.replies.length = k →
      viewG cc P acc tape H k C h m = viewG cc P acc tape' H k C h m := by
  intro n C
  induction C with
  | submit Q => intro k h hk; rfl
  | ask a f ih =>
    intro k h hk
    simp only [viewG]
    rw [ih (H a) k ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ hk]
  | call f ih =>
    intro k h hk
    by_cases hmk : m ≤ k
    · simp only [viewG, if_pos hmk]
    · have lt : k < m := by omega
      have eP : stepPR P acc tape' H k = stepPR P acc tape H k := by
        unfold stepPR; rw [sampleR_congr P acc tape' tape k (agree k lt).symm]
      have hxe : hxR P acc tape' H k h = hxR P acc tape H k h := by
        unfold hxR; rw [eP]
      have hxr : (hxR P acc tape H k h).replies.length = k := by
        unfold hxR; rw [stepHx_replies]; exact hk
      have eC : cG cc P acc tape' H k h = cG cc P acc tape H k h := by
        unfold cG; rw [hxe]; unfold stepCG
        exact hcc tape' tape H 0 _ (by rw [hxr]; exact (agree k lt).symm)
      have hne : hnG cc P acc tape' H k h = hnG cc P acc tape H k h := by
        unfold hnG; rw [hxe, eC]
      have hr : (hnG cc P acc tape H k h).replies.length = k + 1 := by
        unfold hnG; rw [stepH'_replies]; unfold hxR; rw [stepHx_replies, hk]
      simp only [viewG, if_neg hmk, eP, eC, hne]
      rw [ih _ (k+1) _ hr]

/-- The view before call `m` is invariant under the whole seed vector of call `m`. -/
theorem viewG_update (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (hcc : ∀ (tape tape' : RTape) (H : Bytes → State) (seed : Fin 1) (hx : History),
      tape hx.replies.length = tape' hx.replies.length →
      eval H (cc tape seed Round155.fixedPublic hx) =
        eval H (cc tape' seed Round155.fixedPublic hx))
    (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    {n : Nat} (C : CampN n) (m : Nat) (s : CallSeeds) :
    viewG cc P acc (Function.update tape m s) H 0 C Round168.Fixed.initial m =
      viewG cc P acc tape H 0 C Round168.Fixed.initial m :=
  viewG_congr cc hcc P acc _ _ H m (fun j lt => by
    simp only [Function.update_apply, Nat.ne_of_lt lt, ite_false]) C 0 _ rfl

/-- The view of the whole experiment is a prefix of the log of the game inside `genR`. -/
theorem genG_view_prefix (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    {n : Nat} (P : PubData) (acc : AccFn) (tape : RTape) (C : CampN n)
    (H : Bytes → State) (m : Nat) :
    ∃ (R : List (Bytes × State)) (R' : List VisitTrace.Origin),
      (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
        Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).1 =
          (viewG cc P acc tape H 0 C Round168.Fixed.initial m).1 ++ R ∧
      (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
        Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1 =
          (viewG cc P acc tape H 0 C Round168.Fixed.initial m).2 ++ R' :=
  view_prefixG cc P acc tape H m C 0 0 [] [] 0 Round168.Fixed.initial


#print axioms view_prefixG
#print axioms viewG_congr
#print axioms viewG_update
#print axioms genG_view_prefix
end AspisRR.RoundSalt4
end
