import AspisRR24MarkedMass
import AspisWeightedFirstRead

/-! Round 218, item 1 (generic part): the weighted first-read union bound that charges only the
PAID starts of a marked query tree.

Round 24's `AspisRR.MarkedMass.paid_hit_mass` charges one common epsilon per paid query.  The
decoded first-read bound of round 33 charges a weight `wt i t` per fresh decoded start
(`AspisPerStep.WeightedFirstRead`).  This module combines the two: a start is charged only if its
mark is `paid`, it is a fresh read (`t i = none`) and the decoder starts a chain at it.

* `WBudget dec wt q t W`: the structural weighted budget of a marked tree (the paid fresh decoded
  starts consume `wt i t`, everything else consumes nothing).
* `weighted_paid_hit_mass`: if every decoded start's bad mass is at most its weight, the mass of
  `Hit dec bad q t` (the library's first-hit event gated by the paid marks) is at most `W`.
* `pathW`, `wbudget_of_pathW`: the pathwise form.  If on every completed oracle the paid weighted
  count along the actual path is at most `W`, then `WBudget` holds (the marked analogue of
  `weightedReadsBound_of_traces`).
* `pwL` and `pathW_eq_pwL`: the same pathwise weight, stated on the chronological trace and the
  list of marks.
* `mbind`, `liftM`: sequencing of marked trees; `pathW_mbind`, `pathW_liftM_true`.

Nothing here refers to the experiment.  It is a generic probability statement, as round 24's and
round 33's are. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round218
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound
open AspisRR.MarkedMass AspisPerStep.WeightedFirstRead
attribute [local instance] Classical.propDecidable

variable {X M C I A Y O R : Type} [DecidableEq I]

/-- The weighted structural budget of a marked tree.  Only a PAID fresh read at which the decoder
starts a chain consumes its weight. -/
def WBudget (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) :
    Marked I A O → Table I A → ℚ → Prop
  | .done _, _, W => 0 ≤ W
  | .ask paid i next, t, W =>
    match t i with
    | some a => WBudget dec wt (next a) t W
    | none => if paid = true ∧ dec i t ≠ none then
        ∀ a, WBudget dec wt (next a) (put t i a) (W - wt i t)
      else ∀ a, WBudget dec wt (next a) (put t i a) W

attribute [local irreducible] Start Hit bfollow

private theorem wstart_mass [Inhabited A] [Fintype A] [Nonempty A]
    (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop) (wt : I → Table I A → ℚ)
    (hbad : ∀ (a : I) (T : Table I A) own pend g, dec a T = some (own,pend,g) →
      blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ wt a T)
    (i : I) (next : A → Program I A O) (t : Table I A) (fresh : t i = none)
    (isdec : dec i t ≠ none) :
    mean (fun a => lazyMean (next a) (put t i a)
      (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) ≤ wt i t := by
  obtain ⟨⟨own,pend,g⟩,decoded⟩ := Option.ne_none_iff_exists'.mp isdec
  have equiv : ∀ log, Start dec bad t i log ↔
      ∃ out, bfollow g log own pend t = some out ∧ bad out.1 out.2.1 t out.2.2 := by
    intro log
    unfold Start
    constructor
    · rintro ⟨_,own',pend',g',P,m,c,hd,hf,hb⟩
      rw [decoded] at hd
      cases hd
      exact ⟨(P,m,c),hf,hb⟩
    · rintro ⟨⟨P,m,c⟩,hf,hb⟩
      exact ⟨fresh,own,pend,g,P,m,c,decoded,hf,hb⟩
  have bound := chainB g (fun out => bad out.1 out.2.1 t out.2.2)
    (.ask i next) t own pend
  simp only [lazyMean, fresh] at bound
  calc
    _ = mean (fun a => lazyMean (next a) (put t i a)
        (fun r => indicator (∃ out, bfollow g ((i,a)::r.1) own pend t = some out ∧
          bad out.1 out.2.1 t out.2.2))) :=
      mean_congr (fun a => lazyMean_congr _ _ (fun r => indicator_iff (equiv _)))
    _ ≤ _ := bound
    _ ≤ wt i t := hbad i t own pend g decoded

private theorem wmean_add_constant [Fintype A] [Nonempty A] (f : A → ℚ) (c : ℚ) :
    mean (fun a => f a + c) = mean f + c := by
  rw [mean_add, mean_const]

attribute [local irreducible] erase lazyMean mean indicator

private theorem wpaid_step [Inhabited A] [Fintype A] [Nonempty A]
    (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop)
    (epsilon W : ℚ) (i : I) (next : A → Marked I A O) (t : Table I A)
    (head : mean (fun a => lazyMean (erase (next a)) (put t i a)
      (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) ≤ epsilon)
    (tail : ∀ a, lazyMean (erase (next a)) (put t i a)
      (fun r => indicator (Hit dec bad (next a) (put t i a) r.1)) ≤ W-epsilon) :
    mean (fun a => lazyMean (erase (next a)) (put t i a)
      (fun r => indicator (Hit dec bad (.ask true i next) t ((i,a)::r.1)))) ≤ W := by
  calc
    _ ≤ mean (fun a => lazyMean (erase (next a)) (put t i a)
        (fun r => indicator (Start dec bad t i ((i,a)::r.1))) + (W-epsilon)) := by
      apply mean_mono
      intro a
      calc
        _ ≤ lazyMean (erase (next a)) (put t i a)
            (fun r => indicator (Start dec bad t i ((i,a)::r.1)) +
              indicator (Hit dec bad (next a) (put t i a) r.1)) := by
          apply lazyMean_mono
          intro r
          simpa only [Hit, true_and] using indicator_or_le
            (Start dec bad t i ((i,a)::r.1)) (Hit dec bad (next a) (put t i a) r.1)
        _ = lazyMean (erase (next a)) (put t i a)
            (fun r => indicator (Start dec bad t i ((i,a)::r.1))) +
            lazyMean (erase (next a)) (put t i a)
              (fun r => indicator (Hit dec bad (next a) (put t i a) r.1)) :=
          lazyMean_add _ _ _ _
        _ ≤ lazyMean (erase (next a)) (put t i a)
            (fun r => indicator (Start dec bad t i ((i,a)::r.1))) + (W-epsilon) :=
          add_le_add (le_refl (lazyMean (erase (next a)) (put t i a)
            (fun r => indicator (Start dec bad t i ((i,a)::r.1))))) (tail a)
    _ = mean (fun a => lazyMean (erase (next a)) (put t i a)
        (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) + (W-epsilon) :=
      wmean_add_constant (fun a => lazyMean (erase (next a)) (put t i a)
        (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) (W-epsilon)
    _ ≤ epsilon + (W-epsilon) := add_le_add head (le_refl (W-epsilon))
    _ = W := by ring

/-- At a read that is not a paid decoded start the first-hit event is the event of the rest. -/
private theorem hit_ask_inert [Inhabited A] (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop) (paid : Bool) (i : I)
    (next : A → Marked I A O) (t : Table I A) (a : A) (rest : List (I × A))
    (h : ¬ (paid = true ∧ dec i t ≠ none)) :
    Hit dec bad (.ask paid i next) t ((i,a)::rest) ↔ Hit dec bad (next a) (put t i a) rest := by
  simp only [Hit]
  constructor
  · rintro (⟨hp, hs⟩ | h2)
    · exfalso
      apply h
      refine ⟨hp, ?_⟩
      simp only [Start] at hs
      obtain ⟨_, own, pend, g, P, m, c, hd, _⟩ := hs
      rw [hd]
      exact Option.some_ne_none _
    · exact h2
  · intro h2
    exact Or.inr h2

/-- The weighted union bound over paid starts: only paid, fresh, decoded starts are charged. -/
theorem weighted_paid_hit_mass [Inhabited A] [Fintype A] [Nonempty A]
    (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop) (wt : I → Table I A → ℚ)
    (hbad : ∀ (a : I) (T : Table I A) own pend g, dec a T = some (own,pend,g) →
      blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ wt a T)
    (q : Marked I A O) (t : Table I A) (W : ℚ) (budget : WBudget dec wt q t W) :
    lazyMean (erase q) t (fun r => indicator (Hit dec bad q t r.1)) ≤ W := by
  induction q generalizing t W with
  | done o => simpa [erase, lazyMean, Hit, indicator, WBudget] using budget
  | ask paid i next ih =>
    cases ht : t i with
    | some a =>
      have tail := ih a t W (by simpa only [WBudget, ht] using budget)
      apply le_trans _ tail
      apply le_of_eq
      simp only [erase, lazyMean, ht]
      apply lazyMean_congr
      intro r
      simp only [Hit, Start, ht, reduceCtorEq, false_and, and_false, false_or,
        put_self t i a ht]
    | none =>
      by_cases hp : paid = true ∧ dec i t ≠ none
      · have bud : ∀ a, WBudget dec wt (next a) (put t i a) (W - wt i t) := by
          have h2 := budget
          simp only [WBudget, ht, if_pos hp] at h2
          exact h2
        obtain ⟨hpaid, hdec⟩ := hp
        subst hpaid
        have head := wstart_mass dec bad wt hbad i (fun a => erase (next a)) t ht hdec
        have tail : ∀ a, lazyMean (erase (next a)) (put t i a)
            (fun r => indicator (Hit dec bad (next a) (put t i a) r.1)) ≤ W - wt i t :=
          fun a => ih a (put t i a) (W - wt i t) (bud a)
        simp only [erase, lazyMean, ht]
        exact wpaid_step dec bad (wt i t) W i next t head tail
      · have bud : ∀ a, WBudget dec wt (next a) (put t i a) W := by
          have h2 := budget
          simp only [WBudget, ht, if_neg hp] at h2
          exact h2
        simp only [erase, lazyMean, ht]
        calc
          _ = mean (fun a => lazyMean (erase (next a)) (put t i a)
              (fun r => indicator (Hit dec bad (next a) (put t i a) r.1))) := by
            apply mean_congr
            intro a
            apply lazyMean_congr
            intro r
            exact indicator_iff (hit_ask_inert dec bad paid i next t a r.1 hp)
          _ ≤ mean (fun _ : A => W) := mean_mono (fun a =>
            ih a (put t i a) W (bud a))
          _ = W := mean_const _

attribute [local semireducible] erase lazyMean mean indicator Start Hit bfollow

/-! ### The pathwise form -/

/-- The paid weighted count of the path of the completed oracle `H` through the marked tree. -/
def pathW (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) (H : I → A) :
    Marked I A O → Table I A → ℚ
  | .done _, _ => 0
  | .ask paid i next, t =>
    (if paid = true ∧ t i = none ∧ dec i t ≠ none then wt i t else 0) +
      pathW dec wt H (next (H i)) (put t i (H i))

/-- Pathwise weighted bound on every completed oracle gives the structural budget. -/
theorem wbudget_of_pathW [Nonempty A] (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ)
    (q : Marked I A O) :
    ∀ (t : Table I A) (W : ℚ),
      (∀ H : I → A, pathW dec wt (complete t H) q t ≤ W) → WBudget dec wt q t W := by
  induction q with
  | done o =>
    intro t W hW
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    have hb := hW (fun _ => a)
    simpa only [WBudget, pathW] using hb
  | ask paid i next ih =>
    intro t W hW
    cases ht : t i with
    | some a =>
      simp only [WBudget, ht]
      apply ih a t W
      intro H
      have hb := hW H
      simpa only [pathW, complete_cached t H i a ht, ht, reduceCtorEq, false_and, and_false,
        if_false, zero_add, put_self t i a ht] using hb
    | none =>
      by_cases hp : paid = true ∧ dec i t ≠ none
      · simp only [WBudget, ht, if_pos hp]
        intro a
        apply ih a (put t i a) (W - wt i t)
        intro H
        have hb := hW (Function.update H i a)
        have hc : (paid = true ∧ t i = none ∧ dec i t ≠ none) := ⟨hp.1, ht, hp.2⟩
        simp only [pathW, if_pos hc, complete_missing t (Function.update H i a) i ht,
          Function.update_self] at hb
        rw [complete_resample t H i a ht] at hb
        linarith
      · simp only [WBudget, ht, if_neg hp]
        intro a
        apply ih a (put t i a) W
        intro H
        have hb := hW (Function.update H i a)
        have hc : ¬ (paid = true ∧ t i = none ∧ dec i t ≠ none) := fun h => hp ⟨h.1, h.2.2⟩
        simp only [pathW, if_neg hc, zero_add, complete_missing t (Function.update H i a) i ht,
          Function.update_self] at hb
        rw [complete_resample t H i a ht] at hb
        exact hb

/-! ### Trace form -/

/-- The paid weighted count of a chronological trace with its list of marks. -/
def pwL (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) :
    Table I A → List (I × A) → List Bool → ℚ
  | _, [], _ => 0
  | _, _ :: _, [] => 0
  | t, (i, a) :: rest, p :: ms =>
    (if p = true ∧ t i = none ∧ dec i t ≠ none then wt i t else 0) +
      pwL dec wt (put t i a) rest ms

/-- The marks met along the path of the oracle `H`. -/
def marksOf (H : I → A) : Marked I A O → List Bool
  | .done _ => []
  | .ask paid i next => paid :: marksOf H (next (H i))

theorem pathW_eq_pwL (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) (H : I → A)
    (q : Marked I A O) :
    ∀ t : Table I A, pathW dec wt H q t =
      pwL dec wt t (eval H (erase q)).1 (marksOf H q) := by
  induction q with
  | done o => intro t; rfl
  | ask paid i next ih =>
    intro t
    simp only [pathW, erase, eval, marksOf, pwL]
    rw [ih (H i) (put t i (H i))]

theorem pwL_append (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) :
    ∀ (t : Table I A) (a b : List (I × A)) (m1 m2 : List Bool), a.length = m1.length →
      pwL dec wt t (a ++ b) (m1 ++ m2) = pwL dec wt t a m1 + pwL dec wt (applyTrace t a) b m2 := by
  intro t a
  induction a generalizing t with
  | nil =>
    intro b m1 m2 h
    have : m1 = [] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    subst this
    simp [pwL, applyTrace]
  | cons cell rest ih =>
    intro b m1 m2 h
    rcases cell with ⟨i, a⟩
    cases m1 with
    | nil => simp at h
    | cons p ms =>
      simp only [List.cons_append, pwL, applyTrace]
      rw [ih (put t i a) b ms m2 (by simpa using h)]
      ring

theorem pwL_false (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) :
    ∀ (t : Table I A) (tr : List (I × A)) (ms : List Bool), (∀ p ∈ ms, p = false) →
      pwL dec wt t tr ms = 0 := by
  intro t tr
  induction tr generalizing t with
  | nil => intro ms _; rfl
  | cons cell rest ih =>
    rcases cell with ⟨i, a⟩
    intro ms h
    cases ms with
    | nil => rfl
    | cons p ms =>
      have hp : p = false := h p (by simp)
      subst hp
      simp only [pwL, Bool.false_eq_true, false_and, if_false, zero_add]
      exact ih _ ms (fun q hq => h q (by simp [hq]))

theorem pwL_true (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) :
    ∀ (t : Table I A) (tr : List (I × A)),
      pwL dec wt t tr (List.replicate tr.length true) = decoderFirstWeight dec wt t tr := by
  intro t tr
  induction tr generalizing t with
  | nil => rfl
  | cons cell rest ih =>
    rcases cell with ⟨i, a⟩
    simp only [List.length_cons, List.replicate_succ, pwL, decoderFirstWeight, true_and]
    rw [ih]

/-! ### Sequencing -/

def mbind : Marked I A O → (O → Marked I A R) → Marked I A R
  | .done o, k => k o
  | .ask p i next, k => .ask p i (fun a => mbind (next a) k)

/-- Lift an unmarked program, every read carrying the mark `paid`. -/
def liftM (paid : Bool) : Program I A O → Marked I A O
  | .done o => .done o
  | .ask i next => .ask paid i (fun a => liftM paid (next a))

theorem erase_mbind (m : Marked I A O) (k : O → Marked I A R) :
    erase (mbind m k) = bind (erase m) (fun o => erase (k o)) := by
  induction m with
  | done o => rfl
  | ask p i next ih =>
    simp only [mbind, erase, AspisV8R19.OracleProgramOps.bind]
    congr 1; funext a; exact ih a

theorem erase_liftM (paid : Bool) (p : Program I A O) : erase (liftM paid p) = p := by
  induction p with
  | done o => rfl
  | ask i next ih =>
    simp only [liftM, erase]
    congr 1; funext a; exact ih a

theorem pathW_mbind (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) (H : I → A)
    (m : Marked I A O) (k : O → Marked I A R) :
    ∀ t : Table I A, pathW dec wt H (mbind m k) t =
      pathW dec wt H m t + pathW dec wt H (k (eval H (erase m)).2)
        (applyTrace t (eval H (erase m)).1) := by
  induction m with
  | done o => intro t; simp [mbind, pathW, erase, eval, applyTrace]
  | ask p i next ih =>
    intro t
    simp only [mbind, pathW, erase, eval, applyTrace]
    rw [ih (H i) (put t i (H i))]
    ring

theorem pathW_liftM_true (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) (H : I → A)
    (p : Program I A O) :
    ∀ t : Table I A, pathW dec wt H (liftM true p) t =
      decoderFirstWeight dec wt t (eval H p).1 := by
  induction p with
  | done o => intro t; rfl
  | ask i next ih =>
    intro t
    simp only [liftM, pathW, eval, decoderFirstWeight, true_and]
    rw [ih (H i) (put t i (H i))]

theorem eval_erase_mbind (m : Marked I A O) (k : O → Marked I A R) (H : I → A) :
    eval H (erase (mbind m k)) =
      ((eval H (erase m)).1 ++ (eval H (erase (k (eval H (erase m)).2))).1,
        (eval H (erase (k (eval H (erase m)).2))).2) := by
  rw [erase_mbind]
  simp only [eval_bind]

#print axioms weighted_paid_hit_mass
#print axioms wbudget_of_pathW
#print axioms pathW_eq_pwL
#print axioms pwL_append
#print axioms pwL_false
#print axioms pwL_true
#print axioms erase_mbind
#print axioms erase_liftM
#print axioms pathW_mbind
#print axioms pathW_liftM_true
#print axioms eval_erase_mbind
end AspisRR.Round218
end
