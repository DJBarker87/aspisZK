import AspisRRKSSelectedScan

/-! Predictable origin marks for first-hit accounting. A mark is fixed at the
ask constructor BEFORE its answer. Future-event restrictions are not used as
budgets. This generic lemma does not itself attach marks to an RR execution. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.MarkedMass
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
attribute [local instance] Classical.propDecidable

/-- DATA only: paid marks are attached to actual query nodes, not recovered
from the final proof or a post-answer event. -/
inductive Marked (I A O : Type) where
  | done (o : O)
  | ask (paid : Bool) (i : I) (next : A → Marked I A O)

variable {X M C I A Y O : Type} [DecidableEq I]

def erase : Marked I A O → Program I A O
  | .done o => .done o
  | .ask _ i next => .ask i (fun a => erase (next a))

def Start [Inhabited A] (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop)
    (t : Table I A) (i : I) (log : List (I × A)) : Prop :=
  t i = none ∧ ∃ own pend g P m c, dec i t = some (own,pend,g) ∧
    bfollow g log own pend t = some (P,m,c) ∧ bad P m t c

/-- The canonical decoder and its actual completion test, gated only by the
origin mark. Completion may occur much later, including in another call. -/
def Hit [Inhabited A] (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop) :
    Marked I A O → Table I A → List (I × A) → Prop
  | .done _, _, _ => False
  | .ask paid i next, t, log => match log with
    | [] => False
    | (_,a)::rest =>
      (paid = true ∧ Start dec bad t i ((i,a)::rest)) ∨
        Hit dec bad (next a) (put t i a) rest

/-- Pure query budget: every paid query consumes epsilon, even if cached or
undecodable. Unpaid calls consume no scan budget. This is a structural domain
condition, not an assumption bounding the event's probability. -/
def Budget (epsilon : ℚ) : Marked I A O → ℚ → Prop
  | .done _, W => 0 ≤ W
  | .ask paid _ next, W => ∀ a, Budget epsilon (next a)
      (W - if paid then epsilon else 0)

attribute [local irreducible] Start Hit bfollow

private theorem start_mass [Inhabited A] [Fintype A] [Nonempty A]
    (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ)
    (nonneg : 0 ≤ epsilon)
    (hbad : ∀ (a : I) (T : Table I A) own pend g, dec a T = some (own,pend,g) →
      blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon)
    (i : I) (next : A → Program I A O) (t : Table I A) (fresh : t i = none) :
    mean (fun a => lazyMean (next a) (put t i a)
      (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) ≤ epsilon := by
  by_cases absent : dec i t = none
  · simpa [Start, absent, lazyMean_const, mean_const, indicator_false] using nonneg
  · obtain ⟨⟨own,pend,g⟩,decoded⟩ := Option.ne_none_iff_exists'.mp absent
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
      _ ≤ epsilon := hbad i t own pend g decoded

private theorem mean_add_constant [Fintype A] [Nonempty A] (f : A → ℚ) (c : ℚ) :
    mean (fun a => f a + c) = mean f + c := by
  rw [mean_add, mean_const]

attribute [local irreducible] erase lazyMean mean indicator

private theorem paid_step [Inhabited A] [Fintype A] [Nonempty A]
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
      mean_add_constant (fun a => lazyMean (erase (next a)) (put t i a)
        (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) (W-epsilon)
    _ ≤ epsilon + (W-epsilon) := add_le_add head (le_refl (W-epsilon))
    _ = W := by ring


/-- A true subevent union bound: only predictable paid starts are charged.
No conditioning on future root freshness, and no resetting the shared table. -/
theorem paid_hit_mass [Inhabited A] [Fintype A] [Nonempty A]
    (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ)
    (nonneg : 0 ≤ epsilon)
    (hbad : ∀ (a : I) (T : Table I A) own pend g, dec a T = some (own,pend,g) →
      blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon)
    (q : Marked I A O) (t : Table I A) (W : ℚ) (budget : Budget epsilon q W) :
    lazyMean (erase q) t (fun r => indicator (Hit dec bad q t r.1)) ≤ W := by
  induction q generalizing t W with
  | done o => simpa [erase, lazyMean, Hit, indicator, Budget] using budget
  | ask paid i next ih =>
    cases ht : t i with
    | some a =>
      have tail := ih a t (W - if paid then epsilon else 0) (budget a)
      have bound : W - (if paid then epsilon else 0) ≤ W := by
        cases paid <;> simp_all
      apply le_trans _ (tail.trans bound)
      apply le_of_eq
      simp only [erase, lazyMean, ht]
      apply lazyMean_congr
      intro r
      simp only [Hit, Start, ht, reduceCtorEq, false_and, and_false, false_or,
        put_self t i a ht]
    | none =>
      cases paid with
      | false =>
        simp only [erase, lazyMean, ht]
        calc
          _ = mean (fun a => lazyMean (erase (next a)) (put t i a)
              (fun r => indicator (Hit dec bad (next a) (put t i a) r.1))) := by
            apply mean_congr
            intro a
            apply lazyMean_congr
            intro r
            simp [Hit]
          _ ≤ mean (fun _ : A => W) := mean_mono (fun a =>
            ih a (put t i a) W (by simpa [Budget] using budget a))
          _ = W := mean_const _
      | true =>
        have head := start_mass dec bad epsilon nonneg hbad i (fun a => erase (next a)) t ht
        have tail : ∀ a, lazyMean (erase (next a)) (put t i a)
            (fun r => indicator (Hit dec bad (next a) (put t i a) r.1)) ≤ W-epsilon :=
          fun a => ih a (put t i a) (W-epsilon) (by simpa [Budget] using budget a)
        simp only [erase, lazyMean, ht]
        exact paid_step dec bad epsilon W i next t head tail

/-- Complementary origin marks on exactly the same query tree. -/
def flip : Marked I A O → Marked I A O
  | .done o => .done o
  | .ask paid i next => .ask (!paid) i (fun a => flip (next a))

omit [DecidableEq I] in
theorem erase_flip (q : Marked I A O) : erase (flip q) = erase q := by
  induction q with
  | done o => rfl
  | ask paid i next ih =>
    simp only [flip, erase]
    congr 1
    funext a
    exact ih a

/-- Exact partition of the LIBRARY first-hit test. A later final-transcript
filter is free to select a subevent, but cannot retrospectively set the marks. -/
theorem hit_partition [Inhabited A] (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop)
    (q : Marked I A O) (t : Table I A) (H : I → A) :
    hitsChain3 dec bad t (eval H (erase q)).1 ↔
      Hit dec bad q t (eval H (erase q)).1 ∨
      Hit dec bad (flip q) t (eval H (erase q)).1 := by
  induction q generalizing t with
  | done o => simp only [erase, eval, hitsChain3, Hit, flip, or_self]
  | ask paid i next ih =>
    simp only [erase, eval, hitsChain3, Hit, flip]
    rw [ih (H i) (put t i (H i))]
    cases paid <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      true_and, false_and, false_or, Start, or_assoc, or_left_comm]

theorem scan_partition [Inhabited A] (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop)
    (q : Marked I A O) (t : Table I A) (H : I → A) :
    (∃ s ∈ AspisRR.KSSelectedScan.scan dec 0 t (eval H (erase q)).1,
      AspisRR.KSSelectedScan.siteHit dec bad s) ↔
      Hit dec bad q t (eval H (erase q)).1 ∨
      Hit dec bad (flip q) t (eval H (erase q)).1 :=
  (AspisRR.KSSelectedScan.hit_iff dec bad 0 t _).symm.trans (hit_partition dec bad q t H)

/-- Structural budget on paid queries, covering every adaptive answer branch. -/
def CountBound : Marked I A O → Nat → Prop
  | .done _, _ => True
  | .ask paid _ next, n => if paid then
      0 < n ∧ ∀ a, CountBound (next a) (n-1)
    else ∀ a, CountBound (next a) n

theorem count_budget (q : Marked I A O) (epsilon : ℚ) (nonneg : 0 ≤ epsilon)
    (n : Nat) (bound : CountBound q n) : Budget epsilon q ((n : ℚ)*epsilon) := by
  induction q generalizing n with
  | done o => exact mul_nonneg (Nat.cast_nonneg n) nonneg
  | ask paid i next ih =>
    cases paid with
    | false =>
      intro a
      simpa only [Bool.false_eq_true, if_false, sub_zero] using ih a n (bound a)
    | true =>
      rcases bound with ⟨positive,tail⟩
      intro a
      have smaller := ih a (n-1) (tail a)
      have cast : ((n-1 : Nat) : ℚ) = (n : ℚ)-1 := by
        rw [Nat.cast_sub (by omega)]
        simp
      simpa only [if_true, cast, sub_mul, one_mul] using smaller

theorem paid_hit_count_mass [Inhabited A] [Fintype A] [Nonempty A]
    (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ)
    (nonneg : 0 ≤ epsilon)
    (hbad : ∀ (a : I) (T : Table I A) own pend g, dec a T = some (own,pend,g) →
      blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon)
    (q : Marked I A O) (t : Table I A) (n : Nat) (bound : CountBound q n) :
    lazyMean (erase q) t (fun r => indicator (Hit dec bad q t r.1)) ≤ (n : ℚ)*epsilon :=
  paid_hit_mass dec bad epsilon nonneg hbad q t _ (count_budget q epsilon nonneg n bound)

#check @scan_partition
#print axioms scan_partition
#check @erase_flip
#print axioms erase_flip
#check @hit_partition
#print axioms hit_partition
#check @count_budget
#print axioms count_budget
#check @paid_hit_count_mass
#print axioms paid_hit_count_mass
#check @paid_hit_mass
#print axioms paid_hit_mass
end AspisRR.MarkedMass
end
