import AspisRR28AdversaryBudget

/-! Paid-start mass from a budget on actual memoized executions. Unreachable
reply/answer branches do not need a structural HashLimit. Cached reads use
only their stored answer; the shared table is never reset. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.MarkedMass
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
variable {X M C I A Y O : Type} [DecidableEq I]
attribute [local instance] Classical.propDecidable

/-- Runtime count of precisely the predictably paid query constructors.
Repeated paid queries still count as adversary work. -/
def work (H : I → A) : Marked I A O → Nat
  | .done _ => 0
  | .ask paid i next => (if paid then 1 else 0) + work H (next (H i))

/-- Internal induction budget: a cached address has only its actual branch. -/
def MemoBudget (epsilon : ℚ) : Marked I A O → Table I A → ℚ → Prop
  | .done _, _, W => 0 ≤ W
  | .ask paid i next, t, W => match t i with
    | some a => MemoBudget epsilon (next a) t (W - if paid then epsilon else 0)
    | none => ∀ a, MemoBudget epsilon (next a) (put t i a) (W - if paid then epsilon else 0)

/-- Derived from traces of completed tables, rather than a second adversary
budget assumption. This invariant is not a new exported simulator guard. -/
theorem memoBudget_of_work [Nonempty A] (epsilon : ℚ) (p : Marked I A O) :
    ∀ t W, (∀ H : I → A, (work (complete t H) p : ℚ) * epsilon ≤ W) →
      MemoBudget epsilon p t W := by
  induction p with
  | done o =>
      intro t W bound
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      simpa only [MemoBudget, work, Nat.cast_zero, zero_mul] using bound (fun _ => a)
  | ask paid i next ih =>
      intro t W bound
      cases ht : t i with
      | some a =>
          simp only [MemoBudget, ht]
          apply ih a t
          intro H
          have b := bound H
          simp only [work, complete_cached t H i a ht] at b
          cases paid <;> simp_all only [Bool.false_eq_true, ite_false, ite_true,
            Nat.cast_add, Nat.cast_one,
            zero_add, sub_zero, add_mul, one_mul] <;> linarith
      | none =>
          simp only [MemoBudget, ht]
          intro a
          apply ih a (put t i a)
          intro H
          have b := bound (Function.update H i a)
          simp only [work, complete_missing t (Function.update H i a) i ht,
            Function.update_self] at b
          rw [complete_resample t H i a ht] at b
          cases paid <;> simp_all only [Bool.false_eq_true, ite_false, ite_true,
            Nat.cast_add, Nat.cast_one,
            zero_add, sub_zero, add_mul, one_mul] <;> linarith

attribute [local irreducible] Start Hit bfollow

private theorem memo_start_mass [Inhabited A] [Fintype A] [Nonempty A]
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

private theorem memo_mean_add_constant [Fintype A] [Nonempty A] (f : A → ℚ) (c : ℚ) :
    mean (fun a => f a + c) = mean f + c := by
  rw [mean_add, mean_const]

attribute [local irreducible] erase lazyMean mean indicator

private theorem memo_paid_step [Inhabited A] [Fintype A] [Nonempty A]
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
      memo_mean_add_constant (fun a => lazyMean (erase (next a)) (put t i a)
        (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) (W-epsilon)
    _ ≤ epsilon + (W-epsilon) := add_le_add head (le_refl (W-epsilon))
    _ = W := by ring


theorem memo_paid_hit_mass [Inhabited A] [Fintype A] [Nonempty A]
    (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ)
    (nonneg : 0 ≤ epsilon)
    (hbad : ∀ (a : I) (T : Table I A) own pend g, dec a T = some (own,pend,g) →
      blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon)
    (q : Marked I A O) (t : Table I A) (W : ℚ) (budget : MemoBudget epsilon q t W) :
    lazyMean (erase q) t (fun r => indicator (Hit dec bad q t r.1)) ≤ W := by
  induction q generalizing t W with
  | done o => simpa [erase, lazyMean, Hit, indicator, MemoBudget] using budget
  | ask paid i next ih =>
    cases ht : t i with
    | some a =>
      simp only [MemoBudget, ht] at budget
      have tail := ih a t (W - if paid then epsilon else 0) budget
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
      simp only [MemoBudget, ht] at budget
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
            ih a (put t i a) W (by simpa using budget a))
          _ = W := mean_const _
      | true =>
        have head := memo_start_mass dec bad epsilon nonneg hbad i (fun a => erase (next a)) t ht
        have tail : ∀ a, lazyMean (erase (next a)) (put t i a)
            (fun r => indicator (Hit dec bad (next a) (put t i a) r.1)) ≤ W-epsilon :=
          fun a => ih a (put t i a) (W-epsilon) (by simpa using budget a)
        simp only [erase, lazyMean, ht]
        exact memo_paid_step dec bad epsilon W i next t head tail


/-- A single semantic work cap suffices. There is no HashLimit premise. -/
theorem paid_hit_mass_of_work [Inhabited A] [Fintype A] [Nonempty A]
    (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ)
    (nonneg : 0 ≤ epsilon)
    (hbad : ∀ (a : I) (T : Table I A) own pend g, dec a T = some (own,pend,g) →
      blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon)
    (q : Marked I A O) (t : Table I A) (Q_H : Nat)
    (hq : ∀ H : I → A, work (complete t H) q ≤ Q_H) :
    lazyMean (erase q) t (fun r => indicator (Hit dec bad q t r.1)) ≤ (Q_H : ℚ)*epsilon := by
  apply memo_paid_hit_mass dec bad epsilon nonneg hbad
  apply memoBudget_of_work
  intro H
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq H) nonneg

#check @memoBudget_of_work
#print axioms memoBudget_of_work
#check @memo_paid_hit_mass
#print axioms memo_paid_hit_mass
#check @paid_hit_mass_of_work
#print axioms paid_hit_mass_of_work
end AspisRR.MarkedMass
end
