import AspisRefusalTailG35
import AspisCompleteV2Guard3Degree

/-!
# G35 Guard 4 & Final Summary: `earlySearch` (`round_guard3`) Witness-Conditional Transport,
# Eight-Attempt Product Bound, and Non-Vacuity from `failFrac < 1`

This module:
1. Transports `AspisRefine.CompleteV2Guard.earlySearch_fail_fraction_of_witness` (from the
   precompiled `pin3` object `AspisCompleteV2Guard3Degree`) directly onto the real per-attempt
   challenge space `AttemptChallenge`, reducing the distributional Guard 4 hypothesis
   `failFrac (fun x => ¬ earlySearch (issuedOf fallback x)) ≤ pGuard3` to a **single concrete
   point witness** `a₀ : Fin 10 → QM31` satisfying
   `PTOP.EndLink.scheduledChart (PTOP.GuardModel.coverageColumn (recOfAlpha fallback a₀))`,
   at the concrete bound `13770396 / P ≤ 7 / 1000`.
2. Publishes `real_perAttempt_refusal_bound_of_guard3Wit_and_g4d`:
   `failFrac (Refused fallback badPole) ≤ 97 / 1000 + pG4d`,
   closing 13 of the 15 real-event refusal guards unconditionally (`≤ 90 / 1000`), reducing
   `earlySearch` (`round_guard3`) to a single point witness `a₀` (`≤ 7 / 1000`), and retaining
   `G4d` (`semantic_rank` `1080 × 1084`) as its own explicit real-event hypothesis (with `hpole`).
3. Publishes the 8-attempt uniform-product bound `real_eightAttempt_refusal_bound_g35`
   (transport from the random oracle to the uniform product law remains explicitly open, with no
   number attached).
4. Publishes non-vacuity (`exists_not_refused_of_failFrac_lt_one` and
   `exists_passing_challenge_of_guard3Wit_and_g4d`): whenever `failFrac (Refused fallback badPole) < 1`
   (in particular whenever `pG4d < 903 / 1000`, or `≤ 1/3 - 97/1000` for the `1/3` target),
   there exists a real `x : AttemptChallenge` that passes every algebraic refusal check in
   `Refused fallback badPole` (algebraic non-vacuity of G32's `completeness_wallet_full`).
-/

set_option autoImplicit false

noncomputable section

namespace AspisG35.Final

open scoped BigOperators
open FieldInstance54
open PTOP.GuardModel
open AspisG33.Pin3
open AspisG34.Generic
open AspisG34.Pin3
open AspisG34.G4a
open AspisG35.Tail
open AspisRefine.CompleteV2Guard

private theorem zero_mem_copyInactiveRows : (0 : Fin 1024) ∈ R0P.copyInactiveRows :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩

/-- `PTOP.Satisfier.Native.shift` agrees identically with `AspisRefine.CompleteV2Guard.nativeShiftCopy`. -/
theorem native_shift_eq_nativeShiftCopy :
    PTOP.Satisfier.Native.shift = nativeShiftCopy := by
  funext j (x : List QM31)
  unfold PTOP.Satisfier.Native.shift nativeShiftCopy
  by_cases hj : j = 0
  · rw [ite_eq_left hj]
    refine congrArg List.ofFn ?_
    funext i
    rw [ite_eq_left hj]
    unfold R0P.SemSource.successorPoint
    dsimp only
    have hcarry : R0P.SemSource.succCarry (fun k : Fin 10 => x.getD k.val 0) (9 - i.val) =
        ∏ t : Fin 10, if i < t then x.getD t.val 0 else 1 := by
      have hgen : ∀ k : ℕ, k ≤ 9 →
          R0P.SemSource.succCarry (fun m : Fin 10 => x.getD m.val 0) k =
            ∏ t : Fin 10, if 9 - k < t.val then x.getD t.val 0 else 1 := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [R0P.SemSource.succCarry]
          symm
          refine Finset.prod_eq_one fun t _ => ?_
          have : ¬ (9 - 0 < t.val) := by omega
          rw [ite_eq_right this]
        | succ k ih =>
          intro hk
          rw [R0P.SemSource.succCarry, dite_eq_left (by omega : k < 10), ih (by omega)]
          let idx : Fin 10 := ⟨9 - k, by omega⟩
          have he1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin 10))
            (fun t : Fin 10 => if 9 - (k + 1) < t.val then x.getD t.val 0 else 1) (Finset.mem_univ idx)
          have he2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin 10))
            (fun t : Fin 10 => if 9 - k < t.val then x.getD t.val 0 else 1) (Finset.mem_univ idx)
          have h1 : 9 - (k + 1) < idx.val := by dsimp [idx]; omega
          have h2 : ¬ (9 - k < idx.val) := by dsimp [idx]; omega
          rw [ite_eq_left h1] at he1
          rw [ite_eq_right h2, one_mul] at he2
          rw [← he1, ← he2]
          refine congrArg (x.getD (9 - k) 0 * ·) ?_
          refine Finset.prod_congr rfl fun t ht => ?_
          have hne : t.val ≠ 9 - k := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
          by_cases hlt : 9 - k < t.val
          · rw [ite_eq_left hlt, ite_eq_left (by omega : 9 - (k + 1) < t.val)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ (9 - (k + 1) < t.val))]
      rw [hgen (9 - i.val) (by omega), show 9 - (9 - i.val) = i.val by omega]
      refine Finset.prod_congr rfl fun t _ => ?_
      by_cases hlt : i.val < t.val
      · rw [ite_eq_left hlt, ite_eq_left (Fin.lt_def.mpr hlt)]
      · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (Fin.lt_def.mp h))]
    change x.getD i.val 0 + R0P.SemSource.succCarry (K := QM31) (fun k : Fin 10 => x.getD k.val 0) (9 - i.val) -
        (x.getD i.val 0 * R0P.SemSource.succCarry (K := QM31) (fun k : Fin 10 => x.getD k.val 0) (9 - i.val) +
          x.getD i.val 0 * R0P.SemSource.succCarry (K := QM31) (fun k : Fin 10 => x.getD k.val 0) (9 - i.val)) = _
    rw [hcarry]
    ring
  · rw [ite_eq_right hj]
    refine congrArg List.ofFn ?_
    funext i
    rw [ite_eq_right hj]
    unfold R0P.SemSource.xor12Point
    by_cases h : i.val = 6 ∨ i.val = 7
    · have h' : i.val = 7 ∨ i.val = 6 := h.symm
      simp only [h, h', ↓reduceIte]; rfl
    · have h' : ¬ (i.val = 7 ∨ i.val = 6) := fun hc => h hc.symm
      simp only [h, h', ↓reduceIte]; rfl

attribute [local instance] Classical.propDecidable

/-! ## 1. Canonical `AttemptChallenge` family indexed by `alpha : Fin 10 → QM31` -/

def defaultQueries : Fin 22 ↪ Fin (4 * 65536) where
  toFun i := ⟨i.val, by omega⟩
  inj' i j h := Fin.ext (Fin.mk.inj h)

def x0Alpha (a : Fin 10 → QM31) : AttemptChallenge where
  lam := 0
  chi := 0
  alpha := a
  t0 := 0
  t1 := 0
  gamma := 0
  kappa := 0
  alpha0 := 0
  alpha1 := 0
  queries := defaultQueries

instance : Nonempty AttemptChallenge := ⟨x0Alpha (fun _ => 0)⟩

/-- Canonical `Public` record family indexed only by `alpha : Fin 10 → QM31`. -/
def recOfAlpha (fallback : QM31 × QM31) (a : Fin 10 → QM31) :
    PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges :=
  issuedOf fallback (x0Alpha a)

private def canonicalOrder (fallback : QM31 × QM31) : _root_.Equiv (Fin 1024) (Fin 10 → Bool) :=
  (recOfAlpha fallback (fun _ => 0)).order

private def canonicalFirst (fallback : QM31 × QM31) : Fin 56 → Fin 1024 :=
  (recOfAlpha fallback (fun _ => 0)).first

private theorem issuedOf_order_eq_canonical (fallback : QM31 × QM31) (x : AttemptChallenge) :
    (issuedOf fallback x).order = canonicalOrder fallback := rfl

private theorem issuedOf_first_eq_canonical (fallback : QM31 × QM31) (x : AttemptChallenge) :
    (issuedOf fallback x).first = canonicalFirst fallback := rfl

private theorem issuedOf_shift_eq_copy (fallback : QM31 × QM31) (x : AttemptChallenge) :
    (issuedOf fallback x).shift = nativeShiftCopy :=
  (issuedOf_shift fallback x).trans native_shift_eq_nativeShiftCopy

/-! ## 2. `earlySearch (issuedOf fallback x)` depends only on `x.alpha` -/

theorem coverageColumn_issuedOf_eq_recOfAlpha (fallback : QM31 × QM31) (x : AttemptChallenge) :
    PTOP.GuardModel.coverageColumn (issuedOf fallback x) =
      PTOP.GuardModel.coverageColumn (recOfAlpha fallback x.alpha) := by
  let f1 : (Fin 10 → QM31) → PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges :=
    fun a => issuedOf fallback { x with alpha := a }
  have hrep1 := coverageEntryS_rep f1 (canonicalOrder fallback) (canonicalFirst fallback)
    (fun r => r ∈ R0P.copyInactiveRows)
    (fun a => funext (issuedOf_alpha fallback { x with alpha := a }))
    (fun a => issuedOf_shift_eq_copy fallback { x with alpha := a })
    (fun a => issuedOf_order_eq_canonical fallback { x with alpha := a })
    (fun a => issuedOf_first_eq_canonical fallback { x with alpha := a })
    (fun a r => issuedOf_inactive_iff fallback { x with alpha := a } r)
    x.alpha
  have hrep2 := coverageEntryS_rep (recOfAlpha fallback) (canonicalOrder fallback) (canonicalFirst fallback)
    (fun r => r ∈ R0P.copyInactiveRows)
    (fun a => funext (issuedOf_alpha fallback (x0Alpha a)))
    (fun a => issuedOf_shift_eq_copy fallback (x0Alpha a))
    (fun a => issuedOf_order_eq_canonical fallback (x0Alpha a))
    (fun a => issuedOf_first_eq_canonical fallback (x0Alpha a))
    (fun a r => issuedOf_inactive_iff fallback (x0Alpha a) r)
    x.alpha
  funext j coord
  have hx : ({ x with alpha := x.alpha } : AttemptChallenge) = x := by cases x; rfl
  have hf1 : f1 x.alpha = issuedOf fallback x := congrArg (issuedOf fallback) hx
  have h1 := hrep1 coord j
  rw [hf1] at h1
  exact h1.symm.trans (hrep2 coord j)

theorem earlySearch_issuedOf_iff_recOfAlpha (fallback : QM31 × QM31) (x : AttemptChallenge) :
    PTOP.GuardModel.earlySearch (issuedOf fallback x) ↔
      PTOP.GuardModel.earlySearch (recOfAlpha fallback x.alpha) := by
  unfold PTOP.GuardModel.earlySearch
  have h0x := issuedOf_inactive_iff fallback x 0
  have h0a := issuedOf_inactive_iff fallback (x0Alpha x.alpha) 0
  change (PTOP.GuardModel.inactive (issuedOf fallback x) 0 ∧
      PTOP.EndLink.scheduledChart (PTOP.GuardModel.coverageColumn (issuedOf fallback x))) ↔
    (PTOP.GuardModel.inactive (issuedOf fallback (x0Alpha x.alpha)) 0 ∧
      PTOP.EndLink.scheduledChart (PTOP.GuardModel.coverageColumn (recOfAlpha fallback x.alpha)))
  rw [h0x, h0a, coverageColumn_issuedOf_eq_recOfAlpha fallback x]

/-! ## 3. Transport of `earlySearch_fail_fraction_of_witness` onto `AttemptChallenge` -/

private def alphaLimbsEquiv : _root_.Equiv (Fin (10 * 4) → M31) (Fin 10 → QM31) where
  toFun := alphaOf
  invFun a := (alphaLimbs a) ∘ vEquiv.symm
  left_inv w := by
    funext k
    simp only [Function.comp, alphaLimbs_alphaOf, Equiv.apply_symm_apply]
  right_inv a := by
    funext i
    simp only [alphaOf, Function.comp, Equiv.symm_apply_apply, alphaLimbs]
    exact ofLimb_limb (a i)

private theorem failFrac_fun_le_of_filter_bound {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : (ι → α) → Prop) [DecidablePred P] (rhs : NNRat)
    (hb : ∀ (S : Finset α) (T : Finset (ι → α)),
      S = Finset.univ →
      T ⊆ Fintype.piFinset (fun _ : ι => S) →
      (∀ w ∈ T, P w) →
      (T.card : NNRat) / ((S.card : NNRat) ^ Fintype.card ι) ≤ rhs) :
    failFrac P ≤ rhs := by
  have h1 := hb Finset.univ (Finset.univ.filter P) rfl
    (fun _ _ => Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _)
    (fun _ hw => (Finset.mem_filter.mp hw).2)
  unfold failFrac
  rwa [Fintype.card_fun, ← Finset.card_univ, Nat.cast_pow]

theorem earlySearch_real_failFrac_of_witness (fallback : QM31 × QM31)
    (a₀ : Fin 10 → QM31)
    (hwit : PTOP.EndLink.scheduledChart (PTOP.GuardModel.coverageColumn (recOfAlpha fallback a₀))) :
    failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)) ≤
      (7 : NNRat) / 1000 := by
  have hcongr : failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)) =
      failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.earlySearch (recOfAlpha fallback x.alpha)) :=
    failFrac_congr _ _ fun x => not_congr (earlySearch_issuedOf_iff_recOfAlpha fallback x)
  rw [hcongr, failFrac_of_alpha (fun a => ¬ PTOP.GuardModel.earlySearch (recOfAlpha fallback a))]
  rw [← failFrac_equiv alphaLimbsEquiv]
  have hhinact0 : PTOP.GuardModel.inactive (recOfAlpha fallback a₀) 0 :=
    (issuedOf_inactive_iff fallback (x0Alpha a₀) 0).mpr zero_mem_copyInactiveRows
  refine failFrac_fun_le_of_filter_bound
    (fun w : Fin (10 * 4) → M31 => ¬ PTOP.GuardModel.earlySearch (recOfAlpha fallback (alphaOf w)))
    ((7 : NNRat) / 1000) ?_
  intro S T hS hTS hT
  have hbound := earlySearch_fail_fraction_of_witness (recOfAlpha fallback)
    (canonicalOrder fallback) (canonicalFirst fallback) (fun r => r ∈ R0P.copyInactiveRows)
    (fun a => funext (issuedOf_alpha fallback (x0Alpha a)))
    (fun a => issuedOf_shift_eq_copy fallback (x0Alpha a))
    (fun a => issuedOf_order_eq_canonical fallback (x0Alpha a))
    (fun a => issuedOf_first_eq_canonical fallback (x0Alpha a))
    (fun a r => issuedOf_inactive_iff fallback (x0Alpha a) r)
    a₀ hhinact0 hwit S T hTS hT
  have hScard : S.card = FieldInstance54.P := by
    subst hS; simp [FieldInstance54.M31, FieldInstance54.P]
  rw [Fintype.card_fin]
  refine hbound.trans ?_
  rw [hScard]
  show (13770396 : NNRat) / (2147483647 : NNRat) ≤ (7 : NNRat) / 1000
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  norm_num

/-! ## 4. Top-Level G35 Refusal Bounds and Non-Vacuity from `failFrac < 1` -/

/-- Per-attempt refusal bound with 13 of 15 guards closed unconditionally (`≤ 90 / 1000`),
Guard 4 (`earlySearch` / `round_guard3`) reduced to a single concrete point witness `a₀`
(`≤ 7 / 1000`), and `G4d` retained as its own explicit real-event hypothesis (with `hpole`). -/
theorem real_perAttempt_refusal_bound_of_guard3Wit_and_g4d
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096)
    (a₀ : Fin 10 → QM31)
    (hGuard3Wit : PTOP.EndLink.scheduledChart (PTOP.GuardModel.coverageColumn (recOfAlpha fallback a₀)))
    (pG4d : NNRat)
    (hG4d : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d) :
    failFrac (Refused fallback badPole) ≤ (97 : NNRat) / 1000 + pG4d := by
  have h := real_perAttempt_refusal_bound_of_two_open_guards fallback badPole hpole
    ((7 : NNRat) / 1000) pG4d
    (earlySearch_real_failFrac_of_witness fallback a₀ hGuard3Wit) hG4d
  calc failFrac (Refused fallback badPole)
      ≤ (90 : NNRat) / 1000 + (7 : NNRat) / 1000 + pG4d := h
    _ = (97 : NNRat) / 1000 + pG4d := by ring

/-- Eight-attempt refusal bound over independent uniform `Fin 8 → AttemptChallenge` tuples.
Transport from the random oracle to this uniform product law is a separate open step (no number). -/
theorem real_eightAttempt_refusal_bound_g35
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096)
    (a₀ : Fin 10 → QM31)
    (hGuard3Wit : PTOP.EndLink.scheduledChart (PTOP.GuardModel.coverageColumn (recOfAlpha fallback a₀)))
    (pG4d : NNRat)
    (hG4d : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d) :
    failFrac (fun xs : Fin 8 → AttemptChallenge => ∀ k : Fin 8, Refused fallback badPole (xs k)) ≤
      ((97 : NNRat) / 1000 + pG4d) ^ 8 :=
  real_eightAttempt_refusal_bound fallback badPole _
    (real_perAttempt_refusal_bound_of_guard3Wit_and_g4d fallback badPole hpole a₀ hGuard3Wit pG4d hG4d)

/-- Generic non-vacuity: any event on a nonempty finite space with `failFrac < 1` has a passing point. -/
theorem exists_not_of_failFrac_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] (h : failFrac P < 1) :
    ∃ x : Ω, ¬ P x := by
  by_contra hall
  push Not at hall
  have hfilt : Finset.univ.filter P = Finset.univ := by
    ext x; simp [hall x]
  have hpos : (0 : NNRat) < (Fintype.card Ω : NNRat) := by
    exact_mod_cast Fintype.card_pos (α := Ω)
  have heq : failFrac P = 1 := by
    unfold failFrac
    rw [hfilt, Finset.card_univ, div_self (ne_of_gt hpos)]
  exact ne_of_lt h heq

/-- Algebraic non-vacuity of the real refusal suite (`completeness_wallet_full` checks):
from `failFrac (Refused fallback badPole) < 1`, some real challenge passes every algebraic check. -/
theorem exists_passing_challenge_of_failFrac_lt_one
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (h : failFrac (Refused fallback badPole) < 1) :
    ∃ x : AttemptChallenge, ¬ Refused fallback badPole x :=
  exists_not_of_failFrac_lt_one (Refused fallback badPole) h

/-- Non-vacuity under `hpole`, a single `earlySearch` witness `a₀`, and `pG4d < 903 / 1000`. -/
theorem exists_passing_challenge_of_guard3Wit_and_g4d
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096)
    (a₀ : Fin 10 → QM31)
    (hGuard3Wit : PTOP.EndLink.scheduledChart (PTOP.GuardModel.coverageColumn (recOfAlpha fallback a₀)))
    (pG4d : NNRat)
    (hG4d : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d)
    (hsum : (97 : NNRat) / 1000 + pG4d < 1) :
    ∃ x : AttemptChallenge, ¬ Refused fallback badPole x :=
  exists_passing_challenge_of_failFrac_lt_one fallback badPole
    (lt_of_le_of_lt
      (real_perAttempt_refusal_bound_of_guard3Wit_and_g4d fallback badPole hpole a₀ hGuard3Wit pG4d hG4d)
      hsum)

end AspisG35.Final
