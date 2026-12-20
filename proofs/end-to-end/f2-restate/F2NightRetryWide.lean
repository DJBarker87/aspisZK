import F2NightRetryWord
import M31PairedWideSamplerLaw

/-! Ordered eight-limb decoding with separate word-test and packing charges. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open M31RetryOutputFiber FSRetryOutputUniformity

structure LimbRun (A : Type) (n : Nat) where
  value : Option (Fin n → A)
  visits : Nat
  tests : Nat

def scanLimbs {A : Type} : (n : Nat) → (Fin n → Option A × Nat) → LimbRun A n
  | 0, _ => ⟨some Fin.elim0, 0, 0⟩
  | n + 1, draw =>
    let head := draw 0
    match head.1 with
    | none => ⟨none, 1, head.2⟩
    | some a =>
      let tail := scanLimbs n (fun i => draw i.succ)
      ⟨tail.value.map (Fin.cons a), tail.visits + 1, head.2 + tail.tests⟩

def prefixTests {A : Type} : (n : Nat) → (Fin n → Option A × Nat) → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | n + 1, draw, k + 1 => (draw 0).2 + prefixTests n (fun i => draw i.succ) k

theorem scanLimbs_prefix {A : Type} (n : Nat) (draw : Fin n → Option A × Nat) :
    match (scanLimbs n draw).value with
    | some ys => (scanLimbs n draw).visits = n ∧ ∀ i, (draw i).1 = some (ys i)
    | none => ∃ j : Fin n, (scanLimbs n draw).visits = j.val + 1 ∧ (draw j).1 = none ∧
        ∀ i : Fin n, i.val < j.val → ∃ a, (draw i).1 = some a := by
  induction n with
  | zero => exact ⟨rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
    cases h : (draw 0).1 with
    | none =>
      simp only [scanLimbs, h]
      exact ⟨0, rfl, h, fun i hi => (Nat.not_lt_zero i.val hi).elim⟩
    | some a =>
      have ht := ih (fun i => draw i.succ)
      simp only [scanLimbs, h]
      generalize he : scanLimbs n (fun i => draw i.succ) = tail at ht ⊢
      rcases tail with ⟨result, count, tests⟩
      cases result with
      | none =>
        obtain ⟨j, hj, hno, hp⟩ := ht
        refine ⟨j.succ, congrArg (· + 1) hj, hno, ?_⟩
        exact Fin.cases (fun _ => ⟨a, h⟩) (fun i hi => hp i (Nat.lt_of_succ_lt_succ hi))
      | some ys =>
        refine ⟨congrArg (· + 1) ht.1, ?_⟩
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using h
        · simpa only [Fin.cons_succ] using ht.2 j

theorem scanLimbs_tests {A : Type} (n : Nat) (draw : Fin n → Option A × Nat) :
    (scanLimbs n draw).tests = prefixTests n draw (scanLimbs n draw).visits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h : (draw 0).1 with
    | none =>
      have hz : prefixTests n (fun i => draw i.succ) 0 = 0 := by cases n <;> rfl
      simp only [scanLimbs, h, prefixTests, hz, Nat.add_zero]
    | some a =>
      simp only [scanLimbs, h, prefixTests]
      rw [ih]

theorem prefixTests_le {A : Type} (n : Nat) (draw : Fin n → Option A × Nat)
    (k b : Nat) (hb : ∀ i, (draw i).2 ≤ b) :
    prefixTests n draw k ≤ k * b := by
  induction n generalizing k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [prefixTests, Nat.succ_mul]
      exact Nat.add_le_add (hb 0) (ih (fun i => draw i.succ) k (fun i => hb i.succ))
        |>.trans_eq (Nat.add_comm b (k * b))

structure RetryWork where
  wordTests : Nat
  widePacks : Nat

def wideRetryDraw (xs : EightRetryInputs) : Fin 8 → Option Value × Nat :=
  fun i => meteredRetry (xs i)

def meteredWide (xs : EightRetryInputs) : Option WideExactOutput × RetryWork :=
  let out := scanLimbs 8 (wideRetryDraw xs)
  match out.value with
  | none => (none, ⟨out.tests, 0⟩)
  | some ys => (some (outputToWideExact ys), ⟨out.tests, 1⟩)

attribute [local irreducible] scanLimbs meteredRetry actualEightWideSampler outputToWideExact

theorem meteredWide_value (xs : EightRetryInputs) :
    (meteredWide xs).1 = actualEightWideSampler xs := by
  have hp := scanLimbs_prefix 8 (wideRetryDraw xs)
  unfold meteredWide
  cases h : (scanLimbs 8 (wideRetryDraw xs)).value with
  | none =>
    simp only [h]
    obtain ⟨j, _, hno, _⟩ := h ▸ hp
    exact ((actualEightWideSampler_none_iff xs).mpr (fun hall => by
      obtain ⟨a, ha⟩ := hall j
      have hn := (meteredRetry_value (xs j)).symm.trans (show _ = none from hno)
      rw [ha] at hn
      cases hn)).symm
  | some ys =>
    simp only [h]
    have hs := (h ▸ hp).2
    have hy (i : Fin 8) : output decode31 (xs i) = some (ys i) :=
      (meteredRetry_value (xs i)).symm.trans (hs i)
    have hall : AllEightAccepted xs := fun i => ⟨ys i, hy i⟩
    refine ((actualEightWideSampler_some_iff xs (outputToWideExact ys)).mpr
      ⟨ys, hall, ?_, rfl⟩).symm
    funext i
    exact Option.some.inj ((hy i).symm.trans (canonicalOutput_success (xs i) (hall i)))

theorem meteredWide_cost (xs : EightRetryInputs) :
    let run := scanLimbs 8 (wideRetryDraw xs)
    (meteredWide xs).2.wordTests = prefixTests 8 (wideRetryDraw xs) run.visits ∧
      (meteredWide xs).2.widePacks = if (actualEightWideSampler xs).isSome then 1 else 0 := by
  have he := meteredWide_value xs
  have ht := scanLimbs_tests 8 (wideRetryDraw xs)
  unfold meteredWide at he ⊢
  cases h : (scanLimbs 8 (wideRetryDraw xs)).value with
  | none =>
    simp only [h] at he ⊢
    exact ⟨ht, by rw [← he]; rfl⟩
  | some ys =>
    simp only [h] at he ⊢
    exact ⟨ht, by rw [← he]; rfl⟩

theorem meteredWide_caps (xs : EightRetryInputs) :
    (meteredWide xs).2.wordTests ≤ 128 ∧ (meteredWide xs).2.widePacks ≤ 1 := by
  obtain ⟨ht, hp⟩ := meteredWide_cost xs
  have hlim := scanLimbs_prefix 8 (wideRetryDraw xs)
  have hv : (scanLimbs 8 (wideRetryDraw xs)).visits ≤ 8 := by
    cases he : (scanLimbs 8 (wideRetryDraw xs)).value with
    | none =>
      obtain ⟨j, hj, _, _⟩ := he ▸ hlim
      rw [hj]
      exact j.isLt
    | some ys => exact (he ▸ hlim).1.le
  constructor
  · rw [ht]
    exact (prefixTests_le 8 (wideRetryDraw xs) _ 16
      (fun i => (meteredRetry_bounds (xs i)).2)).trans (Nat.mul_le_mul_right 16 hv)
  · rw [hp]
    split <;> omega

#print axioms scanLimbs_prefix
#print axioms scanLimbs_tests
#print axioms prefixTests_le
#print axioms meteredWide_value
#print axioms meteredWide_cost
#print axioms meteredWide_caps

end AspisE2E.F2Night
