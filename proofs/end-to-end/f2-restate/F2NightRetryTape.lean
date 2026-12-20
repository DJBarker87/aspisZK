import F2NightRetryWide
import F2NightSamplerTape

/-! The paired evaluator charges both wide decoders. The tape loop retains
the work of the rejecting pair and reuses each returned pair. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open M31RetryOutputFiber

def RetryWork.zero : RetryWork := ⟨0, 0⟩

def RetryWork.add (a b : RetryWork) : RetryWork :=
  ⟨a.wordTests + b.wordTests, a.widePacks + b.widePacks⟩

def meteredPair (xs : WidePairInput) : Option WidePairOutput × RetryWork :=
  let a := meteredWide xs.1
  let b := meteredWide xs.2
  let value := match a.1, b.1 with
    | some x, some y => some (x, y)
    | _, _ => none
  (value, a.2.add b.2)

attribute [local irreducible] meteredWide

theorem meteredPair_value (xs : WidePairInput) :
    (meteredPair xs).1 = actualWidePairSampler xs := by
  change (match (meteredWide xs.1).1, (meteredWide xs.2).1 with
    | some x, some y => some (x, y)
    | _, _ => none) = actualWidePairSampler xs
  rw [meteredWide_value, meteredWide_value]
  rfl

theorem meteredPair_caps (xs : WidePairInput) :
    (meteredPair xs).2.wordTests ≤ 256 ∧ (meteredPair xs).2.widePacks ≤ 2 := by
  obtain ⟨ha, hpa⟩ := meteredWide_caps xs.1
  obtain ⟨hb, hpb⟩ := meteredWide_caps xs.2
  exact ⟨Nat.add_le_add ha hb, Nat.add_le_add hpa hpb⟩

def pairRetryDraw (n : Nat) (xs : ActualWidePairInputTape n) (i : Nat) :
    Option WidePairOutput × RetryWork :=
  if hi : i < n then meteredPair (xs ⟨i, hi⟩) else (none, RetryWork.zero)

private theorem pairRetryDraw_value (n : Nat) (xs : ActualWidePairInputTape n) (i : Nat) :
    (pairRetryDraw n xs i).1 = pairedDraw n xs i := by
  by_cases hi : i < n
  · simp only [pairRetryDraw, pairedDraw, dite_eq_left hi, meteredPair_value]
  · simp only [pairRetryDraw, pairedDraw, dite_eq_right hi]

private theorem pairRetryDraw_caps (n : Nat) (xs : ActualWidePairInputTape n) (i : Nat) :
    (pairRetryDraw n xs i).2.wordTests ≤ 256 ∧
      (pairRetryDraw n xs i).2.widePacks ≤ 2 := by
  by_cases hi : i < n
  · simpa only [pairRetryDraw, dite_eq_left hi] using meteredPair_caps (xs ⟨i, hi⟩)
  · simp [pairRetryDraw, hi, RetryWork.zero]

def scanRetryTape {A : Type} (draw : Nat → Option A × RetryWork) :
    Nat → Array A → RetryWork → (Option (Array A) × Nat) × RetryWork
  | 0, acc, w => ((some acc, acc.size), w)
  | fuel + 1, acc, w =>
    let step := draw acc.size
    let charged := w.add step.2
    match step.1 with
    | none => ((none, acc.size + 1), charged)
    | some a => scanRetryTape draw fuel (acc.push a) charged

theorem scanRetryTape_value {A : Type} (draw : Nat → Option A × RetryWork)
    (fuel : Nat) (acc : Array A) (w : RetryWork) :
    (scanRetryTape draw fuel acc w).1 =
      scanPairDraws (fun i => (draw i).1) fuel acc := by
  induction fuel generalizing acc w with
  | zero => rfl
  | succ fuel ih =>
    cases h : (draw acc.size).1 with
    | none => simp only [scanRetryTape, scanPairDraws, h]
    | some a =>
      simp only [scanRetryTape, scanPairDraws, h]
      exact ih (acc.push a) (w.add (draw acc.size).2)

def sumPairWork (draw : Nat → RetryWork) : Nat → Nat → RetryWork → RetryWork
  | _, 0, w => w
  | start, k + 1, w => sumPairWork draw (start + 1) k (w.add (draw start))

private theorem scanRetryTape_count_ge {A : Type} (draw : Nat → Option A × RetryWork)
    (fuel : Nat) (acc : Array A) (w : RetryWork) :
    acc.size ≤ (scanRetryTape draw fuel acc w).1.2 := by
  induction fuel generalizing acc w with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    cases h : (draw acc.size).1 with
    | none => simp only [scanRetryTape, h, Nat.le_succ]
    | some a =>
      simp only [scanRetryTape, h]
      exact (by simp : acc.size ≤ (acc.push a).size).trans
        (ih (acc.push a) (w.add (draw acc.size).2))

theorem scanRetryTape_cost {A : Type} (draw : Nat → Option A × RetryWork)
    (fuel : Nat) (acc : Array A) (w : RetryWork) :
    (scanRetryTape draw fuel acc w).2 =
      sumPairWork (fun i => (draw i).2) acc.size
        ((scanRetryTape draw fuel acc w).1.2 - acc.size) w := by
  induction fuel generalizing acc w with
  | zero => simp only [scanRetryTape, Nat.sub_self, sumPairWork]
  | succ fuel ih =>
    cases h : (draw acc.size).1 with
    | none =>
      simp only [scanRetryTape, h, Nat.add_sub_cancel_left, sumPairWork]
    | some a =>
      simp only [scanRetryTape, h]
      let charged := w.add (draw acc.size).2
      let count := (scanRetryTape draw fuel (acc.push a) charged).1.2
      have hge := scanRetryTape_count_ge draw fuel (acc.push a) charged
      have hsub : count - acc.size = (count - (acc.push a).size) + 1 := by
        change (acc.push a).size ≤ count at hge
        rw [Array.size_push] at hge ⊢
        omega
      change (scanRetryTape draw fuel (acc.push a) charged).2 =
        sumPairWork (fun i => (draw i).2) acc.size (count - acc.size) w
      rw [ih (acc.push a) charged, hsub, sumPairWork]
      rw [Array.size_push]

theorem sumPairWork_caps (draw : Nat → RetryWork) (start k : Nat) (w : RetryWork)
    (hw : ∀ i, (draw i).wordTests ≤ 256) (hp : ∀ i, (draw i).widePacks ≤ 2) :
    (sumPairWork draw start k w).wordTests ≤ w.wordTests + 256 * k ∧
      (sumPairWork draw start k w).widePacks ≤ w.widePacks + 2 * k := by
  induction k generalizing start w with
  | zero => simp [sumPairWork]
  | succ k ih =>
    have htail := ih (start + 1) (w.add (draw start))
    have htest := hw start
    have hpack := hp start
    simp only [sumPairWork]
    have ht := htail.1
    have hp' := htail.2
    change _ ≤ w.wordTests + (draw start).wordTests + 256 * k at ht
    change _ ≤ w.widePacks + (draw start).widePacks + 2 * k at hp'
    omega

def meteredRetryTape (n : Nat) (xs : ActualWidePairInputTape n) :
    (Option (ActualWidePairOutputTape n) × Nat) × RetryWork :=
  let out := scanRetryTape (pairRetryDraw n xs) n #[] RetryWork.zero
  ((out.1.1.map (assemblePairTape n), out.1.2), out.2)

attribute [local irreducible] scanRetryTape meteredPairTape

theorem meteredRetryTape_value (n : Nat) (xs : ActualWidePairInputTape n) :
    (meteredRetryTape n xs).1 = meteredPairTape n xs := by
  let render (out : Option (Array WidePairOutput) × Nat) :=
    (out.1.map (assemblePairTape n), out.2)
  unfold meteredRetryTape meteredPairTape
  change render (scanRetryTape (pairRetryDraw n xs) n #[] RetryWork.zero).1 =
    render (scanPairDraws (pairedDraw n xs) n #[])
  rw [scanRetryTape_value]
  simp only [pairRetryDraw_value]

theorem meteredRetryTape_cost (n : Nat) (xs : ActualWidePairInputTape n) :
    (meteredRetryTape n xs).2 =
      sumPairWork (fun i => (pairRetryDraw n xs i).2) 0 (meteredPairTape n xs).2 RetryWork.zero := by
  rw [← meteredRetryTape_value n xs]
  unfold meteredRetryTape
  simpa only [Array.size_empty, Nat.sub_zero] using
    scanRetryTape_cost (pairRetryDraw n xs) n #[] RetryWork.zero

theorem meteredRetryTape_caps (n : Nat) (xs : ActualWidePairInputTape n) :
    (meteredRetryTape n xs).2.wordTests ≤ 256 * (meteredPairTape n xs).2 ∧
      (meteredRetryTape n xs).2.widePacks ≤ 2 * (meteredPairTape n xs).2 := by
  rw [meteredRetryTape_cost]
  simpa only [RetryWork.zero, Nat.zero_add] using
    sumPairWork_caps (fun i => (pairRetryDraw n xs i).2) 0 (meteredPairTape n xs).2 RetryWork.zero
      (fun i => (pairRetryDraw_caps n xs i).1) (fun i => (pairRetryDraw_caps n xs i).2)

#print axioms meteredPair_value
#print axioms meteredPair_caps
#print axioms scanRetryTape_value
#print axioms scanRetryTape_cost
#print axioms sumPairWork_caps
#print axioms meteredRetryTape_value
#print axioms meteredRetryTape_cost
#print axioms meteredRetryTape_caps

end AspisE2E.F2Night
