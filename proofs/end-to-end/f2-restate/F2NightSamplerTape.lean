import M31PairedWideSamplerLaw

/-! An ordered implementation of the paired tape gate. The array carries the
accepted outputs, so downstream consumers read the stored pairs. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open M31RetryOutputFiber

def scanPairDraws {A : Type} (draw : Nat → Option A) :
    Nat → Array A → Option (Array A) × Nat
  | 0, acc => (some acc, acc.size)
  | fuel + 1, acc =>
    match draw acc.size with
    | none => (none, acc.size + 1)
    | some y => scanPairDraws draw fuel (acc.push y)

theorem scanPairDraws_spec {A : Type} (draw : Nat → Option A)
    (fuel : Nat) (acc : Array A)
    (ha : ∀ i < acc.size, draw i = acc[i]?) :
    let out := scanPairDraws draw fuel acc
    match out.1 with
    | some ys =>
      out.2 = acc.size + fuel ∧ ys.size = out.2 ∧
        ∀ i < ys.size, draw i = ys[i]?
    | none =>
      out.2 ≤ acc.size + fuel ∧ ∃ j, j + 1 = out.2 ∧ draw j = none ∧
        ∀ i < j, ∃ y, draw i = some y := by
  induction fuel generalizing acc with
  | zero => exact ⟨by simp [scanPairDraws], rfl, ha⟩
  | succ fuel ih =>
    cases h : draw acc.size with
    | none =>
      simp only [scanPairDraws, h]
      refine ⟨by omega, acc.size, rfl, h, ?_⟩
      intro i hi
      exact ⟨acc[i], (ha i hi).trans (Array.getElem?_eq_getElem hi)⟩
    | some y =>
      have hp : ∀ i < (acc.push y).size, draw i = (acc.push y)[i]? := by
        intro i hi
        rw [Array.size_push] at hi
        by_cases hi' : i < acc.size
        · rw [ha i hi', Array.getElem?_push]
          simp [hi', Nat.ne_of_lt hi']
        · have he : i = acc.size := by omega
          subst i
          simp [h]
      have hs := ih (acc.push y) hp
      rw [Array.size_push] at hs
      simp only [scanPairDraws, h]
      have hcount : acc.size + (fuel + 1) = acc.size + 1 + fuel := by omega
      rw [hcount]
      exact hs

def pairedDraw (n : Nat) (xs : ActualWidePairInputTape n) (i : Nat) :
    Option WidePairOutput :=
  if hi : i < n then actualWidePairSampler (xs ⟨i, hi⟩) else none

def assemblePairTape (n : Nat) (ys : Array WidePairOutput) : ActualWidePairOutputTape n :=
  fun i => ys.getD i.val (0, 0)

def meteredPairTape (n : Nat) (xs : ActualWidePairInputTape n) :
    Option (ActualWidePairOutputTape n) × Nat :=
  let out := scanPairDraws (pairedDraw n xs) n #[]
  (out.1.map (assemblePairTape n), out.2)

attribute [local irreducible] scanPairDraws actualWidePairSamplerTape actualWidePairSampler

theorem meteredPairTape_spec (n : Nat) (xs : ActualWidePairInputTape n) :
    let out := meteredPairTape n xs
    out.1 = actualWidePairSamplerTape n xs ∧
    (match out.1 with
    | some _ => out.2 = n
    | none => ∃ j : Fin n, out.2 = j.val + 1 ∧ actualWidePairSampler (xs j) = none ∧
        ∀ i : Fin n, i.val < j.val → ∃ y, actualWidePairSampler (xs i) = some y) := by
  have hs := scanPairDraws_spec (pairedDraw n xs) n #[] (by simp)
  simp only [Array.size_empty, Nat.zero_add] at hs
  unfold meteredPairTape
  generalize he : scanPairDraws (pairedDraw n xs) n #[] = out at hs ⊢
  rcases out with ⟨tape, count⟩
  cases tape with
  | none =>
    obtain ⟨hb, j, hj, hno, hpre⟩ := hs
    have hjn : j < n := by omega
    have href : actualWidePairSampler (xs ⟨j, hjn⟩) = none := by
      simpa only [pairedDraw, dite_eq_left hjn] using hno
    refine ⟨?_, ⟨⟨j, hjn⟩, hj.symm, href, ?_⟩⟩
    · exact ((actualWidePairSamplerTape_none_iff n xs).mpr
        (fun hall => by
          obtain ⟨y, hy⟩ := hall ⟨j, hjn⟩
          rw [href] at hy
          cases hy)).symm
    · intro i hi
      obtain ⟨y, hy⟩ := hpre i.val hi
      exact ⟨y, by simpa only [pairedDraw, dite_eq_left i.isLt] using hy⟩
  | some ys =>
    obtain ⟨hc, hsize, hdraw⟩ := hs
    refine ⟨((actualWidePairSamplerTape_some_iff n xs (assemblePairTape n ys)).mpr ?_).symm, hc⟩
    intro i
    have hi : i.val < ys.size := by rw [hsize, hc]; exact i.isLt
    simpa only [assemblePairTape, Array.getD_eq_getD_getElem?, pairedDraw, dite_eq_left i.isLt,
      Array.getElem?_eq_getElem hi, Option.getD_some] using hdraw i.val hi

theorem meteredPairTape_le (n : Nat) (xs : ActualWidePairInputTape n) :
    (meteredPairTape n xs).2 ≤ n := by
  have h := (meteredPairTape_spec n xs).2
  cases he : (meteredPairTape n xs).1 with
  | none =>
    rw [he] at h
    obtain ⟨j, hj, _, _⟩ := h
    rw [hj]
    exact j.isLt
  | some ys =>
    rw [he] at h
    exact h.le

#print axioms scanPairDraws_spec
#print axioms meteredPairTape_spec
#print axioms meteredPairTape_le

end AspisE2E.F2Night
