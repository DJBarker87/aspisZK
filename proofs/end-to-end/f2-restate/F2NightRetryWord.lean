import M31RetryOutputFiber
import Lean.Elab.Tactic.Omega

/-! Ordered scalar retry with one decoder invocation per visited word. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open M31AcceptFiber M31RetryOutputFiber FSRetryOutputUniformity

def scanRetry {W A : Type} (decode : W → Option A) :
    (n : Nat) → (Fin n → W) → Option A × Nat
  | 0, _ => (none, 0)
  | n + 1, xs =>
    match decode (xs 0) with
    | some a => (some a, 1)
    | none =>
      let tail := scanRetry decode n (fun i => xs i.succ)
      (tail.1, tail.2 + 1)

theorem scanRetry_value {W A : Type} (decode : W → Option A) (n : Nat)
    (xs : Fin n → W) :
    (scanRetry decode n xs).1 = firstSome (List.ofFn fun i => decode (xs i)) := by
  induction n with
  | zero => simp [scanRetry, firstSome]
  | succ n ih =>
    rw [List.ofFn_succ, scanRetry]
    cases h : decode (xs 0) with
    | none => simpa only [h, firstSome] using ih (fun i => xs i.succ)
    | some a => simp only [firstSome]

theorem scanRetry_prefix {W A : Type} (decode : W → Option A) (n : Nat)
    (xs : Fin n → W) :
    match (scanRetry decode n xs).1 with
    | none => (scanRetry decode n xs).2 = n ∧ ∀ i, decode (xs i) = none
    | some a => ∃ j : Fin n, (scanRetry decode n xs).2 = j.val + 1 ∧ decode (xs j) = some a ∧
        ∀ i : Fin n, i.val < j.val → decode (xs i) = none := by
  induction n with
  | zero =>
    exact ⟨rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
    cases h : decode (xs 0) with
    | some a =>
      simp only [scanRetry, h]
      exact ⟨0, rfl, h, fun i hi => (Nat.not_lt_zero i.val hi).elim⟩
    | none =>
      have ht := ih (fun i => xs i.succ)
      simp only [scanRetry, h]
      generalize he : scanRetry decode n (fun i => xs i.succ) = tail at ht ⊢
      rcases tail with ⟨res, count⟩
      cases res with
      | none =>
        refine ⟨congrArg (· + 1) ht.1, ?_⟩
        exact Fin.cases h ht.2
      | some a =>
        obtain ⟨j, hj, ha, hp⟩ := ht
        refine ⟨j.succ, congrArg (· + 1) hj, ha, ?_⟩
        exact Fin.cases (fun _ => h) (fun i hi => hp i (Nat.lt_of_succ_lt_succ hi))

def meteredRetry (xs : Fin 16 → Word) : Option Value × Nat :=
  scanRetry decode31 16 xs

theorem meteredRetry_value (xs : Fin 16 → Word) :
    (meteredRetry xs).1 = output decode31 xs :=
  scanRetry_value decode31 16 xs

theorem meteredRetry_prefix (xs : Fin 16 → Word) :
    match (meteredRetry xs).1 with
    | none => (meteredRetry xs).2 = 16 ∧ ∀ i, decode31 (xs i) = none
    | some a => ∃ j : Fin 16, (meteredRetry xs).2 = j.val + 1 ∧ decode31 (xs j) = some a ∧
        ∀ i : Fin 16, i.val < j.val → decode31 (xs i) = none :=
  by
    have hp := scanRetry_prefix decode31 16 xs
    unfold meteredRetry
    generalize he : scanRetry decode31 16 xs = out at hp ⊢
    rcases out with ⟨result, count⟩
    cases result <;> exact hp

theorem meteredRetry_bounds (xs : Fin 16 → Word) :
    1 ≤ (meteredRetry xs).2 ∧ (meteredRetry xs).2 ≤ 16 := by
  have hp := meteredRetry_prefix xs
  cases h : (meteredRetry xs).1 with
  | none =>
    rw [h] at hp
    have hc := hp.1
    omega
  | some a =>
    rw [h] at hp
    obtain ⟨j, hj, _, _⟩ := hp
    rw [hj]
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), j.isLt⟩

#print axioms scanRetry_value
#print axioms scanRetry_prefix
#print axioms meteredRetry_value
#print axioms meteredRetry_prefix
#print axioms meteredRetry_bounds

end AspisE2E.F2Night
