import F2NightRetryTape

/-! A failed pair can still incur a successful wide pack. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open M31AcceptFiber M31RetryOutputFiber FSRetryOutputUniformity

private def rejectedWords : RetryInput := fun _ => ⟨2147483647, by decide⟩
private def acceptedWords : RetryInput := fun _ => ⟨0, by decide⟩
private def mixedPair : WidePairInput := (fun _ => rejectedWords, fun _ => acceptedWords)

private theorem rejectedRetry : meteredRetry rejectedWords = (none, 16) := by
  rfl

private theorem acceptedRetry : meteredRetry acceptedWords = (some zeroValue, 1) := by
  rfl

attribute [local irreducible] meteredRetry scanLimbs meteredWide

private theorem prefixTests_constant (n : Nat) (k : Nat) (h : k ≤ n) :
    prefixTests n (fun _ => (some zeroValue, 1)) k = k := by
  induction n generalizing k with
  | zero =>
    have hz : k = 0 := Nat.eq_zero_of_le_zero h
    subst k
    rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [prefixTests, ih k (Nat.le_of_succ_le_succ h)]
      omega

private theorem rejectedWide :
    meteredWide mixedPair.1 = (none, ⟨16, 0⟩) := by
  have hd : wideRetryDraw mixedPair.1 = fun _ => (none, 16) := by
    funext i
    exact rejectedRetry
  unfold meteredWide
  rw [hd]
  simp only [scanLimbs]

private theorem acceptedWide :
    meteredWide mixedPair.2 = (actualEightWideSampler mixedPair.2, ⟨8, 1⟩) := by
  have hd : wideRetryDraw mixedPair.2 = fun _ => (some zeroValue, 1) := by
    funext i
    exact acceptedRetry
  have hout : (scanLimbs 8 (wideRetryDraw mixedPair.2)).value.isSome = true := by
    have hp := scanLimbs_prefix 8 (wideRetryDraw mixedPair.2)
    cases h : (scanLimbs 8 (wideRetryDraw mixedPair.2)).value with
    | none =>
      obtain ⟨j, _, hj, _⟩ := h ▸ hp
      rw [hd] at hj
      cases hj
    | some ys => rfl
  have hvis : (scanLimbs 8 (wideRetryDraw mixedPair.2)).visits = 8 := by
    have hp := scanLimbs_prefix 8 (wideRetryDraw mixedPair.2)
    cases h : (scanLimbs 8 (wideRetryDraw mixedPair.2)).value with
    | none =>
      rw [h] at hout
      cases hout
    | some ys => exact (h ▸ hp).1
  have ha : (actualEightWideSampler mixedPair.2).isSome = true := by
    cases h : actualEightWideSampler mixedPair.2 with
    | some y => rfl
    | none =>
      exfalso
      apply (actualEightWideSampler_none_iff mixedPair.2).mp h
      intro i
      exact ⟨zeroValue, (meteredRetry_value acceptedWords).symm.trans
        (congrArg Prod.fst acceptedRetry)⟩
  obtain ⟨ht, hp⟩ := meteredWide_cost mixedPair.2
  have hw : (meteredWide mixedPair.2).2.wordTests = 8 := by
    rw [ht, hvis, hd]
    exact prefixTests_constant 8 8 (Nat.le_refl _)
  exact Prod.ext (meteredWide_value mixedPair.2) (by
    cases h : (meteredWide mixedPair.2).2
    simp only [h] at hw hp
    rw [ha] at hp
    cases hw
    cases hp
    rfl)

theorem mixedPair_refusal_cost :
    meteredPair mixedPair = (none, ⟨24, 1⟩) := by
  unfold meteredPair
  rw [rejectedWide, acceptedWide]
  cases actualEightWideSampler mixedPair.2 <;> rfl

theorem retryTape_first_refusal_one_pack (n : Nat) :
    meteredRetryTape (n + 1) (fun _ => mixedPair) = ((none, 1), ⟨24, 1⟩) := by
  have hd : pairRetryDraw (n + 1) (fun _ => mixedPair) 0 = (none, ⟨24, 1⟩) := by
    simp only [pairRetryDraw, dite_eq_left (Nat.zero_lt_succ n), mixedPair_refusal_cost]
  unfold meteredRetryTape
  simp only [scanRetryTape, Array.size_empty, hd]
  rfl

#print axioms mixedPair_refusal_cost
#print axioms retryTape_first_refusal_one_pack

end AspisE2E.F2Night
