import CallLaw31V

/-! Pass 37 (CallNearV).  NEW file; imports CallLaw31V only.  The environment-terminal case of the call: when attempt 0
always returns a non-retried `tag`, the call law is within the not-good mass of the point mass at (0, tag). -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.CallNearV
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot PTOP.CallLawPivot PTOP.ComposeTerminal31P PTOP.CallLaw31V
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem near_env31V {X O : Type} [Fintype X] [Nonempty X] [Fintype O]
    (g : Nat → X → O) (r : O → Prop) (good : X → Prop) (v : Nat → O → ℚ) (tag : O)
    (hr : ¬ r tag) (hg0 : ∀ x, g 0 x = tag) (hs0 : SplitLaw good (g 0) (v 0))
    (hv : ∀ k o, 0 ≤ v k o) (h1 : ∀ k, ∑ o, v k o ≤ 1) (n : ℕ)
    (e : CallLawPivot.Publication O (n+1) → Prop) :
    |(if e (some (0, tag)) then (1:ℚ) else 0) - mass (callLaw31 v r (n+1) 0) e| ≤
      mass (uniform : X → ℚ) (fun x => ¬ good x) := by
  rw [mass_callLaw31_succ]
  obtain ⟨hlow, ν, hν0, hν1, hup⟩ := hs0
  have hmsplit := mass_split31V (X := X) good
  set m := mass (uniform : X → ℚ) (fun x => ¬ good x) with hm
  set G := mass (uniform : X → ℚ) good with hG
  have hm0 : 0 ≤ m := mass_nonneg _ (fun _ => uniform_nonneg _) _
  have hχ : ∀ o, mass (uniform : X → ℚ) (fun x => good x ∧ g 0 x = o) = if o = tag then G else 0 := by
    intro o
    by_cases ho : o = tag
    · subst ho
      simp [hg0, hG]
    · have : mass (uniform : X → ℚ) (fun x => good x ∧ g 0 x = o) = 0 := by
        unfold mass
        apply Finset.sum_eq_zero
        intro x _
        simp [hg0, Ne.symm ho]
      simp [this, ho]
  set e' : CallLawPivot.Publication O n → Prop := fun z => e (z.map (fun p => (p.1.succ, p.2))) with he'
  have hT0 : 0 ≤ mass (callLaw31 v r n 1) e' := call_mass_nonneg31V v r hv n 1 e'
  have hT1 : mass (callLaw31 v r n 1) e' ≤ 1 := call_mass_le_one31V v r hv h1 n 1 e'
  set T' := mass (callLaw31 v r n 1) e' with hT'
  have hρ : 0 ≤ rho (v 0) r := mass_nonneg _ (hv 0) _
  have hvtag : G ≤ v 0 tag := by
    have := hlow tag
    rwa [hχ tag, if_pos rfl] at this
  have hsumA : (∑ o, if r o then (0:ℚ) else if e (some (0, o)) then v 0 o else 0) + rho (v 0) r * T' =
      ∑ o, ((if r o then (0:ℚ) else if e (some (0, o)) then v 0 o else 0) + (if r o then v 0 o else 0) * T') := by
    unfold rho mass
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  rw [hsumA]
  have hlowb : (if e (some (0, tag)) then G else 0) ≤
      ∑ o, ((if r o then (0:ℚ) else if e (some (0, o)) then v 0 o else 0) + (if r o then v 0 o else 0) * T') := by
    have hnn : ∀ o ∈ Finset.univ, 0 ≤ ((if r o then (0:ℚ) else if e (some (0, o)) then v 0 o else 0) +
        (if r o then v 0 o else 0) * T') := by
      intro o _
      have := hv 0 o
      apply add_nonneg
      · split_ifs <;> simp [this]
      · split_ifs <;> simp [this, hT0, mul_nonneg]
    refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ tag))
    by_cases he : e (some (0, tag))
    · simp [hr, he]; exact hvtag
    · simp [hr, he]
  have hupb : ∑ o, ((if r o then (0:ℚ) else if e (some (0, o)) then v 0 o else 0) + (if r o then v 0 o else 0) * T') ≤
      (if e (some (0, tag)) then G else 0) + m := by
    have point : ∀ o, ((if r o then (0:ℚ) else if e (some (0, o)) then v 0 o else 0) + (if r o then v 0 o else 0) * T') ≤
        (if o = tag then (if e (some (0, tag)) then G else 0) else 0) + ν o := by
      intro o
      have hu := hup o
      rw [hχ o] at hu
      have hn := hν0 o
      have hv0 := hv 0 o
      by_cases ho : o = tag
      · subst ho
        simp only [hr, if_true, if_false, zero_mul, add_zero]
        by_cases he : e (some (0, o))
        · simp only [he, if_true]; simp only [if_true] at hu; linarith
        · simp only [he, if_false]; linarith
      · simp only [ho, if_false] at hu ⊢
        by_cases hro : r o
        · simp only [hro, if_true, zero_add]
          nlinarith
        · simp only [hro, if_false, zero_mul, add_zero]
          split_ifs <;> linarith
    calc _ ≤ ∑ o, ((if o = tag then (if e (some (0, tag)) then G else 0) else 0) + ν o) :=
          Finset.sum_le_sum (fun o _ => point o)
      _ = (if e (some (0, tag)) then G else 0) + ∑ o, ν o := by
          rw [Finset.sum_add_distrib]
          simp
      _ ≤ _ := by linarith
  rw [abs_le]
  by_cases he : e (some (0, tag))
  · simp only [he, if_true] at hlowb hupb ⊢
    constructor <;> linarith
  · simp only [he, if_false] at hlowb hupb ⊢
    constructor <;> linarith

#print axioms near_env31V

end PTOP.CallNearV
end
