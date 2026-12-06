import ProgramFiniteFubini
import PublicSeedFiniteLaw

noncomputable section
open Classical
namespace ManySpend.PublicSampler
open HonestCall ManySpend.FiniteLaw
set_option autoImplicit false

/-- Replace one ordinal without altering any other seed. -/
def replaceSeed {S : Type} {n : Nat} (t : Fin n → S) (k : Fin n) (s : S) : Fin n → S :=
  fun j => if j = k then s else t j

theorem replaceSeed_at {S : Type} {n : Nat} (t : Fin n → S) (k : Fin n) (s : S) :
    replaceSeed t k s k = s := by simp [replaceSeed]

theorem replaceSeed_other {S : Type} {n : Nat} (t : Fin n → S) (k j : Fin n) (s : S)
    (h : j ≠ k) : replaceSeed t k s j = t j := by simp [replaceSeed,h]

theorem replaceSeed_cons_zero {S : Type} {n : Nat} (head : S) (tail : Fin n → S) (s : S) :
    replaceSeed (Fin.cons head tail) 0 s = Fin.cons s tail := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [replaceSeed]
  · simp [replaceSeed]

theorem replaceSeed_cons_succ {S : Type} {n : Nat} (head : S) (tail : Fin n → S)
    (k : Fin n) (s : S) :
    replaceSeed (Fin.cons head tail) k.succ s = Fin.cons head (replaceSeed tail k s) := by
  have zero_ne : (0 : Fin (n+1)) ≠ k.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [replaceSeed,zero_ne]
  · simp [replaceSeed]

/-- The rest is a normalized, unconditioned full tape. Its selected coordinate
is unused. This redundant coordinate avoids imposing a finite enumeration on
complex dependent public seeds. The observation test remains completely joint. -/
theorem tapeLaw_selected {S : Type} (L : Law S) : ∀ (n : Nat) (k : Fin n)
    (test : (Fin n → S) → ℚ),
    expectation (tapeLaw L n) test =
      expectation (tapeLaw L n) (fun rest => expectation L (fun selected =>
        test (replaceSeed rest k selected))) := by
  intro n
  induction n with
  | zero => intro k; exact Fin.elim0 k
  | succ n ih =>
    intro k test
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [tapeLaw,expectation_bind,expectation_push,replaceSeed_cons_zero]
      rw [expectation_const]
      exact expectation_comm L (tapeLaw L n) (fun head tail => test (Fin.cons head tail))
    · simp only [tapeLaw,expectation_bind,expectation_push,replaceSeed_cons_succ]
      apply congrArg (expectation L)
      funext head
      exact ih j (fun tail => test (Fin.cons head tail))

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.replaceSeed_at
#print axioms ManySpend.PublicSampler.replaceSeed_other
#print axioms ManySpend.PublicSampler.tapeLaw_selected
