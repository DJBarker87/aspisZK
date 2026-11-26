import AspisPrivacyCertificate56aP

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate56aP
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- A singleton window cannot contain an entire nontrivial alphabet.
ADDED length_added is the local list-length input. -/
theorem singleton_avoid64 {A : Type} [Nontrivial A] (l : List A)
    (length_added : l.length ≤ 1) : ∃ a : A, a ∉ l := by
  cases l with
  | nil => exact ⟨Classical.choice (inferInstance : Nonempty A), by simp⟩
  | cons a rest =>
    have empty : rest = [] := by
      apply List.eq_nil_iff_length_eq_zero.mpr
      simp only [List.length_cons] at length_added
      omega
    subst rest
    obtain ⟨b, hb⟩ := exists_ne a
    exact ⟨b, by simpa only [List.mem_singleton] using hb⟩

/-- The concrete byte-layout window has an avoiding State. -/
theorem window_avoid64 (P : Nat) (a : Bytes) : ∃ s : State, s ∉ windows56 P a :=
  singleton_avoid64 (windows56 P a) (windows_length56 P a)

#print axioms singleton_avoid64
#print axioms window_avoid64
end PTOP.AspisPrivacyCertificate62
