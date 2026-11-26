import AspisPrivacyCertificate63_69g

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57fP
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Whether an attempt has a selected non-nonce fill origin. -/
def fillSelected69 (inventory : Finset J57) (k : Fin 8) : Prop :=
  ∃ field, field ≠ .nonce ∧ Sum.inr (k,field) ∈ inventory

theorem closed_root69 (inventory : Finset J57) (k : Fin 8) (i : Fin 16) :
    Sum.inr (k,.root i) ∈ coinFillClosure65 inventory ↔ fillSelected69 inventory k := by
  simp only [coinFillClosure65,Finset.mem_filter,Finset.mem_univ,true_and,fillSelected69]

theorem closed_salt69 (inventory : Finset J57) (k : Fin 8) (i : Fin 16) :
    Sum.inr (k,.saltSeed i) ∈ coinFillClosure65 inventory ↔ fillSelected69 inventory k := by
  simp only [coinFillClosure65,Finset.mem_filter,Finset.mem_univ,true_and,fillSelected69]

/-- Equality of fill-closed inventories has exactly three components.
This pure core does not assert native compatibility. -/
theorem closed_eq_iff69 (left right : Finset J57) :
    coinFillClosure65 left = coinFillClosure65 right ↔
      (∀ i, Sum.inl i ∈ left ↔ Sum.inl i ∈ right) ∧
      (∀ k, Sum.inr (k,.nonce) ∈ left ↔ Sum.inr (k,.nonce) ∈ right) ∧
      (∀ k, fillSelected69 left k ↔ fillSelected69 right k) := by
  constructor
  · intro equal_added
    constructor
    · intro i
      simpa only [coinFillClosure_tape65] using
        (show Sum.inl i ∈ coinFillClosure65 left ↔ Sum.inl i ∈ coinFillClosure65 right by rw [equal_added])
    constructor
    · intro k
      simpa only [coinFillClosure_nonce65] using
        (show Sum.inr (k,.nonce) ∈ coinFillClosure65 left ↔ Sum.inr (k,.nonce) ∈ coinFillClosure65 right by rw [equal_added])
    · intro k
      simpa only [closed_root69] using
        (show Sum.inr (k,.root 0) ∈ coinFillClosure65 left ↔ Sum.inr (k,.root 0) ∈ coinFillClosure65 right by rw [equal_added])
  · rintro ⟨tape_added,nonce_added,fill_added⟩
    apply Finset.ext
    intro j
    cases j with
    | inl i => simpa only [coinFillClosure_tape65] using tape_added i
    | inr cn =>
      rcases cn with ⟨k,field⟩
      cases field with
      | nonce => simpa only [coinFillClosure_nonce65] using nonce_added k
      | root i => simpa only [closed_root69] using fill_added k
      | saltSeed i => simpa only [closed_salt69] using fill_added k

#print axioms closed_root69
#print axioms closed_salt69
#print axioms closed_eq_iff69
end PTOP.AspisPrivacyCertificate62
