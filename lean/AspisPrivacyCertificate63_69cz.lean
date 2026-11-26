import AspisPrivacyCertificate63_69cr

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The finite address encoder preserves an admitted literal address.
ADDED membership is the local domain fact, not a new domain assumption. -/
theorem recode_val69 (domain : Finset Bytes) (anchor : ↥domain) (a : Bytes)
    (member_added : a ∈ domain) : (PTOP.ComposeP.recode domain anchor a).val = a := by
  simp only [PTOP.ComposeP.recode,dif_pos member_added]

#print axioms recode_val69
end PTOP.AspisPrivacyCertificate62
