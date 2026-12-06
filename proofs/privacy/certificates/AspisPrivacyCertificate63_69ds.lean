import AspisPrivacyCertificate63_69cr

namespace PTOP.AspisPrivacyCertificate62
set_option autoImplicit false

/-- Prepending a chronological prefix preserves a literal segment. Pure
list equality, with no added execution or protocol premise. -/
theorem segment_prepend69 {A : Type} (front before middle after : List A) :
    front ++ (before ++ middle ++ after) = (front ++ before) ++ middle ++ after := by
  simp only [List.append_assoc]

#print axioms segment_prepend69
end PTOP.AspisPrivacyCertificate62
