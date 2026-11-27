import AspisPrivacyCertificate63_69cr

namespace PTOP.AspisPrivacyCertificate62
set_option autoImplicit false

/-- Cached answers agree independently of fallback draws. All ADDED facts
are local option/equality inputs, with no protocol assumption. -/
theorem getD_some_pair69 {A : Type} (left right : Option A) (value fl fr a b : A)
    (left_cache_added : left = some value) (right_cache_added : right = some value)
    (left_value_added : left.getD fl = a) (right_value_added : right.getD fr = b) : a = b := by
  rw [left_cache_added,Option.getD_some] at left_value_added
  rw [right_cache_added,Option.getD_some] at right_value_added
  exact left_value_added.symm.trans right_value_added

#print axioms getD_some_pair69
end PTOP.AspisPrivacyCertificate62
