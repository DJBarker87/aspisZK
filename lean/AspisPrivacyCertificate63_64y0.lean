import AspisPrivacyCertificate63_64y

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
set_option autoImplicit false

/-- Remove the successful-output Option wrapper without changing the log.
ADDED same_added is the interpreter equality being transported. -/
theorem option_pair_inj64 {A B : Type} (r s : A × B)
    (same_added : (r.1,some r.2) = (s.1,some s.2)) : r = s := by
  apply Prod.ext
  · exact congrArg (fun z : A × Option B => z.1) same_added
  · exact Option.some.inj (congrArg (fun z : A × Option B => z.2) same_added)

#print axioms option_pair_inj64
end PTOP.AspisPrivacyCertificate62
