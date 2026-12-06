import AspisPrivacyCertificate63_70ha

namespace PTOP.AspisPrivacyCertificate62
set_option autoImplicit false

/-- Pure strong-induction skeleton for the complete transcript chain. ADDED
step_added is the still-open step construction, and payload_added is its
still-open payload case analysis. Neither is discharged by this theorem. -/
theorem transcript_chain_induction70 (P payload : Fin 115 → Prop)
    (step_added : ∀ t, (∀ r, transcriptChainOrder70 r t → P r) → payload t → P t)
    (payload_added : ∀ t, (∀ r, transcriptChainOrder70 r t → P r) → payload t) :
    ∀ t, P t := by
  suffices all : ∀ n, ∀ hn : n < 115, P ⟨n,hn⟩ from fun t => all t.val t.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have previous : ∀ r, transcriptChainOrder70 r (⟨n,hn⟩ : Fin 115) → P r := by
      intro r hr
      exact ih r.val hr r.isLt
    exact step_added ⟨n,hn⟩ previous (payload_added ⟨n,hn⟩ previous)

#print axioms transcript_chain_induction70
end PTOP.AspisPrivacyCertificate62
