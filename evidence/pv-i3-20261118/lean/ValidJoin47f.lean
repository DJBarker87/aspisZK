import ValidJoin47d

namespace I3
open ProverAspis

/-- S2 carries no payment-kind information: a transport-only map cannot
supply both model variants needed by the two successful compile entries.
This does not refute validity at a correctly bound payment variant. -/
theorem no_transport_only_variant47 :
    ¬ ∃ f : transport.Variant → R0P.Variant,
      f variantOf47 = .privateTransfer ∧ f variantOf47 = .withdrawal := by
  rintro ⟨f, hp, hw⟩
  have h : R0P.Variant.privateTransfer = R0P.Variant.withdrawal := hp.symm.trans hw
  cases h

#print axioms no_transport_only_variant47
end I3
