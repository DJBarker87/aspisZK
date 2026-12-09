import AspisDigContextQueries
import AspisMerkleHmerkle

/-! Discharge the implementation query-identity premise of the Merkle join. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages

theorem hmerkle
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8) :
    ∀ D X pub proof H mpub parsed p g q i,
      Join.Context D X pub proof H mpub parsed p g q i →
      Join.MerkleEndpoint pub proof H p parsed q :=
  Merkle.hmerkle ContractAny DigFact_queryIdentity

#print axioms hmerkle
end AspisRefine.Messages
end
