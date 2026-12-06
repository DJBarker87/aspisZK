import AspisGeomEqualityTablesProved
import AspisDigHweights

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join

/-- Exact guarded Weights family with only the two emitted library contracts. -/
theorem hweights_proved
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : AspisR1.LiteralByteProtocol.Decoder) (X : AspisR1.LiteralByteProtocol.Extractor) :
    ∀ pub proof H mpub parsed p g q i,
      Context D X pub proof H mpub parsed p g q i → WeightsEndpoint p i.data :=
  Messages.hweights ContractNe ContractUnwrap D X geomFact_equalityTables

#print axioms hweights_proved
end AspisRefine.Join
end
