import AspisDigPreparedAlignment

/-! Remove the DIG implementation premise from the exact guarded WTS family. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages

theorem hweights
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : AspisR1.LiteralByteProtocol.Decoder) (X : AspisR1.LiteralByteProtocol.Extractor)
    (geom : GeomFact_equalityTables) :
    ∀ pub proof H mpub parsed p g q i,
      Join.Context D X pub proof H mpub parsed p g q i → Join.WeightsEndpoint p i.data :=
  Join.hweights D X (DigFact_preparedAlignment ContractNe ContractUnwrap) geom

#print axioms hweights
end AspisRefine.Messages
end
