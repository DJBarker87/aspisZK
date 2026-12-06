import AspisSecondOffCollision
import AspisDigPreparedAlignment

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open AspisR1 OraclePortSelectedDraft

/-- Exact authenticated off-collision second-fold family. Prepared alignment is proved;
authentication and absence of a duplicate-leaf collision supply payload consistency. -/
theorem hsecond_oca_proved
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) :
    ∀ pub proof H mpub parsed p g q i,
      Context D X pub proof H mpub parsed p g q i →
      ∀ geometry openings, FoldContext proof p geometry openings →
      SecondFoldEndpointOCA H parsed openings p.queries p.rho p.alpha g geometry .NONE i.data q
        (SelectedChallengeMap.rhoOf i.rho) := by
  intro pub proof H mpub parsed p g q i ctx geometry openings fc authenticated clean
  exact hsecond_payload_consistent D X ContractNe ContractMap
    (Messages.DigFact_preparedAlignment ContractNe ContractUnwrap)
    pub proof H mpub parsed p g q i ctx geometry openings fc
    (second_payload_consistent_off_collision H (codecModelBytes proof) parsed ctx.2.1 q authenticated clean)

#print axioms hsecond_oca_proved
end AspisRefine.Join
end
