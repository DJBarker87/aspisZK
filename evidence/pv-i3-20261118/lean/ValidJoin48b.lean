import ValidJoin48a
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The public semantic constructor fixes exactly the payment variant.
The named ADDED correspondence is the same as added_public44/47. -/
theorem public_variant_transfer48 (p) (compiled : I1.Compilation) (sp : DigestPublic)
    (added_public48 : r0.Public.semantic (publicOf32 (.PrivateTransfer p) compiled) = ok sp) :
    sp.variant = .PrivateTransfer := by
  simp only [publicOf32, r0.Public.semantic, private_public, Result.ok.injEq] at added_public48
  subst sp
  rfl

theorem public_variant_withdrawal48 (p) (compiled : I1.Compilation) (sp : DigestPublic)
    (added_public48 : r0.Public.semantic (publicOf32 (.Withdrawal p) compiled) = ok sp) :
    sp.variant = .Withdrawal := by
  simp only [publicOf32, r0.Public.semantic, withdrawal_public, Result.ok.injEq] at added_public48
  subst sp
  rfl

#print axioms public_variant_transfer48
#print axioms public_variant_withdrawal48
#print aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight
#print R0P.copyPatternTuple
#check @List.foldl_hom
#check @List.foldl_map
end I3
