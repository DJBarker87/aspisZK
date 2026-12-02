import BindPublicEmission
import AspisSemanticTerminalTransport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1 AspisR1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The native base cell embeds through both quadratic extensions. -/
theorem semanticBase_wide (x : aspis_core.field.M31) :
    maskEmbed (semanticBase x)=ExactBaseProjection.embed (absM31 x) := by
  ext <;> simp [maskEmbed,semanticBase,ExactBaseProjection.embed]

/-- The native adapter and corrected wire retain the same public fields. -/
theorem semantic_transfer_public_wide
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition) (sp : SemanticPublic)
    (h : r0.Public.semantic (.Transfer p t)=.ok sp) :
    AspisR1.SpendDataMap.mapPublic maskEmbed (semanticPublic sp)=
      AspisR1.SpendDataMap.mapPublic ExactBaseProjection.embed
        (SemanticPublicWire.toPublic (BindPublicEmission.transferWire p t)) := by
  simp only [r0.Public.semantic,private_public] at h
  cases Result.ok_injective h
  simp [semanticPublic,AspisR1.SpendDataMap.mapPublic,AspisR1.SpendDataMap.digest,
    SemanticPublicWire.toPublic,BindPublicEmission.transferWire,
    semanticDigest,absDigest,absFrontier,absIndex,semanticBase_wide,
    byteAbs,absVariant,BindPublicEmission.absWord,BindPublicEmission.absBytes32,codecRawWord]
  all_goals repeat' apply And.intro
  all_goals first | (funext j; exact semanticBase_wide _) | (funext i j; exact semanticBase_wide _) | rfl

/-- The withdrawal adapter retains its amount and destination as well as all
transition and binding fields; this is a representation theorem. -/
theorem semantic_withdrawal_public_wide
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition) (sp : SemanticPublic)
    (h : r0.Public.semantic (.Withdrawal p t)=.ok sp) :
    AspisR1.SpendDataMap.mapPublic maskEmbed (semanticPublic sp)=
      AspisR1.SpendDataMap.mapPublic ExactBaseProjection.embed
        (SemanticPublicWire.toPublic (BindPublicEmission.withdrawalWire p t)) := by
  simp only [r0.Public.semantic,withdrawal_public] at h
  cases Result.ok_injective h
  simp [semanticPublic,AspisR1.SpendDataMap.mapPublic,AspisR1.SpendDataMap.digest,
    SemanticPublicWire.toPublic,BindPublicEmission.withdrawalWire,
    semanticDigest,absDigest,absFrontier,absIndex,semanticBase_wide,
    byteAbs,absVariant,BindPublicEmission.absWord,BindPublicEmission.absBytes32,codecRawWord]
  all_goals repeat' apply And.intro
  all_goals first | (funext j; exact semanticBase_wide _) | (funext i j; exact semanticBase_wide _) | rfl

#print axioms semanticBase_wide
#print axioms semantic_transfer_public_wide
#print axioms semantic_withdrawal_public_wide
end AspisRefine.Semantic
