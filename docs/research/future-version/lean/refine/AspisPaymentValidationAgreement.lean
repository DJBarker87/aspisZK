import AspisPaymentDigestAgreement

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std

theorem digest_canonical_agreement (a : Array U32 8#usize) :
    AspisX2.aspis_statement.pool_v1.payment_relation.digest_is_canonical a =
    AspisX1.aspis_statement.pool_v1.payment_relation.digest_is_canonical a := by
  unfold AspisX2.aspis_statement.pool_v1.payment_relation.digest_is_canonical
    AspisX1.aspis_statement.pool_v1.payment_relation.digest_is_canonical
    AspisX2.aspis_core.field.P AspisX1.aspis_core.field.P
  rfl

/-- Native common-public validation, with every field kept symbolic. -/
theorem common_validation_agreement
    (pool deployment : Array U8 32#usize) (sequence : U64)
    (root nullifier : Array U32 8#usize) (asset : U32) :
    AspisX2.aspis_statement.pool_v1.payment_relation.validate_common
      ⟨pool,deployment,sequence,root,nullifier,asset⟩ =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.validate_common
        ⟨pool,deployment,sequence,root,nullifier,asset⟩) := by
  rw [mapDecoded_outer]
  simp only [AspisX1.aspis_statement.pool_v1.payment_relation.validate_common,
    AspisX2.aspis_statement.pool_v1.payment_relation.validate_common,
    AspisX1.aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY,
    AspisX2.aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY,
    AspisX1.aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH,
    AspisX2.aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH,
    AspisX1.aspis_core.field.P,AspisX2.aspis_core.field.P,
    digest_canonical_agreement]
  codec_walk

#print axioms digest_canonical_agreement
#print axioms common_validation_agreement
end AspisRefine.Payment.Codecs
