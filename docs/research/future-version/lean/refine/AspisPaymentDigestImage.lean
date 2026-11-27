import AspisPaymentDigestAgreement
import AspisPoolDigestInverse

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std

/-- The verifier and Pool digest encoders have the same byte image. -/
theorem verifier_digest_image (a : Array U32 8#usize) :
    AspisX1.aspis_statement.atomic_statement.encode_digest_canonical a =
      .ok (AspisRefine.Pool.digestEncoderBytes a) := by
  change AspisX2.aspis_statement.atomic_statement.encode_digest_canonical a = _
  exact AspisRefine.Pool.digest_encoder_returns a

#print axioms verifier_digest_image
end AspisRefine.Payment.Codecs
