import AspisPoolHashDepositLane2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12

/-- The existing X21 encoder theorem is stronger: canonicality is unnecessary. -/
theorem digest_encoding_success : DigestEncodingGoal12 := by
  intro digest _
  exact ⟨AspisRefine.Pool.digestEncoderBytes digest,
    AspisRefine.Pool.digest_encoder_returns digest⟩

#print axioms digest_encoding_success
end AspisRefine.PoolHash2
end
