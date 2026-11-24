import AspisRRKS10Emission

namespace AspisRR.RoundKS11
open Aeneas Aeneas.Std

/-- The emitted default output-buffer method delegates to the digest method. -/
theorem default_digest_into {H : Type} (d : ProverAspis.aspis_core.digest.Digest32 H)
    (hash : H) (parts : Slice (Slice Std.U8))
    (out : Aeneas.Std.Array Std.U8 32#usize) :
    ProverAspis.aspis_core.digest.Digest32.digest_into.default d hash parts out =
      d.digest hash parts := by
  rfl

#print axioms default_digest_into
end AspisRR.RoundKS11
