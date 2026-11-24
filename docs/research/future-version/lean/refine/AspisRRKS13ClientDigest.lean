import AspisRRKS12Into

namespace AspisRR.RoundKS13
open Aeneas Aeneas.Std Result ProverAspis
open AspisRR.RoundKS12

def clientParts (tag sep : Array U8 1#usize) (left right : Slice U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [Array.to_slice tag, left, Array.to_slice sep, right])

theorem client_host_digest_into_parts (oracle : List U8 → Label)
    (sharedOracle : HostHashvReadsOracle oracle) (tag sep : Array U8 1#usize)
    (left right : Slice U8) (out : Label) :
    prover.HostSha256.Insts.Aspis_coreDigestDigest32.digest_into ()
      (clientParts tag sep left right) out =
      ok (oracle (tag.val ++ left.val ++ sep.val ++ right.val)) := by
  change aspis_prover.host_hashv (clientParts tag sep left right) = _
  rw [sharedOracle]
  simp [clientParts, Array.val_to_slice, Array.make]

#print axioms client_host_digest_into_parts
end AspisRR.RoundKS13
