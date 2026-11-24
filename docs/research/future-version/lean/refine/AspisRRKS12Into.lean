import AspisRRKS12Prover

namespace AspisRR.RoundKS12
open Aeneas Aeneas.Std Result ProverAspis

def nodeParts (left right : Slice U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [
    Array.to_slice (Array.make 1#usize [18#u8]), left,
    Array.to_slice (Array.make 1#usize [255#u8]), right])

theorem host_node_digest_into (oracle : List U8 → Label)
    (sharedOracle : HostHashvReadsOracle oracle) (left right : Slice U8) (out : Label) :
    prover.HostSha256.Insts.Aspis_coreDigestDigest32.digest_into () (nodeParts left right) out =
      ok (oracle ([18#u8] ++ left.val ++ [255#u8] ++ right.val)) := by
  change aspis_prover.host_hashv (nodeParts left right) = _
  rw [sharedOracle]
  simp [nodeParts, Array.val_to_slice, Array.make]

#print axioms host_node_digest_into
end AspisRR.RoundKS12
