import AspisRRKS11Digest

namespace AspisRR.RoundKS12
open Aeneas Aeneas.Std Result ProverAspis
open AspisRR.RoundKS10

abbrev Label := Aeneas.Std.Array U8 32#usize

def HostHashvReadsOracle (oracle : List U8 → Label) : Prop :=
  ∀ p : Slice (Slice U8), aspis_prover.host_hashv p =
    ok (oracle (p.val.flatMap (fun s => s.val)))

theorem host_binary_parent (oracle : List U8 → Label)
    (sharedOracle : HostHashvReadsOracle oracle) (left right : Label) :
    multiproof.binary_parent prover.HostSha256.Insts.Aspis_coreDigestDigest32 () left right =
      ok (oracle ([18#u8] ++ left.val ++ [255#u8] ++ right.val)) := by
  rw [binary_parent_parts]
  change aspis_prover.host_hashv (parts left right) = _
  rw [sharedOracle]
  simp [parts, Array.val_to_slice, Array.make]

#print axioms host_binary_parent
end AspisRR.RoundKS12
