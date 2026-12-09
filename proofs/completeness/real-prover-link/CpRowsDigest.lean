import CpRowsDerivations

/-! # DigestAgree: what the two digest providers are, and what the hypothesis `hd` says

`DigestAgree d1 d2 h1 h2` (`CpLink.VerifyBridge`) is NOT a library row. It says that two
implementations of one standard function (SHA-256 of the concatenated parts) agree:

* client side: `ProverAspis.prover.HostSha256` (Rust: `aspis_r1_cost_probe::prover::HostSha256`,
  `crates/aspis-r1-cost-probe/src/prover.rs:828-832`), whose `digest` is the opaque external
  `aspis_prover.host_hashv` (Rust: `aspis_prover::host_hashv`, `crates/aspis-prover/src/lib.rs:82-89`,
  the `sha2` crate's `Sha256`, `update` per part, `finalize`);
* verifier side: the provider `d2`; on chain `SolanaDigest` (`programs/r1-cost-probe/src/lib.rs:9-31`),
  whose `digest` is `solana_sha256_hasher::hashv(..).to_bytes()` and whose `digest_into` is the
  `sol_sha256` syscall.

Both are opaque externals in the translation (`#print` below: `axiom`). No SHA-256 model exists in
the tree, so neither provider is shown to refine one model function. This file proves only the
reduction of `hd` (at the model oracle `dig H`) to ONE named statement about `host_hashv`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpRows

open Aeneas Aeneas.Std Result CpLink.VerifyBridge

#print _root_.aspis_prover.host_hashv
#print ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32.digest
#print ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
#print ProverAspis.aspis_core.digest.Digest32.digest_into.default
#print AspisRefine.dig
#print AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32
#print AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32.digest
#print AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into

/-- The one statement about the client's host SHA-256 function that `hd` (at `dig H`) amounts to:
`host_hashv` returns the oracle's reply on the concatenation of the parts. -/
def HostHashvIsOracle (H : AspisRefine.Oracle) : Prop :=
  ∀ parts : Slice (Slice U8),
    _root_.aspis_prover.host_hashv parts =
      .ok (AspisRefine.bytesOf (H (AspisRefine.flatten parts)))

theorem digestAgree_hostSha256_dig_of_hostHashv (H : AspisRefine.Oracle)
    (h : HostHashvIsOracle H) :
    DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
      (AspisRefine.dig H) () () := by
  refine ⟨fun s => ?_, fun s dst => ?_⟩
  · exact (h s : _root_.aspis_prover.host_hashv s = _)
  · exact (h s : _root_.aspis_prover.host_hashv s = _)

theorem hostHashv_of_digestAgree_hostSha256_dig (H : AspisRefine.Oracle)
    (h : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
      (AspisRefine.dig H) () ()) :
    HostHashvIsOracle H := fun parts => (h.digest_eq parts : _)

theorem digestAgree_hostSha256_dig_iff (H : AspisRefine.Oracle) :
    DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
      (AspisRefine.dig H) () () ↔ HostHashvIsOracle H :=
  ⟨hostHashv_of_digestAgree_hostSha256_dig H, digestAgree_hostSha256_dig_of_hostHashv H⟩

#print axioms digestAgree_hostSha256_dig_iff

end CpRows
