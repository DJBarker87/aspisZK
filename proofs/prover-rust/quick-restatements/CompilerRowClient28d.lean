import CompilerRowClient28c
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

/-- The client entry of record `RealR1_client::prove_for_proof_accounts_sha256_core` (src/RealR1_client.rs:62-70) returned
`Ok`: its variant argument is the literal S2 (the emitted body), and some attempt ran `prove_masked_with_attempt` to `Ok`
with the entry's own `public` and `compiled`. -/
theorem client_core_ok28 {S F E : Type}
    (stI : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (fI : core.ops.function.FnMut F Std.Usize (Array Std.U8 32#usize))
    (eI : aspis_prover.state_only_entropy.EntropySource E)
    (pub : r0.Public) (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (ns : S) (prov : RealR1_client.ProofAccountAttemptSecrets F E) (r : prover.RetriedProof) (ns' : S)
    (prov' : RealR1_client.ProofAccountAttemptSecrets F E)
    (h : RealR1_client.prove_for_proof_accounts_sha256_core stI fI eI pub compiled ns prov
      = ok (core.result.Result.Ok r, ns', prov')) :
    AttemptRan28 prover.HostSha256.Insts.Aspis_coreDigestDigest32
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck stI pub compiled transport.Variant.S2 () := by
  unfold RealR1_client.prove_for_proof_accounts_sha256_core at h
  obtain ⟨⟨r0, ns1, prov1, ck1⟩, hr0, h⟩ := I1.bind_returns _ _ _ h
  have e := Result.ok_injective h
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  subst e1
  exact (retrying_ok28 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr0).2

/-- `prove_for_proof_accounts_sha256` (RealR1_client.rs:48-56) is a one-line shell of the core entry. -/
theorem client_sha256_ok28 {S F : Type}
    (stI : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (fI : core.ops.function.FnMut F Std.Usize (Array Std.U8 32#usize))
    (pub : r0.Public) (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (ns : S) (pa : F) (r : prover.RetriedProof) (ns' : S)
    (h : RealR1_client.prove_for_proof_accounts_sha256 stI fI pub compiled ns pa
      = ok (core.result.Result.Ok r, ns')) :
    AttemptRan28 prover.HostSha256.Insts.Aspis_coreDigestDigest32
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck stI pub compiled transport.Variant.S2 () := by
  unfold RealR1_client.prove_for_proof_accounts_sha256 at h
  obtain ⟨⟨r0, ns1, prov1⟩, hr0, h⟩ := I1.bind_returns _ _ _ h
  have e := Result.ok_injective h
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  subst e1
  exact client_core_ok28 stI fI _ pub compiled _ _ _ _ _ hr0

/-- `prove_for_publication` (RealR1_publication.rs:51-70) returned a publication: the retry entry (variant literal S2)
returned `Ok` (the `Err` arm of its match cannot yield a publication), hence an attempt ran. -/
theorem publication_ok28 {S E : Type}
    (stI : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (eI : aspis_prover.state_only_entropy.EntropySource E)
    (pub : r0.Public) (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store : S) (entropy : E) (keys : Array (Array Std.U8 32#usize) 8#usize)
    (v : RealR1_client.publication.Publication) (e1 : E) (n : Std.Usize) (store' : S)
    (h : RealR1_client.publication.prove_for_publication stI eI pub compiled store entropy keys
      = ok ((core.result.Result.Ok v, e1, n), store')) :
    AttemptRan28 prover.HostSha256.Insts.Aspis_coreDigestDigest32
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck stI pub compiled transport.Variant.S2 () := by
  unfold RealR1_client.publication.prove_for_publication at h
  obtain ⟨⟨res, store1, provider, ck⟩, hr0, h⟩ := I1.bind_returns _ _ _ h
  rcases res with r | err
  · exact (retrying_ok28 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr0).2
  · exfalso
    try dsimp only at h
    have := Result.ok_injective h
    simp at this

#print axioms client_core_ok28
#print axioms client_sha256_ok28
#print axioms publication_ok28
end I3
