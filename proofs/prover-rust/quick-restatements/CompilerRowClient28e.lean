import CompilerRowClient28d
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

/-- `publish_with_ledger` (RealR1_publication.rs:104-114) returned a publication. -/
theorem publish_ok28 {F E File Err ErrK : Type}
    (fsI : aspis_prover.state_only_entropy.NonceLedgerFs F File Err ErrK)
    (eI : aspis_prover.state_only_entropy.EntropySource E)
    (pub : r0.Public) (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store : aspis_prover.state_only_entropy.NonceLedger F File Err ErrK) (entropy : E)
    (keys : Array (Array Std.U8 32#usize) 8#usize)
    (v : RealR1_client.publication.Publication) (e1 : E) (n : Std.Usize)
    (h : RealR1_client.publication.publish_with_ledger fsI eI pub compiled store entropy keys
      = ok (core.result.Result.Ok v, e1, n)) :
    AttemptRan28 prover.HostSha256.Insts.Aspis_coreDigestDigest32
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      (aspis_prover.state_only_entropy.NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore fsI)
      pub compiled transport.Variant.S2 () := by
  unfold RealR1_client.publication.publish_with_ledger at h
  obtain ⟨⟨⟨res, e2, n2⟩, store1⟩, hr0, h⟩ := I1.bind_returns _ _ _ h
  rcases res with v0 | err
  · exact publication_ok28 _ eI pub compiled store entropy keys v0 e2 n2 store1 hr0
  · exfalso
    obtain ⟨o, ho, h⟩ := I1.bind_returns _ _ _ h
    have := Result.ok_injective h
    simp at this

/-- `prove_for_publication_durable` (RealR1_publication.rs:116-126) returned a publication. -/
theorem durable_ok28 {F D E File Err ErrK : Type}
    (fsI : aspis_prover.state_only_entropy.NonceLedgerFs F File Err ErrK)
    (dI : aspis_prover.state_only_entropy.NonceLedgerDirectory D F Err)
    (eI : aspis_prover.state_only_entropy.EntropySource E)
    (pub : r0.Public) (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (directory : D) (entropy : E) (keys : Array (Array Std.U8 32#usize) 8#usize)
    (v : RealR1_client.publication.Publication) (e1 : E) (n : Std.Usize)
    (h : RealR1_client.publication.prove_for_publication_durable fsI dI eI pub compiled directory entropy keys
      = ok (core.result.Result.Ok v, e1, n)) :
    AttemptRan28 prover.HostSha256.Insts.Aspis_coreDigestDigest32
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      (aspis_prover.state_only_entropy.NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore fsI)
      pub compiled transport.Variant.S2 () := by
  unfold RealR1_client.publication.prove_for_publication_durable at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  rcases r with store | err
  · exact publish_ok28 fsI eI pub compiled store entropy keys v e1 n h
  · exfalso
    have := Result.ok_injective h
    simp at this

/-- `prove_for_publication_in` (RealR1_publication.rs:128-137) returned a publication. -/
theorem in_ok28 {F E File Err ErrK : Type}
    (fsI : aspis_prover.state_only_entropy.NonceLedgerFs F File Err ErrK)
    (eI : aspis_prover.state_only_entropy.EntropySource E)
    (pub : r0.Public) (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (fs : F) (entropy : E) (keys : Array (Array Std.U8 32#usize) 8#usize)
    (v : RealR1_client.publication.Publication) (e1 : E) (n : Std.Usize)
    (h : RealR1_client.publication.prove_for_publication_in fsI eI pub compiled fs entropy keys
      = ok (core.result.Result.Ok v, e1, n)) :
    AttemptRan28 prover.HostSha256.Insts.Aspis_coreDigestDigest32
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      (aspis_prover.state_only_entropy.NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore fsI)
      pub compiled transport.Variant.S2 () := by
  unfold RealR1_client.publication.prove_for_publication_in at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  rcases r with store | err
  · exact publish_ok28 fsI eI pub compiled store entropy keys v e1 n h
  · exfalso
    have := Result.ok_injective h
    simp at this

/-- `prove_for_publication_os` (RealR1_publication.rs:139-146), the entry the wallet calls (spend.rs:115), returned a
publication: an attempt ran `prove_masked_with_attempt` to `Ok` on the entry's own `public` and `compiled`, with the
variant literal S2, over the std-filesystem nonce ledger. -/
theorem os_ok28
    (pub : r0.Public) (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (directory : std.path.PathBuf) (keys : Array (Array Std.U8 32#usize) 8#usize)
    (v : RealR1_client.publication.Publication)
    (h : RealR1_client.publication.prove_for_publication_os pub compiled directory keys
      = ok (core.result.Result.Ok v)) :
    AttemptRan28 prover.HostSha256.Insts.Aspis_coreDigestDigest32
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      (aspis_prover.state_only_entropy.NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind)
      pub compiled transport.Variant.S2 () := by
  unfold RealR1_client.publication.prove_for_publication_os at h
  obtain ⟨⟨res, e1, n⟩, hr, h⟩ := I1.bind_returns _ _ _ h
  have e := Result.ok_injective h
  subst e
  exact durable_ok28 _ _ _ pub compiled directory () keys v e1 n hr

#print axioms publish_ok28
#print axioms durable_ok28
#print axioms in_ok28
#print axioms os_ok28
end I3
