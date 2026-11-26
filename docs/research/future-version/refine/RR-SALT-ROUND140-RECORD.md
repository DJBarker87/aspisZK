FINDING: the pinned spend-path secrets generator reads `leaf_salt_seed` outside salt derivation: it tests the seed for zero before returning attempt secrets (`crates/aspis-prover/src/state_only_entropy.rs:383-406` at `c88da9f6fbd`).

# RR-SALT round 140

Source inspection identified this additional seed reader; no new theorem is proved. The mandated seed-reader stop applies. H1 and G1 are incomplete; H3 and H4, the terminal arm and size table remain open. Earlier results marked as needing re-proof do not yet cover the real retry rule. Out of scope: the real program; any bit figure.

Obligation note: this finding concerns the model interface for RR obligation 15 toward obligation 13; it is not a source refinement or a composed security theorem.

At the pin, `crates/aspis-r1-cost-probe/src/RealR1_client.rs:95,163` invokes the fixed-nonce generator. That generator delegates to `generate_for_mask_nonce_with_entropy` (`state_only_entropy.rs:377-380`), which reads the seed at line 398 and retries entropy sampling when either seed is zero; exhaustion returns `RepeatedZeroBlock` at line 406. The provider maps failure to `Error::Entropy` (`RealR1_client.rs:95,163`), and `retry_attempt` obtains secrets before the attempt (`prover.rs:959-963`); only `Error::Rejected` from the attempt triggers the next attempt (`prover.rs:963-966`). The alternative provider in `prover.rs:857` calls `generate_with_entropy`, which likewise tests the seed at `state_only_entropy.rs:347-368`.

This is a direct seed-dependent control-flow read, separate from the salt-derivation inputs at `state_only_entropy.rs:700,724,747,807`. It is not itself evidence that a derived unshown salt is exposed to the adversary. Its interaction with the nonzero-seed model and entropy failure remains to be assessed; it must not be silently treated as a proved exposure or as a proved non-exposure. The explicit stop instruction for an additional spend-path seed reader precludes continuing to Lean in this round.

No compile or axioms audit was run. No source theorem, acceptance interface, domain-separation lemma, pairing, probability bound, or size figure is claimed.

Landing check exits 0.

Status: target not yet established.
