-- [aspis_wallet]: external functions for `WrapD`, wired to pinned `client-quick` `ProverAspis`.
-- ZERO new axioms remain (all 4 atomic counter axioms removed; `host_hashv` is no longer
-- referenced directly by `WrapD`; only `OsEntropy::fill` is re-exported for the thin
-- `prove_payment_for_publication` caller and is not referenced by `prove_payment_for_publication_with_digest`).
-- Placed in `namespace WrapD` so `WrapD` has its own isolated namespace with zero clashes
-- against `WrapAspis` or any existing module.
module
public import Aeneas
public import ProverAspis.Types
public import ProverAspis.FunsExternal
public import ProverAspis.Funs
public import WrapD.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
noncomputable section

namespace WrapD

namespace Bridge

def toProverError : WrapD.aspis_r1_cost_probe.verifier.Error → ProverAspis.verifier.Error
  | .Parse => .Parse
  | .Semantic => .Semantic
  | .Transcript => .Transcript
  | .Relation => .Relation
  | .Merkle => .Merkle
  | .Query => .Query
  | .Checkpoint => .Checkpoint
  | .Allocation => .Allocation
  | .Rejected => .Rejected
  | .AttemptsExhausted => .AttemptsExhausted
  | .Entropy => .Entropy

def fromProverError : ProverAspis.verifier.Error → WrapD.aspis_r1_cost_probe.verifier.Error
  | .Parse => .Parse
  | .Semantic => .Semantic
  | .Transcript => .Transcript
  | .Relation => .Relation
  | .Merkle => .Merkle
  | .Query => .Query
  | .Checkpoint => .Checkpoint
  | .Allocation => .Allocation
  | .Rejected => .Rejected
  | .AttemptsExhausted => .AttemptsExhausted
  | .Entropy => .Entropy

def toProverPubError :
    WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError →
    ProverAspis.RealR1_client.publication.PublicationError
  | .Prover e => .Prover (toProverError e)
  | .Afterstate e => .Afterstate e
  | .InvalidSuccessfulCount => .InvalidSuccessfulCount
  | .PackedLength => .PackedLength

def fromProverPubError :
    ProverAspis.RealR1_client.publication.PublicationError →
    WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError
  | .Prover e => .Prover (fromProverError e)
  | .Afterstate e => .Afterstate e
  | .InvalidSuccessfulCount => .InvalidSuccessfulCount
  | .PackedLength => .PackedLength

def toProverPublication
    (p : WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication) :
    ProverAspis.RealR1_client.publication.Publication :=
  { proof := p.proof
    selected_account_index := p.selected_account_index
    attempts := p.attempts
    audit := p.audit }

def fromProverPublication
    (p : ProverAspis.RealR1_client.publication.Publication) :
    WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication :=
  { proof := p.proof
    selected_account_index := p.selected_account_index
    attempts := p.attempts
    audit := p.audit }

def fromProverRetriedProof
    (p : ProverAspis.prover.RetriedProof) :
    WrapD.aspis_r1_cost_probe.prover.RetriedProof :=
  { proof := p.proof
    audit := p.audit
    attempts := p.attempts }

def toProverVariant : WrapD.aspis_r1_cost_probe.transport.Variant → ProverAspis.transport.Variant
  | .S1 => .S1
  | .S2 => .S2
  | .D => .D

def toProverLatePublic
    (s : WrapD.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1) :
    ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1 :=
  { live_snapshot := s.live_snapshot
    candidate_afterstate := s.candidate_afterstate }

def toProverCompiled
    (c : WrapD.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1) :
    ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1 :=
  { trace := c.trace
    semantic_c1 := c.semantic_c1
    public_statement := toProverLatePublic c.public_statement }

def toProverPublic :
    WrapD.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public →
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public
  | .Transfer p s => .Transfer p (toProverLatePublic s)
  | .Withdrawal p s => .Withdrawal p (toProverLatePublic s)

-- Note: Charon prunes the unused default method `Digest32::digest_into` from
-- `WrapD.aspis_core.digest.Digest32`, whereas `ProverAspis.aspis_core.digest.Digest32`
-- retains it. `toProverDigest` supplies the exact Rust default body
-- (`crates/aspis-core/src/digest.rs:13-15`: `*out = self.digest(parts);`), which matches
-- both `prover::HostSha256` and `Asm.oracleDigest`.
def toProverDigest {H : Type _}
    (dg : WrapD.aspis_core.digest.Digest32 H) :
    ProverAspis.aspis_core.digest.Digest32 H :=
  { coremarkerCopyInst := dg.coremarkerCopyInst
    digest := dg.digest
    digest_into := fun self parts _ => dg.digest self parts }

def toProverEntropy {E : Type _}
    (ent : WrapD.aspis_prover.state_only_entropy.EntropySource E) :
    ProverAspis.aspis_prover.state_only_entropy.EntropySource E :=
  { fill := ent.fill }

def toProverStore {S : Type _}
    (st : WrapD.aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S) :
    ProverAspis.aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S :=
  { reserve := st.reserve }

def toProverR1PublicChallenges
    (c : WrapD.aspis_prover.R1PublicChallenges) :
    ProverAspis.aspis_prover.R1PublicChallenges :=
  { alpha := c.alpha
    z := c.z
    gamma := c.gamma
    kappa := c.kappa
    alpha0 := c.alpha0
    alpha1 := c.alpha1
    queries := c.queries }

def fromProverR1PublicChallenges
    (c : ProverAspis.aspis_prover.R1PublicChallenges) :
    WrapD.aspis_prover.R1PublicChallenges :=
  { alpha := c.alpha
    z := c.z
    gamma := c.gamma
    kappa := c.kappa
    alpha0 := c.alpha0
    alpha1 := c.alpha1
    queries := c.queries }

def toProverCheck {C : Type _}
    (chk : WrapD.aspis_r1_cost_probe.prover.AttemptCheck C) :
    ProverAspis.prover.AttemptCheck C :=
  { accepted := fun self c => chk.accepted self (fromProverR1PublicChallenges c) }

def toProverProvider {P : Type _}
    (pr : WrapD.aspis_r1_cost_probe.prover.AttemptSecretsProvider P) :
    ProverAspis.prover.AttemptSecretsProvider P :=
  { attempt_secrets := fun p k => do
      let (r, p1) ← pr.attempt_secrets p k
      match r with
      | .Ok v => ok (.Ok v, p1)
      | .Err e => ok (.Err (toProverError e), p1) }

def mapCoreResult {A B C D : Type _} (f : A → C) (g : B → D) :
    core.result.Result A B → core.result.Result C D
  | .Ok a => .Ok (f a)
  | .Err b => .Err (g b)

end Bridge

/-! ### Prover-crate & statement-crate functions wired directly to `ProverAspis` (`client-quick`) -/

def aspis_prover.state_only_entropy.OsEntropy.Insts.Aspis_proverState_only_entropyEntropySource.fill
    (self : WrapD.aspis_prover.state_only_entropy.OsEntropy) (dest : Slice Std.U8) :
    Result ((core.result.Result Unit WrapD.getrandom_2.error.Error) ×
      WrapD.aspis_prover.state_only_entropy.OsEntropy × (Slice Std.U8)) :=
  _root_.aspis_prover.state_only_entropy.OsEntropy.Insts.Aspis_proverState_only_entropyEntropySource.fill
    self dest

def aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy
    {T0 : Type _}
    (EntropySourceInst : WrapD.aspis_prover.state_only_entropy.EntropySource T0)
    (nonce : Array Std.U8 32#usize) (entropy : T0) :
    Result ((core.result.Result
      WrapD.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets
      WrapD.aspis_prover.state_only_entropy.StateOnlyAttemptEntropyError) × T0) :=
  ProverAspis.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy
    (WrapD.Bridge.toProverEntropy EntropySourceInst) nonce entropy

def aspis_r1_cost_probe.verifier.candidate.one_tx.format.PROOF_BYTES : Result Std.Usize :=
  ProverAspis.verifier.candidate.one_tx.format.PROOF_BYTES

def aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
    {H : Type _}
    (dg : WrapD.aspis_core.digest.Digest32 H)
    (pub : WrapD.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (body : Slice Std.U8) (h : H) :
    Result (core.result.Result Unit WrapD.aspis_r1_cost_probe.verifier.Error) := do
  let r ← ProverAspis.verifier.candidate.one_tx.verify_unobserved
    (WrapD.Bridge.toProverDigest dg) (WrapD.Bridge.toProverPublic pub) body h
  ok (WrapD.Bridge.mapCoreResult id WrapD.Bridge.fromProverError r)

def aspis_r1_cost_probe.verifier.candidate.one_tx.pack
    {H : Type _}
    (dg : WrapD.aspis_core.digest.Digest32 H)
    (pub : WrapD.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice Std.U8) (h : H) :
    Result (core.result.Result (alloc.vec.Vec Std.U8) WrapD.aspis_r1_cost_probe.verifier.Error) := do
  let r ← ProverAspis.verifier.candidate.one_tx.pack
    (WrapD.Bridge.toProverDigest dg) (WrapD.Bridge.toProverPublic pub) proof h
  ok (WrapD.Bridge.mapCoreResult id WrapD.Bridge.fromProverError r)

def aspis_r1_cost_probe.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck.accepted
    (self : WrapD.aspis_r1_cost_probe.prover.NonDegenerateCheck)
    (challenges : WrapD.aspis_prover.R1PublicChallenges) :
    Result (Bool × WrapD.aspis_r1_cost_probe.prover.NonDegenerateCheck) :=
  ProverAspis.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck.accepted
    self (WrapD.Bridge.toProverR1PublicChallenges challenges)

def aspis_r1_cost_probe.prover.HostSha256.Insts.CoreCloneClone.clone
    (self : WrapD.aspis_r1_cost_probe.prover.HostSha256) :
    Result WrapD.aspis_r1_cost_probe.prover.HostSha256 :=
  ProverAspis.prover.HostSha256.Insts.CoreCloneClone.clone self

def aspis_r1_cost_probe.prover.HostSha256.Insts.Aspis_coreDigestDigest32.digest
    (self : WrapD.aspis_r1_cost_probe.prover.HostSha256)
    (parts : Slice (Slice Std.U8)) :
    Result (Array Std.U8 32#usize) :=
  ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32.digest self parts

def aspis_r1_cost_probe.prover.prove_masked_retrying_from_timed_with_digest
    {H : Type _} {P : Type _} {S : Type _} {C : Type _}
    (dg : WrapD.aspis_core.digest.Digest32 H)
    (pr : WrapD.aspis_r1_cost_probe.prover.AttemptSecretsProvider P)
    (st : WrapD.aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (chk : WrapD.aspis_r1_cost_probe.prover.AttemptCheck C)
    (pub : WrapD.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : WrapD.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : WrapD.aspis_r1_cost_probe.transport.Variant)
    (h : H) (store : S) (provider : P) (check : C) :
    Result ((core.result.Result WrapD.aspis_r1_cost_probe.prover.RetriedProof
      WrapD.aspis_r1_cost_probe.verifier.Error) × S × P × C) := do
  let (r, s1, p1, c1) ←
    ProverAspis.prover.prove_masked_retrying_from_timed_with_digest
      (WrapD.Bridge.toProverDigest dg)
      (WrapD.Bridge.toProverProvider pr)
      (WrapD.Bridge.toProverStore st)
      (WrapD.Bridge.toProverCheck chk)
      (WrapD.Bridge.toProverPublic pub)
      (WrapD.Bridge.toProverCompiled compiled)
      (WrapD.Bridge.toProverVariant variant)
      h store provider check
  ok (WrapD.Bridge.mapCoreResult
        WrapD.Bridge.fromProverRetriedProof
        WrapD.Bridge.fromProverError r, s1, p1, c1)

def aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
    (afterstate : WrapD.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1) :
    Result (core.result.Result (Array Std.U8 688#usize)
      WrapD.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifierTransportErrorV1) :=
  ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
    afterstate

end WrapD
