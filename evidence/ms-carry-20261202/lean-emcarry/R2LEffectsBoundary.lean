import R2LInterfaces

/- Source boundary facts, not a probabilistic refinement or an OS law. -/
noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- The selected OS entry has exactly the public construction identified by I3. -/
theorem source_entry_binding (payment : I3.Payment32) (compiled : I1.Compilation)
    (directory : std.path.PathBuf) (keys : Array (Array U8 32#usize) 8#usize) :
    sourceEntry payment compiled directory keys =
      RealR1_client.publication.prove_for_publication_os
        (I3.publicOf32 payment compiled) compiled directory keys :=
  I3.entry_unfold32 payment compiled directory keys

/-- Exact point where the emitted concrete digest stops being an interpreted
random-oracle interface. No law of host_hashv is asserted. -/
theorem host_digest_boundary (self : prover.HostSha256) (parts : Slice (Slice U8)) :
    prover.HostSha256.Insts.Aspis_coreDigestDigest32.digest self parts =
      aspis_prover.host_hashv parts := rfl

/-- A pure source function cannot acquire an oracle argument by eta expansion.
This isolates the precise residual if someone tries to prove all-oracle equality
with the unparameterized OS result. It does not assert a model counterexample. -/
theorem literal_os_attachment_forces_constancy
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (directory : std.path.PathBuf) (keys : Array (Array U8 32#usize) 8#usize)
    {Observation : Type}
    (observe : Result (core.result.Result RealR1_client.publication.Publication
      (RealR1_client.publication.DurablePublicationError core.io.error.Error core.io.error.ErrorKind)) → Observation)
    (candidate : PC50 → Hash → Observation)
    (attachment : ∀ pc oracle, candidate pc oracle = observe (sourceEntry payment compiled directory keys)) :
    ∀ pc pc' oracle oracle', candidate pc oracle = candidate pc' oracle' := by
  intro pc pc' oracle oracle'
  exact (attachment pc oracle).trans (attachment pc' oracle').symm

/-- Generic emitted provider construction. Its supplied algorithm is explicit
candidate data; this is not the OS provider and no distribution is asserted. -/
def interpretedProvider
    (algorithm : PC50 → Nat → core.result.Result
      aspis_prover.state_only_entropy.StateOnlyAttemptSecrets verifier.Error) :
    prover.AttemptSecretsProvider PC50 where
  attempt_secrets pc k := ok (algorithm pc k.val, pc)

/-- Errors as well as successes are retained by the interface. In particular
an all-success ProviderBinding is insufficient for the all-coins target. -/
theorem interpreted_provider_result
    (algorithm : PC50 → Nat → core.result.Result
      aspis_prover.state_only_entropy.StateOnlyAttemptSecrets verifier.Error)
    (pc : PC50) (k : Usize) :
    (interpretedProvider algorithm).attempt_secrets pc k = ok (algorithm pc k.val, pc) := rfl

/-- The model's nonce-zero rejection happens before any entropy read. -/
theorem model_zero_nonce (tape : PrivateTape) (available : Fin 16 → Bool) :
    getSecrets ((fun _ => 0), tape) available = .error false := by
  simp [getSecrets, nonzero]

#print axioms source_entry_binding
#print axioms host_digest_boundary
#print axioms literal_os_attachment_forces_constancy
#print axioms interpreted_provider_result
#print axioms model_zero_nonce
end PTOP.R2L
end
