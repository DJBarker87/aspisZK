import R2LEffectsProvider
import R2LEffectsSampler

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_entropy PVSim.Prelude
set_option autoImplicit false

def providerEntropyResult
    (r : core.result.Result StateOnlyAttemptSecrets StateOnlyAttemptEntropyError) :
    core.result.Result StateOnlyAttemptSecrets verifier.Error :=
  match r with
  | .Ok secret => .Ok secret
  | .Err _ => .Err .Entropy

/-- One actual native provider callback, with a fresh explicit per-attempt tape.
This is not yet the eight-attempt shared-entropy simulation. -/
theorem publication_provider_sample_refines
    (self : RealR1_client.publication.PublicationSecrets Nat) (k : Usize)
    (nonce : State) (t : PrivateTape) (available : Fin 16 → Bool)
    (failure : Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (order : k = self.entered) (index : Array.index_usize self.keys k = ok (sourceState nonce))
    (fresh : self.entropy = 0) :
    RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets
      (tapeEntropy t available failure) self k =
    let detailed := getSecretsDetailed (nonce,t) available failure
    ok (providerEntropyResult (encodeEntropy wrap32 detailed.1),
      { self with entered := Usize.wrapping_add self.entered 1#usize, entropy := detailed.2.length }) := by
  rw [publication_provider_in_order _ _ _ _ order index, fresh,
    sampler_refines nonce t available failure wrap32 wrap64 row32 row64]
  simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry]
  cases he : (getSecretsDetailed (nonce,t) available failure).1 with
  | ok secret => rfl
  | error error => cases error <;> rfl

#print axioms publication_provider_sample_refines
end PTOP.R2L
end
