import R2LEffectsCallEntropy
import R2LEffectsProviderSampler

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open aspis_prover.state_only_entropy
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

/-- Whole actual provider callback under the shared interpretation. Its keys and
entered counter remain native data; every result retains the final entropy state. -/
theorem publication_shared_provider_refines
    (self : RealR1_client.publication.PublicationSecrets CallEntropyState)
    (pc : PC50) (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (k : Fin 8) (ki : Usize) (n : Nat)
    (order : ki = self.entered)
    (index : Array.index_usize self.keys ki = ok (sourceState (coinsOf50 pc k).1))
    (cursor : self.entropy = (pc,⟨k.val,0,n⟩)) :
    RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets
      (callEntropy available failure) self ki =
    let detailed := getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)
    ok (providerEntropyResult (encodeEntropy wrap32 detailed.1),
      { self with
        entered := Usize.wrapping_add self.entered 1#usize
        entropy := (pc,sharedFinish ⟨k.val,0,n⟩ detailed.1 detailed.2.length) }) := by
  rw [publication_provider_in_order _ _ _ _ order index, cursor,
    call_sampler_refines pc available failure wrap32 wrap64 row32 row64 k n]
  simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry]
  cases he : (getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)).1 with
  | ok secret => rfl
  | error error => cases error <;> rfl

/-- Relation needed at each reached provider callback. Terminal error states
are deliberately not asserted to satisfy it. -/
def ProviderReady (self : RealR1_client.publication.PublicationSecrets CallEntropyState)
    (pc : PC50) (k : Nat) : Prop :=
  self.entered.val = k ∧ ∃ n, self.entropy = (pc,⟨k,0,n⟩)

theorem shared_provider_success_ready (platform : I1.PlatformWord64)
    (self : RealR1_client.publication.PublicationSecrets CallEntropyState)
    (pc : PC50) (k n reads : Nat) (secret : Secrets)
    (ready : ProviderReady self pc k) (bound : k < 8) :
    ProviderReady { self with
      entered := Usize.wrapping_add self.entered 1#usize
      entropy := (pc,sharedFinish ⟨k,0,n⟩ (.ok secret) reads) } pc (k+1) := by
  have entered := ready.1
  constructor
  · rw [I2.wrap_add_small platform self.entered 1#usize (by change self.entered.val + 1 < 65536; omega)]
    change self.entered.val + 1 = k+1
    omega
  · exact ⟨n+reads,rfl⟩

/-- The normalized provider result, including both entropy errors. Its total
out-of-range branch is never used by the emitted eight-attempt core. -/
def callProviderOutcome
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (pc : PC50) (k : Nat) : core.result.Result StateOnlyAttemptSecrets verifier.Error :=
  if h : k < 8 then providerEntropyResult (encodeEntropy wrap32
    (getSecretsDetailed (coinsOf50 pc ⟨k,h⟩) (available ⟨k,h⟩) (failure ⟨k,h⟩)).1)
  else .Err .AttemptsExhausted

def normalizedCallProvider
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error) : prover.AttemptSecretsProvider PC50 :=
  interpretedProvider (callProviderOutcome wrap32 available failure)

theorem normalized_provider_computation (h : CoreHarness)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error) :
    ProviderComputationBinding { h with provider := normalizedCallProvider wrap32 available failure }
      (fun pc k => ok (callProviderOutcome wrap32 available failure pc k)) := by
  intro pc k hk
  simp only [normalizedCallProvider, interpretedProvider, bind_tc_eq, bind_ok]

#print axioms publication_shared_provider_refines
#print axioms shared_provider_success_ready
#print axioms normalized_provider_computation
end PTOP.R2L
end
