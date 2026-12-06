import R2LEffectsSharedProvider

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open aspis_prover.state_only_entropy
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

/-- Native array indexing, not an asserted equality of provider state types. -/
def ProviderKeys (keys : Array (Array U8 32#usize) 8#usize) (pc : PC50) : Prop :=
  ∀ (ki : Usize) (h : ki.val < 8),
    Array.index_usize keys ki = ok (sourceState (coinsOf50 pc ⟨ki.val,h⟩).1)

/-- Failure-inclusive simulation of one reached callback. On success its native
state is ready for the next callback. On error the returned native state is kept
by publication_shared_provider_refines and the retry entry terminates. -/
theorem shared_provider_simulation (platform : I1.PlatformWord64)
    (self : RealR1_client.publication.PublicationSecrets CallEntropyState)
    (pc : PC50) (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (ki : Usize) (bound : ki.val < 8)
    (keys : ProviderKeys self.keys pc) (ready : ProviderReady self pc ki.val) :
    ∃ (out : core.result.Result StateOnlyAttemptSecrets verifier.Error)
      (next : RealR1_client.publication.PublicationSecrets CallEntropyState),
      RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets
        (callEntropy available failure) self ki = ok (out,next) ∧
      (normalizedCallProvider wrap32 available failure).attempt_secrets pc ki = ok (out,pc) ∧
      ProviderKeys next.keys pc ∧
      (∀ secret, out = .Ok secret → ProviderReady next pc (ki.val+1)) := by
  obtain ⟨n, cursor⟩ := ready.2
  let k : Fin 8 := ⟨ki.val,bound⟩
  let detail := getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)
  let next : RealR1_client.publication.PublicationSecrets CallEntropyState :=
    { self with
      entered := Usize.wrapping_add self.entered 1#usize
      entropy := (pc,sharedFinish ⟨ki.val,0,n⟩ detail.1 detail.2.length) }
  refine ⟨providerEntropyResult (encodeEntropy wrap32 detail.1),next,?_,?_,keys,?_⟩
  · exact publication_shared_provider_refines self pc available failure wrap32 wrap64 row32 row64
      k ki n (UScalar.eq_of_val_eq ready.1.symm) (keys ki bound) cursor
  · simp only [normalizedCallProvider, interpretedProvider, callProviderOutcome, dite_eq_left bound]
    rfl
  · intro secret success
    cases hd : detail.1 with
    | error err => cases err <;> simp [hd,encodeEntropy,providerEntropyResult] at success
    | ok sec =>
      simp only [next, hd]
      exact shared_provider_success_ready platform self pc ki.val n detail.2.length sec ready bound

#print axioms shared_provider_simulation
end PTOP.R2L
end
