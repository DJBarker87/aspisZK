import R2LEffectsSamplerNonce
import R2LEffectsHistoryProvider

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy RealR1_client.publication
set_option autoImplicit false

/-- The real provider preserves its key array on every return. On success its
secret nonce is exactly the indexed caller key. No wrapper or entropy law. -/
theorem publication_provider_nonce {T : Type} (inst : EntropySource T)
    (self : PublicationSecrets T) (ki : Usize) (order : ki = self.entered) :
    EffectReturns (fun pair => pair.2.keys = self.keys ∧ ∀ secret,
      pair.1 = .Ok secret → Array.index_usize self.keys ki = ok secret.mask_nonce)
      ((PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider inst).attempt_secrets self ki) := by
  change EffectReturns _ (PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets inst self ki)
  unfold PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets
  simp only [order,ite_true]
  apply effect_returns_bind
  intro nonce indexed
  simp only [lift,bind_tc_eq,bind_ok]
  apply effect_returns_bind
  rintro ⟨out,state⟩ returned
  have same := sampler_success_nonce inst nonce self.entropy (out,state) returned
  cases out with
  | Err error => exact effect_returns_ok _ _ ⟨rfl,by intro secret h; cases h⟩
  | Ok secret =>
      apply effect_returns_ok
      refine ⟨rfl,?_⟩
      intro other eq
      cases eq
      rw [same secret rfl]
      exact indexed

end PTOP.R2L
end
