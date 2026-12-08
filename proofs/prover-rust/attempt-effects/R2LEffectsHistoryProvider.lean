import R2LEffectsHistory

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy RealR1_client.publication
set_option autoImplicit false

/-- On every returned provider callback (including entropy errors), entered
advances once. No entropy, key-wrapper or allocation success law is needed. -/
theorem publication_provider_entered {Ent : Type} (entropySource : EntropySource Ent)
    (platform : I1.PlatformWord64) (provider : PublicationSecrets Ent) (ki : Usize)
    (order : provider.entered.val = ki.val) (bound : ki.val < 8) :
    EffectReturns (fun pair => pair.2.entered.val = ki.val + 1)
      ((PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider entropySource).attempt_secrets
        provider ki) := by
  have same : ki = provider.entered := UScalar.eq_of_val_eq order.symm
  have next : (Usize.wrapping_add provider.entered 1#usize).val = ki.val+1 := by
    rw [I2.wrap_add_small platform provider.entered 1#usize
      (by change provider.entered.val + 1 < 65536; omega)]
    change provider.entered.val + 1 = ki.val + 1
    omega
  change EffectReturns _ (PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets
    entropySource provider ki)
  unfold PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets
  simp only [same,ite_true,bind_tc_eq,bind_ok,lift]
  apply effect_returns_bind_all
  intro nonce
  apply effect_returns_bind_all
  rintro ⟨out,entropy⟩
  cases out <;> apply effect_returns_ok <;> simpa only [same] using next

end PTOP.R2L
end
