import R2LEffectsNonce

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false

/-- The exact emitted provider in its required callback order. This decomposition
keeps all outer Result failures of the sampler; the sampler is not assumed total. -/
theorem publication_provider_in_order {E : Type} (inst : EntropySource E)
    (self : RealR1_client.publication.PublicationSecrets E) (k : Usize)
    (nonce : Array U8 32#usize) (order : k = self.entered)
    (index : Array.index_usize self.keys k = ok nonce) :
    RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets
      inst self k = (do
        let (result, state) ← StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy inst nonce self.entropy
        match result with
        | .Ok secret => ok (.Ok secret,
            { self with entered := Usize.wrapping_add self.entered 1#usize, entropy := state })
        | .Err _ => ok (.Err verifier.Error.Entropy,
            { self with entered := Usize.wrapping_add self.entered 1#usize, entropy := state })) := by
  simp only [RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets,
    ite_eq_left order, index, lift, bind_tc_eq, bind_ok, Aeneas.Std.uncurry]
  -- Only the two continuation functions remain; compare their pure branches.
  congr 1
  all_goals
    funext pair
    rcases pair with ⟨result,state⟩
    cases result <;> rfl

/-- All sampler Rust errors map to Entropy and retain the sampler's returned state. -/
theorem publication_provider_error {E : Type} (inst : EntropySource E)
    (self : RealR1_client.publication.PublicationSecrets E) (k : Usize)
    (nonce : Array U8 32#usize) (state : E) (error : StateOnlyAttemptEntropyError)
    (order : k = self.entered) (index : Array.index_usize self.keys k = ok nonce)
    (sample : StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy inst nonce self.entropy =
      ok (.Err error,state)) :
    RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets
      inst self k = ok (.Err verifier.Error.Entropy,
        { self with entered := Usize.wrapping_add self.entered 1#usize, entropy := state }) := by
  rw [publication_provider_in_order inst self k nonce order index, sample]
  simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry]

/-- In particular, a zero caller key consumes an attempt but no entropy fill. -/
theorem publication_provider_zero_nonce {E : Type} (inst : EntropySource E)
    (self : RealR1_client.publication.PublicationSecrets E) (k : Usize)
    (order : k = self.entered)
    (index : Array.index_usize self.keys k = ok (Array.repeat 32#usize 0#u8)) :
    RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets
      inst self k = ok (.Err verifier.Error.Entropy,
        { self with entered := Usize.wrapping_add self.entered 1#usize }) := by
  exact publication_provider_error inst self k _ self.entropy .RepeatedZeroBlock
    order index (source_zero_nonce inst self.entropy)

#print axioms publication_provider_in_order
#print axioms publication_provider_error
#print axioms publication_provider_zero_nonce
end PTOP.R2L
end
