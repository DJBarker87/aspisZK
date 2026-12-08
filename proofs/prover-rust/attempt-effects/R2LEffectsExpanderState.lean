import R2LEffectsExpander

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
set_option autoImplicit false

/-- Restrict continuation equality to actual returns, preserving native errors
and divergence rather than requiring an invariant at unreachable states. -/
theorem effect_bind_returned_congr {A B : Type} (step : Result A) (f g : A → Result B)
    (same : ∀ a, step = ok a → f a = g a) :
    Aeneas.Std.bind step f = Aeneas.Std.bind step g := by
  rcases ledger_result_cases step with ⟨a,h⟩ | ⟨e,h⟩ | h
  · rw [h,bind_ok,bind_ok]; exact same a h
  · simp [h]
  · simp [h]

/-- The cached decoder cannot change the stored digest interpretation. -/
theorem mask_consume_hash {H : Type} (self : SeedExpander H)
    (out : U32 × SeedExpander H) (returned : Material.consumeMaskBlock self = ok out) :
    out.2.hash = self.hash := by
  unfold Material.consumeMaskBlock at returned
  obtain ⟨s,hs,returned⟩ := I1.bind_returns _ _ _ returned
  obtain ⟨r,hr,returned⟩ := I1.bind_returns _ _ _ returned
  obtain ⟨a,ha,returned⟩ := I1.bind_returns _ _ _ returned
  cases Result.ok_injective returned
  rfl

theorem source_consume_hash {H : Type} (self : Profile21SourceExpander H)
    (out : U32 × Profile21SourceExpander H) (returned : Material.consumeBlock self = ok out) :
    out.2.hash = self.hash := by
  unfold Material.consumeBlock at returned
  obtain ⟨s,hs,returned⟩ := I1.bind_returns _ _ _ returned
  obtain ⟨r,hr,returned⟩ := I1.bind_returns _ _ _ returned
  obtain ⟨a,ha,returned⟩ := I1.bind_returns _ _ _ returned
  cases Result.ok_injective returned
  rfl

/-- This invariant follows from the emitted step for every successful return. -/
theorem mask_next_word_hash {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : SeedExpander H) (out : U32 × SeedExpander H)
    (returned : SeedExpander.next_word dg self = ok out) : out.2.hash = self.hash := by
  rw [Material.mask_next_word] at returned
  split at returned
  · obtain ⟨bytes,hb,returned⟩ := I1.bind_returns _ _ _ returned
    exact mask_consume_hash {self with counter := core.num.U64.wrapping_add self.counter 1#u64, block := bytes, word := 0#usize} out returned
  · exact mask_consume_hash _ out returned

theorem source_next_word_hash {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : Profile21SourceExpander H) (out : U32 × Profile21SourceExpander H)
    (returned : Profile21SourceExpander.next_word dg self = ok out) : out.2.hash = self.hash := by
  rw [Material.next_word] at returned
  split at returned
  · obtain ⟨seed,hs,returned⟩ := I1.bind_returns _ _ _ returned
    obtain ⟨bytes,hb,returned⟩ := I1.bind_returns _ _ _ returned
    exact source_consume_hash {self with counter := core.num.U64.wrapping_add self.counter 1#u64, block := bytes, word := 0#usize} out returned
  · exact source_consume_hash _ out returned

#print axioms effect_bind_returned_congr
#print axioms mask_consume_hash
#print axioms source_consume_hash
#print axioms mask_next_word_hash
#print axioms source_next_word_hash
end PTOP.R2L
end
