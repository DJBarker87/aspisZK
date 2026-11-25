import CompilerRowInactive26d
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The two emitted constructors of the semantic public statement fix the variant by the recipient: a private
transfer carries `some recipient` and `PrivateTransfer`, a withdrawal carries `none` and `Withdrawal`. -/
theorem semantic_public_variant26 (sp : SemanticPublic)
    (h : (∃ p t, private_public p t = ok sp) ∨ (∃ p t, withdrawal_public p t = ok sp)) :
    (sp.variant = CompiledVariant.PrivateTransfer ∧ core.option.Option.is_some sp.recipient = true) ∨
    (sp.variant = CompiledVariant.Withdrawal ∧ core.option.Option.is_some sp.recipient = false) := by
  rcases h with ⟨p,t,h⟩ | ⟨p,t,h⟩
  · left
    unfold private_public at h
    have e := Result.ok_injective h
    subst e
    exact ⟨rfl, rfl⟩
  · right
    unfold withdrawal_public at h
    have e := Result.ok_injective h
    subst e
    exact ⟨rfl, rfl⟩

/-- `hvar` from one shared fact: the compiler's public statement and the terminal's semantic public statement
agree on the presence of the recipient commitment (both are built from the same typed public statement by
`private_public` / `withdrawal_public` and by the prove entry's `recipient_commitment := some ...` / `none`;
that equality of the two constructions in one execution is the per-execution antecedent `hsame`, NOT derived). -/
theorem hvar26 input out rec chg pub anchor snapshot (c : I1.Compilation)
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (sp : SemanticPublic)
    (hsp : (∃ p t, private_public p t = ok sp) ∨ (∃ p t, withdrawal_public p t = ok sp))
    (hsame : core.option.Option.is_some pub.recipient_commitment = core.option.Option.is_some sp.recipient) :
    VariantEq25 c.trace.variant (copyVariantModel sp.variant) := by
  have hs := semantic_public_variant26 sp hsp
  refine variant_eq26 input out rec chg pub anchor snapshot c h (copyVariantModel sp.variant) ⟨?_, ?_⟩
  · intro h1
    rw [hsame] at h1
    rcases hs with ⟨hv,_⟩ | ⟨_,hr⟩
    · rw [hv]; rfl
    · rw [hr] at h1; exact absurd h1 (by simp)
  · intro h1
    rw [hsame] at h1
    rcases hs with ⟨_,hr⟩ | ⟨hv,_⟩
    · rw [hr] at h1; exact absurd h1 (by simp)
    · rw [hv]; rfl

#print axioms semantic_public_variant26
#print axioms hvar26
end I3
