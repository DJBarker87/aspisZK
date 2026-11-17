import AspisSemanticPublicDomains
import AspisDigPublicState
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The seven native public array domains used by the SEM-B digest producer
come from the actual successful serializer, including each present recipient. -/
theorem public_semantic_input_canonical
    (pub : EmittedPublic) (mpub : ModelPublic) (sp : SemanticPublic)
    (hpub : absPublic pub=.ok (some mpub))
    (hsp : r0.Public.semantic pub=.ok sp) :
    (∀ x ∈ sp.anchor.val, CanonM31 x) ∧
    (∀ x ∈ sp.nullifier.val, CanonM31 x) ∧
    (∀ a ∈ sp.recipient, ∀ x ∈ a.val, CanonM31 x) ∧
    (∀ x ∈ sp.change.val, CanonM31 x) ∧
    (∀ j, ∀ x ∈ (arrayAt sp.transition.live_snapshot.frontier j).val, CanonM31 x) ∧
    (∀ x ∈ sp.transition.candidate_afterstate.next_root.val, CanonM31 x) ∧
    (∀ j, ∀ x ∈ (arrayAt sp.transition.candidate_afterstate.next_frontier j).val, CanonM31 x) := by
  obtain ⟨out,hout,_,_⟩ := SemanticTranscript.abstract_public_bytes pub mpub hpub
  cases pub with
  | Transfer p t =>
    obtain ⟨hc,ht⟩ := public_transfer_canonical_from_success p t out hout
    simp only [r0.Public.semantic,private_public] at hsp
    cases Result.ok_injective hsp
    refine ⟨?_,?_,?_,?_,ht.1,ht.2.1,ht.2.2⟩
    · intro x hx
      apply hc x
      simp only [List.mem_append,List.mem_singleton]
      aesop
    · intro x hx
      apply hc x
      simp only [List.mem_append,List.mem_singleton]
      aesop
    · intro a ha x hx
      have ea : a=p.recipient_commitment := (Option.mem_some_iff.mp ha).symm
      subst a
      apply hc x
      simp only [List.mem_append,List.mem_singleton]
      aesop
    · intro x hx
      apply hc x
      simp only [List.mem_append,List.mem_singleton]
      aesop
  | Withdrawal p t =>
    obtain ⟨hc,ht⟩ := public_withdrawal_canonical_from_success p t out hout
    simp only [r0.Public.semantic,withdrawal_public] at hsp
    cases Result.ok_injective hsp
    refine ⟨?_,?_,?_,?_,ht.1,ht.2.1,ht.2.2⟩
    · intro x hx
      apply hc x
      simp only [List.mem_append,List.mem_singleton]
      aesop
    · intro x hx
      apply hc x
      simp only [List.mem_append,List.mem_singleton]
      aesop
    · intro a ha
      cases ha
    · intro x hx
      apply hc x
      simp only [List.mem_append,List.mem_singleton]
      aesop

#print axioms public_semantic_input_canonical
end AspisRefine.Semantic
