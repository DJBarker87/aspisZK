import ValidJoin47c

noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- This is the public transition used by the helper closure at emitted
Funs.lean:60952-60957, via Public.transition at :32113-32121. -/
theorem public_transition47 (payment : Payment32) (compiled : I1.Compilation) :
    r0.Public.transition (publicOf32 payment compiled) = ok compiled.public_statement := by
  cases payment <;> simp [publicOf32, r0.Public.transition, r0.Public.semantic,
    private_public, withdrawal_public]

/-- ADDED public-record readback is retained by name, as in added_public44.
It binds the semantic record, not a new independent index. -/
theorem public_transition_readback47 (payment : Payment32) (compiled : I1.Compilation)
    (sp : DigestPublic)
    (added_public47 : r0.Public.semantic (publicOf32 payment compiled) = ok sp) :
    sp.transition = compiled.public_statement := by
  cases payment <;>
    simp only [publicOf32, r0.Public.semantic, private_public, withdrawal_public,
      Result.ok.injEq] at added_public47
  all_goals subst sp; rfl

theorem index_public47 (payment : Payment32) (compiled : I1.Compilation)
    (sp : DigestPublic)
    (added_public47 : r0.Public.semantic (publicOf32 payment compiled) = ok sp) :
    indexOf47 compiled = sp.transition.live_snapshot.next_pair_index.val := by
  rw [public_transition_readback47 payment compiled sp added_public47]
  rfl

/-- The exact U64 byte array supplied to the serializer is the one for the
compile-bound index. Emitted public_bytes uses to_le_bytes on this field at
Funs.lean:32579-32583, :32645-32649, :32731-32735 and :32798-32802 (all arms).
This is equality of the serializer argument/array, not a new parser theorem. -/
theorem index_serialized47 (payment : Payment32) (compiled : I1.Compilation)
    (sp : DigestPublic)
    (added_public47 : r0.Public.semantic (publicOf32 payment compiled) = ok sp) :
    core.num.U64.to_le_bytes compiled.public_statement.live_snapshot.next_pair_index =
      core.num.U64.to_le_bytes sp.transition.live_snapshot.next_pair_index := by
  rw [public_transition_readback47 payment compiled sp added_public47]

#print R0P.Variant
#print transport.Variant
#print axioms public_transition47
#print axioms public_transition_readback47
#print axioms index_public47
#print axioms index_serialized47
end I3
