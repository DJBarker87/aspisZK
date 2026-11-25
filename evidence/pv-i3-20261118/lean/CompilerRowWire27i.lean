import CompilerRowWire27h
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- The terminal's semantic public statement of any typed public exists (`Public.semantic` is total), so the naming
hypothesis `hsp` of `copy_summand_zero27` is not a restriction. -/
theorem semantic_total27 (pub : r0.Public) : ∃ sp, r0.Public.semantic pub = ok sp := by
  cases pub with
  | Transfer p t =>
    unfold r0.Public.semantic
    simp only []
    unfold private_public
    first | exact ⟨_, rfl⟩ | simp
  | Withdrawal p t =>
    unfold r0.Public.semantic
    simp only []
    unfold withdrawal_public
    first | exact ⟨_, rfl⟩ | simp

/-- Satisfiability of the Boolean point hypothesis `hp` of `copy_summand_zero27` at every row (constant coordinate
polynomials): the premise is not contradictory with the row range, and it is the only premise of the theorem that is
not about the emitted execution, the caller's binding, or an adopted row. -/
theorem hp_satisfiable27 (rr : Nat) :
    ∃ (coord : Nat → Polynomial QM31Exact) (x : QM31Exact),
      ∀ i, i < 10 → (coord i).eval x = if (rr / 2^(9-i)) % 2 = 0 then 0 else 1 := by
  refine ⟨fun i => Polynomial.C (if (rr / 2^(9-i)) % 2 = 0 then 0 else 1), 0, ?_⟩
  intro i _
  simp only [Polynomial.eval_C]

/-- The two disjuncts of the caller's binding are exclusive: a typed public is a transfer or a withdrawal. -/
theorem callerbound_exclusive27 (pub : r0.Public) (c : I1.Compilation) (h : CallerBound27 pub c) :
    (∃ p t, pub = r0.Public.Transfer p t) ∨ (∃ p t, pub = r0.Public.Withdrawal p t) := by
  rcases h with ⟨p,w,ctx,s,t,_,hp⟩ | ⟨p,w,ctx,s,t,_,hp⟩
  · exact Or.inl ⟨p,t,hp⟩
  · exact Or.inr ⟨p,t,hp⟩

#print axioms semantic_total27
#print axioms hp_satisfiable27
#print axioms callerbound_exclusive27
end I3
