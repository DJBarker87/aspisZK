import CompilerRowEmptyChainLoop28
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- The twenty concrete parent evaluations the terminal's literal table encodes: `T[0]` is the parent of two zero
digests and `T[k + 1]` the parent of `T[k]` with itself.  Each is one evaluation of the emitted statement-side parent
hash on a concrete input.  NOT proved in this pass (see the result record). -/
def EmptyTableSteps28 : Prop :=
  (format.pool_v1_tree_parent (Array.repeat 8#usize aspis_core.field.M31.ZERO)
      (Array.repeat 8#usize aspis_core.field.M31.ZERO) = ok (I3.publicEmptyTable[0]!)) ∧
  ∀ k, k < 19 → format.pool_v1_tree_parent (I3.publicEmptyTable[k]!) (I3.publicEmptyTable[k]!) =
    ok (I3.publicEmptyTable[k + 1]!)

/-- The hashed `pair_empty_roots` equal the terminal's literal table for the 20 levels the walk uses, from the 20
concrete parent evaluations alone: the recurrence is read symbolically (induction over the loop, no hash evaluated). -/
theorem empty_literal_of_steps28 (platform : I1.PlatformWord64) (steps : EmptyTableSteps28) :
    PairEmptyRootsLiteral28 := by
  intro roots h
  obtain ⟨⟨a, ha, h0⟩, hstep⟩ := empty_roots_chain28 platform roots h
  intro j
  induction j with
  | zero =>
    intro _
    rw [h0]
    exact Result.ok_injective (ha.symm.trans steps.1)
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    obtain ⟨b, hb, hbe⟩ := hstep j (by omega)
    rw [ih'] at hb
    rw [hbe]
    exact Result.ok_injective (hb.symm.trans (steps.2 j (by omega)))

#print axioms empty_literal_of_steps28
end I2
