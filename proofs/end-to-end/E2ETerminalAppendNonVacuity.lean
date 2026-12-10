import E2ETerminalAppendBridge
import AspisBlitzRustNV2Statement

/-!
# E2ETerminalAppendNonVacuity — the premises of the Stage 4 shape lemma hold at a real-shaped terminal

The existing real-shaped honest withdrawal statement of `AspisBlitzRustNV2Statement`
(`nvEmittedPub d`, live index 0, concrete emitted candidate frontier) satisfies
`TransitionConsistent`.  This module instantiates `validate_transition_loop_shape_from_zero` on it,
so that the premise `validate_transition_loop ... = ok (Ok ())` of the shape lemma is exhibited and
the conclusion is computed.  RELATIVE witness: nothing here instantiates `RunContext19` or `Rspend`.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.TerminalAppendNonVacuity

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Semantic AspisRefine.Join
open AspisR1 AspisBlitzRustNV
open aspis_statement.pool_v1.pair_forest_semantic_terminal

theorem nv_loop_shape_witness (d : HonestSpend.Data) (j : Nat) (hj : j < 20) (hj0 : j ≠ 0) :
    (AspisRefine.Semantic.arrayAt (nvAfterstate d).next_frontier ⟨j, by scalar_tac⟩ :
        Array aspis_core.field.M31 8#usize) =
      AspisE2E.MerkleForest.emptyNode AspisE2E.ForestBase.poolCompress
        AspisE2E.ForestBase.poolEmptyLeaf j := by
  obtain ⟨sp, hsp, hspt⟩ : ∃ sp, r0.Public.semantic (nvEmittedPub d) = .ok sp ∧
      sp.transition = nvLaneTransition d := ⟨_, rfl, rfl⟩
  have hTC := nv_transition_consistent d sp hsp
  obtain ⟨carry, hc, _, heq⟩ :=
    SemBFact_bounded_append_carry sp.transition.live_snapshot.next_pair_index
  have hloop := hTC.2.2 carry hc
  have hidx : sp.transition.live_snapshot.next_pair_index.val = 0 := by rw [hspt]; rfl
  have hcar : carry.val = 0 := by rw [heq, hidx]; rfl
  have hshape := AspisE2E.LoopShape.validate_transition_loop_shape_from_zero
    sp.transition.live_snapshot.frontier sp.transition.candidate_afterstate
    sp.transition.live_snapshot.next_pair_index carry hloop j hj (by omega)
  rw [if_pos (Or.inr (by rw [hidx]; exact Nat.zero_testBit j))] at hshape
  rw [hspt] at hshape
  exact hshape

#print axioms nv_loop_shape_witness

end AspisE2E.TerminalAppendNonVacuity
end
