import OutputChildren12
import PathBit12
import CarryWriter12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def OccupancyWords12 (c : I1.Compilation) (transfer : Bool) : Prop :=
  (∀ k, k<8 → aspis_core.field.M31.add (bankWord9 c (8+k) 64) (tupleOffset9 true k) = ok (bankWord9 c (2+k) 1017)) ∧
  bankWord9 c 0 913 = bankWord9 c 10 1017 ∧
  (transfer=true → ∀ k, k<8 → bankWord9 c k 523 = bankWord9 c (2+k) 1018) ∧
  (transfer=true → ∀ k, k<8 → bankWord9 c k 475 = bankWord9 c k 540) ∧
  (transfer=false → ∀ k, k<8 → bankWord9 c k 523 = bankWord9 c k 540) ∧
  (∀ k, k<8 → aspis_core.field.M31.add (bankWord9 c (8+k) 528) (tupleOffset9 true k) = ok (bankWord9 c (2+k) 1018))

theorem occupancy_words12 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) (hcan : I1.CanonicalCompilation c) w p
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (inputKids : ∃ left, children w p 4#usize = ok (left,w.pair_second)) :
    OccupancyWords12 c p.transfer := by
  obtain ⟨pt,cur,leftPath,rightPath,hpt,ha,blocks,hpath,rest⟩ := native_readback_join platform w p _ _ _ hs
  obtain ⟨output,ho,ai,asel,ao⟩ := aux_occupancy_words12 platform c w p pt hs hpt
  obtain ⟨inLeft,hinput⟩ := inputKids
  have nk4 : node_kind 4#usize = ok true := node_kind_true_draft std _ (Or.inl (by decide))
  have nk33 : node_kind 33#usize = ok true := node_kind_true_draft std _ (Or.inr (by decide))
  obtain ⟨left,right,hchildren⟩ := writer_children_exists12 w p 33#usize _ nk33 (blocks 33#usize (by decide))
  obtain ⟨rightEq,calls,withdrawal⟩ := output_children_calls12 w p left right output hchildren ho
  have inCancel := node_right_cancel12 std platform c hcan w p pt hs hpt blocks 4#usize inLeft w.pair_second (by decide) nk4 hinput 2 1017 (by decide) (by decide) ai
  have outUntweaked : ∀ k, k<8 → bankWord9 c (2+k) 1018 = right[k]! := by
    intro k hk
    simpa only [rightEq] using ao k hk
  have outCancel := node_right_cancel12 std platform c hcan w p pt hs hpt blocks 33#usize left right (by decide) nk33 hchildren 2 1018 (by decide) (by decide) outUntweaked
  have node := writer_node_read platform w p 33#usize _ left right nk33 hchildren (blocks 33#usize (by decide))
  have leftBank : ∀ k, k<8 → bankWord9 c k 540 = left[k]! := by
    intro k hk
    rw [block_bank_word9 platform c w p pt hs hpt k 540 (by omega) (by decide)]
    exact node.1 k hk
  have nk32 := carry_node_false12 std 32#usize (by decide)
  have zk32 := (carry_zero_false12 std p 31#usize 32#usize (by simp [CarryFrom12]) rfl
    (by intro h; rcases h with h | h <;> cases h)).2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [show (4#usize).val=4 from rfl] using inCancel
  · exact (path_bit_bank12 platform c w p pt cur leftPath rightPath hs hpt hpath).trans asel.symm
  · intro transfer k hk
    have read := sponge_digest_bank_general12 platform c w p pt hs hpt blocks 32#usize (by decide) nk32 zk32 right (calls transfer).2 k hk
    exact read.trans (outUntweaked k hk).symm
  · intro transfer k hk
    have zk29 : zero_kind p 29#usize = ok false := (zero_kind_false_boundary p _).mpr (Or.inl transfer)
    have read := sponge_digest_bank_general12 platform c w p pt hs hpt blocks 29#usize (by decide)
      (carry_node_false12 std _ (by decide)) zk29 left (calls transfer).1 k hk
    exact read.trans (leftBank k hk).symm
  · intro transfer k hk
    have read := sponge_digest_bank_general12 platform c w p pt hs hpt blocks 32#usize (by decide) nk32 zk32 left (withdrawal transfer) k hk
    exact read.trans (leftBank k hk).symm
  · simpa only [show (33#usize).val=33 from rfl] using outCancel

#print axioms occupancy_words12
end I2
