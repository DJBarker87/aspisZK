import AuxOccupancy12
import ConsumerRead9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem aux_occupancy_words12 (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) :
    ∃ output, out_rec w p = ok output ∧
      (∀ k, k < 8 → bankWord9 c (2+k) 1017 = w.pair_second[k]!) ∧
      bankWord9 c 10 1017 = w.bits[0]! ∧
      (∀ k, k < 8 → bankWord9 c (2+k) 1018 = output.commitment[k]!) := by
  obtain ⟨input,output,hi,ho,reads⟩ := parts_occupancy_read12 platform w p pt hpt
  unfold in_rec at hi
  obtain ⟨bit,hbit,hi⟩ := I1.bind_returns _ _ _ hi
  cases Result.ok_injective hi
  refine ⟨output,ho,?_,?_,?_⟩
  · intro k hk
    rw [aux_bank_word12 platform c w p pt hs hpt (2+k) 1017 (by omega) (by decide) (by decide)]
    rw [show (1017-1008)*16+(2+k)=146+k by omega]
    exact reads.1 k hk
  · rw [aux_bank_word12 platform c w p pt hs hpt 10 1017 (by decide) (by decide) (by decide)]
    exact (reads.2.1 rfl).trans (by simpa only [show (0#usize).val=0 from rfl] using index_read _ _ _ hbit)
  · intro k hk
    rw [aux_bank_word12 platform c w p pt hs hpt (2+k) 1018 (by omega) (by decide) (by decide)]
    rw [show (1018-1008)*16+(2+k)=162+k by omega]
    exact reads.2.2 k hk

theorem node_right_cancel12 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) (hcan : I1.CanonicalCompilation c) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt)
    (blocks : ∀ n : Usize, n.val < 57 → rust_writer_chain w p n = ok pt.blocks.val[n.val]!)
    h left right (hb : h.val < 57)
    (nk : node_kind h = ok true) (childrenEq : children w p h = ok (left,right))
    col row (hcol : col+8≤16) (hrow : row<1024)
    (untweaked : ∀ k, k<8 → bankWord9 c (col+k) row = right[k]!) :
    ∀ k, k<8 → aspis_core.field.M31.add (bankWord9 c (8+k) (16*h.val))
      (tupleOffset9 true k) = ok (bankWord9 c (col+k) row) := by
  have node := writer_node_read platform w p h _ left right nk childrenEq (blocks h hb)
  intro k hk
  have can : I1.CanonM right[k]! := by
    rw [←untweaked k hk]
    exact registry_word_canonical7 c hcan _ row (by omega) hrow
  have read := block_bank_word9 platform c w p pt hs hpt (8+k) (16*h.val) (by omega) (by omega)
  have div : (16*h.val)/16=h.val := by omega
  have rem : (16*h.val)%16=0 := by omega
  rw [div,rem] at read
  simp only [Nat.zero_mul,Nat.zero_add] at read
  rw [untweaked k hk]
  simp only [tupleOffset9,true_and]
  by_cases last : k=7
  · subst k
    rw [if_pos rfl,read]
    obtain ⟨t,ht,he⟩ := node.2.2.1
    rw [he]
    exact canonical_tweak_cancel _ t can ht
  · rw [if_neg last,read,node.2.1 k (by omega)]
    exact field_add_zero9 _ can

#print axioms aux_occupancy_words12
#print axioms node_right_cancel12
end I2
