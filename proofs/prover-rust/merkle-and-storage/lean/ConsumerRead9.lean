import EndpointRead9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem path_row_bounds9 side l lane (hl : l < 24) (hk : lane < 8) :
    producerRow9 side l < 1024 ∧ consumerRow9 side l < 1024 ∧
      producerColumn9 side lane < 16 ∧ pathColumn7 side lane < 16 := by
  cases side <;> simp only [producerRow9,consumerRow9,producerColumn9,pathColumn7,pathBlock9,pathRow]
  all_goals split_ifs <;> omega

theorem path_word_canonical9 (std : StdRangeInclusiveContains)
    (platform : I1.PlatformWord64) (c : I1.Compilation) (hcan : I1.CanonicalCompilation c) w p pt cur left right
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) (ha : path_arrays w p = ok (cur,left,right))
    (hblocks : ∀ n : Usize, n.val < 57 → rust_writer_chain w p n = ok pt.blocks.val[n.val]!)
    (hpath : ∀ l, l < 24 → PathLevelReads w.bits cur left right pt.path l)
    side l lane (hl : l < 24) (hk : lane < 8) :
    I1.CanonM (pathWord7 cur left right side l lane) := by
  rw [←path_producer_word9 std platform c w p pt cur left right hs hpt ha hblocks hpath side l lane hl hk]
  have bounds := path_row_bounds9 side l lane hl hk
  exact registry_word_canonical7 c hcan _ _ bounds.2.2.1 bounds.1

theorem path_consumer_add9 (std : StdRangeInclusiveContains)
    (platform : I1.PlatformWord64) (c : I1.Compilation) (hcan : I1.CanonicalCompilation c) w p pt cur left right
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) (ha : path_arrays w p = ok (cur,left,right))
    (hblocks : ∀ n : Usize, n.val < 57 → rust_writer_chain w p n = ok pt.blocks.val[n.val]!)
    (hpath : ∀ l, l < 24 → PathLevelReads w.bits cur left right pt.path l)
    side l lane (hl : l < 24) (hk : lane < 8) :
    aspis_core.field.M31.add (bankWord9 c (pathColumn7 side lane) (consumerRow9 side l))
      (tupleOffset9 (consumerTweak7 side) lane) = ok (pathWord7 cur left right side l lane) := by
  have can := path_word_canonical9 std platform c hcan w p pt cur left right hs hpt ha hblocks hpath side l lane hl hk
  let level := usizen9 l
  have lv : level.val = l := usizen9_val _ (by omega)
  have pb := pathNode_value9 platform level (by rw [lv]; exact hl)
  have bn : (pathNode level).val = pathBlock9 l := by rw [pb.1,lv]
  have node := writer_node_read platform w p (pathNode level) _ _ _
    (path_node_kind_draft std platform level (by rw [lv]; exact hl))
    (path_children_read platform w p cur left right ha level (by rw [lv]; exact hl))
    (hblocks (pathNode level) pb.2)
  simp only [lv] at node
  cases side with
  | current =>
    have read := path_bank_word9 platform c w p pt cur left right hs hpt hpath .current l lane hl hk
    simpa only [consumerRow9,consumerTweak7,tupleOffset9,Bool.false_eq_true,false_and,↓reduceIte,pathPhysicalRow7] using
      (show aspis_core.field.M31.add (bankWord9 c (pathColumn7 .current lane) (pathPhysicalRow7 .current l)) aspis_core.field.M31.ZERO = ok (pathWord7 cur left right .current l lane) by rw [read]; exact field_add_zero9 _ can)
  | left =>
    have rb : 16*pathBlock9 l+12 < 912 := by omega
    have read := block_bank_word9 platform c w p pt hs hpt lane (16*pathBlock9 l+12) (by omega) rb
    have re : (16*pathBlock9 l+12)/16 = (pathNode level).val := by omega
    have rm : (16*pathBlock9 l+12)%16 = 12 := by omega
    rw [re,rm] at read
    have raw : bankWord9 c lane (16*pathBlock9 l+12) = (left[l]!)[lane]! :=
      read.trans (node.1 lane hk)
    simp only [consumerRow9,pathColumn7,consumerTweak7,tupleOffset9,Bool.false_eq_true,false_and,↓reduceIte,pathWord7]
    rw [raw]
    exact field_add_zero9 _ can
  | right =>
    have rb : 16*pathBlock9 l < 912 := by omega
    have read := block_bank_word9 platform c w p pt hs hpt (8+lane) (16*pathBlock9 l) (by omega) rb
    have re : (16*pathBlock9 l)/16 = (pathNode level).val := by omega
    have rm : (16*pathBlock9 l)%16 = 0 := by omega
    rw [re,rm] at read
    simp only [Nat.zero_mul,Nat.zero_add] at read
    simp only [consumerRow9,pathColumn7,consumerTweak7,tupleOffset9,true_and,pathWord7]
    by_cases last : lane = 7
    · subst lane
      rw [if_pos rfl,read]
      obtain ⟨t,ht,he⟩ := node.2.2.1
      rw [he]
      exact canonical_tweak_cancel _ t can ht
    · rw [if_neg last,read,node.2.1 lane (by omega)]
      exact field_add_zero9 _ can

#print axioms path_row_bounds9
#print axioms path_word_canonical9
#print axioms path_consumer_add9
end I2
