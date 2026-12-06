import ConsumerRead9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

theorem tuple_returns_equal9 (platform : I1.PlatformWord64) trace producer consumer (value : Nat → aspis_core.field.M31)
    (hp : ∀ lane : Usize, lane.val < 16 → tuple_limb_value trace producer.limbs[lane.val]! = ok (value lane.val))
    (hc : ∀ lane : Usize, lane.val < 16 → tuple_limb_value trace consumer.limbs[lane.val]! = ok (value lane.val)) :
    ∃ out, tuple_value trace producer = ok out ∧ tuple_value trace consumer = ok out := by
  obtain ⟨a,ha,ra⟩ := tuple_value_returns7 platform trace producer value hp
  obtain ⟨b,hb,rb⟩ := tuple_value_returns7 platform trace consumer value hc
  have eq : a = b := by
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem (by simp [Array.length])
    intro i h1 h2
    have ib : i < 16 := by simpa [Array.length] using h1
    have eq := (ra i ib).trans (rb i ib).symm
    rw [Array.getElem!_Nat_eq,Array.getElem!_Nat_eq,
      List.getElem!_of_getElem? (List.getElem?_eq_getElem h1),
      List.getElem!_of_getElem? (List.getElem?_eq_getElem h2)] at eq
    exact eq
  exact ⟨a,ha,by simpa only [eq] using hb⟩

/-- One statement indexed by side and level covers the 72 concrete path links. -/
theorem path_link_equal9 (std : StdRangeInclusiveContains)
    (platform : I1.PlatformWord64) (c : I1.Compilation) (hcan : I1.CanonicalCompilation c)
    (storage : CompilationStorage c) (side : PathSide7) (l : Nat) (hl : l < 24)
    legacy id link
    (hlink : forest_copy_link legacy (pathScheduled9 side l) id = ok (.Ok link)) :
    LinkEqual c.trace link := by
  obtain ⟨w,p,hs⟩ := storage
  obtain ⟨pt,cur,left,right,hpt,ha,hblocks,hpath,_,_⟩ := native_readback_join platform w p _ _ _ hs
  obtain ⟨hp,hc⟩ := forest_path_constructor7 legacy (pathScheduled9 side l) id link side (u8n9 l) rfl hlink
  have bounds := path_row_bounds9 side l 0 hl (by decide)
  have rp : (UScalar.cast .Usize (pathScheduled9 side l).producer_row).val = producerRow9 side l := by
    simp only [pathScheduled9,u16n9,UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,
      UScalarTy.numBits,UScalarTy.Usize_numBits_eq,platform]
    omega
  have rc : (UScalar.cast .Usize (pathScheduled9 side l).consumer_row).val = consumerRow9 side l := by
    simp only [pathScheduled9,u16n9,UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,
      UScalarTy.numBits,UScalarTy.Usize_numBits_eq,platform]
    omega
  have sp : (producerStart7 side).val ≤ 8 := by cases side <;> decide
  have sc : (consumerStart7 side).val ≤ 8 := by cases side <;> decide
  let word := pathWord7 cur left right side l
  have prod := tuple_cells_read9 platform c hcan _ (producerStart7 side) false link.producer
    (by rw [rp]; exact bounds.1) sp hp word ?_
  · have cons := tuple_cells_read9 platform c hcan _ (consumerStart7 side) (consumerTweak7 side) link.consumer
      (by rw [rc]; exact bounds.2.1) sc hc word ?_
    · exact tuple_returns_equal9 platform c.trace link.producer link.consumer
        (fun k => if k < 8 then word k else aspis_core.field.M31.ZERO) prod cons
    · intro lane hk
      have va := wrap_add_small platform (consumerStart7 side) lane (by omega)
      have ve : (Usize.wrapping_add (consumerStart7 side) lane).val = pathColumn7 side lane.val := by
        rw [va]; cases side <;> simp [consumerStart7,pathColumn7]
      simpa only [rc,ve,bankWord9,word] using
        path_consumer_add9 std platform c hcan w p pt cur left right hs hpt ha hblocks hpath side l lane.val hl hk
  · intro lane hk
    have va := wrap_add_small platform (producerStart7 side) lane (by omega)
    have ve : (Usize.wrapping_add (producerStart7 side) lane).val = producerColumn9 side lane.val := by
      rw [va]; cases side <;> simp [producerStart7,producerColumn9]
    rw [rp,ve]
    change aspis_core.field.M31.add (bankWord9 c (producerColumn9 side lane.val) (producerRow9 side l)) (tupleOffset9 false lane.val) = ok (word lane.val)
    rw [path_producer_word9 std platform c w p pt cur left right hs hpt ha hblocks hpath side l lane.val hl hk]
    simp only [tupleOffset9,Bool.false_eq_true,false_and,↓reduceIte]
    exact field_add_zero9 _ (path_word_canonical9 std platform c hcan w p pt cur left right hs hpt ha hblocks hpath side l lane.val hl hk)

#print axioms tuple_returns_equal9
#print axioms path_link_equal9
end I2
