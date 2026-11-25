import ValidJoin49al
import PathEquality9
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
open I2
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
/-- Path cell core. ADDED tuple equations replace only the native constructor
return used by path_link_equal9; no registry success is required. -/
theorem path_link_shape49 (std : StdRangeInclusiveContains)
    (platform : I1.PlatformWord64) (c : I1.Compilation) (hcan : I1.CanonicalCompilation c)
    (storage : CompilationStorage c) (side : PathSide7) (l : Nat) (hl : l < 24)
    (link : PoolV1PairCopyLinkV1)
    (added_tuples49 :
      aspis_statement.pool_v1.pair_forest_trace.tuple_cells
        (UScalar.cast .Usize (pathScheduled9 side l).producer_row) (producerStart7 side) 8#usize false = ok link.producer ∧
      aspis_statement.pool_v1.pair_forest_trace.tuple_cells
        (UScalar.cast .Usize (pathScheduled9 side l).consumer_row) (consumerStart7 side) 8#usize (consumerTweak7 side) = ok link.consumer) :
    LinkEqual c.trace link := by
  obtain ⟨w,p,hs⟩ := storage
  obtain ⟨pt,cur,left,right,hpt,ha,hblocks,hpath,_,_⟩ := native_readback_join platform w p _ _ _ hs
  obtain ⟨hp,hc⟩ := added_tuples49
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


#print axioms path_link_shape49
end I3
