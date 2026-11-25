import TupleRead9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def bankWord9 (c : I1.Compilation) (col row : Nat) : aspis_core.field.M31 :=
  (((bankByKind c.trace.stable.c1 c.trace.late (registryBankKind row))[col]!).val[row]!)

theorem block_bank_word9 (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) col row (hc : col < 16) (hr : row < 912) :
    bankWord9 c col row = (pt.blocks.val[row/16]!)[(row%16)*16+col]! := by
  have cv := usizen9_val col (by omega)
  have rv := usizen9_val row (by omega)
  have kv := usizen9_val (col*1024+row) (by omega)
  obtain ⟨pt',hp,read⟩ := native_registry_block_read platform w p _ _ _ hs
    (usizen9 col) (usizen9 row) (usizen9 (col*1024+row))
    (by rw [cv]; exact hc) (by rw [rv]; exact hr) (by rw [kv,cv,rv])
  have eq : pt' = pt := Result.ok_injective (hp.symm.trans hpt)
  simpa only [bankWord9,cv,rv,eq] using read

theorem path_bank_word9 (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt cur left right
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt)
    (hpath : ∀ l, l < 24 → PathLevelReads w.bits cur left right pt.path l)
    side l lane (hl : l < 24) (hk : lane < 8) :
    bankWord9 c (pathColumn7 side lane) (pathPhysicalRow7 side l) = pathWord7 cur left right side l lane := by
  have cb : pathColumn7 side lane < 16 := by cases side <;> simp [pathColumn7] <;> omega
  have rb : pathPhysicalRow7 side l < 1008 := by cases side <;> simp [pathPhysicalRow7,pathRow] <;> omega
  have cv := usizen9_val (pathColumn7 side lane) (by omega)
  have rv := usizen9_val (pathPhysicalRow7 side l) (by omega)
  have kv := usizen9_val ((pathColumn7 side lane)*1024+pathPhysicalRow7 side l) (by omega)
  simpa only [bankWord9,cv,rv] using path_endpoint_read7 platform w p _ _ _ pt cur left right hs hpt hpath side l lane hl hk
    (usizen9 (pathColumn7 side lane)) (usizen9 (pathPhysicalRow7 side l))
    (usizen9 ((pathColumn7 side lane)*1024+pathPhysicalRow7 side l)) cv rv (by rw [kv,cv,rv])

def producerColumn9 (side : PathSide7) (lane : Nat) : Nat :=
  match side with | .right => 8+lane | _ => lane

theorem path_producer_word9 (std : StdRangeInclusiveContains)
    (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt cur left right
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) (ha : path_arrays w p = ok (cur,left,right))
    (hblocks : ∀ n : Usize, n.val < 57 → rust_writer_chain w p n = ok pt.blocks.val[n.val]!)
    (hpath : ∀ l, l < 24 → PathLevelReads w.bits cur left right pt.path l)
    side l lane (hl : l < 24) (hk : lane < 8) :
    bankWord9 c (producerColumn9 side lane) (producerRow9 side l) = pathWord7 cur left right side l lane := by
  cases side with
  | left => exact path_bank_word9 platform c w p pt cur left right hs hpt hpath .left l lane hl hk
  | right => exact path_bank_word9 platform c w p pt cur left right hs hpt hpath .right l lane hl hk
  | current =>
    simp only [producerColumn9,pathWord7,producerRow9]
    by_cases hz : l = 0
    · subst l
      rw [if_pos rfl,block_bank_word9 platform c w p pt hs hpt lane 59 (by omega) (by decide)]
      simpa using path_initial_writer_draft std platform w p cur left right ha _
        (hblocks 3#usize (by decide)) lane hk
    · rw [if_neg hz]
      let prev := usizen9 (l-1)
      have pv : prev.val = l-1 := usizen9_val _ (by omega)
      have pb := pathNode_value9 platform prev (by rw [pv]; omega)
      have bn : (pathNode prev).val = pathBlock9 (l-1) := by rw [pb.1,pv]
      have rb : 16*pathBlock9 (l-1)+11 < 912 := by omega
      rw [block_bank_word9 platform c w p pt hs hpt lane _ (by omega) rb]
      have re : (16*pathBlock9 (l-1)+11)/16 = (pathNode prev).val := by omega
      have rm : (16*pathBlock9 (l-1)+11)%16 = 11 := by omega
      rw [re,rm]
      have next := wrap_add_small platform prev 1#usize (by rw [pv]; simp; omega)
      have nv : (prev.wrapping_add 1#usize).val = l := by rw [next,pv]; change l-1+1=l; omega
      simpa only [nv,show 11*16+lane = 176+lane from rfl] using
        path_successor_writer_draft std platform w p cur left right ha prev
          (by rw [pv]; omega) _ (hblocks (pathNode prev) pb.2) lane hk

#print axioms block_bank_word9
#print axioms path_bank_word9
#print axioms path_producer_word9
end I2
