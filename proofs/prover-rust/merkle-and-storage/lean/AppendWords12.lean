import AppendProducer12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def AppendWords12 (c : I1.Compilation) (side : Bool) (level : Nat) : Prop :=
  if side then
    ∀ k, k<8 → aspis_core.field.M31.add (bankWord9 c (8+k) (16*(34+level))) (tupleOffset9 true k) =
      ok (bankWord9 c k (16*(33+level)+11))
  else ∀ k, k<8 → bankWord9 c k (16*(33+level)+11) = bankWord9 c k (16*(34+level)+12)

theorem append_word_reads12 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) (hcan : I1.CanonicalCompilation c) w p
    (storage : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    level (hl : level.val<20) side (hbit : app_bit_r p level = ok side) : AppendWords12 c side level.val := by
  obtain ⟨pt,curPath,leftPath,rightPath,hpt,ha,blocks,hpath,rest⟩ := native_readback_join platform w p _ _ _ storage
  have nodeval := append_node_val12 level hl
  have prodval := append_producer_val12 level hl
  have nk : node_kind (appendNode12 level) = ok true :=
    node_kind_true_draft std _ (Or.inr (by rw [nodeval]; omega))
  have hb : (appendNode12 level).val<57 := by rw [nodeval]; omega
  obtain ⟨left,right,hchildren⟩ := writer_children_exists12 w p (appendNode12 level) _ nk (blocks _ hb)
  have hc := hchildren
  rw [append_children_expr12 platform w p level hl] at hc
  obtain ⟨cur,hcur,hc⟩ := I1.bind_returns _ _ _ hc
  obtain ⟨sib,hs,hc⟩ := I1.bind_returns _ _ _ hc
  obtain ⟨bit,hb',hc⟩ := I1.bind_returns _ _ _ hc
  have be : bit=side := Result.ok_injective (hb'.symm.trans hbit)
  rw [be] at hc
  have prodWriter := append_current_writer12 std platform w p level cur _ hl hcur
    (blocks (appendProducer12 level) (by rw [prodval]; omega))
  have producer : ∀ k, k<8 → bankWord9 c k (16*(33+level.val)+11) = cur[k]! := by
    intro k hk
    have read := block_bank_word9 platform c w p pt storage hpt k (16*(33+level.val)+11) (by omega) (by omega)
    have div : (16*(33+level.val)+11)/16 = (appendProducer12 level).val := by omega
    have rem : (16*(33+level.val)+11)%16=11 := by omega
    rw [div,rem] at read
    exact read.trans (prodWriter k hk)
  cases side
  · simp only [ordered_r,Bool.false_eq_true,↓reduceIte] at hc
    have le : left=cur := (congrArg Prod.fst (Result.ok_injective hc)).symm
    have node := writer_node_read platform w p (appendNode12 level) _ left right nk hchildren (blocks _ hb)
    simp only [AppendWords12,Bool.false_eq_true,↓reduceIte]
    intro k hk
    have read := block_bank_word9 platform c w p pt storage hpt k (16*(34+level.val)+12) (by omega) (by omega)
    have div : (16*(34+level.val)+12)/16=(appendNode12 level).val := by omega
    have rem : (16*(34+level.val)+12)%16=12 := by omega
    rw [div,rem] at read
    have consumer := read.trans (node.1 k hk)
    rw [le] at consumer
    exact (producer k hk).trans consumer.symm
  · simp only [ordered_r,↓reduceIte] at hc
    have re : right=cur := (congrArg Prod.snd (Result.ok_injective hc)).symm
    have equal : ∀ k, k<8 → bankWord9 c (0+k) (16*(33+level.val)+11) = right[k]! := by
      intro k hk
      simpa only [Nat.zero_add,re] using producer k hk
    have cancel := node_right_cancel12 std platform c hcan w p pt storage hpt blocks
      (appendNode12 level) left right hb nk hchildren 0 (16*(33+level.val)+11) (by decide) (by omega) equal
    simpa only [AppendWords12,↓reduceIte,nodeval,Nat.zero_add] using cancel

#print axioms append_word_reads12
end I2
