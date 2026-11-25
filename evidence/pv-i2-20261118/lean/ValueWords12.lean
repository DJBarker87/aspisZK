import PartsValue12
import SaltRead12
import CarryWriter12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem value_sponge_word12 (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt)
    (blocks : ∀ n : Usize, n.val < 57 → rust_writer_chain w p n = ok pt.blocks.val[n.val]!)
    h (hb : h.val < 57) (nk : node_kind h = ok false) (zk : zero_kind p h = ok false)
    amount asset salt (chunkEq : schunk w p h = note_c2r amount asset salt)
    (lenEq : sclen h = ok 8#usize) :
    bankWord9 c 0 (16*h.val+12) = amount := by
  obtain ⟨pre,chunk,len,ab,rounds,hpre,hchunk,hlen,hab,hperm,hpr,har⟩ :=
    writer_sponge_inputs12 platform w p h _ nk zk (blocks h hb)
  have he : len=8#usize := Result.ok_injective (hlen.symm.trans lenEq)
  subst len
  rw [chunkEq] at hchunk
  have first : chunk[0]! = amount := by simpa using note_c2r_read12 platform amount asset salt chunk hchunk 0 (by decide)
  rw [block_bank_word9 platform c w p pt hs hpt 0 (16*h.val+12) (by decide) (by omega)]
  have hd : (16*h.val+12)/16=h.val := by omega
  have hm : (16*h.val+12)%16=12 := by omega
  rw [hd,hm]
  exact (har 0 (by decide) (by decide)).trans first

def ValueWords12 (c : I1.Compilation) (transfer : Bool) : Prop :=
  bankWord9 c 0 44 = bankWord9 c 10 1008 ∧
  (transfer=true → bankWord9 c 0 460 = bankWord9 c 10 1010) ∧
  bankWord9 c 0 508 = bankWord9 c 10 1012 ∧
  bankWord9 c 10 1008 = bankWord9 c 0 1014 ∧
  bankWord9 c 10 1010 = bankWord9 c 1 1014 ∧
  bankWord9 c 10 1012 = bankWord9 c 1 1015 ∧
  bankWord9 c 2 1014 = bankWord9 c 0 1015

theorem value_words12 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) w p
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1) :
    ValueWords12 c p.transfer := by
  obtain ⟨pt,cur,left,right,hpt,ha,blocks,hpath,rest⟩ := native_readback_join platform w p _ _ _ hs
  obtain ⟨ai,ao,ac,bi,bo,bc,bp⟩ := aux_value_words12 platform c w p pt hs hpt
  have input := value_sponge_word12 platform c w p pt hs hpt blocks 2#usize (by decide)
    (scalar_node_false12 std _ (by decide)) (scalar_zero_false12 std p _ (by decide))
    w.input_value p.asset w.salt (by simp [schunk]) (by simp [sclen])
  have change := value_sponge_word12 platform c w p pt hs hpt blocks 31#usize (by decide)
    (carry_node_false12 std _ (by decide))
    (carry_zero_false12 std p 30#usize 31#usize (by simp [CarryFrom12]) rfl (by intro h; rcases h with h | h <;> cases h)).2
    w.change_value p.asset w.change_salt (by simp [schunk]) (by simp [sclen])
  refine ⟨input.trans ai.symm,?_,change.trans ac.symm,bi,bo,bc,bp⟩
  intro transfer
  have zero : zero_kind p 28#usize = ok false := (zero_kind_false_boundary p _).mpr (Or.inl transfer)
  have output := value_sponge_word12 platform c w p pt hs hpt blocks 28#usize (by decide)
    (carry_node_false12 std _ (by decide)) zero
    w.output_value p.asset w.recipient_salt (by simp [schunk]) (by simp [sclen])
  exact output.trans ao.symm

#print axioms value_sponge_word12
#print axioms value_words12
end I2
