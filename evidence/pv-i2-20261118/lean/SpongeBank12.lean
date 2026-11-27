import SpongeRead12
import ScalarSelectors12
import EndpointRead9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem sponge_chunk_bank12 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt)
    (blocks : ∀ n : Usize, n.val < 57 → rust_writer_chain w p n = ok pt.blocks.val[n.val]!)
    (h : Usize) (hh : h.val < 4 ∨ (25 ≤ h.val ∧ h.val ≤ 26)) :
    ∃ chunk len, schunk w p h = ok chunk ∧ sclen h = ok len ∧
      ∀ k, k < 8 → k < len.val → bankWord9 c k (16*h.val+12) = chunk[k]! := by
  have hb : h.val < 57 := by omega
  obtain ⟨pre,chunk,len,ab,rounds,hpre,hchunk,hlen,hab,hperm,hpr,har⟩ :=
    writer_sponge_inputs12 platform w p h _ (scalar_node_false12 std h hh)
      (scalar_zero_false12 std p h (by omega)) (blocks h hb)
  refine ⟨chunk,len,hchunk,hlen,?_⟩
  intro k hk hl
  rw [block_bank_word9 platform c w p pt hs hpt k (16*h.val+12) (by omega) (by omega)]
  have hd : (16*h.val+12)/16 = h.val := by omega
  have hm : (16*h.val+12)%16 = 12 := by omega
  rw [hd,hm]
  exact har k hk hl

theorem sponge_digest_bank12 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt)
    (blocks : ∀ n : Usize, n.val < 57 → rust_writer_chain w p n = ok pt.blocks.val[n.val]!)
    (h : Usize) (hh : h.val < 4 ∨ (25 ≤ h.val ∧ h.val ≤ 26)) digest
    (hd : note_digest_r w p h = ok digest) :
    ∀ k, k < 8 → bankWord9 c k (16*h.val+11) = digest[k]! := by
  intro k hk
  rw [block_bank_word9 platform c w p pt hs hpt k (16*h.val+11) (by omega) (by omega)]
  have div : (16*h.val+11)/16 = h.val := by omega
  have rem : (16*h.val+11)%16 = 11 := by omega
  rw [div,rem]
  exact writer_sponge_digest_read platform w p h _ digest
    (scalar_node_false12 std h hh) (scalar_zero_false12 std p h (by omega))
    (blocks h (by omega)) hd k hk

#print axioms sponge_chunk_bank12
#print axioms sponge_digest_bank12
end I2
