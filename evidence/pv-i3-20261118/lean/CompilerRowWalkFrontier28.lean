import CompilerRowWalkRecords28
import CompilerRowDigestFinal27
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- Append node `m` (writer block `34 + m`): the compile's bank cells at row 16(34+m)+12 lanes 0..7 are the ordered
pair's left child, row 16(34+m) lanes 8..14 its right child and lane 15 the right child's last word plus the node tweak.
The pair is `ordered_r (app_cur_r m) (app_sib_r m) (app_bit_r m)`. -/
theorem append_node_read28 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) (m : Nat) (hm : m < 20) :
    ∃ cur sib bit left right,
      app_cur_r w p (I3.digestShiftWord m) = ok cur ∧ app_sib_r p (I3.digestShiftWord m) = ok sib ∧
      app_bit_r p (I3.digestShiftWord m) = ok bit ∧ ordered_r cur sib bit = ok (left, right) ∧
      (∀ k, k < 8 → bankWord9 c k ((34 + m) * 16 + 12) = left[k]!) ∧
      (∀ k, k < 7 → bankWord9 c (8 + k) ((34 + m) * 16) = right[k]!) ∧
      ∃ t, aspis_r0_block_writer_copies.m31_add right[7]! aspis_r0_block_writer_copies.TWEAK = ok t ∧
        bankWord9 c 15 ((34 + m) * 16) = t := by
  have lv : (I3.digestShiftWord m).val = m := I3.digest_shift_word m (by omega)
  have nv := append_node_val12 (I3.digestShiftWord m) (by omega)
  obtain ⟨_, hblk, _⟩ := parts_read platform w p pt hpt
  have hw := hblk (appendNode12 (I3.digestShiftWord m)) (by rw [nv, lv]; omega)
  have nk : node_kind (appendNode12 (I3.digestShiftWord m)) = ok true :=
    node_kind_true_draft std _ (Or.inr (by rw [nv, lv]; omega))
  obtain ⟨left, right, hch⟩ := writer_children_exists12 w p _ _ nk hw
  have hch0 := hch
  rw [append_children_expr12 platform w p (I3.digestShiftWord m) (by omega)] at hch
  obtain ⟨cur, hcur, hch⟩ := I1.bind_returns _ _ _ hch
  obtain ⟨sib, hsib, hch⟩ := I1.bind_returns _ _ _ hch
  obtain ⟨bit, hbit, hch⟩ := I1.bind_returns _ _ _ hch
  obtain ⟨hl, hr, ht, _⟩ := writer_node_read platform w p _ _ left right nk hch0 hw
  have hb' : pt.blocks.val[34 + m]! = pt.blocks.val[(appendNode12 (I3.digestShiftWord m)).val]! := by
    rw [nv, lv]
  refine ⟨cur, sib, bit, left, right, hcur, hsib, hbit, hch, ?_, ?_, ?_⟩
  · intro k hk
    rw [block_bank_word9 platform c w p pt hs hpt k ((34 + m) * 16 + 12) (by omega) (by omega)]
    have e1 : ((34 + m) * 16 + 12) / 16 = 34 + m := by omega
    have e2 : (((34 + m) * 16 + 12) % 16) * 16 + k = 192 + k := by omega
    rw [e1, e2, hb']
    exact hl k hk
  · intro k hk
    rw [block_bank_word9 platform c w p pt hs hpt (8 + k) ((34 + m) * 16) (by omega) (by omega)]
    have e1 : ((34 + m) * 16) / 16 = 34 + m := by omega
    have e2 : (((34 + m) * 16) % 16) * 16 + (8 + k) = 8 + k := by omega
    rw [e1, e2, hb']
    exact hr k hk
  · obtain ⟨t, htt, hbt⟩ := ht
    refine ⟨t, htt, ?_⟩
    rw [block_bank_word9 platform c w p pt hs hpt 15 ((34 + m) * 16) (by omega) (by omega)]
    have e1 : ((34 + m) * 16) / 16 = 34 + m := by omega
    have e2 : (((34 + m) * 16) % 16) * 16 + 15 = 15 := by omega
    rw [e1, e2, hb']
    exact hbt

/-- When the append bit at level `m` is set, the sibling is the frontier word and the ordered pair puts it on the left. -/
theorem append_left_frontier28 (platform : I1.PlatformWord64) (p : RP) (m : Nat) (hm : m < 20) cur sib bit left right
    (hsib : app_sib_r p (I3.digestShiftWord m) = ok sib) (hbit : app_bit_r p (I3.digestShiftWord m) = ok bit)
    (hord : ordered_r cur sib bit = ok (left, right))
    (hset : ¬ (U64.wrapping_shr p.next_pair_index (I3.digestShiftWord m) &&& 1#u64 = 0#u64)) :
    left = p.frontier[m]! := by
  have lv : (I3.digestShiftWord m).val = m := I3.digest_shift_word m (by omega)
  have hb : app_bit_r p (I3.digestShiftWord m) = ok true := by
    unfold app_bit_r
    simp only [lift, bind_ok]
    congr 1
    exact bne_iff_ne.mpr hset
  have bt : bit = true := Result.ok_injective (hbit.symm.trans hb)
  subst bt
  unfold app_sib_r at hsib
  rw [hb] at hsib
  simp only [bind_ok, ite_true, lift] at hsib
  have cv := append_cast_val12 platform (I3.digestShiftWord m) (by omega)
  have e := index_read _ _ _ hsib
  unfold ordered_r at hord
  simp only [ite_true] at hord
  have pair := Result.ok_injective hord
  have el : left = sib := (congrArg Prod.fst pair).symm
  rw [el, e, cv, lv]

#print axioms append_node_read28
#print axioms append_left_frontier28
end I2
