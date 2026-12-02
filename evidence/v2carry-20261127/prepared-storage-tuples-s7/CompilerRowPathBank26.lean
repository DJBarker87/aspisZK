import CompilerRowPathBits26
import AcceptedPathStorage
import PathChildren
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

theorem path_order26 w p cur left right (h : path_arrays w p = ok (cur, left, right)) (l : Usize) (hl : l.val < 24) :
    ∃ sib bit, Array.index_usize w.sibs l = ok sib ∧ bit_b w l = ok bit ∧
      ordered_r cur[l.val]! sib bit = ok (left[l.val]!, right[l.val]!) := by
  unfold path_arrays at h
  obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨lr, hlr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨left', hle, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨right', hri, h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  obtain ⟨sib, bit, hs, hb, hord⟩ := path_pair_read cur w lr hlr l hl
  have pair : lr[l.val]! = (left[l.val]!, right[l.val]!) := by
    rw [path_left_read lr left hle l.val hl, path_right_read lr right hri l.val hl]
  rw [pair] at hord
  exact ⟨sib, bit, hs, hb, hord⟩

theorem path_bank_word26 (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) col row (hc : col < 16) (hr1 : 912 ≤ row) (hr2 : row < 1008) :
    bankWord9 c col row = pt.path[(row - 912) * 16 + col]! := by
  have cv := usizen9_val col (by omega)
  have rv := usizen9_val row (by omega)
  have kv := usizen9_val (col * 1024 + row) (by omega)
  obtain ⟨pt', hp, read⟩ := native_registry_path_read platform w p _ _ _ hs
    (usizen9 col) (usizen9 row) (usizen9 (col * 1024 + row))
    (by rw [cv]; exact hc) (by rw [rv]; exact hr1) (by rw [rv]; exact hr2) (by rw [kv, cv, rv])
  have eq : pt' = pt := Result.ok_injective (hp.symm.trans hpt)
  simpa only [bankWord9, cv, rv, eq] using read

/-- Path rows of the compiled trace: bank row `912 + pathRow l` carries the level's bit in lane 0 and the
current digest in lanes 1..8; the next row carries the ordered pair (left in lanes 0..7, right in 8..15). -/
def PathBank26 (c : I1.Compilation) : Prop :=
  ∀ l, l < 24 →
    (bankWord9 c 0 (912 + pathRow l)).val ≤ 1 ∧
    (bankWord9 c 0 (912 + pathRow l) = 0#u32 →
      ∀ k, k < 8 → bankWord9 c k (912 + pathRow l + 1) = bankWord9 c (1 + k) (912 + pathRow l)) ∧
    (bankWord9 c 0 (912 + pathRow l) = 1#u32 →
      ∀ k, k < 8 → bankWord9 c (8 + k) (912 + pathRow l + 1) = bankWord9 c (1 + k) (912 + pathRow l))

theorem path_bank_of_facts26 (platform : I1.PlatformWord64) (c : I1.Compilation) w p
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hbits : ∀ j, j < 24 → (w.bits[j]!).val ≤ 1) : PathBank26 c := by
  have hs' := hs
  obtain ⟨sb0,mb0,base,hraw,hbase,hws,hwm⟩ := hs'
  obtain ⟨pt, _, _, _, _, hpt, _⟩ := hraw
  obtain ⟨_, _, cur, left, right, hpa, hwr⟩ := parts_read platform w p pt hpt
  have reads := path_block_read platform w.bits cur left right pt.path hwr
  intro l hl
  have hrow : pathRow l + 1 < 96 := by unfold pathRow; omega
  have b0 := path_bank_word26 platform c w p pt hs hpt 0 (912 + pathRow l) (by omega) (by omega) (by omega)
  have rd := reads l hl
  have hbase : pathBase l = pathRow l * 16 := rfl
  have e0 : bankWord9 c 0 (912 + pathRow l) = w.bits[l]! := by
    rw [b0]
    have := rd.1
    rw [hbase] at this
    have e : (912 + pathRow l - 912) * 16 + 0 = pathRow l * 16 := by omega
    rw [e]
    exact this
  obtain ⟨sib, bit, hsib, hbit, hord⟩ := path_order26 w p cur left right hpa (usizen9 l)
    (by rw [usizen9_val l (by omega)]; exact hl)
  rw [usizen9_val l (by omega)] at hord
  have eb : bit = (w.bits[l]! != 0#u32) := by
    unfold bit_b at hbit
    obtain ⟨x, hx, hbit⟩ := I1.bind_returns _ _ _ hbit
    have := index_read w.bits (usizen9 l) x hx
    rw [usizen9_val l (by omega)] at this
    rw [← Result.ok_injective hbit, this]
  have cell : ∀ col row, col < 16 → row < 96 → bankWord9 c col (912 + row) = pt.path[row * 16 + col]! := by
    intro col row hc hr
    rw [path_bank_word26 platform c w p pt hs hpt col (912 + row) hc (by omega) (by omega)]
    have e : (912 + row - 912) * 16 + col = row * 16 + col := by omega
    rw [e]
  refine ⟨(congrArg UScalar.val e0).le.trans (hbits l hl), ?_, ?_⟩
  · intro h0 k hk
    have hb0 : w.bits[l]! = 0#u32 := by rw [← e0]; exact h0
    have hbit_false : bit = false := by rw [eb, hb0]; rfl
    subst hbit_false
    unfold ordered_r at hord
    simp only [Bool.false_eq_true, ↓reduceIte] at hord
    have hpair := Result.ok_injective hord
    have hleft : left[l]! = cur[l]! := (Prod.mk.inj hpair).1.symm
    rw [show 912 + pathRow l + 1 = 912 + (pathRow l + 1) by omega]
    rw [cell k (pathRow l + 1) (by omega) (by omega), cell (1 + k) (pathRow l) (by omega) (by omega)]
    have r1 := (rd.2 k hk).2.1
    have r2 := (rd.2 k hk).1
    rw [hbase] at r1 r2
    rw [show (pathRow l + 1) * 16 + k = pathRow l * 16 + 16 + k by ring,
      show pathRow l * 16 + (1 + k) = pathRow l * 16 + 1 + k by ring, r1, r2, hleft]
  · intro h1 k hk
    have hb1 : w.bits[l]! = 1#u32 := by rw [← e0]; exact h1
    have hbit_true : bit = true := by rw [eb, hb1]; rfl
    subst hbit_true
    unfold ordered_r at hord
    simp only [↓reduceIte] at hord
    have hpair := Result.ok_injective hord
    have hright : right[l]! = cur[l]! := (Prod.mk.inj hpair).2.symm
    rw [show 912 + pathRow l + 1 = 912 + (pathRow l + 1) by omega]
    rw [cell (8 + k) (pathRow l + 1) (by omega) (by omega), cell (1 + k) (pathRow l) (by omega) (by omega)]
    have r1 := (rd.2 k hk).2.2
    have r2 := (rd.2 k hk).1
    rw [hbase] at r1 r2
    rw [show (pathRow l + 1) * 16 + (8 + k) = pathRow l * 16 + 24 + k by ring,
      show pathRow l * 16 + (1 + k) = pathRow l * 16 + 1 + k by ring, r1, r2, hright]

theorem path_bank_transfer26 (platform : I1.PlatformWord64) p w ctx s c
    (h : aspis_statement.pool_v1.pair_forest_trace.compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    PathBank26 c := by
  obtain ⟨w', p', hs, _, hb⟩ := transfer_pathfacts26 platform p w ctx s c h
  exact path_bank_of_facts26 platform c w' p' hs hb

theorem path_bank_withdrawal26 (platform : I1.PlatformWord64) p w ctx s c
    (h : aspis_statement.pool_v1.pair_forest_trace.compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    PathBank26 c := by
  obtain ⟨w', p', hs, _, hb⟩ := withdrawal_pathfacts26 platform p w ctx s c h
  exact path_bank_of_facts26 platform c w' p' hs hb

#print axioms path_bank_transfer26
#print axioms path_bank_withdrawal26
end I2
