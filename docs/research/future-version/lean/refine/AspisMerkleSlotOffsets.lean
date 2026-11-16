import AspisParserHeader

/-! Four finite slot offsets, reusing the merged parser layout proof. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe.verifier.candidate.one_tx
open AspisRefine.Parser

private theorem slot_body_0 (slot : Usize) (active : 0#usize < slot) :
    format.slot_offset_loop.body slot 28359#usize 0#usize =
      .ok (.cont (37831#usize, 1#usize)) := by
  unfold format.slot_offset_loop.body
  rw [if_pos active]
  rw [show Array.index_usize format.SLOT_NODES 0#usize = .ok 296#usize by unfold format.SLOT_NODES Array.index_usize; rfl]
  simp only [bind_ok, lift]
  rw [usize_wrapping_mul_eq 32#usize 296#usize 9472#usize (by decide),
    usize_wrapping_add_eq 28359#usize 9472#usize 37831#usize (by decide),
    usize_wrapping_add_eq 0#usize 1#usize 1#usize (by decide)]

private theorem slot_body_1 (slot : Usize) (active : 1#usize < slot) :
    format.slot_offset_loop.body slot 37831#usize 1#usize =
      .ok (.cont (47303#usize, 2#usize)) := by
  unfold format.slot_offset_loop.body
  rw [if_pos active]
  rw [show Array.index_usize format.SLOT_NODES 1#usize = .ok 296#usize by unfold format.SLOT_NODES Array.index_usize; rfl]
  simp only [bind_ok, lift]
  rw [usize_wrapping_mul_eq 32#usize 296#usize 9472#usize (by decide),
    usize_wrapping_add_eq 37831#usize 9472#usize 47303#usize (by decide),
    usize_wrapping_add_eq 1#usize 1#usize 2#usize (by decide)]

private theorem slot_body_2 (slot : Usize) (active : 2#usize < slot) :
    format.slot_offset_loop.body slot 47303#usize 2#usize =
      .ok (.cont (55431#usize, 3#usize)) := by
  unfold format.slot_offset_loop.body
  rw [if_pos active]
  rw [show Array.index_usize format.SLOT_NODES 2#usize = .ok 254#usize by unfold format.SLOT_NODES Array.index_usize; rfl]
  simp only [bind_ok, lift]
  rw [usize_wrapping_mul_eq 32#usize 254#usize 8128#usize (by decide),
    usize_wrapping_add_eq 47303#usize 8128#usize 55431#usize (by decide),
    usize_wrapping_add_eq 2#usize 1#usize 3#usize (by decide)]


private theorem slot_body_done (slot cursor : Usize) :
    format.slot_offset_loop.body slot cursor slot = .ok (.done cursor) := by
  unfold format.slot_offset_loop.body
  rw [if_neg (by simp only [UScalar.lt_equiv]; omega)]

theorem source_slot_offsets :
    format.slot_offset 0#usize = .ok 28359#usize ∧
    format.slot_offset 1#usize = .ok 37831#usize ∧
    format.slot_offset 2#usize = .ok 47303#usize ∧
    format.slot_offset 3#usize = .ok 55431#usize := by
  refine ⟨?_,?_,?_,packed_slot_offset⟩
  · unfold format.slot_offset
    rw [format.OFF_NODES,packed_off_nodes]
    simp only [bind_ok]
    unfold format.slot_offset_loop
    rw [loop.eq_1]
    simp only [slot_body_done,bind_ok]
  · unfold format.slot_offset
    rw [format.OFF_NODES,packed_off_nodes]
    simp only [bind_ok]
    unfold format.slot_offset_loop
    rw [loop.eq_1]
    simp only [slot_body_0 1#usize (by decide),bind_ok]
    rw [loop.eq_1]
    simp only [slot_body_done,bind_ok]
  · unfold format.slot_offset
    rw [format.OFF_NODES,packed_off_nodes]
    simp only [bind_ok]
    unfold format.slot_offset_loop
    rw [loop.eq_1]
    simp only [slot_body_0 2#usize (by decide),bind_ok]
    rw [loop.eq_1]
    simp only [slot_body_1 2#usize (by decide),bind_ok]
    rw [loop.eq_1]
    simp only [slot_body_done,bind_ok]

#print axioms source_slot_offsets
end AspisRefine.Merkle
