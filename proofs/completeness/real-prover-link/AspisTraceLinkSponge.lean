import AspisTraceLinkNode

/-! Direct emitted sponge initial state and absorption writers. -/
set_option autoImplicit false

namespace AspisRefine.TraceLink
open Aeneas Aeneas.Std Result

theorem sponge_init_spec (domain len : U32) :
    ∃ s, ProverAspis.aspis_r0_block_writer_copies.sponge_init domain len = ok s ∧
      ∀ k, s.val[k]! = if k = 8 then domain else if k = 9 then len else 0#u32 := by
  have h8 : (8#usize : Usize).val < (16#usize).val := by simp
  have h9 : (9#usize : Usize).val < (16#usize).val := by simp
  refine ⟨((Array.repeat 16#usize 0#u32).set 8#usize domain).set 9#usize len, ?_, fun k => ?_⟩
  · rw [ProverAspis.aspis_r0_block_writer_copies.sponge_init, update_ok _ _ _ h8]
    simp only [bind_ok]
    rw [update_ok _ _ _ h9]
  · rw [set_get_any _ _ _ h9 k, set_get_any _ _ _ h8 k, rep16, show (8#usize : Usize).val = 8 by simp,
      show (9#usize : Usize).val = 9 by simp]
    split_ifs <;> first | rfl | omega

theorem sponge_absorb_loop_spec (chunk : Array U32 8#usize) (len : Usize) :
    ∀ (n : Nat) (lane : Usize) (ab : Array U32 16#usize), lane.val + n = 8 →
      ∃ a', ProverAspis.aspis_r0_block_writer_copies.sponge_absorb_loop chunk len ab lane = ok a' ∧
        ∀ k, a'.val[k]! = if lane.val ≤ k ∧ k < 8 ∧ k < len.val then chunk.val[k]! else ab.val[k]!
  | 0, lane, ab, h => by
      refine ⟨ab, ?_, fun k => by rw [if_neg (by omega)]⟩
      rw [ProverAspis.aspis_r0_block_writer_copies.sponge_absorb_loop, loop]
      simp only [ProverAspis.aspis_r0_block_writer_copies.sponge_absorb_loop.body]
      rw [if_neg (by rw [UScalar.lt_equiv]; scalar_tac)]
      simp only [bind_ok]
  | n + 1, lane, ab, h => by
      have hlt : lane < 8#usize := by rw [UScalar.lt_equiv]; scalar_tac
      have hb : lane.val < (8#usize).val := by simp; omega
      have hb16 : lane.val < (16#usize).val := by simp; omega
      have hl1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 := uadd _ _ (by scalar_tac)
      by_cases hl : lane < len
      · have hl' : lane.val < len.val := by rw [UScalar.lt_equiv] at hl; exact hl
        obtain ⟨a', ha', hs⟩ := sponge_absorb_loop_spec chunk len n (Usize.wrapping_add lane 1#usize)
          (ab.set lane (chunk.val[lane.val]!)) (by rw [hl1]; omega)
        refine ⟨a', ?_, fun k => ?_⟩
        · rw [ProverAspis.aspis_r0_block_writer_copies.sponge_absorb_loop, loop]
          simp only [ProverAspis.aspis_r0_block_writer_copies.sponge_absorb_loop.body, if_pos hlt]
          rw [ if_pos hl, index_ok chunk lane hb]
          simp only [bind_ok]
          rw [update_ok ab lane _ hb16]
          simp only [bind_ok, lift]
          simpa only [ProverAspis.aspis_r0_block_writer_copies.sponge_absorb_loop, ProverAspis.aspis_r0_block_writer_copies.sponge_absorb_loop.body, lift, bind_ok] using ha'
        · rw [hs k, hl1, set_get_any ab lane _ hb16 k]
          split_ifs <;> first | rfl | omega | (subst_vars; rfl)
      · have hl' : ¬ lane.val < len.val := by rw [UScalar.lt_equiv] at hl; exact hl
        obtain ⟨a', ha', hs⟩ := sponge_absorb_loop_spec chunk len n (Usize.wrapping_add lane 1#usize)
          ab (by rw [hl1]; omega)
        refine ⟨a', ?_, fun k => ?_⟩
        · rw [ProverAspis.aspis_r0_block_writer_copies.sponge_absorb_loop, loop]
          simp only [ProverAspis.aspis_r0_block_writer_copies.sponge_absorb_loop.body, if_pos hlt]
          rw [ if_neg hl]
          simp only [bind_ok, lift]
          simpa only [ProverAspis.aspis_r0_block_writer_copies.sponge_absorb_loop, ProverAspis.aspis_r0_block_writer_copies.sponge_absorb_loop.body, lift, bind_ok] using ha'
        · rw [hs k, hl1]
          split_ifs <;> first | rfl | omega

theorem sponge_absorb_spec (chunk : Array U32 8#usize) (len : Usize) :
    ∃ ab, ProverAspis.aspis_r0_block_writer_copies.sponge_absorb chunk len = ok ab ∧
      ∀ k, ab.val[k]! = if k < 8 ∧ k < len.val then chunk.val[k]! else 0#u32 := by
  obtain ⟨a, ha, hs⟩ := sponge_absorb_loop_spec chunk len 8 0#usize (Array.repeat 16#usize 0#u32) (by simp)
  refine ⟨a, by rw [ProverAspis.aspis_r0_block_writer_copies.sponge_absorb]; exact ha, fun k => ?_⟩
  rw [hs k, rep16]
  simp only [show (0#usize : Usize).val = 0 by simp, Nat.zero_le, true_and]


#print axioms sponge_init_spec
#print axioms sponge_absorb_loop_spec
#print axioms sponge_absorb_spec
end AspisRefine.TraceLink
