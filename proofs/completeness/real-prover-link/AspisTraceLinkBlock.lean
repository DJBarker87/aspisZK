import AspisTraceLinkOccupancy

/-! The pinned emitted block writer, with all eleven round vectors symbolic.
No Poseidon refinement is assumed or claimed by this storage theorem. -/
set_option autoImplicit false

namespace AspisRefine.TraceLink
open Aeneas Aeneas.Std Result ProverAspis.aspis_r0_block_writer_copies

theorem index_ok_gen {α : Type} [Inhabited α] {n : Usize}
    (v : Array α n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize v i = ok (v.val[i.val]!) := by
  unfold Array.index_usize
  have hl : i.val < v.val.length := by rw [v.property]; exact h
  rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl,
    List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  rfl

theorem ends_loop (pre absorb : Array U32 16#usize) :
    ∀ (n : Nat) (lane : Usize) (block : Array U32 256#usize), lane.val + n = 16 →
      ∃ b', write_block_ends_loop pre absorb block lane = ok b' ∧
        ∀ k, b'.val[k]! = if lane.val ≤ k ∧ k < 16 then pre.val[k]!
          else if 192 + lane.val ≤ k ∧ k < 208 then absorb.val[k - 192]! else block.val[k]!
  | 0, lane, block, h => by
      refine ⟨block, ?_, fun k => by rw [if_neg (by omega), if_neg (by omega)]⟩
      rw [write_block_ends_loop, loop]
      simp only [write_block_ends_loop.body]
      rw [if_neg (by rw [UScalar.lt_equiv]; scalar_tac)]
      simp only [bind_ok]
  | n + 1, lane, block, h => by
      have hlt : lane < 16#usize := by rw [UScalar.lt_equiv]; scalar_tac
      have hb : lane.val < (16#usize).val := by simp; omega
      have h192 : (Usize.wrapping_add 192#usize lane).val = 192 + lane.val := by
        rw [uadd _ _ (by scalar_tac)]; simp
      have hl1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 := uadd _ _ (by scalar_tac)
      have hb1 : lane.val < (256#usize).val := by simp; omega
      have hb2 : (Usize.wrapping_add 192#usize lane).val < (256#usize).val := by rw [h192]; simp; omega
      let b1 := block.set lane (pre.val[lane.val]!)
      obtain ⟨b', hb', hs⟩ := ends_loop pre absorb n (Usize.wrapping_add lane 1#usize)
        (b1.set (Usize.wrapping_add 192#usize lane) (absorb.val[lane.val]!)) (by rw [hl1]; omega)
      refine ⟨b', ?_, fun k => ?_⟩
      · rw [write_block_ends_loop, loop]
        simp only [write_block_ends_loop.body, if_pos hlt]
        rw [ index_ok pre lane hb]
        simp only [bind_ok]
        rw [update_ok block lane _ hb1]
        simp only [bind_ok]
        rw [index_ok absorb lane hb]
        simp only [bind_ok, lift]
        rw [update_ok b1 _ _ hb2]
        simp only [bind_ok]
        simpa only [write_block_ends_loop, write_block_ends_loop.body, lift, bind_ok] using hb'
      · have g2 := set_get b1 (Usize.wrapping_add 192#usize lane) (absorb.val[lane.val]!) hb2 k
        have g1 := set_get block lane (pre.val[lane.val]!) hb1 k
        rw [h192] at g2
        rw [hs k, hl1, g2]
        show _ = _
        rw [show b1.val[k]! = (block.set lane (pre.val[lane.val]!)).val[k]! from rfl, g1]
        by_cases e1 : k = lane.val
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos e1,
            if_pos (show lane.val ≤ k ∧ k < 16 by omega), e1]
        by_cases e2 : k = 192 + lane.val
        · rw [if_neg (by omega), if_neg (by omega), if_pos e2, if_neg (show ¬ (lane.val ≤ k ∧ k < 16) by omega),
            if_pos (show 192 + lane.val ≤ k ∧ k < 208 by omega), show k - 192 = lane.val by omega]
        rw [if_neg e2, if_neg e1]
        by_cases a : lane.val + 1 ≤ k ∧ k < 16
        · rw [if_pos a, if_pos (show lane.val ≤ k ∧ k < 16 by omega)]
        rw [if_neg a, if_neg (show ¬ (lane.val ≤ k ∧ k < 16) by omega)]
        by_cases b : 192 + (lane.val + 1) ≤ k ∧ k < 208
        · rw [if_pos b, if_pos (show 192 + lane.val ≤ k ∧ k < 208 by omega)]
        rw [if_neg b, if_neg (show ¬ (192 + lane.val ≤ k ∧ k < 208) by omega)]

theorem rounds_inner (rounds : Array (Array U32 16#usize) 11#usize) (r : Usize) (hr : r.val < 11) :
    ∀ (n : Nat) (lane : Usize) (block : Array U32 256#usize), lane.val + n = 16 →
      ∃ b', write_block_rounds_loop0_loop0 rounds block r lane = ok b' ∧
        ∀ k, b'.val[k]! = if (r.val + 1) * 16 + lane.val ≤ k ∧ k < (r.val + 1) * 16 + 16
          then (rounds.val[r.val]!).val[k % 16]! else block.val[k]!
  | 0, lane, block, h => by
      refine ⟨block, ?_, fun k => by rw [if_neg (by omega)]⟩
      rw [write_block_rounds_loop0_loop0, loop]
      simp only [write_block_rounds_loop0_loop0.body]
      rw [if_neg (by rw [UScalar.lt_equiv]; scalar_tac)]
      simp only [bind_ok]
  | n + 1, lane, block, h => by
      have hlt : lane < 16#usize := by rw [UScalar.lt_equiv]; scalar_tac
      have hb : lane.val < (16#usize).val := by simp; omega
      have hrb : r.val < (11#usize).val := by simpa using hr
      have hr1 : (Usize.wrapping_add r 1#usize).val = r.val + 1 := uadd _ _ (by scalar_tac)
      have hm : (Usize.wrapping_mul (Usize.wrapping_add r 1#usize) 16#usize).val = (r.val + 1) * 16 := by
        rw [umul _ _ (by rw [hr1]; simp; omega), hr1]; simp
      have hi : (Usize.wrapping_add (Usize.wrapping_mul (Usize.wrapping_add r 1#usize) 16#usize) lane).val =
          (r.val + 1) * 16 + lane.val := by rw [uadd _ _ (by rw [hm]; scalar_tac), hm]
      have hib : (Usize.wrapping_add (Usize.wrapping_mul (Usize.wrapping_add r 1#usize) 16#usize) lane).val <
          (256#usize).val := by rw [hi]; simp; omega
      have hl1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 := uadd _ _ (by scalar_tac)
      obtain ⟨b', hb', hs⟩ := rounds_inner rounds r hr n (Usize.wrapping_add lane 1#usize)
        (block.set _ ((rounds.val[r.val]!).val[lane.val]!)) (by rw [hl1]; omega)
      refine ⟨b', ?_, fun k => ?_⟩
      · rw [write_block_rounds_loop0_loop0, loop]
        simp only [write_block_rounds_loop0_loop0.body, if_pos hlt]
        rw [ index_ok_gen rounds r hrb]
        simp only [bind_ok]
        rw [index_ok (rounds.val[r.val]!) lane hb]
        simp only [bind_ok, lift]
        rw [update_ok block _ _ hib]
        simp only [bind_ok]
        simpa only [write_block_rounds_loop0_loop0, write_block_rounds_loop0_loop0.body, index_ok_gen rounds r hrb, lift, bind_ok] using hb'
      · rw [hs k, hl1, set_get block _ _ hib k, hi]
        by_cases e : k = (r.val + 1) * 16 + lane.val
        · rw [if_neg (by omega), if_pos e, if_pos (show (r.val + 1) * 16 + lane.val ≤ k ∧
            k < (r.val + 1) * 16 + 16 by omega)]
          congr 2; omega
        rw [if_neg e]
        by_cases a : (r.val + 1) * 16 + (lane.val + 1) ≤ k ∧ k < (r.val + 1) * 16 + 16
        · rw [if_pos a, if_pos (show (r.val + 1) * 16 + lane.val ≤ k ∧ k < (r.val + 1) * 16 + 16 by omega)]
        rw [if_neg a, if_neg (show ¬ ((r.val + 1) * 16 + lane.val ≤ k ∧ k < (r.val + 1) * 16 + 16) by omega)]

theorem rounds_outer (rounds : Array (Array U32 16#usize) 11#usize) :
    ∀ (n : Nat) (r : Usize) (block : Array U32 256#usize), r.val + n = 11 →
      ∃ b', write_block_rounds_loop0 rounds block r = ok b' ∧
        ∀ k, b'.val[k]! = if (r.val + 1) * 16 ≤ k ∧ k < 192
          then (rounds.val[k / 16 - 1]!).val[k % 16]! else block.val[k]!
  | 0, r, block, h => by
      refine ⟨block, ?_, fun k => by rw [if_neg (by omega)]⟩
      rw [write_block_rounds_loop0, loop]
      simp only [write_block_rounds_loop0.body]
      rw [if_neg (by rw [UScalar.lt_equiv]; scalar_tac)]
      simp only [bind_ok]
  | n + 1, r, block, h => by
      have hlt : r < 11#usize := by rw [UScalar.lt_equiv]; scalar_tac
      have hr11 : r.val < 11 := by omega
      have hr1 : (Usize.wrapping_add r 1#usize).val = r.val + 1 := uadd _ _ (by scalar_tac)
      obtain ⟨b1, hb1, hs1⟩ := rounds_inner rounds r hr11 16 0#usize block (by simp)
      obtain ⟨b', hb', hs⟩ := rounds_outer rounds n (Usize.wrapping_add r 1#usize) b1 (by rw [hr1]; omega)
      refine ⟨b', ?_, fun k => ?_⟩
      · rw [write_block_rounds_loop0, loop]
        simp only [write_block_rounds_loop0.body, if_pos hlt]
        rw [ hb1]
        simp only [bind_ok, lift]
        simpa only [write_block_rounds_loop0, write_block_rounds_loop0.body, lift, bind_ok] using hb'
      · rw [hs k, hr1, hs1 k]
        simp only [show (0#usize : Usize).val = 0 by simp, Nat.add_zero]
        split_ifs <;> first | rfl | omega | (rw [show k / 16 - 1 = r.val by omega])

/-- The cells of a written block. -/
def BlockVal (pre absorb : Array U32 16#usize) (rounds : Array (Array U32 16#usize) 11#usize) (k : Nat) : U32 :=
  if k < 16 then pre.val[k]! else if k < 192 then (rounds.val[k / 16 - 1]!).val[k % 16]!
  else if k < 208 then absorb.val[k - 192]! else 0#u32

theorem rep256 (k : Nat) : (((Array.repeat 256#usize 0#u32 : Array U32 256#usize).val[k]! : U32)) = 0#u32 := by
  rw [Array.repeat_val]
  by_cases hk : k < (256#usize : Usize).val
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hk]; rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_neg hk]; rfl

theorem block_spec (pre absorb : Array U32 16#usize) (rounds : Array (Array U32 16#usize) 11#usize) :
    ∃ b, write_block pre absorb rounds = ok b ∧ ∀ k, b.val[k]! = BlockVal pre absorb rounds k := by
  obtain ⟨b1, hb1, hs1⟩ := ends_loop pre absorb 16 0#usize (Array.repeat 256#usize 0#u32) (by simp)
  obtain ⟨b2, hb2, hs2⟩ := rounds_outer rounds 11 0#usize b1 (by simp)
  refine ⟨b2, ?_, fun k => ?_⟩
  · rw [write_block, write_block_ends, hb1]
    simp only [bind_ok]
    rw [write_block_rounds]
    exact hb2
  · rw [hs2 k, hs1 k, rep256]
    simp only [show (0#usize : Usize).val = 0 by simp, Nat.zero_le, true_and, Nat.add_zero, Nat.zero_add]
    unfold BlockVal
    by_cases a : k < 16
    · rw [if_neg (by omega), if_pos a, if_pos a]
    by_cases b : k < 192
    · rw [if_pos ⟨by omega, b⟩, if_neg a, if_pos b]
    rw [if_neg (by omega), if_neg a, if_neg a, if_neg b]
    by_cases c : k < 208
    · rw [if_pos ⟨by omega, c⟩, if_pos c]
    · rw [if_neg (by omega), if_neg c]


#print axioms index_ok_gen
#print axioms ends_loop
#print axioms rounds_inner
#print axioms rounds_outer
#print axioms rep256
#print axioms block_spec
end AspisRefine.TraceLink
