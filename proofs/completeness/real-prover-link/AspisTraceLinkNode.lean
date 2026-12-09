import AspisTraceLinkOccupancy

/-! Direct emitted node input writers. All arrays remain symbolic. -/
set_option autoImplicit false
namespace AspisRefine.TraceLink
open Aeneas Aeneas.Std Result

/-- The array frame rule at any fixed array size. -/
theorem set_get_any {n : Usize} (v : Array U32 n) (i : Usize) (x : U32)
    (hi : i.val < n.val) (k : Nat) :
    (v.set i x).val[k]! = if k = i.val then x else v.val[k]! := by
  rw [Array.set_val_eq]
  exact getElem!_set_list _ _ _ _ (by rw [v.property]; exact hi)

theorem u32_add_small (a b : U32) (h : a.val + b.val < 2 ^ 32) : (U32.wrapping_add a b).val = a.val + b.val := by
  rw [U32.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; simpa using h)

theorem u32_sub_small (a b : U32) (h : b.val ≤ a.val) : (U32.wrapping_sub a b).val = a.val - b.val := by
  rw [U32.wrapping_sub_val_eq, UScalar.size_def]
  simp only [show UScalarTy.U32.numBits = 32 from rfl]
  have ha := a.hBounds
  rw [show a.val + (2 ^ 32 - b.val) = (a.val - b.val) + 2 ^ 32 by
    simp only [show UScalarTy.U32.numBits = 32 from rfl] at ha; omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by simp only [show UScalarTy.U32.numBits = 32 from rfl] at ha; omega)

theorem pval : (ProverAspis.aspis_r0_block_writer_copies.P : U32).val = 2147483647 := by rw [ProverAspis.aspis_r0_block_writer_copies.P]; simp
theorem tval : (ProverAspis.aspis_r0_block_writer_copies.TWEAK : U32).val = 1095962629 := by rw [ProverAspis.aspis_r0_block_writer_copies.TWEAK]; simp

theorem m31_add_spec (a b : U32) (ha : a.val < 2147483647) (hb : b.val < 2147483647) :
    ∃ z, ProverAspis.aspis_r0_block_writer_copies.m31_add a b = ok z ∧
      z.val = (if 2147483647 ≤ a.val + b.val then a.val + b.val - 2147483647 else a.val + b.val) := by
  have h1 := u32_add_small a b (by omega)
  rw [ProverAspis.aspis_r0_block_writer_copies.m31_add]
  simp only [lift, bind_ok]
  by_cases hs : U32.wrapping_add a b >= ProverAspis.aspis_r0_block_writer_copies.P
  · rw [if_pos hs]
    have hs' : 2147483647 ≤ a.val + b.val := by rw [ge_iff_le, UScalar.le_equiv, pval, h1] at hs; exact hs
    exact ⟨_, rfl, by rw [u32_sub_small _ _ (by rw [pval, h1]; exact hs'), h1, pval, if_pos hs']⟩
  · rw [if_neg hs]
    have hs' : ¬ 2147483647 ≤ a.val + b.val := by rw [ge_iff_le, UScalar.le_equiv, pval, h1] at hs; exact hs
    exact ⟨_, rfl, by rw [h1, if_neg hs']⟩

theorem node_pre_loop_spec (right : Array U32 8#usize) :
    ∀ (n : Nat) (lane : Usize) (pre : Array U32 16#usize), lane.val + n = 8 →
      ∃ p', ProverAspis.aspis_r0_block_writer_copies.node_pre_loop right pre lane = ok p' ∧
        ∀ k, p'.val[k]! = if 8 + lane.val ≤ k ∧ k < 16 then right.val[k - 8]! else pre.val[k]!
  | 0, lane, pre, h => by
      refine ⟨pre, ?_, fun k => by rw [if_neg (by omega)]⟩
      rw [ProverAspis.aspis_r0_block_writer_copies.node_pre_loop, loop]
      simp only [ProverAspis.aspis_r0_block_writer_copies.node_pre_loop.body]
      rw [if_neg (by rw [UScalar.lt_equiv]; scalar_tac)]
      simp only [bind_ok]
  | n + 1, lane, pre, h => by
      have hlt : lane < 8#usize := by rw [UScalar.lt_equiv]; scalar_tac
      have hb : lane.val < (8#usize).val := by simp; omega
      have h8 : (Usize.wrapping_add 8#usize lane).val = 8 + lane.val := by rw [uadd _ _ (by scalar_tac)]; simp
      have hb8 : (Usize.wrapping_add 8#usize lane).val < (16#usize).val := by rw [h8]; simp; omega
      have hl1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 := uadd _ _ (by scalar_tac)
      obtain ⟨p', hp', hs⟩ := node_pre_loop_spec right n (Usize.wrapping_add lane 1#usize)
        (pre.set (Usize.wrapping_add 8#usize lane) (right.val[lane.val]!)) (by rw [hl1]; omega)
      refine ⟨p', ?_, fun k => ?_⟩
      · rw [ProverAspis.aspis_r0_block_writer_copies.node_pre_loop, loop]
        simp only [ProverAspis.aspis_r0_block_writer_copies.node_pre_loop.body, if_pos hlt]
        rw [ index_ok right lane hb]
        simp only [bind_ok, lift]
        rw [update_ok pre _ _ hb8]
        simp only [bind_ok]
        simpa only [ProverAspis.aspis_r0_block_writer_copies.node_pre_loop, ProverAspis.aspis_r0_block_writer_copies.node_pre_loop.body, lift, bind_ok] using hp'
      · have g := set_get_any pre (Usize.wrapping_add 8#usize lane) (right.val[lane.val]!) hb8 k
        rw [h8] at g
        rw [hs k, hl1, g]
        split_ifs <;> first | rfl | omega | (rw [show k - 8 = lane.val by omega])

theorem rep16 (k : Nat) : (((Array.repeat 16#usize 0#u32 : Array U32 16#usize).val[k]! : U32)) = 0#u32 := by
  rw [Array.repeat_val]
  by_cases hk : k < (16#usize : Usize).val
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hk]; rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_neg hk]; rfl

theorem node_pre_spec (right : Array U32 8#usize) (hr : ∀ i, i < 8 → (right.val[i]!).val < 2147483647) :
    ∃ pre, ProverAspis.aspis_r0_block_writer_copies.node_pre right = ok pre ∧
      ∀ k, (pre.val[k]!).val = if k < 8 then 0 else if k = 15 then
        (if 2147483647 ≤ (right.val[7]!).val + 1095962629 then (right.val[7]!).val + 1095962629 - 2147483647
         else (right.val[7]!).val + 1095962629)
        else if k < 16 then (right.val[k - 8]!).val else 0 := by
  obtain ⟨p1, hp1, hs1⟩ := node_pre_loop_spec right 8 0#usize (Array.repeat 16#usize 0#u32) (by simp)
  obtain ⟨z, hz, hzv⟩ := m31_add_spec (right.val[7]!) ProverAspis.aspis_r0_block_writer_copies.TWEAK (hr 7 (by norm_num))
    (by rw [tval]; norm_num)
  rw [tval] at hzv
  have h15 : (15#usize : Usize).val < (16#usize).val := by simp
  refine ⟨p1.set 15#usize z, ?_, fun k => ?_⟩
  · rw [ProverAspis.aspis_r0_block_writer_copies.node_pre, hp1]
    simp only [bind_ok]
    rw [index_ok right 7#usize (by simp)]
    simp only [bind_ok]
    rw [show (7#usize : Usize).val = 7 by simp, hz]
    simp only [bind_ok]
    rw [update_ok p1 _ _ h15]
  · rw [set_get_any p1 15#usize z h15 k, hs1 k, rep16, show (15#usize : Usize).val = 15 by simp]
    simp only [show (0#usize : Usize).val = 0 by simp, Nat.add_zero]
    have z0 : (0#u32 : U32).val = 0 := by simp
    by_cases e15 : k = 15
    · rw [if_pos e15, if_neg (by omega), if_pos e15, hzv]
    rw [if_neg e15]
    by_cases a : k < 8
    · rw [if_neg (show ¬ (8 ≤ k ∧ k < 16) by omega), if_pos a, z0]
    rw [if_neg a, if_neg e15]
    by_cases b : k < 16
    · rw [if_pos (show 8 ≤ k ∧ k < 16 by omega), if_pos b]
    · rw [if_neg (show ¬ (8 ≤ k ∧ k < 16) by omega), if_neg b, z0]

theorem node_absorb_loop_spec (left : Array U32 8#usize) :
    ∀ (n : Nat) (lane : Usize) (ab : Array U32 16#usize), lane.val + n = 8 →
      ∃ a', ProverAspis.aspis_r0_block_writer_copies.node_absorb_loop left ab lane = ok a' ∧
        ∀ k, a'.val[k]! = if lane.val ≤ k ∧ k < 8 then left.val[k]! else ab.val[k]!
  | 0, lane, ab, h => by
      refine ⟨ab, ?_, fun k => by rw [if_neg (by omega)]⟩
      rw [ProverAspis.aspis_r0_block_writer_copies.node_absorb_loop, loop]
      simp only [ProverAspis.aspis_r0_block_writer_copies.node_absorb_loop.body]
      rw [if_neg (by rw [UScalar.lt_equiv]; scalar_tac)]
      simp only [bind_ok]
  | n + 1, lane, ab, h => by
      have hlt : lane < 8#usize := by rw [UScalar.lt_equiv]; scalar_tac
      have hb : lane.val < (8#usize).val := by simp; omega
      have hb16 : lane.val < (16#usize).val := by simp; omega
      have hl1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 := uadd _ _ (by scalar_tac)
      obtain ⟨a', ha', hs⟩ := node_absorb_loop_spec left n (Usize.wrapping_add lane 1#usize)
        (ab.set lane (left.val[lane.val]!)) (by rw [hl1]; omega)
      refine ⟨a', ?_, fun k => ?_⟩
      · rw [ProverAspis.aspis_r0_block_writer_copies.node_absorb_loop, loop]
        simp only [ProverAspis.aspis_r0_block_writer_copies.node_absorb_loop.body, if_pos hlt]
        rw [ index_ok left lane hb]
        simp only [bind_ok]
        rw [update_ok ab _ _ hb16]
        simp only [bind_ok, lift]
        simpa only [ProverAspis.aspis_r0_block_writer_copies.node_absorb_loop, ProverAspis.aspis_r0_block_writer_copies.node_absorb_loop.body, lift, bind_ok] using ha'
      · rw [hs k, hl1, set_get_any ab lane _ hb16 k]
        split_ifs <;> first | rfl | omega | (subst_vars; rfl)

theorem node_absorb_spec (left : Array U32 8#usize) :
    ∃ ab, ProverAspis.aspis_r0_block_writer_copies.node_absorb left = ok ab ∧
      ∀ k, ab.val[k]! = if k < 8 then left.val[k]! else 0#u32 := by
  obtain ⟨a, ha, hs⟩ := node_absorb_loop_spec left 8 0#usize (Array.repeat 16#usize 0#u32) (by simp)
  refine ⟨a, by rw [ProverAspis.aspis_r0_block_writer_copies.node_absorb]; exact ha, fun k => ?_⟩
  rw [hs k, rep16]
  simp only [show (0#usize : Usize).val = 0 by simp, Nat.zero_le, true_and]


#print axioms set_get_any
#print axioms u32_add_small
#print axioms u32_sub_small
#print axioms pval
#print axioms tval
#print axioms m31_add_spec
#print axioms node_pre_loop_spec
#print axioms rep16
#print axioms node_pre_spec
#print axioms node_absorb_loop_spec
#print axioms node_absorb_spec
end AspisRefine.TraceLink
