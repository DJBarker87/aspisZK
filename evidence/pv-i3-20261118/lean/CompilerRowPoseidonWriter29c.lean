import CompilerRowPoseidonWriter29b
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem zero16_lane29 (j : Nat) (hj : j < 16) : (Array.repeat 16#usize (0#u32))[j]! = 0#u32 := by
  rw [Array.getElem!_Nat_eq, Array.repeat_val]
  have h16 : (16#usize).val = 16 := rfl
  rw [h16]
  have hj' : j < (List.replicate 16 (0#u32)).length := by simpa using hj
  rw [getElem!_pos (List.replicate 16 (0#u32)) j hj']
  simp only [List.getElem_replicate]

theorem bw_add_eq29 (a : U32) :
    aspis_r0_block_writer_copies.m31_add a aspis_r0_block_writer_copies.TWEAK =
      aspis_core.field.M31.add a 1095962629#u32 := by
  simp only [aspis_r0_block_writer_copies.m31_add, aspis_r0_block_writer_copies.TWEAK,
    aspis_r0_block_writer_copies.P, aspis_core.field.M31.add, aspis_core.field.P, lift, bind_ok]


theorem node_pre_val29 (platform : I1.PlatformWord64) (R : Array U32 8#usize) (pre : Array U32 16#usize)
    (h7 : (R[7]!).val < pM25)
    (h : aspis_r0_block_writer_copies.node_pre R = ok pre) :
    (∀ k, k < 8 → (pre[k]!).val = 0) ∧ (∀ k, k < 7 → pre[8 + k]! = R[k]!) ∧
      (pre[15]!).val = ((R[7]!).val + tweak29) % pM25 := by
  unfold aspis_r0_block_writer_copies.node_pre at h
  obtain ⟨pre1, hp1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i7, hi7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i1, hi1, h⟩ := I1.bind_returns _ _ _ h
  have lp := node_pre_loop_val29 platform R _ pre1 hp1
  have r7 : i7 = R[7]! := index_read _ _ _ hi7
  rw [bw_add_eq29] at hi1
  have vadd := stmt_add_val29 i7 1095962629#u32 i1 (by rw [r7]; exact h7) (by decide) hi1
  have uu := upd_val25 _ _ _ _ h
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [uu, if_neg (by change k ≠ 15; omega), lp.2 k hk, zero16_lane29 k (by omega)]
    rfl
  · intro k hk
    rw [uu, if_neg (by change 8 + k ≠ 15; omega)]
    exact lp.1 k (by omega)
  · rw [uu, if_pos (show (15:Nat) = (15#usize).val from rfl), vadd.1, r7]
    rfl

theorem node_absorb_val29 (platform : I1.PlatformWord64) (L : Array U32 8#usize) (ab : Array U32 16#usize)
    (h : aspis_r0_block_writer_copies.node_absorb L = ok ab) :
    (∀ k, k < 8 → ab[k]! = L[k]!) ∧ ∀ k, 8 ≤ k → k < 16 → (ab[k]!).val = 0 := by
  unfold aspis_r0_block_writer_copies.node_absorb at h
  have lp := node_absorb_loop_val29 platform L _ ab h
  refine ⟨lp.1, ?_⟩
  intro k hk1 hk2
  rw [lp.2 k hk1, zero16_lane29 k hk2]
  rfl

theorem digest8_val29 (s : Array U32 16#usize) (d : Array U32 8#usize)
    (h : aspis_statement.pool_v1.pair_forest_copy_builder.digest8 s = ok d) :
    ∀ j, j < 8 → d[j]! = s[j]! := by
  unfold aspis_statement.pool_v1.pair_forest_copy_builder.digest8 at h
  have key := from_fn_indexed 8#usize
    aspis_statement.pool_v1.pair_forest_copy_builder.digest8.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (fun j x => x = s[j]!) (fun c => c = s) s d rfl ?_ h
  · intro j hj; exact key j (by have : (8#usize).val = 8 := rfl; omega)
  · intro c i x c' hc hi hcall
    subst hc
    simp only [aspis_statement.pool_v1.pair_forest_copy_builder.digest8.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
      aspis_statement.pool_v1.pair_forest_copy_builder.digest8.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut] at hcall
    obtain ⟨x0, hx0, hcall⟩ := I1.bind_returns _ _ _ hcall
    have he := Result.ok_injective hcall
    cases he
    exact ⟨index_read _ _ _ hx0, rfl⟩

#print axioms node_pre_val29
#print axioms node_absorb_val29
#print axioms digest8_val29
end I2
