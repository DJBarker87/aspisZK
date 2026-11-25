import CompilerRowPoseidonStmtArith29
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem lane_val29 (u v0 v1 v2 v3 : U32) :
    (U64.wrapping_add (UScalar.cast .U64 u) (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
      (UScalar.cast .U64 v0) (UScalar.cast .U64 v1)) (UScalar.cast .U64 v2)) (UScalar.cast .U64 v3))).val =
      u.val + (v0.val + v1.val + v2.val + v3.val) := by
  have := U32.le_max u
  have := U32.le_max v0
  have := U32.le_max v1
  have := U32.le_max v2
  have := U32.le_max v3
  simp only [wadd_val29, cast64_25]
  omega

/-- The statement-side external linear layer on lane values: the writer's `extLin25`. -/
theorem ext_lazy_val29 (state res : Array U32 16#usize)
    (h : aspis_statement.poseidon2.external_linear_lazy state = ok res) :
    ∀ i, i < 16 → (res[i]!).val = extLin25 (st25 state) i := by
  unfold aspis_statement.poseidon2.external_linear_lazy at h
  simp only [lift, bind_ok] at h
  obtain ⟨a0, ha0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a1, ha1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a2, ha2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a3, ha3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨R0, hR0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a4, ha4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a5, ha5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a6, ha6, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a7, ha7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨R1, hR1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a8, ha8, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a9, ha9, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a10, ha10, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a11, ha11, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨R2, hR2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a12, ha12, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a13, ha13, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a14, ha14, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a15, ha15, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨R3, hR3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q00, hq00, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q01, hq01, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q02, hq02, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q03, hq03, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q10, hq10, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q11, hq11, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q12, hq12, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q13, hq13, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q20, hq20, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q21, hq21, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q22, hq22, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q23, hq23, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q30, hq30, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q31, hq31, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q32, hq32, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q33, hq33, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m0, hm0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S1, hS1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m1, hm1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S2, hS2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m2, hm2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S3, hS3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m3, hm3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S4, hS4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m4, hm4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S5, hS5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m5, hm5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S6, hS6, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m6, hm6, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S7, hS7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m7, hm7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S8, hS8, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m8, hm8, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S9, hS9, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m9, hm9, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S10, hS10, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m10, hm10, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S11, hS11, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m11, hm11, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S12, hS12, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m12, hm12, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S13, hS13, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m13, hm13, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S14, hS14, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m14, hm14, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S15, hS15, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m15, hm15, h⟩ := I1.bind_returns _ _ _ h
  have ea0 : a0 = state[0]! := index_read _ _ _ ha0
  have ea1 : a1 = state[1]! := index_read _ _ _ ha1
  have ea2 : a2 = state[2]! := index_read _ _ _ ha2
  have ea3 : a3 = state[3]! := index_read _ _ _ ha3
  have ea4 : a4 = state[4]! := index_read _ _ _ ha4
  have ea5 : a5 = state[5]! := index_read _ _ _ ha5
  have ea6 : a6 = state[6]! := index_read _ _ _ ha6
  have ea7 : a7 = state[7]! := index_read _ _ _ ha7
  have ea8 : a8 = state[8]! := index_read _ _ _ ha8
  have ea9 : a9 = state[9]! := index_read _ _ _ ha9
  have ea10 : a10 = state[10]! := index_read _ _ _ ha10
  have ea11 : a11 = state[11]! := index_read _ _ _ ha11
  have ea12 : a12 = state[12]! := index_read _ _ _ ha12
  have ea13 : a13 = state[13]! := index_read _ _ _ ha13
  have ea14 : a14 = state[14]! := index_read _ _ _ ha14
  have ea15 : a15 = state[15]! := index_read _ _ _ ha15
  obtain ⟨y00, y01, y02, y03, hy0, vy00, vy01, vy02, vy03⟩ := mat4_lazy_val29 _ _ _ _ _ hR0
  obtain ⟨g00, g01, g02, g03⟩ := arr4_get25 R0 y00 y01 y02 y03 hy0
  obtain ⟨y10, y11, y12, y13, hy1, vy10, vy11, vy12, vy13⟩ := mat4_lazy_val29 _ _ _ _ _ hR1
  obtain ⟨g10, g11, g12, g13⟩ := arr4_get25 R1 y10 y11 y12 y13 hy1
  obtain ⟨y20, y21, y22, y23, hy2, vy20, vy21, vy22, vy23⟩ := mat4_lazy_val29 _ _ _ _ _ hR2
  obtain ⟨g20, g21, g22, g23⟩ := arr4_get25 R2 y20 y21 y22 y23 hy2
  obtain ⟨y30, y31, y32, y33, hy3, vy30, vy31, vy32, vy33⟩ := mat4_lazy_val29 _ _ _ _ _ hR3
  obtain ⟨g30, g31, g32, g33⟩ := arr4_get25 R3 y30 y31 y32 y33 hy3
  have eq00 : q00 = y00 := by rw [index_read _ _ _ hq00]; exact g00
  have eq01 : q01 = y10 := by rw [index_read _ _ _ hq01]; exact g10
  have eq02 : q02 = y20 := by rw [index_read _ _ _ hq02]; exact g20
  have eq03 : q03 = y30 := by rw [index_read _ _ _ hq03]; exact g30
  have eq10 : q10 = y01 := by rw [index_read _ _ _ hq10]; exact g01
  have eq11 : q11 = y11 := by rw [index_read _ _ _ hq11]; exact g11
  have eq12 : q12 = y21 := by rw [index_read _ _ _ hq12]; exact g21
  have eq13 : q13 = y31 := by rw [index_read _ _ _ hq13]; exact g31
  have eq20 : q20 = y02 := by rw [index_read _ _ _ hq20]; exact g02
  have eq21 : q21 = y12 := by rw [index_read _ _ _ hq21]; exact g12
  have eq22 : q22 = y22 := by rw [index_read _ _ _ hq22]; exact g22
  have eq23 : q23 = y32 := by rw [index_read _ _ _ hq23]; exact g32
  have eq30 : q30 = y03 := by rw [index_read _ _ _ hq30]; exact g03
  have eq31 : q31 = y13 := by rw [index_read _ _ _ hq31]; exact g13
  have eq32 : q32 = y23 := by rw [index_read _ _ _ hq32]; exact g23
  have eq33 : q33 = y33 := by rw [index_read _ _ _ hq33]; exact g33
  have sv0 : a0.val = st25 state 0 := by rw [ea0]; rfl
  have sv1 : a1.val = st25 state 1 := by rw [ea1]; rfl
  have sv2 : a2.val = st25 state 2 := by rw [ea2]; rfl
  have sv3 : a3.val = st25 state 3 := by rw [ea3]; rfl
  have sv4 : a4.val = st25 state 4 := by rw [ea4]; rfl
  have sv5 : a5.val = st25 state 5 := by rw [ea5]; rfl
  have sv6 : a6.val = st25 state 6 := by rw [ea6]; rfl
  have sv7 : a7.val = st25 state 7 := by rw [ea7]; rfl
  have sv8 : a8.val = st25 state 8 := by rw [ea8]; rfl
  have sv9 : a9.val = st25 state 9 := by rw [ea9]; rfl
  have sv10 : a10.val = st25 state 10 := by rw [ea10]; rfl
  have sv11 : a11.val = st25 state 11 := by rw [ea11]; rfl
  have sv12 : a12.val = st25 state 12 := by rw [ea12]; rfl
  have sv13 : a13.val = st25 state 13 := by rw [ea13]; rfl
  have sv14 : a14.val = st25 state 14 := by rw [ea14]; rfl
  have sv15 : a15.val = st25 state 15 := by rw [ea15]; rfl
  have G0 : y00.val = extG25 (st25 state) 0 := by
    rw [vy00, sv0, sv1, sv2, sv3]
    unfold extG25; norm_num
  have G1 : y01.val = extG25 (st25 state) 1 := by
    rw [vy01, sv0, sv1, sv2, sv3]
    unfold extG25; norm_num
  have G2 : y02.val = extG25 (st25 state) 2 := by
    rw [vy02, sv0, sv1, sv2, sv3]
    unfold extG25; norm_num
  have G3 : y03.val = extG25 (st25 state) 3 := by
    rw [vy03, sv0, sv1, sv2, sv3]
    unfold extG25; norm_num
  have G4 : y10.val = extG25 (st25 state) 4 := by
    rw [vy10, sv4, sv5, sv6, sv7]
    unfold extG25; norm_num
  have G5 : y11.val = extG25 (st25 state) 5 := by
    rw [vy11, sv4, sv5, sv6, sv7]
    unfold extG25; norm_num
  have G6 : y12.val = extG25 (st25 state) 6 := by
    rw [vy12, sv4, sv5, sv6, sv7]
    unfold extG25; norm_num
  have G7 : y13.val = extG25 (st25 state) 7 := by
    rw [vy13, sv4, sv5, sv6, sv7]
    unfold extG25; norm_num
  have G8 : y20.val = extG25 (st25 state) 8 := by
    rw [vy20, sv8, sv9, sv10, sv11]
    unfold extG25; norm_num
  have G9 : y21.val = extG25 (st25 state) 9 := by
    rw [vy21, sv8, sv9, sv10, sv11]
    unfold extG25; norm_num
  have G10 : y22.val = extG25 (st25 state) 10 := by
    rw [vy22, sv8, sv9, sv10, sv11]
    unfold extG25; norm_num
  have G11 : y23.val = extG25 (st25 state) 11 := by
    rw [vy23, sv8, sv9, sv10, sv11]
    unfold extG25; norm_num
  have G12 : y30.val = extG25 (st25 state) 12 := by
    rw [vy30, sv12, sv13, sv14, sv15]
    unfold extG25; norm_num
  have G13 : y31.val = extG25 (st25 state) 13 := by
    rw [vy31, sv12, sv13, sv14, sv15]
    unfold extG25; norm_num
  have G14 : y32.val = extG25 (st25 state) 14 := by
    rw [vy32, sv12, sv13, sv14, sv15]
    unfold extG25; norm_num
  have G15 : y33.val = extG25 (st25 state) 15 := by
    rw [vy33, sv12, sv13, sv14, sv15]
    unfold extG25; norm_num
  have u1 : ∀ k, S1[k]! = if k = 0 then m0 else state[k]! := fun k => upd_val25 _ _ _ _ hS1 k
  have u2 : ∀ k, S2[k]! = if k = 1 then m1 else S1[k]! := fun k => upd_val25 _ _ _ _ hS2 k
  have u3 : ∀ k, S3[k]! = if k = 2 then m2 else S2[k]! := fun k => upd_val25 _ _ _ _ hS3 k
  have u4 : ∀ k, S4[k]! = if k = 3 then m3 else S3[k]! := fun k => upd_val25 _ _ _ _ hS4 k
  have u5 : ∀ k, S5[k]! = if k = 4 then m4 else S4[k]! := fun k => upd_val25 _ _ _ _ hS5 k
  have u6 : ∀ k, S6[k]! = if k = 5 then m5 else S5[k]! := fun k => upd_val25 _ _ _ _ hS6 k
  have u7 : ∀ k, S7[k]! = if k = 6 then m6 else S6[k]! := fun k => upd_val25 _ _ _ _ hS7 k
  have u8 : ∀ k, S8[k]! = if k = 7 then m7 else S7[k]! := fun k => upd_val25 _ _ _ _ hS8 k
  have u9 : ∀ k, S9[k]! = if k = 8 then m8 else S8[k]! := fun k => upd_val25 _ _ _ _ hS9 k
  have u10 : ∀ k, S10[k]! = if k = 9 then m9 else S9[k]! := fun k => upd_val25 _ _ _ _ hS10 k
  have u11 : ∀ k, S11[k]! = if k = 10 then m10 else S10[k]! := fun k => upd_val25 _ _ _ _ hS11 k
  have u12 : ∀ k, S12[k]! = if k = 11 then m11 else S11[k]! := fun k => upd_val25 _ _ _ _ hS12 k
  have u13 : ∀ k, S13[k]! = if k = 12 then m12 else S12[k]! := fun k => upd_val25 _ _ _ _ hS13 k
  have u14 : ∀ k, S14[k]! = if k = 13 then m13 else S13[k]! := fun k => upd_val25 _ _ _ _ hS14 k
  have u15 : ∀ k, S15[k]! = if k = 14 then m14 else S14[k]! := fun k => upd_val25 _ _ _ _ hS15 k
  have u16 : ∀ k, res[k]! = if k = 15 then m15 else S15[k]! := fun k => upd_val25 _ _ _ _ h k
  intro i hi
  interval_cases i
  · have e : res[0]! = m0 := by
      rw [u16 0, if_neg (by omega), u15 0, if_neg (by omega), u14 0, if_neg (by omega), u13 0, if_neg (by omega), u12 0, if_neg (by omega), u11 0, if_neg (by omega), u10 0, if_neg (by omega), u9 0, if_neg (by omega), u8 0, if_neg (by omega), u7 0, if_neg (by omega), u6 0, if_neg (by omega), u5 0, if_neg (by omega), u4 0, if_neg (by omega), u3 0, if_neg (by omega), u2 0, if_neg (by omega), u1 0, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm0
    rw [e, vm.1, lane_val29]
    simp only [eq00, eq01, eq02, eq03, G0, G0, G4, G8, G12]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[1]! = m1 := by
      rw [u16 1, if_neg (by omega), u15 1, if_neg (by omega), u14 1, if_neg (by omega), u13 1, if_neg (by omega), u12 1, if_neg (by omega), u11 1, if_neg (by omega), u10 1, if_neg (by omega), u9 1, if_neg (by omega), u8 1, if_neg (by omega), u7 1, if_neg (by omega), u6 1, if_neg (by omega), u5 1, if_neg (by omega), u4 1, if_neg (by omega), u3 1, if_neg (by omega), u2 1, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm1
    rw [e, vm.1, lane_val29]
    simp only [eq10, eq11, eq12, eq13, G1, G1, G5, G9, G13]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[2]! = m2 := by
      rw [u16 2, if_neg (by omega), u15 2, if_neg (by omega), u14 2, if_neg (by omega), u13 2, if_neg (by omega), u12 2, if_neg (by omega), u11 2, if_neg (by omega), u10 2, if_neg (by omega), u9 2, if_neg (by omega), u8 2, if_neg (by omega), u7 2, if_neg (by omega), u6 2, if_neg (by omega), u5 2, if_neg (by omega), u4 2, if_neg (by omega), u3 2, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm2
    rw [e, vm.1, lane_val29]
    simp only [eq20, eq21, eq22, eq23, G2, G2, G6, G10, G14]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[3]! = m3 := by
      rw [u16 3, if_neg (by omega), u15 3, if_neg (by omega), u14 3, if_neg (by omega), u13 3, if_neg (by omega), u12 3, if_neg (by omega), u11 3, if_neg (by omega), u10 3, if_neg (by omega), u9 3, if_neg (by omega), u8 3, if_neg (by omega), u7 3, if_neg (by omega), u6 3, if_neg (by omega), u5 3, if_neg (by omega), u4 3, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm3
    rw [e, vm.1, lane_val29]
    simp only [eq30, eq31, eq32, eq33, G3, G3, G7, G11, G15]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[4]! = m4 := by
      rw [u16 4, if_neg (by omega), u15 4, if_neg (by omega), u14 4, if_neg (by omega), u13 4, if_neg (by omega), u12 4, if_neg (by omega), u11 4, if_neg (by omega), u10 4, if_neg (by omega), u9 4, if_neg (by omega), u8 4, if_neg (by omega), u7 4, if_neg (by omega), u6 4, if_neg (by omega), u5 4, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm4
    rw [e, vm.1, lane_val29]
    simp only [eq00, eq01, eq02, eq03, G4, G0, G4, G8, G12]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[5]! = m5 := by
      rw [u16 5, if_neg (by omega), u15 5, if_neg (by omega), u14 5, if_neg (by omega), u13 5, if_neg (by omega), u12 5, if_neg (by omega), u11 5, if_neg (by omega), u10 5, if_neg (by omega), u9 5, if_neg (by omega), u8 5, if_neg (by omega), u7 5, if_neg (by omega), u6 5, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm5
    rw [e, vm.1, lane_val29]
    simp only [eq10, eq11, eq12, eq13, G5, G1, G5, G9, G13]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[6]! = m6 := by
      rw [u16 6, if_neg (by omega), u15 6, if_neg (by omega), u14 6, if_neg (by omega), u13 6, if_neg (by omega), u12 6, if_neg (by omega), u11 6, if_neg (by omega), u10 6, if_neg (by omega), u9 6, if_neg (by omega), u8 6, if_neg (by omega), u7 6, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm6
    rw [e, vm.1, lane_val29]
    simp only [eq20, eq21, eq22, eq23, G6, G2, G6, G10, G14]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[7]! = m7 := by
      rw [u16 7, if_neg (by omega), u15 7, if_neg (by omega), u14 7, if_neg (by omega), u13 7, if_neg (by omega), u12 7, if_neg (by omega), u11 7, if_neg (by omega), u10 7, if_neg (by omega), u9 7, if_neg (by omega), u8 7, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm7
    rw [e, vm.1, lane_val29]
    simp only [eq30, eq31, eq32, eq33, G7, G3, G7, G11, G15]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[8]! = m8 := by
      rw [u16 8, if_neg (by omega), u15 8, if_neg (by omega), u14 8, if_neg (by omega), u13 8, if_neg (by omega), u12 8, if_neg (by omega), u11 8, if_neg (by omega), u10 8, if_neg (by omega), u9 8, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm8
    rw [e, vm.1, lane_val29]
    simp only [eq00, eq01, eq02, eq03, G8, G0, G4, G8, G12]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[9]! = m9 := by
      rw [u16 9, if_neg (by omega), u15 9, if_neg (by omega), u14 9, if_neg (by omega), u13 9, if_neg (by omega), u12 9, if_neg (by omega), u11 9, if_neg (by omega), u10 9, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm9
    rw [e, vm.1, lane_val29]
    simp only [eq10, eq11, eq12, eq13, G9, G1, G5, G9, G13]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[10]! = m10 := by
      rw [u16 10, if_neg (by omega), u15 10, if_neg (by omega), u14 10, if_neg (by omega), u13 10, if_neg (by omega), u12 10, if_neg (by omega), u11 10, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm10
    rw [e, vm.1, lane_val29]
    simp only [eq20, eq21, eq22, eq23, G10, G2, G6, G10, G14]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[11]! = m11 := by
      rw [u16 11, if_neg (by omega), u15 11, if_neg (by omega), u14 11, if_neg (by omega), u13 11, if_neg (by omega), u12 11, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm11
    rw [e, vm.1, lane_val29]
    simp only [eq30, eq31, eq32, eq33, G11, G3, G7, G11, G15]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[12]! = m12 := by
      rw [u16 12, if_neg (by omega), u15 12, if_neg (by omega), u14 12, if_neg (by omega), u13 12, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm12
    rw [e, vm.1, lane_val29]
    simp only [eq00, eq01, eq02, eq03, G12, G0, G4, G8, G12]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[13]! = m13 := by
      rw [u16 13, if_neg (by omega), u15 13, if_neg (by omega), u14 13, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm13
    rw [e, vm.1, lane_val29]
    simp only [eq10, eq11, eq12, eq13, G13, G1, G5, G9, G13]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[14]! = m14 := by
      rw [u16 14, if_neg (by omega), u15 14, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm14
    rw [e, vm.1, lane_val29]
    simp only [eq20, eq21, eq22, eq23, G14, G2, G6, G10, G14]
    simp only [extLin25, extS25]
    norm_num <;> omega
  · have e : res[15]! = m15 := by
      rw [u16 15, if_pos rfl]
    have vm := stmt_reduce_u62_val29 _ _ hm15
    rw [e, vm.1, lane_val29]
    simp only [eq30, eq31, eq32, eq33, G15, G3, G7, G11, G15]
    simp only [extLin25, extS25]
    norm_num <;> omega
#print axioms ext_lazy_val29
end I2
