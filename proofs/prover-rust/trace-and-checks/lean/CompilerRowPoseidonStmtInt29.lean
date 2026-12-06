import CompilerRowPoseidonStmtExt29
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-- The statement-side shift table equals the writer's. -/
theorem shifts_stmt_agree29 : ∀ k, k < 15 →
    (aspis_statement.poseidon2.INTERNAL_SHIFTS[k]!).val = (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[k]!).val := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | decide
    | (simp [aspis_statement.poseidon2.INTERNAL_SHIFTS, aspis_r0_poseidon_copy.INTERNAL_SHIFTS, Array.getElem!_Nat_eq])
    | (unfold aspis_statement.poseidon2.INTERNAL_SHIFTS aspis_r0_poseidon_copy.INTERNAL_SHIFTS; decide)

theorem castPs29 : (UScalar.cast .U64 aspis_core.field.P).val = 2147483647 := by
  simp [aspis_core.field.P, UScalar.cast_val_eq]

theorem sh_le29 : ∀ k, k < 15 → (aspis_statement.poseidon2.INTERNAL_SHIFTS[k]!).val ≤ 16 := by
  intro k hk
  rw [shifts_stmt_agree29 k hk]
  exact shifts_le25 k hk


theorem part_val29 (r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 : U32) :
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 r1) (UScalar.cast .U64 r2)) (UScalar.cast .U64 r3)) (UScalar.cast .U64 r4)) (UScalar.cast .U64 r5)) (UScalar.cast .U64 r6)) (UScalar.cast .U64 r7)) (UScalar.cast .U64 r8)) (UScalar.cast .U64 r9)) (UScalar.cast .U64 r10)) (UScalar.cast .U64 r11)) (UScalar.cast .U64 r12)) (UScalar.cast .U64 r13)) (UScalar.cast .U64 r14)) (UScalar.cast .U64 r15)).val = r1.val + r2.val + r3.val + r4.val + r5.val + r6.val + r7.val + r8.val + r9.val + r10.val + r11.val + r12.val + r13.val + r14.val + r15.val := by
  have := U32.le_max r1
  have := U32.le_max r2
  have := U32.le_max r3
  have := U32.le_max r4
  have := U32.le_max r5
  have := U32.le_max r6
  have := U32.le_max r7
  have := U32.le_max r8
  have := U32.le_max r9
  have := U32.le_max r10
  have := U32.le_max r11
  have := U32.le_max r12
  have := U32.le_max r13
  have := U32.le_max r14
  have := U32.le_max r15
  simp only [wadd_val29, cast64_25]
  omega


theorem z0_val29 (r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 s0 : U32) (hs0 : s0.val < pM25) :
    (U64.wrapping_sub (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 r1) (UScalar.cast .U64 r2)) (UScalar.cast .U64 r3)) (UScalar.cast .U64 r4)) (UScalar.cast .U64 r5)) (UScalar.cast .U64 r6)) (UScalar.cast .U64 r7)) (UScalar.cast .U64 r8)) (UScalar.cast .U64 r9)) (UScalar.cast .U64 r10)) (UScalar.cast .U64 r11)) (UScalar.cast .U64 r12)) (UScalar.cast .U64 r13)) (UScalar.cast .U64 r14)) (UScalar.cast .U64 r15)) (UScalar.cast .U64 aspis_core.field.P)) (UScalar.cast .U64 s0)).val =
      r1.val + r2.val + r3.val + r4.val + r5.val + r6.val + r7.val + r8.val + r9.val + r10.val + r11.val + r12.val + r13.val + r14.val + r15.val + pM25 - s0.val := by
  have hp := part_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
  have hc := castPs29
  have hs := cast64_25 s0
  have ha : (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 r1) (UScalar.cast .U64 r2)) (UScalar.cast .U64 r3)) (UScalar.cast .U64 r4)) (UScalar.cast .U64 r5)) (UScalar.cast .U64 r6)) (UScalar.cast .U64 r7)) (UScalar.cast .U64 r8)) (UScalar.cast .U64 r9)) (UScalar.cast .U64 r10)) (UScalar.cast .U64 r11)) (UScalar.cast .U64 r12)) (UScalar.cast .U64 r13)) (UScalar.cast .U64 r14)) (UScalar.cast .U64 r15)) (UScalar.cast .U64 aspis_core.field.P)).val = (r1.val + r2.val + r3.val + r4.val + r5.val + r6.val + r7.val + r8.val + r9.val + r10.val + r11.val + r12.val + r13.val + r14.val + r15.val) + 2147483647 := by
    rw [wadd_val29, hp, hc]
    have := U32.le_max r1
    have := U32.le_max r2
    have := U32.le_max r3
    have := U32.le_max r4
    have := U32.le_max r5
    have := U32.le_max r6
    have := U32.le_max r7
    have := U32.le_max r8
    have := U32.le_max r9
    have := U32.le_max r10
    have := U32.le_max r11
    have := U32.le_max r12
    have := U32.le_max r13
    have := U32.le_max r14
    have := U32.le_max r15
    omega
  rw [wsub_val29 _ _ (by rw [ha, hs]; unfold pM25 at hs0; omega), ha, hs]


theorem lane_int_val29 (r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 s0 v : U32) (sh : U8) (hsh : (core.convert.num.FromU32U8.from sh).val ≤ 16) :
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 r1) (UScalar.cast .U64 r2)) (UScalar.cast .U64 r3)) (UScalar.cast .U64 r4)) (UScalar.cast .U64 r5)) (UScalar.cast .U64 r6)) (UScalar.cast .U64 r7)) (UScalar.cast .U64 r8)) (UScalar.cast .U64 r9)) (UScalar.cast .U64 r10)) (UScalar.cast .U64 r11)) (UScalar.cast .U64 r12)) (UScalar.cast .U64 r13)) (UScalar.cast .U64 r14)) (UScalar.cast .U64 r15)) (UScalar.cast .U64 s0))
      (U64.wrapping_shl (UScalar.cast .U64 v) (core.convert.num.FromU32U8.from sh))).val =
      r1.val + r2.val + r3.val + r4.val + r5.val + r6.val + r7.val + r8.val + r9.val + r10.val + r11.val + r12.val + r13.val + r14.val + r15.val + s0.val + v.val * 2 ^ (core.convert.num.FromU32U8.from sh).val := by
  have hp := part_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
  have hs := cast64_25 s0
  have hv := cast64_25 v
  have hl := shl64_small25 (UScalar.cast .U64 v) (core.convert.num.FromU32U8.from sh) (by rw [hv]; exact U32.le_max v) hsh
  rw [wadd_val29, wadd_val29, hp, hs, hl, hv]
  have := U32.le_max r1
  have := U32.le_max r2
  have := U32.le_max r3
  have := U32.le_max r4
  have := U32.le_max r5
  have := U32.le_max r6
  have := U32.le_max r7
  have := U32.le_max r8
  have := U32.le_max r9
  have := U32.le_max r10
  have := U32.le_max r11
  have := U32.le_max r12
  have := U32.le_max r13
  have := U32.le_max r14
  have := U32.le_max r15
  have := U32.le_max s0
  have h2 : 2 ^ (core.convert.num.FromU32U8.from sh).val ≤ 65536 := by
    calc 2 ^ (core.convert.num.FromU32U8.from sh).val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hsh
      _ = 65536 := by norm_num
  have h3 := Nat.mul_le_mul (U32.le_max v) h2
  omega


theorem sum15_29 (s : Nat → Nat) : sumFrom25 s 15 = s 1 + s 2 + s 3 + s 4 + s 5 + s 6 + s 7 + s 8 + s 9 + s 10 + s 11 + s 12 + s 13 + s 14 + s 15 := by
  simp [sumFrom25]

theorem pM25_eq29 : pM25 = 2147483647 := rfl

/-- The statement-side internal linear layer on lane values: the writer's `intPart25` / `intFull25` model. -/
theorem int_lazy_val29 (state res : Array U32 16#usize) (hs0 : (state[0]!).val < pM25)
    (h : aspis_statement.poseidon2.internal_linear_lazy state = ok res) :
    (res[0]!).val = (intPart25 (st25 state) + pM25 - st25 state 0) % pM25 ∧
    ∀ i, 1 ≤ i → i < 16 → (res[i]!).val =
      (intFull25 (st25 state) + st25 state i * 2 ^ (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[i - 1]!).val) % pM25 := by
  unfold aspis_statement.poseidon2.internal_linear_lazy at h
  simp only [lift, bind_ok] at h
  obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3, hr3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r4, hr4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r5, hr5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r6, hr6, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r7, hr7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r8, hr8, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r9, hr9, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r10, hr10, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r11, hr11, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r12, hr12, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r13, hr13, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r14, hr14, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r15, hr15, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r0, hr0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z0, hz0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S1, hS1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v1, hv1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh1, hsh1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z1, hz1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S2, hS2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v2, hv2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh2, hsh2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z2, hz2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S3, hS3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v3, hv3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh3, hsh3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z3, hz3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S4, hS4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v4, hv4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh4, hsh4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z4, hz4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S5, hS5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v5, hv5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh5, hsh5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z5, hz5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S6, hS6, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v6, hv6, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh6, hsh6, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z6, hz6, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S7, hS7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v7, hv7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh7, hsh7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z7, hz7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S8, hS8, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v8, hv8, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh8, hsh8, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z8, hz8, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S9, hS9, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v9, hv9, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh9, hsh9, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z9, hz9, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S10, hS10, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v10, hv10, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh10, hsh10, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z10, hz10, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S11, hS11, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v11, hv11, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh11, hsh11, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z11, hz11, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S12, hS12, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v12, hv12, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh12, hsh12, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z12, hz12, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S13, hS13, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v13, hv13, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh13, hsh13, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z13, hz13, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S14, hS14, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v14, hv14, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh14, hsh14, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z14, hz14, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨S15, hS15, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v15, hv15, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sh15, hsh15, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z15, hz15, h⟩ := I1.bind_returns _ _ _ h
  have er0 : r0 = state[0]! := index_read _ _ _ hr0
  have er1 : r1 = state[1]! := index_read _ _ _ hr1
  have er2 : r2 = state[2]! := index_read _ _ _ hr2
  have er3 : r3 = state[3]! := index_read _ _ _ hr3
  have er4 : r4 = state[4]! := index_read _ _ _ hr4
  have er5 : r5 = state[5]! := index_read _ _ _ hr5
  have er6 : r6 = state[6]! := index_read _ _ _ hr6
  have er7 : r7 = state[7]! := index_read _ _ _ hr7
  have er8 : r8 = state[8]! := index_read _ _ _ hr8
  have er9 : r9 = state[9]! := index_read _ _ _ hr9
  have er10 : r10 = state[10]! := index_read _ _ _ hr10
  have er11 : r11 = state[11]! := index_read _ _ _ hr11
  have er12 : r12 = state[12]! := index_read _ _ _ hr12
  have er13 : r13 = state[13]! := index_read _ _ _ hr13
  have er14 : r14 = state[14]! := index_read _ _ _ hr14
  have er15 : r15 = state[15]! := index_read _ _ _ hr15
  have u1 : ∀ j, S1[j]! = if j = 0 then z0 else state[j]! := fun j => upd_val25 _ _ _ _ hS1 j
  have u2 : ∀ j, S2[j]! = if j = 1 then z1 else S1[j]! := fun j => upd_val25 _ _ _ _ hS2 j
  have u3 : ∀ j, S3[j]! = if j = 2 then z2 else S2[j]! := fun j => upd_val25 _ _ _ _ hS3 j
  have u4 : ∀ j, S4[j]! = if j = 3 then z3 else S3[j]! := fun j => upd_val25 _ _ _ _ hS4 j
  have u5 : ∀ j, S5[j]! = if j = 4 then z4 else S4[j]! := fun j => upd_val25 _ _ _ _ hS5 j
  have u6 : ∀ j, S6[j]! = if j = 5 then z5 else S5[j]! := fun j => upd_val25 _ _ _ _ hS6 j
  have u7 : ∀ j, S7[j]! = if j = 6 then z6 else S6[j]! := fun j => upd_val25 _ _ _ _ hS7 j
  have u8 : ∀ j, S8[j]! = if j = 7 then z7 else S7[j]! := fun j => upd_val25 _ _ _ _ hS8 j
  have u9 : ∀ j, S9[j]! = if j = 8 then z8 else S8[j]! := fun j => upd_val25 _ _ _ _ hS9 j
  have u10 : ∀ j, S10[j]! = if j = 9 then z9 else S9[j]! := fun j => upd_val25 _ _ _ _ hS10 j
  have u11 : ∀ j, S11[j]! = if j = 10 then z10 else S10[j]! := fun j => upd_val25 _ _ _ _ hS11 j
  have u12 : ∀ j, S12[j]! = if j = 11 then z11 else S11[j]! := fun j => upd_val25 _ _ _ _ hS12 j
  have u13 : ∀ j, S13[j]! = if j = 12 then z12 else S12[j]! := fun j => upd_val25 _ _ _ _ hS13 j
  have u14 : ∀ j, S14[j]! = if j = 13 then z13 else S13[j]! := fun j => upd_val25 _ _ _ _ hS14 j
  have u15 : ∀ j, S15[j]! = if j = 14 then z14 else S14[j]! := fun j => upd_val25 _ _ _ _ hS15 j
  have u16 : ∀ j, res[j]! = if j = 15 then z15 else S15[j]! := fun j => upd_val25 _ _ _ _ h j
  have ev1 : v1 = state[1]! := by
    rw [index_read _ _ _ hv1]
    simp only [u1]
    simp
  have eh1 : sh1 = aspis_statement.poseidon2.INTERNAL_SHIFTS[0]! := index_read _ _ _ hsh1
  have ev2 : v2 = state[2]! := by
    rw [index_read _ _ _ hv2]
    simp only [u2, u1]
    simp
  have eh2 : sh2 = aspis_statement.poseidon2.INTERNAL_SHIFTS[1]! := index_read _ _ _ hsh2
  have ev3 : v3 = state[3]! := by
    rw [index_read _ _ _ hv3]
    simp only [u3, u2, u1]
    simp
  have eh3 : sh3 = aspis_statement.poseidon2.INTERNAL_SHIFTS[2]! := index_read _ _ _ hsh3
  have ev4 : v4 = state[4]! := by
    rw [index_read _ _ _ hv4]
    simp only [u4, u3, u2, u1]
    simp
  have eh4 : sh4 = aspis_statement.poseidon2.INTERNAL_SHIFTS[3]! := index_read _ _ _ hsh4
  have ev5 : v5 = state[5]! := by
    rw [index_read _ _ _ hv5]
    simp only [u5, u4, u3, u2, u1]
    simp
  have eh5 : sh5 = aspis_statement.poseidon2.INTERNAL_SHIFTS[4]! := index_read _ _ _ hsh5
  have ev6 : v6 = state[6]! := by
    rw [index_read _ _ _ hv6]
    simp only [u6, u5, u4, u3, u2, u1]
    simp
  have eh6 : sh6 = aspis_statement.poseidon2.INTERNAL_SHIFTS[5]! := index_read _ _ _ hsh6
  have ev7 : v7 = state[7]! := by
    rw [index_read _ _ _ hv7]
    simp only [u7, u6, u5, u4, u3, u2, u1]
    simp
  have eh7 : sh7 = aspis_statement.poseidon2.INTERNAL_SHIFTS[6]! := index_read _ _ _ hsh7
  have ev8 : v8 = state[8]! := by
    rw [index_read _ _ _ hv8]
    simp only [u8, u7, u6, u5, u4, u3, u2, u1]
    simp
  have eh8 : sh8 = aspis_statement.poseidon2.INTERNAL_SHIFTS[7]! := index_read _ _ _ hsh8
  have ev9 : v9 = state[9]! := by
    rw [index_read _ _ _ hv9]
    simp only [u9, u8, u7, u6, u5, u4, u3, u2, u1]
    simp
  have eh9 : sh9 = aspis_statement.poseidon2.INTERNAL_SHIFTS[8]! := index_read _ _ _ hsh9
  have ev10 : v10 = state[10]! := by
    rw [index_read _ _ _ hv10]
    simp only [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]
    simp
  have eh10 : sh10 = aspis_statement.poseidon2.INTERNAL_SHIFTS[9]! := index_read _ _ _ hsh10
  have ev11 : v11 = state[11]! := by
    rw [index_read _ _ _ hv11]
    simp only [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]
    simp
  have eh11 : sh11 = aspis_statement.poseidon2.INTERNAL_SHIFTS[10]! := index_read _ _ _ hsh11
  have ev12 : v12 = state[12]! := by
    rw [index_read _ _ _ hv12]
    simp only [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]
    simp
  have eh12 : sh12 = aspis_statement.poseidon2.INTERNAL_SHIFTS[11]! := index_read _ _ _ hsh12
  have ev13 : v13 = state[13]! := by
    rw [index_read _ _ _ hv13]
    simp only [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]
    simp
  have eh13 : sh13 = aspis_statement.poseidon2.INTERNAL_SHIFTS[12]! := index_read _ _ _ hsh13
  have ev14 : v14 = state[14]! := by
    rw [index_read _ _ _ hv14]
    simp only [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]
    simp
  have eh14 : sh14 = aspis_statement.poseidon2.INTERNAL_SHIFTS[13]! := index_read _ _ _ hsh14
  have ev15 : v15 = state[15]! := by
    rw [index_read _ _ _ hv15]
    simp only [u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]
    simp
  have eh15 : sh15 = aspis_statement.poseidon2.INTERNAL_SHIFTS[14]! := index_read _ _ _ hsh15
  have hs0' : (r0).val < pM25 := by rw [er0]; exact hs0
  have hz0v := stmt_reduce_u62_val29 _ _ hz0
  rw [z0_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 hs0'] at hz0v
  have hzk1 := stmt_reduce_u62_val29 _ _ hz1
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v1 sh1 (by rw [core.convert.num.FromU32U8.from_val_eq, eh1]; exact sh_le29 0 (by omega))] at hzk1
  have hzk2 := stmt_reduce_u62_val29 _ _ hz2
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v2 sh2 (by rw [core.convert.num.FromU32U8.from_val_eq, eh2]; exact sh_le29 1 (by omega))] at hzk2
  have hzk3 := stmt_reduce_u62_val29 _ _ hz3
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v3 sh3 (by rw [core.convert.num.FromU32U8.from_val_eq, eh3]; exact sh_le29 2 (by omega))] at hzk3
  have hzk4 := stmt_reduce_u62_val29 _ _ hz4
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v4 sh4 (by rw [core.convert.num.FromU32U8.from_val_eq, eh4]; exact sh_le29 3 (by omega))] at hzk4
  have hzk5 := stmt_reduce_u62_val29 _ _ hz5
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v5 sh5 (by rw [core.convert.num.FromU32U8.from_val_eq, eh5]; exact sh_le29 4 (by omega))] at hzk5
  have hzk6 := stmt_reduce_u62_val29 _ _ hz6
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v6 sh6 (by rw [core.convert.num.FromU32U8.from_val_eq, eh6]; exact sh_le29 5 (by omega))] at hzk6
  have hzk7 := stmt_reduce_u62_val29 _ _ hz7
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v7 sh7 (by rw [core.convert.num.FromU32U8.from_val_eq, eh7]; exact sh_le29 6 (by omega))] at hzk7
  have hzk8 := stmt_reduce_u62_val29 _ _ hz8
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v8 sh8 (by rw [core.convert.num.FromU32U8.from_val_eq, eh8]; exact sh_le29 7 (by omega))] at hzk8
  have hzk9 := stmt_reduce_u62_val29 _ _ hz9
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v9 sh9 (by rw [core.convert.num.FromU32U8.from_val_eq, eh9]; exact sh_le29 8 (by omega))] at hzk9
  have hzk10 := stmt_reduce_u62_val29 _ _ hz10
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v10 sh10 (by rw [core.convert.num.FromU32U8.from_val_eq, eh10]; exact sh_le29 9 (by omega))] at hzk10
  have hzk11 := stmt_reduce_u62_val29 _ _ hz11
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v11 sh11 (by rw [core.convert.num.FromU32U8.from_val_eq, eh11]; exact sh_le29 10 (by omega))] at hzk11
  have hzk12 := stmt_reduce_u62_val29 _ _ hz12
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v12 sh12 (by rw [core.convert.num.FromU32U8.from_val_eq, eh12]; exact sh_le29 11 (by omega))] at hzk12
  have hzk13 := stmt_reduce_u62_val29 _ _ hz13
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v13 sh13 (by rw [core.convert.num.FromU32U8.from_val_eq, eh13]; exact sh_le29 12 (by omega))] at hzk13
  have hzk14 := stmt_reduce_u62_val29 _ _ hz14
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v14 sh14 (by rw [core.convert.num.FromU32U8.from_val_eq, eh14]; exact sh_le29 13 (by omega))] at hzk14
  have hzk15 := stmt_reduce_u62_val29 _ _ hz15
  rw [lane_int_val29 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r0 v15 sh15 (by rw [core.convert.num.FromU32U8.from_val_eq, eh15]; exact sh_le29 14 (by omega))] at hzk15
  have hsum : r1.val + r2.val + r3.val + r4.val + r5.val + r6.val + r7.val + r8.val + r9.val + r10.val + r11.val + r12.val + r13.val + r14.val + r15.val = sumFrom25 (st25 state) 15 := by
    rw [sum15_29]
    simp only [er1, er2, er3, er4, er5, er6, er7, er8, er9, er10, er11, er12, er13, er14, er15, st25]
  have hr0v : r0.val = st25 state 0 := by rw [er0]; rfl
  refine ⟨?_, ?_⟩
  · have e : res[0]! = z0 := by
      rw [u16 0, if_neg (by omega), u15 0, if_neg (by omega), u14 0, if_neg (by omega), u13 0, if_neg (by omega), u12 0, if_neg (by omega), u11 0, if_neg (by omega), u10 0, if_neg (by omega), u9 0, if_neg (by omega), u8 0, if_neg (by omega), u7 0, if_neg (by omega), u6 0, if_neg (by omega), u5 0, if_neg (by omega), u4 0, if_neg (by omega), u3 0, if_neg (by omega), u2 0, if_neg (by omega), u1 0, if_pos rfl]
    rw [e, hz0v.1, hsum, hr0v]
    unfold intPart25
    have hs0' : st25 state 0 < pM25 := hs0
    simp only [pM25_eq29] at hs0' ⊢
    omega
  · intro i hi1 hi2
    interval_cases i
    · have e : res[1]! = z1 := by
        rw [u16 1, if_neg (by omega), u15 1, if_neg (by omega), u14 1, if_neg (by omega), u13 1, if_neg (by omega), u12 1, if_neg (by omega), u11 1, if_neg (by omega), u10 1, if_neg (by omega), u9 1, if_neg (by omega), u8 1, if_neg (by omega), u7 1, if_neg (by omega), u6 1, if_neg (by omega), u5 1, if_neg (by omega), u4 1, if_neg (by omega), u3 1, if_neg (by omega), u2 1, if_pos rfl]
      rw [e, (hzk1).1, hsum, hr0v, ev1, eh1, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 0 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega
    · have e : res[2]! = z2 := by
        rw [u16 2, if_neg (by omega), u15 2, if_neg (by omega), u14 2, if_neg (by omega), u13 2, if_neg (by omega), u12 2, if_neg (by omega), u11 2, if_neg (by omega), u10 2, if_neg (by omega), u9 2, if_neg (by omega), u8 2, if_neg (by omega), u7 2, if_neg (by omega), u6 2, if_neg (by omega), u5 2, if_neg (by omega), u4 2, if_neg (by omega), u3 2, if_pos rfl]
      rw [e, (hzk2).1, hsum, hr0v, ev2, eh2, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 1 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega
    · have e : res[3]! = z3 := by
        rw [u16 3, if_neg (by omega), u15 3, if_neg (by omega), u14 3, if_neg (by omega), u13 3, if_neg (by omega), u12 3, if_neg (by omega), u11 3, if_neg (by omega), u10 3, if_neg (by omega), u9 3, if_neg (by omega), u8 3, if_neg (by omega), u7 3, if_neg (by omega), u6 3, if_neg (by omega), u5 3, if_neg (by omega), u4 3, if_pos rfl]
      rw [e, (hzk3).1, hsum, hr0v, ev3, eh3, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 2 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega
    · have e : res[4]! = z4 := by
        rw [u16 4, if_neg (by omega), u15 4, if_neg (by omega), u14 4, if_neg (by omega), u13 4, if_neg (by omega), u12 4, if_neg (by omega), u11 4, if_neg (by omega), u10 4, if_neg (by omega), u9 4, if_neg (by omega), u8 4, if_neg (by omega), u7 4, if_neg (by omega), u6 4, if_neg (by omega), u5 4, if_pos rfl]
      rw [e, (hzk4).1, hsum, hr0v, ev4, eh4, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 3 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega
    · have e : res[5]! = z5 := by
        rw [u16 5, if_neg (by omega), u15 5, if_neg (by omega), u14 5, if_neg (by omega), u13 5, if_neg (by omega), u12 5, if_neg (by omega), u11 5, if_neg (by omega), u10 5, if_neg (by omega), u9 5, if_neg (by omega), u8 5, if_neg (by omega), u7 5, if_neg (by omega), u6 5, if_pos rfl]
      rw [e, (hzk5).1, hsum, hr0v, ev5, eh5, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 4 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega
    · have e : res[6]! = z6 := by
        rw [u16 6, if_neg (by omega), u15 6, if_neg (by omega), u14 6, if_neg (by omega), u13 6, if_neg (by omega), u12 6, if_neg (by omega), u11 6, if_neg (by omega), u10 6, if_neg (by omega), u9 6, if_neg (by omega), u8 6, if_neg (by omega), u7 6, if_pos rfl]
      rw [e, (hzk6).1, hsum, hr0v, ev6, eh6, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 5 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega
    · have e : res[7]! = z7 := by
        rw [u16 7, if_neg (by omega), u15 7, if_neg (by omega), u14 7, if_neg (by omega), u13 7, if_neg (by omega), u12 7, if_neg (by omega), u11 7, if_neg (by omega), u10 7, if_neg (by omega), u9 7, if_neg (by omega), u8 7, if_pos rfl]
      rw [e, (hzk7).1, hsum, hr0v, ev7, eh7, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 6 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega
    · have e : res[8]! = z8 := by
        rw [u16 8, if_neg (by omega), u15 8, if_neg (by omega), u14 8, if_neg (by omega), u13 8, if_neg (by omega), u12 8, if_neg (by omega), u11 8, if_neg (by omega), u10 8, if_neg (by omega), u9 8, if_pos rfl]
      rw [e, (hzk8).1, hsum, hr0v, ev8, eh8, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 7 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega
    · have e : res[9]! = z9 := by
        rw [u16 9, if_neg (by omega), u15 9, if_neg (by omega), u14 9, if_neg (by omega), u13 9, if_neg (by omega), u12 9, if_neg (by omega), u11 9, if_neg (by omega), u10 9, if_pos rfl]
      rw [e, (hzk9).1, hsum, hr0v, ev9, eh9, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 8 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega
    · have e : res[10]! = z10 := by
        rw [u16 10, if_neg (by omega), u15 10, if_neg (by omega), u14 10, if_neg (by omega), u13 10, if_neg (by omega), u12 10, if_neg (by omega), u11 10, if_pos rfl]
      rw [e, (hzk10).1, hsum, hr0v, ev10, eh10, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 9 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega
    · have e : res[11]! = z11 := by
        rw [u16 11, if_neg (by omega), u15 11, if_neg (by omega), u14 11, if_neg (by omega), u13 11, if_neg (by omega), u12 11, if_pos rfl]
      rw [e, (hzk11).1, hsum, hr0v, ev11, eh11, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 10 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega
    · have e : res[12]! = z12 := by
        rw [u16 12, if_neg (by omega), u15 12, if_neg (by omega), u14 12, if_neg (by omega), u13 12, if_pos rfl]
      rw [e, (hzk12).1, hsum, hr0v, ev12, eh12, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 11 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega
    · have e : res[13]! = z13 := by
        rw [u16 13, if_neg (by omega), u15 13, if_neg (by omega), u14 13, if_pos rfl]
      rw [e, (hzk13).1, hsum, hr0v, ev13, eh13, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 12 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega
    · have e : res[14]! = z14 := by
        rw [u16 14, if_neg (by omega), u15 14, if_pos rfl]
      rw [e, (hzk14).1, hsum, hr0v, ev14, eh14, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 13 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega
    · have e : res[15]! = z15 := by
        rw [u16 15, if_pos rfl]
      rw [e, (hzk15).1, hsum, hr0v, ev15, eh15, core.convert.num.FromU32U8.from_val_eq]
      simp only [Nat.reduceSub]
      rw [shifts_stmt_agree29 14 (by omega)]
      unfold intFull25 intPart25 st25
      simp only [pM25_eq29]
      omega

#print axioms int_lazy_val29
end I2
