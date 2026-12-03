import R2LInhab2Records

noncomputable section
namespace PTOP.R2L.Inhab2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_trace pair_forest_copy_builder
open PTOP.R2L.Inhab
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ### Arithmetic helpers for `inv_r`, `write_value_block`, `write_path_block`, and `children` -/

private theorem u64_rem_ok (x d : U64) (hd : d.val ≠ 0) :
    ∃ r : U64, x % d = ok r := by
  have hspec := UScalar.rem_spec (x := x) (y := d) hd
  obtain ⟨r, hr, _⟩ := I2.spec_to_ok29 hspec
  exact ⟨r, hr⟩

private theorem u32_rem_ok (x d : U32) (hd : d.val ≠ 0) :
    ∃ r : U32, x % d = ok r ∧ r.val = x.val % d.val := by
  have hspec := UScalar.rem_spec (x := x) (y := d) hd
  obtain ⟨r, hr, hval⟩ := I2.spec_to_ok29 hspec
  exact ⟨r, hr, hval⟩

private theorem usize_div_ok (x d : Usize) (hd : d.val ≠ 0) :
    ∃ q : Usize, x / d = ok q ∧ q.val = x.val / d.val :=
  UScalar.div_spec (x := x) (y := d) hd

private theorem usize_rem_ok (x d : Usize) (hd : d.val ≠ 0) :
    ∃ r : Usize, x % d = ok r ∧ r.val = x.val % d.val := by
  have hspec := UScalar.rem_spec (x := x) (y := d) hd
  obtain ⟨r, hr, hval⟩ := I2.spec_to_ok29 hspec
  exact ⟨r, hr, hval⟩

private theorem usize_xor12_lt16 (x : Usize) (hx : x.val < 8) :
    (x ^^^ 12#usize).val < 16 := by
  let c12 : Usize := 12#usize
  change (x.bv ^^^ c12.bv).toNat < 16
  rw [BitVec.toNat_xor, UScalar.bv_toNat, UScalar.bv_toNat]
  have h12 : c12.val = 12 := rfl
  rw [h12]
  exact Nat.xor_lt_two_pow (n := 4) (by omega) (by decide)

private theorem u32_add_one (x : U32) (hx : x.val < 100) :
    (Std.U32.wrapping_add x 1#u32).val = x.val + 1 := by
  let one : U32 := 1#u32
  change (x.bv + one.bv).toNat = x.val + 1
  rw [BitVec.toNat_add, UScalar.bv_toNat]
  have h1 : one.bv.toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega)]

/-! ### Totality of `inv_r` -/

private theorem inv_r_loop_ok (b e acc : U64) :
    ∃ out : U64, inv_r_loop b e acc = ok out := by
  unfold inv_r_loop
  have hp_ne0 : (UScalar.cast .U64 aspis_core.field.P : U64).val ≠ 0 := by
    unfold aspis_core.field.P
    simp only [UScalar.cast_val_eq, U64.size, UScalarTy.U64_numBits_eq]
    decide
  obtain ⟨out, hout, _⟩ := I2.loop_ok_inv30
    (fun st : U64 × U64 × U64 => inv_r_loop.body st.1 st.2.1 st.2.2)
    (fun st => st.2.1.val) (fun _ => True) (fun _ => True)
    (b, e, acc) trivial (by
      rintro ⟨b0, e0, acc0⟩ _
      unfold inv_r_loop.body
      by_cases hpos : e0 > 0#u64
      · have he_pos : 0 < e0.val := by
          have := (UScalar.lt_equiv _ _).mp hpos
          change 0 < e0.val at this; exact this
        have hshr : (Std.U64.wrapping_shr e0 1#u32).val = e0.val / 2 := by
          change (e0.bv >>> ((1#u32).bv.toNat % 64)).toNat = e0.val / 2
          rw [BitVec.toNat_ushiftRight, UScalar.bv_toNat]
          have h1 : (1#u32).bv.toNat % 64 = 1 := rfl
          rw [h1, Nat.shiftRight_eq_div_pow]
        obtain ⟨b1, hb1⟩ := u64_rem_ok (Std.U64.wrapping_mul b0 b0)
          (UScalar.cast .U64 aspis_core.field.P) hp_ne0
        by_cases hodd : (e0 &&& 1#u64) = 1#u64
        · obtain ⟨acc1, hacc1⟩ := u64_rem_ok (Std.U64.wrapping_mul acc0 b0)
            (UScalar.cast .U64 aspis_core.field.P) hp_ne0
          refine ⟨.cont (b1, Std.U64.wrapping_shr e0 1#u32, acc1), ?_, trivial, by dsimp only; omega⟩
          simp only [hpos, ↓reduceIte, lift, bind_ok, hodd, hacc1, hb1]
        · refine ⟨.cont (b1, Std.U64.wrapping_shr e0 1#u32, acc0), ?_, trivial, by dsimp only; omega⟩
          simp only [hpos, ↓reduceIte, lift, bind_ok, hodd, hb1]
      · exact ⟨.done acc0, by simp only [hpos, ↓reduceIte], trivial⟩)
  exact ⟨out, hout⟩

theorem inv_r_ok (x : U32) : ∃ y : U32, inv_r x = ok y := by
  unfold inv_r
  have hp_ne0 : (UScalar.cast .U64 aspis_core.field.P : U64).val ≠ 0 := by
    unfold aspis_core.field.P
    simp only [UScalar.cast_val_eq, U64.size, UScalarTy.U64_numBits_eq]
    decide
  obtain ⟨b, hb⟩ := u64_rem_ok (UScalar.cast .U64 x) (UScalar.cast .U64 aspis_core.field.P) hp_ne0
  obtain ⟨acc, hacc⟩ := inv_r_loop_ok b
    (UScalar.cast .U64 (Std.U32.wrapping_sub aspis_core.field.P 2#u32)) 1#u64
  refine ⟨UScalar.cast .U32 acc, ?_⟩
  simp only [lift, bind_ok, hb, hacc]

/-! ### Totality of `aspis_r0_writer_copies` aux and path block writers -/

private theorem writer_m31_sub_ok (a b : U32) :
    ∃ r : U32, aspis_r0_writer_copies.m31_sub a b = ok r := by
  unfold aspis_r0_writer_copies.m31_sub
  simp only [lift, bind_ok]
  split <;> exact ⟨_, rfl⟩

private theorem write_value_block_inner_ok (platform : I1.PlatformWord64)
    (block : Array U32 256#usize) (raw : U32) (base : Usize) (hbase : base.val ≤ 4) :
    ∃ blk : Array U32 256#usize,
      aspis_r0_writer_copies.write_value_block_loop0_loop0 block raw base 0#u32 = ok blk := by
  have h30 : (30#u32).val = 30 := rfl
  have h256 : (256#usize).val = 256 := rfl
  unfold aspis_r0_writer_copies.write_value_block_loop0_loop0
  obtain ⟨blk, hblk, _⟩ := I2.loop_ok_inv30
    (fun st : (Array U32 256#usize) × U32 =>
      aspis_r0_writer_copies.write_value_block_loop0_loop0.body raw base st.1 st.2)
    (fun st => 30 - st.2.val) (fun st => st.2.val ≤ 30) (fun _ => True)
    (block, 0#u32) (by change 0 ≤ 30; omega) (by
      rintro ⟨b, bit⟩ hle
      dsimp only at hle
      unfold aspis_r0_writer_copies.write_value_block_loop0_loop0.body
      by_cases hlt : bit.val < 30
      · have hbit30 : bit < 30#u32 := (UScalar.lt_equiv _ _).mpr (by rw [h30]; exact hlt)
        let row : Usize :=
          if bit < 10#u32 then base
          else if bit < 20#u32 then Std.Usize.wrapping_add base 1#usize
          else base ^^^ 12#usize
        have hrow_ok : (if bit < 10#u32 then ok base
            else if bit < 20#u32 then ok (Std.Usize.wrapping_add base 1#usize)
            else ok (base ^^^ 12#usize)) = ok row := by
          dsimp only [row]
          split
          · rfl
          · split <;> rfl
        have hrow_lt : row.val ≤ 15 := by
          dsimp only [row]
          split
          · omega
          · split
            · rw [usize_add_one2 platform base (by omega)]; omega
            · have := usize_xor12_lt16 base (by omega)
              omega
        obtain ⟨i2, hi2, hi2_val⟩ := u32_rem_ok bit 10#u32 (by decide)
        have hi2_lt10 : i2.val < 10 := by rw [hi2_val]; change bit.val % 10 < 10; omega
        have hi3_val : (UScalar.cast .Usize i2 : Usize).val < 10 := by
          simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, platform]
          rw [Nat.mod_eq_of_lt (by omega)]; exact hi2_lt10
        have hi1_val : (Std.Usize.wrapping_mul row 16#usize).val = row.val * 16 := by
          have h16 : (16#usize).val = 16 := rfl
          rw [usize_wrap_mul_val2 platform row 16#usize (by rw [h16]; omega), h16]
        have hi4_val : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul row 16#usize)
            (UScalar.cast .Usize i2)).val < 256 := by
          rw [usize_wrap_add_val2 platform _ _ (by rw [hi1_val]; omega), hi1_val]
          omega
        obtain ⟨b1, hb1⟩ := I2.upd_ex29 b
          (Std.Usize.wrapping_add (Std.Usize.wrapping_mul row 16#usize) (UScalar.cast .Usize i2))
          (Std.U32.wrapping_shr raw bit &&& 1#u32) (by rw [h256]; exact hi4_val)
        have hbit1 : (Std.U32.wrapping_add bit 1#u32).val = bit.val + 1 :=
          u32_add_one bit (by omega)
        refine ⟨.cont (b1, Std.U32.wrapping_add bit 1#u32), ?_, by dsimp only; omega, by dsimp only; omega⟩
        rw [if_pos hbit30, hrow_ok, bind_ok]
        simp only [lift, bind_ok, hi2, hb1]
      · have hnlt : ¬ bit < 30#u32 := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h30] at this; exact this)
        exact ⟨.done b, by rw [if_neg hnlt], trivial⟩)
  exact ⟨blk, hblk⟩

private theorem write_value_block_ok (platform : I1.PlatformWord64)
    (values : Array U32 3#usize) :
    ∃ blk : Array U32 256#usize, aspis_r0_writer_copies.write_value_block values = ok blk := by
  have h3 : (3#usize).val = 3 := rfl
  have h256 : (256#usize).val = 256 := rfl
  have hloop : ∃ blk1, aspis_r0_writer_copies.write_value_block_loop0 values
      (Array.repeat 256#usize 0#u32) 0#usize = ok blk1 := by
    unfold aspis_r0_writer_copies.write_value_block_loop0
    obtain ⟨blk1, hblk1, _⟩ := I2.loop_ok_inv30
      (fun st : (Array U32 256#usize) × Usize =>
        aspis_r0_writer_copies.write_value_block_loop0.body values st.1 st.2)
      (fun st => 3 - st.2.val) (fun st => st.2.val ≤ 3) (fun _ => True)
      (Array.repeat 256#usize 0#u32, 0#usize) (by change 0 ≤ 3; omega) (by
        rintro ⟨b, j⟩ hle
        dsimp only at hle
        unfold aspis_r0_writer_copies.write_value_block_loop0.body
        by_cases hlt : j.val < 3
        · have hj3 : j < 3#usize := (UScalar.lt_equiv _ _).mpr (by rw [h3]; exact hlt)
          have hidx := I2.idx_ok29 values j (by rw [h3]; exact hlt)
          have hbase_val : (Std.Usize.wrapping_mul 2#usize j).val = 2 * j.val :=
            usize_lit_mul2 platform 2#usize j 2 rfl (by omega)
          obtain ⟨b1, hb1⟩ := write_value_block_inner_ok platform b (values[j.val]!)
            (Std.Usize.wrapping_mul 2#usize j) (by rw [hbase_val]; omega)
          have hm16 : (Std.Usize.wrapping_mul (Std.Usize.wrapping_mul 2#usize j) 16#usize).val =
              (2 * j.val) * 16 := by
            have h16 : (16#usize).val = 16 := rfl
            rw [usize_wrap_mul_val2 platform _ 16#usize (by rw [hbase_val, h16]; omega), hbase_val, h16]
          have ha10 : (Std.Usize.wrapping_add
              (Std.Usize.wrapping_mul (Std.Usize.wrapping_mul 2#usize j) 16#usize) 10#usize).val =
              (2 * j.val) * 16 + 10 := by
            rw [usize_add_lit2 platform _ 10#usize 10 rfl (by rw [hm16]; omega), hm16]
          obtain ⟨b2, hb2⟩ := I2.upd_ex29 b1
            (Std.Usize.wrapping_add (Std.Usize.wrapping_mul (Std.Usize.wrapping_mul 2#usize j) 16#usize) 10#usize)
            (values[j.val]!) (by rw [h256, ha10]; omega)
          have hj1 : (Std.Usize.wrapping_add j 1#usize).val = j.val + 1 :=
            usize_add_one2 platform j (by omega)
          refine ⟨.cont (b2, Std.Usize.wrapping_add j 1#usize), ?_, by dsimp only; omega, by dsimp only; omega⟩
          simp only [if_pos hj3, hidx, lift, bind_ok, hb1, hb2]
        · have hnlt : ¬ j < 3#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h3] at this; exact this)
          exact ⟨.done b, by rw [if_neg hnlt], trivial⟩)
    exact ⟨blk1, hblk1⟩
  obtain ⟨blk1, hblk1⟩ := hloop
  unfold aspis_r0_writer_copies.write_value_block
  have hi0 := I2.idx_ok29 values 0#usize (by decide)
  have hi1 := I2.idx_ok29 values 1#usize (by decide)
  have hi2 := I2.idx_ok29 values 2#usize (by decide)
  obtain ⟨part, hpart⟩ := writer_m31_sub_ok (values[(0#usize).val]!) (values[(1#usize).val]!)
  have hm6 : (Std.Usize.wrapping_mul 6#usize 16#usize).val = 96 := by
    rw [usize_lit_mul2 platform 6#usize 16#usize 6 rfl (by decide)]; decide
  have hm7 : (Std.Usize.wrapping_mul 7#usize 16#usize).val = 112 := by
    rw [usize_lit_mul2 platform 7#usize 16#usize 7 rfl (by decide)]; decide
  have ha61 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 6#usize 16#usize) 1#usize).val = 97 := by
    rw [usize_add_one2 platform _ (by rw [hm6]; omega), hm6]
  have ha62 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 6#usize 16#usize) 2#usize).val = 98 := by
    rw [usize_add_lit2 platform _ 2#usize 2 rfl (by rw [hm6]; omega), hm6]
  have ha71 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 7#usize 16#usize) 1#usize).val = 113 := by
    rw [usize_add_one2 platform _ (by rw [hm7]; omega), hm7]
  obtain ⟨blk2, hblk2⟩ := I2.upd_ex29 blk1 (Std.Usize.wrapping_mul 6#usize 16#usize)
    (values[(0#usize).val]!) (by rw [h256, hm6]; omega)
  obtain ⟨blk3, hblk3⟩ := I2.upd_ex29 blk2
    (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 6#usize 16#usize) 1#usize)
    (values[(1#usize).val]!) (by rw [h256, ha61]; omega)
  obtain ⟨blk4, hblk4⟩ := I2.upd_ex29 blk3
    (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 6#usize 16#usize) 2#usize)
    part (by rw [h256, ha62]; omega)
  obtain ⟨blk5, hblk5⟩ := I2.upd_ex29 blk4 (Std.Usize.wrapping_mul 7#usize 16#usize)
    part (by rw [h256, hm7]; omega)
  obtain ⟨blk6, hblk6⟩ := I2.upd_ex29 blk5
    (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 7#usize 16#usize) 1#usize)
    (values[(2#usize).val]!) (by rw [h256, ha71]; omega)
  refine ⟨blk6, ?_⟩
  simp only [hblk1, hi0, hi1, hi2, hpart, lift, bind_ok, hblk2, hblk3, hblk4, hblk5, hblk6]

private theorem write_occupancy_row_ok (platform : I1.PlatformWord64)
    (block : Array U32 256#usize) (local_row : Usize) (hlr : local_row.val ≤ 10)
    (occ : aspis_r0_writer_copies.OccRecord) :
    ∃ blk : Array U32 256#usize,
      aspis_r0_writer_copies.write_occupancy_row block local_row occ = ok blk := by
  have h8 : (8#usize).val = 8 := rfl
  have h16 : (16#usize).val = 16 := rfl
  have h256 : (256#usize).val = 256 := rfl
  unfold aspis_r0_writer_copies.write_occupancy_row
  let base : Usize := Std.Usize.wrapping_mul local_row 16#usize
  have hbase : base.val = local_row.val * 16 := by
    dsimp only [base]
    rw [usize_wrap_mul_val2 platform local_row 16#usize (by rw [h16]; omega), h16]
  have hb1 : (Std.Usize.wrapping_add base 1#usize).val = base.val + 1 :=
    usize_add_one2 platform base (by omega)
  obtain ⟨block1, hblock1⟩ := I2.upd_ex29 block base occ.occupied (by rw [h256]; omega)
  obtain ⟨a, ha⟩ := I2.upd_ex29 block1 (Std.Usize.wrapping_add base 1#usize) occ.inverse
    (by rw [h256, hb1]; omega)
  have hloop : ∃ blk2, aspis_r0_writer_copies.write_occupancy_row_loop occ.commitment a base 0#usize = ok blk2 := by
    unfold aspis_r0_writer_copies.write_occupancy_row_loop
    obtain ⟨blk2, hblk2, _⟩ := I2.loop_ok_inv30
      (fun st : (Array U32 256#usize) × Usize =>
        aspis_r0_writer_copies.write_occupancy_row_loop.body occ.commitment base st.1 st.2)
      (fun st => 8 - st.2.val) (fun st => st.2.val ≤ 8) (fun _ => True)
      (a, 0#usize) (by change 0 ≤ 8; omega) (by
        rintro ⟨b, lane⟩ hle
        dsimp only at hle
        unfold aspis_r0_writer_copies.write_occupancy_row_loop.body
        by_cases hlt : lane.val < 8
        · have hl8 : lane < 8#usize := (UScalar.lt_equiv _ _).mpr (by rw [h8]; exact hlt)
          have hidx := I2.idx_ok29 occ.commitment lane (by rw [h8]; exact hlt)
          have hb2 : (Std.Usize.wrapping_add base 2#usize).val = base.val + 2 :=
            usize_add_lit2 platform base 2#usize 2 rfl (by omega)
          have hpos : (Std.Usize.wrapping_add (Std.Usize.wrapping_add base 2#usize) lane).val =
              base.val + 2 + lane.val := by
            rw [usize_wrap_add_val2 platform _ lane (by rw [hb2]; omega), hb2]
          obtain ⟨b1, hupd⟩ := I2.upd_ex29 b
            (Std.Usize.wrapping_add (Std.Usize.wrapping_add base 2#usize) lane)
            (occ.commitment[lane.val]!) (by rw [h256, hpos]; omega)
          have hl1 : (Std.Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
            usize_add_one2 platform lane (by omega)
          refine ⟨.cont (b1, Std.Usize.wrapping_add lane 1#usize), ?_, by dsimp only; omega, by dsimp only; omega⟩
          rw [if_pos hl8, hidx, bind_ok]
          simp only [lift, bind_ok]
          rw [hupd, bind_ok]
        · have hnlt : ¬ lane < 8#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h8] at this; exact this)
          exact ⟨.done b, by rw [if_neg hnlt], trivial⟩)
    exact ⟨blk2, hblk2⟩
  obtain ⟨blk2, hblk2⟩ := hloop
  cases hsel : occ.has_selected with
  | true =>
    have hb10 : (Std.Usize.wrapping_add base 10#usize).val = base.val + 10 :=
      usize_add_lit2 platform base 10#usize 10 rfl (by omega)
    obtain ⟨blk3, hblk3⟩ := I2.upd_ex29 blk2 (Std.Usize.wrapping_add base 10#usize) occ.selected
      (by rw [h256, hb10]; omega)
    exact ⟨blk3, by simp [lift, base, hblock1, ha, hblk2, hsel, hblk3]⟩
  | false =>
    exact ⟨blk2, by simp [lift, base, hblock1, ha, hblk2, hsel]⟩

theorem write_aux_block_ok (platform : I1.PlatformWord64)
    (values : Array U32 3#usize)
    (input output : aspis_r0_writer_copies.OccRecord) :
    ∃ aux : Array U32 256#usize,
      aspis_r0_writer_copies.write_aux_block values input output = ok aux := by
  unfold aspis_r0_writer_copies.write_aux_block
  obtain ⟨b0, hb0⟩ := write_value_block_ok platform values
  obtain ⟨b1, hb1⟩ := write_occupancy_row_ok platform b0 9#usize (by decide) input
  obtain ⟨b2, hb2⟩ := write_occupancy_row_ok platform b1 10#usize (by decide) output
  exact ⟨b2, by rw [hb0, bind_ok, hb1, bind_ok, hb2]⟩

private theorem path_base_local_row_ok (platform : I1.PlatformWord64)
    (level : Usize) (hl : level.val < 24) :
    ∃ r : Usize, aspis_r0_writer_copies.path_base_local_row level = ok r ∧ r.val ≤ 93 := by
  unfold aspis_r0_writer_copies.path_base_local_row
  obtain ⟨q, hq, hq_val⟩ := usize_div_ok level 4#usize (by decide)
  obtain ⟨rem, hrem, hrem_val⟩ := usize_rem_ok level 4#usize (by decide)
  have h4 : (4#usize).val = 4 := rfl
  have hq_le : q.val ≤ 5 := by rw [hq_val, h4]; omega
  have hrem_le : rem.val ≤ 3 := by rw [hrem_val, h4]; omega
  have hm16 : (Std.Usize.wrapping_mul 16#usize q).val = 16 * q.val :=
    usize_lit_mul2 platform 16#usize q 16 rfl (by omega)
  have ha1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 16#usize q) 1#usize).val = 16 * q.val + 1 := by
    rw [usize_add_one2 platform _ (by rw [hm16]; omega), hm16]
  have hm4 : (Std.Usize.wrapping_mul 4#usize rem).val = 4 * rem.val :=
    usize_lit_mul2 platform 4#usize rem 4 rfl (by omega)
  let res : Usize := Std.Usize.wrapping_add
    (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 16#usize q) 1#usize)
    (Std.Usize.wrapping_mul 4#usize rem)
  have hres : res.val = 16 * q.val + 1 + 4 * rem.val := by
    dsimp only [res]
    rw [usize_wrap_add_val2 platform _ _ (by rw [ha1, hm4]; omega), ha1, hm4]
  refine ⟨res, ?_, by omega⟩
  simp only [hq, hrem, lift, bind_ok, res]

private theorem write_path_level_ok (platform : I1.PlatformWord64)
    (buf : Array U32 1536#usize) (level : Usize) (hl : level.val < 24)
    (bit : U32) (current left right : Array U32 8#usize) :
    ∃ buf' : Array U32 1536#usize,
      aspis_r0_writer_copies.write_path_level buf level bit current left right = ok buf' := by
  have h8 : (8#usize).val = 8 := rfl
  have h16 : (16#usize).val = 16 := rfl
  have h1536 : (1536#usize).val = 1536 := rfl
  unfold aspis_r0_writer_copies.write_path_level
  obtain ⟨r, hr, hr_le⟩ := path_base_local_row_ok platform level hl
  let base : Usize := Std.Usize.wrapping_mul r 16#usize
  have hbase : base.val = r.val * 16 := by
    dsimp only [base]
    rw [usize_wrap_mul_val2 platform r 16#usize (by rw [h16]; omega), h16]
  obtain ⟨buf0, hbuf0⟩ := I2.upd_ex29 buf base bit (by rw [h1536]; omega)
  have hloop : ∃ buf', aspis_r0_writer_copies.write_path_level_loop current left right buf0 base 0#usize = ok buf' := by
    unfold aspis_r0_writer_copies.write_path_level_loop
    obtain ⟨buf', hbuf', _⟩ := I2.loop_ok_inv30
      (fun st : (Array U32 1536#usize) × Usize =>
        aspis_r0_writer_copies.write_path_level_loop.body current left right base st.1 st.2)
      (fun st => 8 - st.2.val) (fun st => st.2.val ≤ 8) (fun _ => True)
      (buf0, 0#usize) (by change 0 ≤ 8; omega) (by
        rintro ⟨b, lane⟩ hle
        dsimp only at hle
        unfold aspis_r0_writer_copies.write_path_level_loop.body
        by_cases hlt : lane.val < 8
        · have hl8 : lane < 8#usize := (UScalar.lt_equiv _ _).mpr (by rw [h8]; exact hlt)
          have hc := I2.idx_ok29 current lane (by rw [h8]; exact hlt)
          have hlf := I2.idx_ok29 left lane (by rw [h8]; exact hlt)
          have hrt := I2.idx_ok29 right lane (by rw [h8]; exact hlt)
          have hb1 : (Std.Usize.wrapping_add base 1#usize).val = base.val + 1 :=
            usize_add_one2 platform base (by omega)
          have hp1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_add base 1#usize) lane).val =
              base.val + 1 + lane.val := by
            rw [usize_wrap_add_val2 platform _ lane (by rw [hb1]; omega), hb1]
          obtain ⟨b1, hb_1⟩ := I2.upd_ex29 b
            (Std.Usize.wrapping_add (Std.Usize.wrapping_add base 1#usize) lane)
            (current[lane.val]!) (by rw [h1536, hp1]; omega)
          have hb16 : (Std.Usize.wrapping_add base 16#usize).val = base.val + 16 :=
            usize_add_lit2 platform base 16#usize 16 rfl (by omega)
          have hp2 : (Std.Usize.wrapping_add (Std.Usize.wrapping_add base 16#usize) lane).val =
              base.val + 16 + lane.val := by
            rw [usize_wrap_add_val2 platform _ lane (by rw [hb16]; omega), hb16]
          obtain ⟨b2, hb_2⟩ := I2.upd_ex29 b1
            (Std.Usize.wrapping_add (Std.Usize.wrapping_add base 16#usize) lane)
            (left[lane.val]!) (by rw [h1536, hp2]; omega)
          have hb24 : (Std.Usize.wrapping_add (Std.Usize.wrapping_add base 16#usize) 8#usize).val =
              base.val + 24 := by
            rw [usize_add_lit2 platform _ 8#usize 8 rfl (by rw [hb16]; omega), hb16]
          have hp3 : (Std.Usize.wrapping_add
              (Std.Usize.wrapping_add (Std.Usize.wrapping_add base 16#usize) 8#usize) lane).val =
              base.val + 24 + lane.val := by
            rw [usize_wrap_add_val2 platform _ lane (by rw [hb24]; omega), hb24]
          obtain ⟨b3, hb_3⟩ := I2.upd_ex29 b2
            (Std.Usize.wrapping_add (Std.Usize.wrapping_add (Std.Usize.wrapping_add base 16#usize) 8#usize) lane)
            (right[lane.val]!) (by rw [h1536, hp3]; omega)
          have hl1 : (Std.Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
            usize_add_one2 platform lane (by omega)
          refine ⟨.cont (b3, Std.Usize.wrapping_add lane 1#usize), ?_, by dsimp only; omega, by dsimp only; omega⟩
          simp only [if_pos hl8, hc, hlf, hrt, lift, bind_ok, hb_1, hb_2, hb_3]
        · have hnlt : ¬ lane < 8#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h8] at this; exact this)
          exact ⟨.done b, by rw [if_neg hnlt], trivial⟩)
    exact ⟨buf', hbuf'⟩
  obtain ⟨buf', hbuf'⟩ := hloop
  refine ⟨buf', ?_⟩
  rw [hr, bind_ok]
  simp only [lift, bind_ok]
  rw [hbuf0, bind_ok]
  exact hbuf'

theorem write_path_block_ok (platform : I1.PlatformWord64)
    (bits : Array U32 24#usize)
    (current left right : Array (Array U32 8#usize) 24#usize) :
    ∃ buf : Array U32 1536#usize,
      aspis_r0_writer_copies.write_path_block bits current left right = ok buf := by
  have h24 : (24#usize).val = 24 := rfl
  unfold aspis_r0_writer_copies.write_path_block aspis_r0_writer_copies.write_path_block_loop
  obtain ⟨buf, hbuf, _⟩ := I2.loop_ok_inv30
    (fun st : (Array U32 1536#usize) × Usize =>
      aspis_r0_writer_copies.write_path_block_loop.body bits current left right st.1 st.2)
    (fun st => 24 - st.2.val) (fun st => st.2.val ≤ 24) (fun _ => True)
    (Array.repeat 1536#usize 0#u32, 0#usize) (by change 0 ≤ 24; omega) (by
      rintro ⟨b, level⟩ hle
      dsimp only at hle
      unfold aspis_r0_writer_copies.write_path_block_loop.body
      by_cases hlt : level.val < 24
      · have hl24 : level < 24#usize := (UScalar.lt_equiv _ _).mpr (by rw [h24]; exact hlt)
        have hbi := I2.idx_ok29 bits level (by rw [h24]; exact hlt)
        have hci := I2.idx_ok29 current level (by rw [h24]; exact hlt)
        have hli := I2.idx_ok29 left level (by rw [h24]; exact hlt)
        have hri := I2.idx_ok29 right level (by rw [h24]; exact hlt)
        obtain ⟨b1, hb1⟩ := write_path_level_ok platform b level hlt
          (bits[level.val]!) (current[level.val]!) (left[level.val]!) (right[level.val]!)
        have hl1 : (Std.Usize.wrapping_add level 1#usize).val = level.val + 1 :=
          usize_add_one2 platform level (by omega)
        refine ⟨.cont (b1, Std.Usize.wrapping_add level 1#usize), ?_, by dsimp only; omega, by dsimp only; omega⟩
        rw [if_pos hl24, hbi, bind_ok, hci, bind_ok, hli, bind_ok, hri, bind_ok, hb1, bind_ok]
        simp only [lift, bind_ok]
      · have hnlt : ¬ level < 24#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h24] at this; exact this)
        exact ⟨.done b, by rw [if_neg hnlt], trivial⟩)
  exact ⟨buf, hbuf⟩

/-! ### Totality of `path_arrays`, `in_rec`, `out_rec`, `children`, `rust_writer_chain`, and `parts` -/

theorem path_arrays_ok (platform : I1.PlatformWord64) (w : RW) (p : RP) (hcan : RWCanon w p) :
    ∃ cur l r, path_arrays w p = ok (cur, l, r) := by
  have h24 : (24#usize).val = 24 := rfl
  unfold path_arrays
  have hcur_spec := core.array.from_fn.spec_getElem! 24#usize
    path_arrays.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328
    (inv := fun _ st => st = (w, p)) (post := fun _ _ => True)
    (w, p) rfl (by
      intro i st hi hst
      subst st; rw [h24] at hi
      obtain ⟨d, hd, _⟩ := tree_cur_r_ok platform w p hcan i.val (by omega) i rfl
      simp [path_arrays.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328,
        path_arrays.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut, hd])
  obtain ⟨cur, hcur, _⟩ := I2.spec_to_ok29 hcur_spec
  have hlr_spec := core.array.from_fn.spec_getElem! 24#usize
    path_arrays.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePairArrayU328ArrayU328
    (inv := fun _ st => st = (cur, w)) (post := fun _ _ => True)
    (cur, w) rfl (by
      intro i st hi hst
      subst st; rw [h24] at hi
      have hb := bit_b_ok w i hi
      have hidx1 := I2.idx_ok29 cur i (by rw [h24]; exact hi)
      have hidx2 := I2.idx_ok29 w.sibs i (by rw [h24]; exact hi)
      dsimp only [path_arrays.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePairArrayU328ArrayU328,
        path_arrays.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePairArrayU328ArrayU328.call_mut]
      change (do
        let a1 ← cur.index_usize i
        let a2 ← w.sibs.index_usize i
        let b ← bit_b w i
        let p ← ordered_r a1 a2 b
        ok (p, (cur, w))) ⦃ _ g' => True ∧ g' = (cur, w) ⦄
      rw [hidx1, bind_ok, hidx2, bind_ok, hb, bind_ok]
      unfold ordered_r
      cases (w.bits[i.val]! != 0#u32) <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok]; exact ⟨trivial, rfl⟩))
  obtain ⟨lr, hlr, _⟩ := I2.spec_to_ok29 hlr_spec
  have hl_spec := core.array.from_fn.spec_getElem! 24#usize
    path_arrays.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328
    (inv := fun _ st => st = lr) (post := fun _ _ => True)
    lr rfl (by
      intro i st hi hst
      subst st; rw [h24] at hi
      have hidx := I2.idx_ok29 lr i (by rw [h24]; exact hi)
      rcases hpair : lr[i.val]! with ⟨x, y⟩
      rw [hpair] at hidx
      dsimp only [path_arrays.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328,
        path_arrays.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut]
      rw [hidx, bind_ok]
      change ok (x, lr) ⦃ _ g' => True ∧ g' = lr ⦄
      rw [WP.spec_ok]; exact ⟨trivial, rfl⟩)
  obtain ⟨l, hl, _⟩ := I2.spec_to_ok29 hl_spec
  have hr_spec := core.array.from_fn.spec_getElem! 24#usize
    path_arrays.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328
    (inv := fun _ st => st = lr) (post := fun _ _ => True)
    lr rfl (by
      intro i st hi hst
      subst st; rw [h24] at hi
      have hidx := I2.idx_ok29 lr i (by rw [h24]; exact hi)
      rcases hpair : lr[i.val]! with ⟨x, y⟩
      rw [hpair] at hidx
      dsimp only [path_arrays.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328,
        path_arrays.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut]
      rw [hidx, bind_ok]
      change ok (y, lr) ⦃ _ g' => True ∧ g' = lr ⦄
      rw [WP.spec_ok]; exact ⟨trivial, rfl⟩)
  obtain ⟨r, hr, _⟩ := I2.spec_to_ok29 hr_spec
  exact ⟨cur, l, r, by rw [hcur, bind_ok, hlr, bind_ok, hl, bind_ok, hr, bind_ok]⟩

theorem in_rec_ok (w : RW) : ∃ r : aspis_r0_writer_copies.OccRecord, in_rec w = ok r := by
  unfold in_rec
  rw [I2.idx_ok29 w.bits 0#usize (by decide), bind_ok]
  exact ⟨_, rfl⟩

theorem out_rec_ok (platform : I1.PlatformWord64) (w : RW) (p : RP) (hcan : RWCanon w p) :
    ∃ r : aspis_r0_writer_copies.OccRecord, out_rec w p = ok r := by
  unfold out_rec
  cases htr : p.transfer with
  | true =>
    obtain ⟨c, hc, _⟩ := change_dr_ok platform w p hcan
    have hidx := I2.idx_ok29 c 7#usize (by decide)
    obtain ⟨inv, hinv⟩ := inv_r_ok (c[(7#usize).val]!)
    exact ⟨_, by simp only [↓reduceIte, hc, bind_ok, hidx, hinv]; rfl⟩
  | false =>
    exact ⟨_, by simp only [Bool.false_eq_true, ↓reduceIte]; rfl⟩

private theorem node_kind_ok (stdRI : I2.StdRangeInclusiveContains) (h : Usize) :
    ∃ b : Bool, node_kind h = ok b := by
  unfold node_kind
  obtain ⟨ri1, hri1, hc1⟩ := I1.bind_returns _ _ _ (stdRI 4#usize 24#usize h)
  obtain ⟨ri2, hri2, hc2⟩ := I1.bind_returns _ _ _ (stdRI 33#usize 56#usize h)
  rw [hri1, bind_ok, hc1, bind_ok]
  split
  · exact ⟨true, rfl⟩
  · exact ⟨_, by rw [hri2, bind_ok, hc2]⟩

private theorem zero_kind_ok (stdRI : I2.StdRangeInclusiveContains) (p : RP) (h : Usize) :
    ∃ b : Bool, zero_kind p h = ok b := by
  unfold zero_kind
  by_cases htr : p.transfer = true
  · exact ⟨false, by simp only [htr, ↓reduceIte]⟩
  · simp only [htr, ↓reduceIte]
    exact ⟨_, stdRI 27#usize 29#usize h⟩

theorem children_ok (platform : I1.PlatformWord64) (w : RW) (p : RP) (hcan : RWCanon w p)
    (h : Usize) (hh : h.val < 57) :
    ∃ l r : Digest, children w p h = ok (l, r) ∧ DigCanon l ∧ DigCanon r := by
  have h4 : (4#usize).val = 4 := rfl
  have h24 : (24#usize).val = 24 := rfl
  have h33 : (33#usize).val = 33 := rfl
  have h34 : (34#usize).val = 34 := rfl
  have h53 : (53#usize).val = 53 := rfl
  have h54 : (54#usize).val = 54 := rfl
  have hord : ∀ (a a1 : Digest) (b : Bool), DigCanon a → DigCanon a1 →
      ∃ l r, ordered_r a a1 b = ok (l, r) ∧ DigCanon l ∧ DigCanon r := by
    intro a a1 b ha ha1
    unfold ordered_r
    cases b
    · exact ⟨a, a1, rfl, ha, ha1⟩
    · exact ⟨a1, a, rfl, ha1, ha⟩
  unfold children
  by_cases hge4 : 4#usize ≤ h
  · have hge4_nat : 4 ≤ h.val := by have := (UScalar.le_equiv _ _).mp hge4; rw [h4] at this; exact this
    rw [if_pos hge4]
    by_cases hle24 : h ≤ 24#usize
    · have hle24_nat : h.val ≤ 24 := by have := (UScalar.le_equiv _ _).mp hle24; rw [h24] at this; exact this
      rw [if_pos hle24]
      have hsub : (Std.Usize.wrapping_sub h 4#usize).val = h.val - 4 :=
        usize_sub_lit2 h 4#usize 4 rfl hge4_nat
      obtain ⟨a, ha, ha_can⟩ := tree_cur_r_ok platform w p hcan (h.val - 4) (by omega)
        (Std.Usize.wrapping_sub h 4#usize) hsub
      have hsib := I2.idx_ok29 w.sibs (Std.Usize.wrapping_sub h 4#usize) (by rw [h24, hsub]; omega)
      have hb := bit_b_ok w (Std.Usize.wrapping_sub h 4#usize) (by omega)
      obtain ⟨l, r, hlr, hl, hr⟩ := hord a (w.sibs[(Std.Usize.wrapping_sub h 4#usize).val]!)
        (w.bits[(Std.Usize.wrapping_sub h 4#usize).val]! != 0#u32)
        ha_can (hcan.sibs _ (by omega))
      exact ⟨l, r, by simp only [lift, bind_ok]; rw [ha, bind_ok, hsib, bind_ok, hb, bind_ok, hlr], hl, hr⟩
    · rw [if_neg hle24]
      by_cases hge54 : 54#usize ≤ h
      · have hge54_nat : 54 ≤ h.val := by have := (UScalar.le_equiv _ _).mp hge54; rw [h54] at this; exact this
        rw [if_pos hge54]
        have hsub : (Std.Usize.wrapping_sub h 33#usize).val = h.val - 33 :=
          usize_sub_lit2 h 33#usize 33 rfl (by omega)
        obtain ⟨a, ha, ha_can⟩ := tree_cur_r_ok platform w p hcan (h.val - 33) (by omega)
          (Std.Usize.wrapping_sub h 33#usize) hsub
        have hsib := I2.idx_ok29 w.sibs (Std.Usize.wrapping_sub h 33#usize) (by rw [h24, hsub]; omega)
        have hb := bit_b_ok w (Std.Usize.wrapping_sub h 33#usize) (by omega)
        obtain ⟨l, r, hlr, hl, hr⟩ := hord a (w.sibs[(Std.Usize.wrapping_sub h 33#usize).val]!)
          (w.bits[(Std.Usize.wrapping_sub h 33#usize).val]! != 0#u32)
          ha_can (hcan.sibs _ (by omega))
        exact ⟨l, r, by simp only [lift, bind_ok]; rw [ha, bind_ok, hsib, bind_ok, hb, bind_ok, hlr], hl, hr⟩
      · rw [if_neg hge54]
        by_cases heq33 : h = 33#usize
        · rw [if_pos heq33]
          cases htr : p.transfer with
          | true =>
            obtain ⟨a, ha, ha_can⟩ := recip_dr_ok platform w p hcan
            obtain ⟨a1, ha1, ha1_can⟩ := change_dr_ok platform w p hcan
            exact ⟨a, a1, by simp only [↓reduceIte, ha, bind_ok, ha1], ha_can, ha1_can⟩
          | false =>
            obtain ⟨a, ha, ha_can⟩ := change_dr_ok platform w p hcan
            exact ⟨a, ZERO8, by simp only [Bool.false_eq_true, ↓reduceIte, ha, bind_ok], ha_can, digCanon_zero8⟩
        · rw [if_neg heq33]
          by_cases hge34 : 34#usize ≤ h
          · have hge34_nat : 34 ≤ h.val := by have := (UScalar.le_equiv _ _).mp hge34; rw [h34] at this; exact this
            rw [if_pos hge34]
            by_cases hle53 : h ≤ 53#usize
            · have hle53_nat : h.val ≤ 53 := by have := (UScalar.le_equiv _ _).mp hle53; rw [h53] at this; exact this
              rw [if_pos hle53]
              let sub34 : Usize := Std.Usize.wrapping_sub h 34#usize
              have hsub34 : sub34.val = h.val - 34 :=
                usize_sub_lit2 h 34#usize 34 rfl hge34_nat
              have htry_spec := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec sub34
              obtain ⟨res, hres, hres_ok, _⟩ := I2.spec_to_ok29 htry_spec
              have hle_u32max : sub34.val ≤ U32.max := by
                have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, UScalar.max, U32.numBits]
                omega
              obtain ⟨level, hres_eq, hlevel_val⟩ := hres_ok hle_u32max
              have hlevel_lt20 : level.val < 20 := by
                rw [hlevel_val, hsub34]
                exact Nat.sub_lt_left_of_lt_add hge34_nat (by omega)
              obtain ⟨a, ha, ha_can⟩ := app_cur_r_ok platform w p hcan level.val (Nat.le_of_lt hlevel_lt20) level rfl
              obtain ⟨a1, ha1, ha1_can⟩ := app_sib_r_ok platform w p hcan level hlevel_lt20
              have hb : app_bit_r p level =
                  ok ((Std.U64.wrapping_shr p.next_pair_index level &&& 1#u64) != 0#u64) := by
                unfold app_bit_r; simp only [lift, bind_ok]
              obtain ⟨l, r, hlr, hl, hr⟩ := hord a a1
                ((Std.U64.wrapping_shr p.next_pair_index level &&& 1#u64) != 0#u64) ha_can ha1_can
              refine ⟨l, r, ?_, hl, hr⟩
              simp [lift, sub34, hres, hres_eq, core.result.Result.unwrap, ha, ha1, hb, hlr]
            · rw [if_neg hle53]
              exact ⟨ZERO8, ZERO8, rfl, digCanon_zero8, digCanon_zero8⟩
          · rw [if_neg hge34]
            exact ⟨ZERO8, ZERO8, rfl, digCanon_zero8, digCanon_zero8⟩
  · have hlt4_nat : h.val < 4 := by
      have : ¬ (4 ≤ h.val) := fun hn => hge4 ((UScalar.le_equiv _ _).mpr (by rw [h4]; exact hn))
      omega
    have hn54 : ¬ (54#usize ≤ h) := fun hn => by
      have := (UScalar.le_equiv _ _).mp hn; rw [h54] at this; omega
    have hne33 : h ≠ 33#usize := fun heq => by
      have := congrArg UScalar.val heq; rw [h33] at this; omega
    have hn34 : ¬ (34#usize ≤ h) := fun hn => by
      have := (UScalar.le_equiv _ _).mp hn; rw [h34] at this; omega
    rw [if_neg hge4, if_neg hn54, if_neg hne33, if_neg hn34]
    exact ⟨ZERO8, ZERO8, rfl, digCanon_zero8, digCanon_zero8⟩

/-- `rust_writer_chain w p h` is total for all `h < 57` on canonical `(w, p)` and produces
canonical pre-state (`[0..16)`) and absorb-state (`[192..200)`) words. -/
theorem rust_writer_chain_ok (platform : I1.PlatformWord64)
    (stdRI : I2.StdRangeInclusiveContains)
    (w : RW) (p : RP) (hcan : RWCanon w p) (h : Usize) (hh : h.val < 57) :
    ∃ blk : Array U32 256#usize,
      rust_writer_chain w p h = ok blk ∧
      (∀ j < 16, (blk[j]!).val < I2.pM25) ∧
      (∀ j < 8, (blk[192 + j]!).val < I2.pM25) := by
  unfold rust_writer_chain
  obtain ⟨nk, hnk⟩ := node_kind_ok stdRI h
  rw [hnk, bind_ok]
  cases nk with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨l, r, hch, hl, hr⟩ := children_ok platform w p hcan h hh
    obtain ⟨pre, hpre, hpre_can⟩ := node_pre_ok platform r hr
    obtain ⟨ab, hab, hab_can⟩ := node_absorb_ok platform l hl
    obtain ⟨rounds, hrounds, _⟩ := perm_rounds_ok platform pre ab
    obtain ⟨blk, hblk, hblk_pre, hblk_ab⟩ := write_block_ok platform pre ab rounds
    refine ⟨blk, ?_, fun j hj => by rw [hblk_pre j hj]; exact hpre_can j hj,
      fun j hj => by rw [hblk_ab j (by omega)]; exact hab_can j (by omega)⟩
    simp [hch, hpre, hab, perm, hrounds, hblk]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨zk, hzk⟩ := zero_kind_ok stdRI p h
    rw [hzk, bind_ok]
    cases zk with
    | true =>
      simp only [↓reduceIte]
      let z : Array U32 16#usize := Array.repeat 16#usize 0#u32
      have hz_can : ∀ j < 16, (z[j]!).val < I2.pM25 := fun j hj => by
        rw [array_repeat_get 16#usize 0#u32 j hj]; decide
      obtain ⟨rounds, hrounds, _⟩ := perm_rounds_ok platform z z
      obtain ⟨blk, hblk, hblk_pre, hblk_ab⟩ := write_block_ok platform z z rounds
      refine ⟨blk, ?_, fun j hj => by rw [hblk_pre j hj]; exact hz_can j hj,
        fun j hj => by rw [hblk_ab j (by omega)]; exact hz_can j (by omega)⟩
      simp [z, perm, hrounds, hblk]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨pre, hpre, hpre_can⟩ := sponge_pre_ok platform w p hcan h
      obtain ⟨ch, hch, hch_can⟩ := schunk_ok platform w p hcan h
      obtain ⟨clen, hclen⟩ := sclen_ok h
      obtain ⟨ab, hab, hab_can⟩ := sponge_absorb_ok platform ch clen hch_can
      obtain ⟨rounds, hrounds, _⟩ := perm_rounds_ok platform pre ab
      obtain ⟨blk, hblk, hblk_pre, hblk_ab⟩ := write_block_ok platform pre ab rounds
      refine ⟨blk, ?_, fun j hj => by rw [hblk_pre j hj]; exact hpre_can j hj,
        fun j hj => by rw [hblk_ab j (by omega)]; exact hab_can j (by omega)⟩
      rw [hpre, bind_ok, hch, bind_ok, hclen, bind_ok, hab, bind_ok]
      unfold perm
      rw [hrounds, bind_ok, hblk]

/-- `parts w p` is total on canonical `(w, p)` and satisfies the exact `parts_ok` specification
required by `ForestInnerWF`. -/
theorem parts_ok_of_canon (platform : I1.PlatformWord64)
    (stdRI : I2.StdRangeInclusiveContains)
    (w : RW) (p : RP) (hcan : RWCanon w p) :
    ∃ pt : Parts,
      parts w p = ok pt ∧
      pt.blocks.val.length = 57 ∧
      (∀ b : Usize, b.val < 57 → rust_writer_chain w p b = ok (pt.blocks.val[b.val]!)) ∧
      (∀ b : Nat, b < 57 →
        (∀ j < 16, ((pt.blocks.val[b]!)[j]!).val < I2.pM25) ∧
        (∀ j < 8, ((pt.blocks.val[b]!)[192 + j]!).val < I2.pM25)) := by
  have h57 : (57#usize).val = 57 := rfl
  have hloop : ∃ blocks1 : alloc.vec.Vec (Array U32 256#usize),
      parts_loop w p (alloc.vec.Vec.with_capacity (Array U32 256#usize) 57#usize) 0#usize = ok blocks1 ∧
      blocks1.val.length = 57 ∧
      (∀ b : Usize, b.val < 57 → rust_writer_chain w p b = ok (blocks1.val[b.val]!)) ∧
      (∀ b : Nat, b < 57 →
        (∀ j < 16, ((blocks1.val[b]!)[j]!).val < I2.pM25) ∧
        (∀ j < 8, ((blocks1.val[b]!)[192 + j]!).val < I2.pM25)) := by
    unfold parts_loop
    exact I2.loop_ok_inv30
      (fun st : (alloc.vec.Vec (Array U32 256#usize)) × Usize =>
        parts_loop.body w p st.1 st.2)
      (fun st => 57 - st.2.val)
      (fun st => st.2.val ≤ 57 ∧ st.1.val.length = st.2.val ∧
        (∀ b : Usize, b.val < st.2.val → rust_writer_chain w p b = ok (st.1.val[b.val]!)) ∧
        (∀ b : Nat, b < st.2.val →
          (∀ j < 16, ((st.1.val[b]!)[j]!).val < I2.pM25) ∧
          (∀ j < 8, ((st.1.val[b]!)[192 + j]!).val < I2.pM25)))
      (fun blks => blks.val.length = 57 ∧
        (∀ b : Usize, b.val < 57 → rust_writer_chain w p b = ok (blks.val[b.val]!)) ∧
        (∀ b : Nat, b < 57 →
          (∀ j < 16, ((blks.val[b]!)[j]!).val < I2.pM25) ∧
          (∀ j < 8, ((blks.val[b]!)[192 + j]!).val < I2.pM25)))
      (alloc.vec.Vec.with_capacity (Array U32 256#usize) 57#usize, 0#usize)
      ⟨by change 0 ≤ 57; omega, rfl,
       fun b hb => by change b.val < 0 at hb; omega,
       fun b hb => by change b < 0 at hb; omega⟩ (by
        rintro ⟨blks, h⟩ ⟨hle, hlen, hchain, hblk_can⟩
        dsimp only at hle hlen hchain hblk_can
        unfold parts_loop.body
        by_cases hlt : h.val < 57
        · have hh57 : h < 57#usize := (UScalar.lt_equiv _ _).mpr (by rw [h57]; exact hlt)
          obtain ⟨blk, hblk, hblk_pre, hblk_ab⟩ := rust_writer_chain_ok platform stdRI w p hcan h hlt
          have hpush_spec := alloc.vec.Vec.push_spec blks blk (by
            have hmax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalar.max, Usize.numBits, platform]
            omega)
          obtain ⟨blks1, hpush, hblks1_val⟩ := I2.spec_to_ok29 hpush_spec
          have hh1 : (Std.Usize.wrapping_add h 1#usize).val = h.val + 1 :=
            usize_add_one2 platform h (by omega)
          have hget_new : ∀ i : Nat, i < h.val + 1 →
              blks1.val[i]! = if i = h.val then blk else blks.val[i]! := by
            intro i hi
            rw [hblks1_val]
            by_cases hih : i = h.val
            · subst hih
              simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen]
            · simp only [hih, ↓reduceIte, List.getElem!_eq_getElem?_getD,
                List.getElem?_append_left (by omega : i < blks.val.length)]
          refine ⟨.cont (blks1, Std.Usize.wrapping_add h 1#usize), ?_,
            ⟨by dsimp only; omega,
             by dsimp only; rw [hblks1_val, List.length_append, hlen, hh1]; rfl,
             fun b hb => by
               dsimp only at hb; rw [hh1] at hb
               rw [hget_new b.val hb]
               by_cases hbh : b.val = h.val
               · rw [if_pos hbh]
                 have hbeq : b = h := UScalar.eq_of_val_eq hbh
                 rw [hbeq]; exact hblk
               · rw [if_neg hbh]
                 exact hchain b (by omega),
             fun b hb => by
               dsimp only at hb; rw [hh1] at hb
               rw [hget_new b hb]
               by_cases hbh : b = h.val
               · rw [if_pos hbh]; exact ⟨hblk_pre, hblk_ab⟩
               · rw [if_neg hbh]; exact hblk_can b (by omega)⟩,
            by dsimp only; omega⟩
          rw [if_pos hh57, hblk, bind_ok, hpush, bind_ok]
          simp only [lift, bind_ok]
        · have hnlt : ¬ h < 57#usize := fun hlt' => hlt (by have := (UScalar.lt_equiv _ _).mp hlt'; rw [h57] at this; exact this)
          have hh57_eq : h.val = 57 := by omega
          rw [hh57_eq] at hlen hchain hblk_can
          exact ⟨.done blks, by rw [if_neg hnlt], ⟨hlen, hchain, hblk_can⟩⟩)
  obtain ⟨blocks1, hblocks1, hlen, hchain, hblk_can⟩ := hloop
  obtain ⟨cur, l, r, hpa⟩ := path_arrays_ok platform w p hcan
  obtain ⟨path_blk, hpath⟩ := write_path_block_ok platform w.bits cur l r
  obtain ⟨in_r, hin_r⟩ := in_rec_ok w
  obtain ⟨out_r, hout_r⟩ := out_rec_ok platform w p hcan
  obtain ⟨aux_blk, haux⟩ := write_aux_block_ok platform
    (Array.make 3#usize [w.input_value, w.output_value, w.change_value]) in_r out_r
  refine ⟨{ blocks := blocks1, path := path_blk, aux := aux_blk }, ?_, hlen, hchain, hblk_can⟩
  unfold parts
  simp [hblocks1, hpa, hpath, hin_r, hout_r, haux]

#print axioms inv_r_ok
#print axioms write_aux_block_ok
#print axioms write_path_block_ok
#print axioms rust_writer_chain_ok
#print axioms parts_ok_of_canon
end PTOP.R2L.Inhab2
end
