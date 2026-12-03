import R2LInhab2Std

noncomputable section
namespace PTOP.R2L.Inhab2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_copy_builder
open PTOP.R2L.Inhab
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] Classical.propDecidable

/-! ### Basic Usize/U64/Array helpers -/

theorem usize_wrap_add_val2 (platform : I1.PlatformWord64) (x y : Usize)
    (h : x.val + y.val < 2 ^ 64) :
    (Std.Usize.wrapping_add x y).val = x.val + y.val := by
  change (x.bv + y.bv).toNat = x.val + y.val
  rw [BitVec.toNat_add, UScalar.bv_toNat, UScalar.bv_toNat, platform, Nat.mod_eq_of_lt h]

theorem usize_add_one2 (platform : I1.PlatformWord64) (x : Usize) (hx : x.val < 100000) :
    (Std.Usize.wrapping_add x 1#usize).val = x.val + 1 := by
  have h1 : (1#usize).val = 1 := rfl
  rw [usize_wrap_add_val2 platform x 1#usize (by rw [h1]; omega), h1]

theorem usize_add_lit2 (platform : I1.PlatformWord64) (x c : Usize) (k : Nat)
    (hc : c.val = k) (h : x.val + k < 2 ^ 64) :
    (Std.Usize.wrapping_add x c).val = x.val + k := by
  rw [usize_wrap_add_val2 platform x c (by rw [hc]; exact h), hc]

theorem usize_lit_add2 (platform : I1.PlatformWord64) (c x : Usize) (k : Nat)
    (hc : c.val = k) (h : k + x.val < 2 ^ 64) :
    (Std.Usize.wrapping_add c x).val = k + x.val := by
  rw [usize_wrap_add_val2 platform c x (by rw [hc]; exact h), hc]

theorem usize_wrap_mul_val2 (platform : I1.PlatformWord64) (x y : Usize)
    (h : x.val * y.val < 2 ^ 64) :
    (Std.Usize.wrapping_mul x y).val = x.val * y.val := by
  change (x.bv * y.bv).toNat = x.val * y.val
  rw [BitVec.toNat_mul, UScalar.bv_toNat, UScalar.bv_toNat, platform, Nat.mod_eq_of_lt h]

theorem usize_lit_mul2 (platform : I1.PlatformWord64) (c x : Usize) (k : Nat)
    (hc : c.val = k) (h : k * x.val < 2 ^ 64) :
    (Std.Usize.wrapping_mul c x).val = k * x.val := by
  rw [usize_wrap_mul_val2 platform c x (by rw [hc]; exact h), hc]

theorem usize_wrap_sub_val2 (x y : Usize) (h : y.val ≤ x.val) :
    (Std.Usize.wrapping_sub x y).val = x.val - y.val := by
  change (x.bv - y.bv).toNat = x.val - y.val
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, UScalar.bv_toNat, UScalar.bv_toNat]; exact h),
    UScalar.bv_toNat, UScalar.bv_toNat]

theorem usize_sub_lit2 (x c : Usize) (k : Nat) (hc : c.val = k) (h : k ≤ x.val) :
    (Std.Usize.wrapping_sub x c).val = x.val - k := by
  rw [usize_wrap_sub_val2 x c (by rw [hc]; exact h), hc]

theorem u64_rem_ok2 (x y : U64) (hy : 0 < y.val) :
    ∃ r : U64, x % y = ok r ∧ r.val = x.val % y.val :=
  I2.spec_to_ok29 (UScalar.rem_spec (x := x) (y := y) (by omega))

theorem usize_rem_ok2 (x y : Usize) (hy : 0 < y.val) :
    ∃ r : Usize, x % y = ok r ∧ r.val = x.val % y.val :=
  I2.spec_to_ok29 (UScalar.rem_spec (x := x) (y := y) (by omega))

theorem poseidon_cast_P_val :
    (UScalar.cast .U64 aspis_r0_poseidon_copy.P).val = 2147483647 := by
  unfold aspis_r0_poseidon_copy.P
  decide

theorem u64_rem_poseidon_P_ok (x : U64) :
    ∃ r : U64, x % UScalar.cast .U64 aspis_r0_poseidon_copy.P = ok r ∧ r.val < I2.pM25 := by
  obtain ⟨r, hr, hrv⟩ := u64_rem_ok2 x (UScalar.cast .U64 aspis_r0_poseidon_copy.P)
    (by rw [poseidon_cast_P_val]; omega)
  refine ⟨r, hr, ?_⟩
  rw [hrv, poseidon_cast_P_val]
  exact Nat.mod_lt _ (by decide)

theorem array_upd_get_eq {α : Type} [Inhabited α] {n : Usize}
    (a b : Array α n) (i : Usize) (v : α)
    (hi : i.val < n.val) (hupd : Array.update a i v = ok b) :
    ∀ k : Nat, k < n.val → b[k]! = if k = i.val then v else a[k]! := by
  have hl : a.val.length = n.val := a.property
  obtain ⟨out, hout, houtset⟩ := I2.spec_to_ok29 (Array.update_spec a i v (by simp [hl, hi]))
  have hbo : b = out := Result.ok_injective (hupd.symm.trans hout)
  subst hbo
  subst houtset
  intro k hk
  simp only [Array.getElem!_Nat_eq, Array.set_val_eq]
  by_cases hki : k = i.val
  · subst hki
    simp only [↓reduceIte, List.getElem!_eq_getElem?_getD,
      List.getElem?_set_self (by omega : i.val < a.val.length), Option.getD_some]
  · simp only [hki, ↓reduceIte, List.getElem!_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm hki)]

theorem array_repeat_get {α : Type} [Inhabited α] (n : Usize) (v : α)
    (k : Nat) (hk : k < n.val) :
    (Array.repeat n v)[k]! = v := by
  rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD]
  simp only [Array.repeat, Array.from_val, List.getElem?_replicate, hk, ↓reduceIte, Option.getD_some]

/-! ### `aspis_r0_poseidon_copy` totality -/

theorem poseidon_m31_add_ok (a b : U32) :
    ∃ r, aspis_r0_poseidon_copy.m31_add a b = ok r := by
  unfold aspis_r0_poseidon_copy.m31_add
  obtain ⟨r, hr, _⟩ := u64_rem_poseidon_P_ok
    (Std.U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  exact ⟨UScalar.cast .U32 r, by simp only [lift, bind_ok]; rw [hr, bind_ok]⟩

theorem poseidon_m31_mul_ok (a b : U32) :
    ∃ r, aspis_r0_poseidon_copy.m31_mul a b = ok r := by
  unfold aspis_r0_poseidon_copy.m31_mul
  obtain ⟨r, hr, _⟩ := u64_rem_poseidon_P_ok
    (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  exact ⟨UScalar.cast .U32 r, by simp only [lift, bind_ok]; rw [hr, bind_ok]⟩

theorem poseidon_pow5_ok (x : U32) :
    ∃ r, aspis_r0_poseidon_copy.pow5 x = ok r := by
  unfold aspis_r0_poseidon_copy.pow5
  obtain ⟨s, hs⟩ := poseidon_m31_mul_ok x x
  obtain ⟨q, hq⟩ := poseidon_m31_mul_ok s s
  obtain ⟨r, hr⟩ := poseidon_m31_mul_ok q x
  exact ⟨r, by rw [hs, bind_ok, hq, bind_ok, hr]⟩

theorem poseidon_mat4_ok (a b c d : U32) :
    ∃ m, aspis_r0_poseidon_copy.mat4 a b c d = ok m := by
  unfold aspis_r0_poseidon_copy.mat4
  let a1 := UScalar.cast .U64 a
  let b1 := UScalar.cast .U64 b
  let c1 := UScalar.cast .U64 c
  let d1 := UScalar.cast .U64 d
  obtain ⟨r0, hr0, _⟩ := u64_rem_poseidon_P_ok
    (Std.U64.wrapping_add (Std.U64.wrapping_add
      (Std.U64.wrapping_add (Std.U64.wrapping_mul 2#u64 a1) (Std.U64.wrapping_mul 3#u64 b1)) c1) d1)
  obtain ⟨r1, hr1, _⟩ := u64_rem_poseidon_P_ok
    (Std.U64.wrapping_add (Std.U64.wrapping_add
      (Std.U64.wrapping_add a1 (Std.U64.wrapping_mul 2#u64 b1)) (Std.U64.wrapping_mul 3#u64 c1)) d1)
  obtain ⟨r2, hr2, _⟩ := u64_rem_poseidon_P_ok
    (Std.U64.wrapping_add (Std.U64.wrapping_add
      (Std.U64.wrapping_add a1 b1) (Std.U64.wrapping_mul 2#u64 c1)) (Std.U64.wrapping_mul 3#u64 d1))
  obtain ⟨r3, hr3, _⟩ := u64_rem_poseidon_P_ok
    (Std.U64.wrapping_add (Std.U64.wrapping_add
      (Std.U64.wrapping_add (Std.U64.wrapping_mul 3#u64 a1) b1) c1) (Std.U64.wrapping_mul 2#u64 d1))
  refine ⟨Array.make 4#usize [UScalar.cast .U32 r0, UScalar.cast .U32 r1,
    UScalar.cast .U32 r2, UScalar.cast .U32 r3], ?_⟩
  simp only [lift, bind_ok]
  rw [hr0, bind_ok, hr1, bind_ok, hr2, bind_ok, hr3, bind_ok]

theorem poseidon_ext_groups_ok (platform : I1.PlatformWord64) (state : Array U32 16#usize) :
    ∃ out, aspis_r0_poseidon_copy.ext_groups state = ok out := by
  have h4 : (4#usize).val = 4 := rfl
  have h16 : (16#usize).val = 16 := rfl
  unfold aspis_r0_poseidon_copy.ext_groups aspis_r0_poseidon_copy.ext_groups_loop
  obtain ⟨out, hout, _⟩ := I2.loop_ok_inv30
    (fun st : (Array U32 16#usize) × Usize =>
      aspis_r0_poseidon_copy.ext_groups_loop.body state st.1 st.2)
    (fun st => 4 - st.2.val)
    (fun st => st.2.val ≤ 4) (fun _ => True)
    (Array.repeat 16#usize 0#u32, 0#usize) (by change 0 ≤ 4; omega) (by
      rintro ⟨out, g⟩ hg
      dsimp only at hg
      unfold aspis_r0_poseidon_copy.ext_groups_loop.body
      by_cases hlt : g.val < 4
      · have hg4 : g < 4#usize := (UScalar.lt_equiv _ _).mpr (by rw [h4]; exact hlt)
        have hm : (Std.Usize.wrapping_mul 4#usize g).val = 4 * g.val :=
          usize_lit_mul2 platform 4#usize g 4 rfl (by omega)
        have ha1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 1#usize).val = 4 * g.val + 1 := by
          rw [usize_add_one2 platform _ (by rw [hm]; omega), hm]
        have ha2 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 2#usize).val = 4 * g.val + 2 := by
          rw [usize_add_lit2 platform _ 2#usize 2 rfl (by rw [hm]; omega), hm]
        have ha3 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 3#usize).val = 4 * g.val + 3 := by
          rw [usize_add_lit2 platform _ 3#usize 3 rfl (by rw [hm]; omega), hm]
        have hi0 := I2.idx_ok29 state (Std.Usize.wrapping_mul 4#usize g) (by rw [h16, hm]; omega)
        have hi1 := I2.idx_ok29 state (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 1#usize) (by rw [h16, ha1]; omega)
        have hi2 := I2.idx_ok29 state (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 2#usize) (by rw [h16, ha2]; omega)
        have hi3 := I2.idx_ok29 state (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 3#usize) (by rw [h16, ha3]; omega)
        obtain ⟨m, hm_ok⟩ := poseidon_mat4_ok
          (state[(Std.Usize.wrapping_mul 4#usize g).val]!)
          (state[(Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 1#usize).val]!)
          (state[(Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 2#usize).val]!)
          (state[(Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 3#usize).val]!)
        have hm0 := I2.idx_ok29 m 0#usize (by decide)
        have hm1 := I2.idx_ok29 m 1#usize (by decide)
        have hm2 := I2.idx_ok29 m 2#usize (by decide)
        have hm3 := I2.idx_ok29 m 3#usize (by decide)
        obtain ⟨o1, ho1⟩ := I2.upd_ex29 out (Std.Usize.wrapping_mul 4#usize g) (m[(0#usize).val]!) (by rw [h16, hm]; omega)
        obtain ⟨o2, ho2⟩ := I2.upd_ex29 o1 (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 1#usize) (m[(1#usize).val]!) (by rw [h16, ha1]; omega)
        obtain ⟨o3, ho3⟩ := I2.upd_ex29 o2 (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 2#usize) (m[(2#usize).val]!) (by rw [h16, ha2]; omega)
        obtain ⟨o4, ho4⟩ := I2.upd_ex29 o3 (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 3#usize) (m[(3#usize).val]!) (by rw [h16, ha3]; omega)
        have hg1 : (Std.Usize.wrapping_add g 1#usize).val = g.val + 1 :=
          usize_add_one2 platform g (by omega)
        refine ⟨.cont (o4, Std.Usize.wrapping_add g 1#usize), ?_, by dsimp only; omega, by dsimp only; omega⟩
        rw [if_pos hg4]
        simp only [lift, bind_ok]
        rw [hi0, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3, bind_ok, hm_ok, bind_ok,
          hm0, bind_ok, ho1, bind_ok, hm1, bind_ok, ho2, bind_ok,
          hm2, bind_ok, ho3, bind_ok, hm3, bind_ok, ho4, bind_ok]
      · have hng4 : ¬ g < 4#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h4] at this; exact this)
        exact ⟨.done out, by rw [if_neg hng4], trivial⟩)
  exact ⟨out, hout⟩

theorem poseidon_ext_sums_ok (platform : I1.PlatformWord64) (grouped : Array U32 16#usize) :
    ∃ sums, aspis_r0_poseidon_copy.ext_sums grouped = ok sums := by
  have h4 : (4#usize).val = 4 := rfl
  have h16 : (16#usize).val = 16 := rfl
  unfold aspis_r0_poseidon_copy.ext_sums aspis_r0_poseidon_copy.ext_sums_loop
  obtain ⟨sums, hsums, _⟩ := I2.loop_ok_inv30
    (fun st : (Array U32 4#usize) × Usize =>
      aspis_r0_poseidon_copy.ext_sums_loop.body grouped st.1 st.2)
    (fun st => 4 - st.2.val) (fun st => st.2.val ≤ 4) (fun _ => True)
    (Array.repeat 4#usize 0#u32, 0#usize) (by change 0 ≤ 4; omega) (by
      rintro ⟨sums, col⟩ hcol
      dsimp only at hcol
      unfold aspis_r0_poseidon_copy.ext_sums_loop.body
      by_cases hlt : col.val < 4
      · have hc4 : col < 4#usize := (UScalar.lt_equiv _ _).mpr (by rw [h4]; exact hlt)
        have ha4 : (Std.Usize.wrapping_add 4#usize col).val = 4 + col.val :=
          usize_lit_add2 platform 4#usize col 4 rfl (by omega)
        have ha8 : (Std.Usize.wrapping_add 8#usize col).val = 8 + col.val :=
          usize_lit_add2 platform 8#usize col 8 rfl (by omega)
        have ha12 : (Std.Usize.wrapping_add 12#usize col).val = 12 + col.val :=
          usize_lit_add2 platform 12#usize col 12 rfl (by omega)
        have hi0 := I2.idx_ok29 grouped col (by rw [h16]; omega)
        have hi1 := I2.idx_ok29 grouped (Std.Usize.wrapping_add 4#usize col) (by rw [h16, ha4]; omega)
        have hi2 := I2.idx_ok29 grouped (Std.Usize.wrapping_add 8#usize col) (by rw [h16, ha8]; omega)
        have hi3 := I2.idx_ok29 grouped (Std.Usize.wrapping_add 12#usize col) (by rw [h16, ha12]; omega)
        let s := Std.U64.wrapping_add
          (Std.U64.wrapping_add
            (Std.U64.wrapping_add (UScalar.cast .U64 (grouped[col.val]!))
              (UScalar.cast .U64 (grouped[(Std.Usize.wrapping_add 4#usize col).val]!)))
            (UScalar.cast .U64 (grouped[(Std.Usize.wrapping_add 8#usize col).val]!)))
          (UScalar.cast .U64 (grouped[(Std.Usize.wrapping_add 12#usize col).val]!))
        obtain ⟨r, hr, _⟩ := u64_rem_poseidon_P_ok s
        obtain ⟨sums1, hupd⟩ := I2.upd_ex29 sums col (UScalar.cast .U32 r) (by rw [h4]; exact hlt)
        have hc1 : (Std.Usize.wrapping_add col 1#usize).val = col.val + 1 :=
          usize_add_one2 platform col (by omega)
        refine ⟨.cont (sums1, Std.Usize.wrapping_add col 1#usize), ?_, by dsimp only; omega, by dsimp only; omega⟩
        rw [if_pos hc4]
        simp only [lift, bind_ok]
        rw [hi0, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3, bind_ok, hr, bind_ok, hupd, bind_ok]
      · have hnc4 : ¬ col < 4#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h4] at this; exact this)
        exact ⟨.done sums, by rw [if_neg hnc4], trivial⟩)
  exact ⟨sums, hsums⟩

theorem poseidon_ext_add_ok (platform : I1.PlatformWord64)
    (grouped : Array U32 16#usize) (sums : Array U32 4#usize) :
    ∃ out, aspis_r0_poseidon_copy.ext_add grouped sums = ok out := by
  have h4 : (4#usize).val = 4 := rfl
  have h16 : (16#usize).val = 16 := rfl
  unfold aspis_r0_poseidon_copy.ext_add aspis_r0_poseidon_copy.ext_add_loop
  obtain ⟨out, hout, _⟩ := I2.loop_ok_inv30
    (fun st : (Array U32 16#usize) × Usize =>
      aspis_r0_poseidon_copy.ext_add_loop.body grouped sums st.1 st.2)
    (fun st => 16 - st.2.val) (fun st => st.2.val ≤ 16) (fun _ => True)
    (Array.repeat 16#usize 0#u32, 0#usize) (by change 0 ≤ 16; omega) (by
      rintro ⟨out, i⟩ hi
      dsimp only at hi
      unfold aspis_r0_poseidon_copy.ext_add_loop.body
      by_cases hlt : i.val < 16
      · have hi16 : i < 16#usize := (UScalar.lt_equiv _ _).mpr (by rw [h16]; exact hlt)
        have hidx1 := I2.idx_ok29 grouped i (by rw [h16]; exact hlt)
        obtain ⟨r, hr, hrv⟩ := usize_rem_ok2 i 4#usize (by rw [h4]; omega)
        have hidx2 := I2.idx_ok29 sums r (by rw [h4, hrv]; exact Nat.mod_lt _ (by omega))
        obtain ⟨v, hv⟩ := poseidon_m31_add_ok (grouped[i.val]!) (sums[r.val]!)
        obtain ⟨out1, hupd⟩ := I2.upd_ex29 out i v (by rw [h16]; exact hlt)
        have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          usize_add_one2 platform i (by omega)
        refine ⟨.cont (out1, Std.Usize.wrapping_add i 1#usize), ?_, by dsimp only; omega, by dsimp only; omega⟩
        rw [if_pos hi16]
        simp only [lift, bind_ok]
        rw [hidx1, bind_ok, hr, bind_ok, hidx2, bind_ok, hv, bind_ok, hupd, bind_ok]
      · have hni16 : ¬ i < 16#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h16] at this; exact this)
        exact ⟨.done out, by rw [if_neg hni16], trivial⟩)
  exact ⟨out, hout⟩

theorem poseidon_external_linear_ok (platform : I1.PlatformWord64) (state : Array U32 16#usize) :
    ∃ out, aspis_r0_poseidon_copy.external_linear state = ok out := by
  unfold aspis_r0_poseidon_copy.external_linear
  obtain ⟨g, hg⟩ := poseidon_ext_groups_ok platform state
  obtain ⟨s, hs⟩ := poseidon_ext_sums_ok platform g
  obtain ⟨o, ho⟩ := poseidon_ext_add_ok platform g s
  exact ⟨o, by rw [hg, bind_ok, hs, bind_ok, ho]⟩

theorem poseidon_int_part_sum_ok (platform : I1.PlatformWord64) (state : Array U32 16#usize) :
    ∃ r, aspis_r0_poseidon_copy.int_part_sum state = ok r := by
  have h16 : (16#usize).val = 16 := rfl
  unfold aspis_r0_poseidon_copy.int_part_sum aspis_r0_poseidon_copy.int_part_sum_loop
  obtain ⟨acc, hacc, _⟩ := I2.loop_ok_inv30
    (fun st : U64 × Usize =>
      aspis_r0_poseidon_copy.int_part_sum_loop.body state st.1 st.2)
    (fun st => 16 - st.2.val) (fun st => st.2.val ≤ 16) (fun _ => True)
    (0#u64, 1#usize) (by change 1 ≤ 16; omega) (by
      rintro ⟨acc, i⟩ hi
      dsimp only at hi
      unfold aspis_r0_poseidon_copy.int_part_sum_loop.body
      by_cases hlt : i.val < 16
      · have hi16 : i < 16#usize := (UScalar.lt_equiv _ _).mpr (by rw [h16]; exact hlt)
        have hidx := I2.idx_ok29 state i (by rw [h16]; exact hlt)
        have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          usize_add_one2 platform i (by omega)
        refine ⟨.cont (Std.U64.wrapping_add acc (UScalar.cast .U64 (state[i.val]!)),
          Std.Usize.wrapping_add i 1#usize), ?_, by dsimp only; omega, by dsimp only; omega⟩
        rw [if_pos hi16, hidx, bind_ok]; simp only [lift, bind_ok]
      · have hni16 : ¬ i < 16#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h16] at this; exact this)
        exact ⟨.done acc, by rw [if_neg hni16], trivial⟩)
  obtain ⟨r, hr, _⟩ := u64_rem_poseidon_P_ok acc
  exact ⟨UScalar.cast .U32 r, by rw [hacc, bind_ok]; simp only [lift, bind_ok]; rw [hr, bind_ok]⟩

theorem poseidon_internal_linear_ok (platform : I1.PlatformWord64)
    (state : Array U32 16#usize) (shifts : Array U32 15#usize) :
    ∃ out, aspis_r0_poseidon_copy.internal_linear state shifts = ok out := by
  have h15 : (15#usize).val = 15 := rfl
  have h16 : (16#usize).val = 16 := rfl
  unfold aspis_r0_poseidon_copy.internal_linear aspis_r0_poseidon_copy.internal_linear_loop
  obtain ⟨part, hpart⟩ := poseidon_int_part_sum_ok platform state
  have hidx0 := I2.idx_ok29 state 0#usize (by decide)
  obtain ⟨full, hfull⟩ := poseidon_m31_add_ok part (state[(0#usize).val]!)
  obtain ⟨r0, hr0, _⟩ := u64_rem_poseidon_P_ok
    (Std.U64.wrapping_sub
      (Std.U64.wrapping_add (UScalar.cast .U64 part) (UScalar.cast .U64 aspis_r0_poseidon_copy.P))
      (UScalar.cast .U64 (state[(0#usize).val]!)))
  obtain ⟨a0, ha0⟩ := I2.upd_ex29 (Array.repeat 16#usize 0#u32) 0#usize (UScalar.cast .U32 r0) (by decide)
  obtain ⟨out, hout, _⟩ := I2.loop_ok_inv30
    (fun st : (Array U32 16#usize) × Usize =>
      aspis_r0_poseidon_copy.internal_linear_loop.body state shifts full st.1 st.2)
    (fun st => 16 - st.2.val) (fun st => 1 ≤ st.2.val ∧ st.2.val ≤ 16) (fun _ => True)
    (a0, 1#usize) ⟨by change 1 ≤ 1; omega, by change 1 ≤ 16; omega⟩ (by
      rintro ⟨out, i⟩ ⟨hge1, hle16⟩
      dsimp only at hge1 hle16
      unfold aspis_r0_poseidon_copy.internal_linear_loop.body
      by_cases hlt : i.val < 16
      · have hi16 : i < 16#usize := (UScalar.lt_equiv _ _).mpr (by rw [h16]; exact hlt)
        have hidx1 := I2.idx_ok29 state i (by rw [h16]; exact hlt)
        have hsub1 : (Std.Usize.wrapping_sub i 1#usize).val = i.val - 1 :=
          usize_sub_lit2 i 1#usize 1 rfl (by omega)
        have hidx2 := I2.idx_ok29 shifts (Std.Usize.wrapping_sub i 1#usize) (by rw [h15, hsub1]; omega)
        obtain ⟨r, hr, _⟩ := u64_rem_poseidon_P_ok
          (Std.U64.wrapping_add (UScalar.cast .U64 full)
            (Std.U64.wrapping_shl (UScalar.cast .U64 (state[i.val]!))
              (shifts[(Std.Usize.wrapping_sub i 1#usize).val]!)))
        obtain ⟨out1, hupd⟩ := I2.upd_ex29 out i (UScalar.cast .U32 r) (by rw [h16]; exact hlt)
        have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          usize_add_one2 platform i (by omega)
        refine ⟨.cont (out1, Std.Usize.wrapping_add i 1#usize), ?_,
          ⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
        rw [if_pos hi16]
        simp only [lift, bind_ok]
        rw [hidx1, bind_ok, hidx2, bind_ok, hr, bind_ok, hupd, bind_ok]
      · have hni16 : ¬ i < 16#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h16] at this; exact this)
        exact ⟨.done out, by rw [if_neg hni16], trivial⟩)
  refine ⟨out, ?_⟩
  rw [hpart, bind_ok, hidx0, bind_ok, hfull, bind_ok]
  simp only [lift, bind_ok]
  rw [hr0, bind_ok, ha0, bind_ok]
  exact hout

theorem poseidon_sbox_full_ok (platform : I1.PlatformWord64)
    (state c : Array U32 16#usize) :
    ∃ out, aspis_r0_poseidon_copy.sbox_full state c = ok out := by
  have h16 : (16#usize).val = 16 := rfl
  unfold aspis_r0_poseidon_copy.sbox_full aspis_r0_poseidon_copy.sbox_full_loop
  obtain ⟨out, hout, _⟩ := I2.loop_ok_inv30
    (fun st : (Array U32 16#usize) × Usize =>
      aspis_r0_poseidon_copy.sbox_full_loop.body state c st.1 st.2)
    (fun st => 16 - st.2.val) (fun st => st.2.val ≤ 16) (fun _ => True)
    (Array.repeat 16#usize 0#u32, 0#usize) (by change 0 ≤ 16; omega) (by
      rintro ⟨out, i⟩ hi
      dsimp only at hi
      unfold aspis_r0_poseidon_copy.sbox_full_loop.body
      by_cases hlt : i.val < 16
      · have hi16 : i < 16#usize := (UScalar.lt_equiv _ _).mpr (by rw [h16]; exact hlt)
        have hidx1 := I2.idx_ok29 state i (by rw [h16]; exact hlt)
        have hidx2 := I2.idx_ok29 c i (by rw [h16]; exact hlt)
        obtain ⟨a, ha⟩ := poseidon_m31_add_ok (state[i.val]!) (c[i.val]!)
        obtain ⟨p, hp⟩ := poseidon_pow5_ok a
        obtain ⟨out1, hupd⟩ := I2.upd_ex29 out i p (by rw [h16]; exact hlt)
        have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          usize_add_one2 platform i (by omega)
        refine ⟨.cont (out1, Std.Usize.wrapping_add i 1#usize), ?_, by dsimp only; omega, by dsimp only; omega⟩
        rw [if_pos hi16, hidx1, bind_ok, hidx2, bind_ok, ha, bind_ok, hp, bind_ok, hupd, bind_ok]
        simp only [lift, bind_ok]
      · have hni16 : ¬ i < 16#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h16] at this; exact this)
        exact ⟨.done out, by rw [if_neg hni16], trivial⟩)
  exact ⟨out, hout⟩

theorem poseidon_full_round_ok (platform : I1.PlatformWord64)
    (state c : Array U32 16#usize) :
    ∃ out, aspis_r0_poseidon_copy.full_round state c = ok out := by
  unfold aspis_r0_poseidon_copy.full_round
  obtain ⟨a, ha⟩ := poseidon_sbox_full_ok platform state c
  obtain ⟨b, hb⟩ := poseidon_external_linear_ok platform a
  exact ⟨b, by rw [ha, bind_ok, hb]⟩

theorem poseidon_internal_round_ok (platform : I1.PlatformWord64)
    (state : Array U32 16#usize) (c0 : U32) (shifts : Array U32 15#usize) :
    ∃ out, aspis_r0_poseidon_copy.internal_round state c0 shifts = ok out := by
  unfold aspis_r0_poseidon_copy.internal_round
  have hidx0 := I2.idx_ok29 state 0#usize (by decide)
  obtain ⟨a, ha⟩ := poseidon_m31_add_ok (state[(0#usize).val]!) c0
  obtain ⟨p, hp⟩ := poseidon_pow5_ok a
  obtain ⟨st1, hst1⟩ := I2.upd_ex29 state 0#usize p (by decide)
  obtain ⟨out, hout⟩ := poseidon_internal_linear_ok platform st1 shifts
  exact ⟨out, by rw [hidx0, bind_ok, ha, bind_ok, hp, bind_ok, hst1, bind_ok, hout]⟩

theorem poseidon_absorb_into_ok (platform : I1.PlatformWord64)
    (pre absorb : Array U32 16#usize) :
    ∃ out, aspis_r0_poseidon_copy.absorb_into pre absorb = ok out := by
  have h8 : (8#usize).val = 8 := rfl
  have h16 : (16#usize).val = 16 := rfl
  unfold aspis_r0_poseidon_copy.absorb_into aspis_r0_poseidon_copy.absorb_into_loop
  obtain ⟨out, hout, _⟩ := I2.loop_ok_inv30
    (fun st : (Array U32 16#usize) × Usize =>
      aspis_r0_poseidon_copy.absorb_into_loop.body pre absorb st.1 st.2)
    (fun st => 8 - st.2.val) (fun st => st.2.val ≤ 8) (fun _ => True)
    (pre, 0#usize) (by change 0 ≤ 8; omega) (by
      rintro ⟨out, i⟩ hi
      dsimp only at hi
      unfold aspis_r0_poseidon_copy.absorb_into_loop.body
      by_cases hlt : i.val < 8
      · have hi8 : i < 8#usize := (UScalar.lt_equiv _ _).mpr (by rw [h8]; exact hlt)
        have hidx1 := I2.idx_ok29 pre i (by rw [h16]; omega)
        have hidx2 := I2.idx_ok29 absorb i (by rw [h16]; omega)
        obtain ⟨v, hv⟩ := poseidon_m31_add_ok (pre[i.val]!) (absorb[i.val]!)
        obtain ⟨out1, hupd⟩ := I2.upd_ex29 out i v (by rw [h16]; omega)
        have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          usize_add_one2 platform i (by omega)
        refine ⟨.cont (out1, Std.Usize.wrapping_add i 1#usize), ?_, by dsimp only; omega, by dsimp only; omega⟩
        rw [if_pos hi8, hidx1, bind_ok, hidx2, bind_ok, hv, bind_ok, hupd, bind_ok]
        simp only [lift, bind_ok]
      · have hni8 : ¬ i < 8#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h8] at this; exact this)
        exact ⟨.done out, by rw [if_neg hni8], trivial⟩)
  exact ⟨out, hout⟩

theorem poseidon_leading_pair_ok (platform : I1.PlatformWord64)
    (pre absorb c0 c1 : Array U32 16#usize) :
    ∃ out, aspis_r0_poseidon_copy.leading_pair pre absorb c0 c1 = ok out := by
  unfold aspis_r0_poseidon_copy.leading_pair
  obtain ⟨a, ha⟩ := poseidon_absorb_into_ok platform pre absorb
  obtain ⟨s, hs⟩ := poseidon_external_linear_ok platform a
  obtain ⟨a1, ha1⟩ := poseidon_full_round_ok platform s c0
  obtain ⟨a2, ha2⟩ := poseidon_full_round_ok platform a1 c1
  exact ⟨a2, by rw [ha, bind_ok, hs, bind_ok, ha1, bind_ok, ha2]⟩

theorem poseidon_apply_round_ok (platform : I1.PlatformWord64)
    (state : Array U32 16#usize) (round : Usize) (hr : round.val < 22) :
    ∃ out, aspis_r0_poseidon_copy.apply_round state round = ok out := by
  have h4 : (4#usize).val = 4 := rfl
  have h14 : (14#usize).val = 14 := rfl
  have h18 : (18#usize).val = 18 := rfl
  unfold aspis_r0_poseidon_copy.apply_round
  by_cases hlt4 : round.val < 4
  · have hr4 : round < 4#usize := (UScalar.lt_equiv _ _).mpr (by rw [h4]; exact hlt4)
    have hidx := I2.idx_ok29 aspis_r0_poseidon_copy.EXTERNAL_INITIAL round (by rw [h4]; exact hlt4)
    obtain ⟨out, hout⟩ := poseidon_full_round_ok platform state
      (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[round.val]!)
    exact ⟨out, by rw [if_pos hr4, hidx, bind_ok, hout]⟩
  · have hnr4 : ¬ round < 4#usize := fun h => hlt4 (by have := (UScalar.lt_equiv _ _).mp h; rw [h4] at this; exact this)
    by_cases hlt18 : round.val < 18
    · have hr18 : round < 18#usize := (UScalar.lt_equiv _ _).mpr (by rw [h18]; exact hlt18)
      have hsub4 : (Std.Usize.wrapping_sub round 4#usize).val = round.val - 4 :=
        usize_sub_lit2 round 4#usize 4 rfl (by omega)
      have hidx := I2.idx_ok29 aspis_r0_poseidon_copy.INTERNAL (Std.Usize.wrapping_sub round 4#usize)
        (by rw [h14, hsub4]; omega)
      obtain ⟨out, hout⟩ := poseidon_internal_round_ok platform state
        (aspis_r0_poseidon_copy.INTERNAL[(Std.Usize.wrapping_sub round 4#usize).val]!)
        aspis_r0_poseidon_copy.INTERNAL_SHIFTS
      exact ⟨out, by rw [if_neg hnr4, if_pos hr18]; simp only [lift, bind_ok]; rw [hidx, bind_ok, hout]⟩
    · have hnr18 : ¬ round < 18#usize := fun h => hlt18 (by have := (UScalar.lt_equiv _ _).mp h; rw [h18] at this; exact this)
      have hsub18 : (Std.Usize.wrapping_sub round 18#usize).val = round.val - 18 :=
        usize_sub_lit2 round 18#usize 18 rfl (by omega)
      have hidx := I2.idx_ok29 aspis_r0_poseidon_copy.EXTERNAL_FINAL (Std.Usize.wrapping_sub round 18#usize)
        (by rw [h4, hsub18]; omega)
      obtain ⟨out, hout⟩ := poseidon_full_round_ok platform state
        (aspis_r0_poseidon_copy.EXTERNAL_FINAL[(Std.Usize.wrapping_sub round 18#usize).val]!)
      exact ⟨out, by rw [if_neg hnr4, if_neg hnr18]; simp only [lift, bind_ok]; rw [hidx, bind_ok, hout]⟩

/-- Writer-side Poseidon2 `perm_rounds` is unconditionally total and all 11×16 output words are `< pM25`. -/
theorem perm_rounds_ok (platform : I1.PlatformWord64) (pre ab : Array U32 16#usize) :
    ∃ rounds, aspis_r0_poseidon_copy.perm_rounds pre ab = ok rounds ∧
      ∀ t : Nat, t < 11 → ∀ j : Nat, j < 16 → ((rounds[t]!)[j]!).val < I2.pM25 := by
  have h11 : (11#usize).val = 11 := rfl
  have hres : ∃ rounds, aspis_r0_poseidon_copy.perm_rounds pre ab = ok rounds := by
    unfold aspis_r0_poseidon_copy.perm_rounds aspis_r0_poseidon_copy.perm_rounds_loop
    have hc0 := I2.idx_ok29 aspis_r0_poseidon_copy.EXTERNAL_INITIAL 0#usize (by decide)
    have hc1 := I2.idx_ok29 aspis_r0_poseidon_copy.EXTERNAL_INITIAL 1#usize (by decide)
    obtain ⟨st0, hst0⟩ := poseidon_leading_pair_ok platform pre ab
      (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[(0#usize).val]!)
      (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[(1#usize).val]!)
    obtain ⟨r0, hr0⟩ := I2.upd_ex29 (Array.repeat 11#usize (Array.repeat 16#usize 0#u32))
      0#usize st0 (by decide)
    obtain ⟨rounds, hrounds, _⟩ := I2.loop_ok_inv30
      (fun st : (Array (Array U32 16#usize) 11#usize) × (Array U32 16#usize) × Usize =>
        aspis_r0_poseidon_copy.perm_rounds_loop.body st.1 st.2.1 st.2.2)
      (fun st => 11 - st.2.2.val) (fun st => st.2.2.val ≤ 11) (fun _ => True)
      (r0, st0, 1#usize) (by change 1 ≤ 11; omega) (by
        rintro ⟨rounds, state, k⟩ hk
        dsimp only at hk
        unfold aspis_r0_poseidon_copy.perm_rounds_loop.body
        by_cases hlt : k.val < 11
        · have hk11 : k < 11#usize := (UScalar.lt_equiv _ _).mpr (by rw [h11]; exact hlt)
          have h2k : (Std.Usize.wrapping_mul 2#usize k).val = 2 * k.val :=
            usize_lit_mul2 platform 2#usize k 2 rfl (by omega)
          have h2k1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize k) 1#usize).val = 2 * k.val + 1 := by
            rw [usize_add_one2 platform _ (by rw [h2k]; omega), h2k]
          obtain ⟨a, ha⟩ := poseidon_apply_round_ok platform state
            (Std.Usize.wrapping_mul 2#usize k) (by rw [h2k]; omega)
          obtain ⟨st1, hst1⟩ := poseidon_apply_round_ok platform a
            (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize k) 1#usize) (by rw [h2k1]; omega)
          obtain ⟨rounds1, hupd⟩ := I2.upd_ex29 rounds k st1 (by rw [h11]; exact hlt)
          have hk1 : (Std.Usize.wrapping_add k 1#usize).val = k.val + 1 :=
            usize_add_one2 platform k (by omega)
          refine ⟨.cont (rounds1, st1, Std.Usize.wrapping_add k 1#usize), ?_,
            by dsimp only; omega, by dsimp only; omega⟩
          rw [if_pos hk11]
          simp only [lift, bind_ok]
          rw [ha, bind_ok, hst1, bind_ok, hupd, bind_ok]
        · have hnk11 : ¬ k < 11#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h11] at this; exact this)
          exact ⟨.done rounds, by rw [if_neg hnk11], trivial⟩)
    refine ⟨rounds, ?_⟩
    dsimp only
    rw [hc0, bind_ok, hc1, bind_ok, hst0, bind_ok, hr0, bind_ok]
    exact hrounds
  obtain ⟨rounds, hrounds⟩ := hres
  refine ⟨rounds, hrounds, ?_⟩
  have hmod := I2.perm_rounds_model29 platform pre ab rounds hrounds
  intro t ht j hj
  rw [hmod t ht j hj]
  exact I2.iterR_lt29 _ 0 (2 * t + 2) (by omega) j hj

/-! ### `aspis_r0_block_writer_copies` totality and canonical bounds -/

theorem bw_m31_add_ok (a b : U32) (ha : a.val < I2.pM25) (hb : b.val < I2.pM25) :
    ∃ r, aspis_r0_block_writer_copies.m31_add a b = ok r ∧ r.val < I2.pM25 := by
  have hp : aspis_r0_block_writer_copies.P.val = I2.pM25 := by
    unfold aspis_r0_block_writer_copies.P I2.pM25; decide
  unfold aspis_r0_block_writer_copies.m31_add
  set s := Std.U32.wrapping_add a b
  have hs : s.val = a.val + b.val := by
    change (a.bv + b.bv).toNat = a.val + b.val
    rw [BitVec.toNat_add, UScalar.bv_toNat, UScalar.bv_toNat]
    have hpv : I2.pM25 = 2147483647 := rfl
    rw [Nat.mod_eq_of_lt (by omega)]
  by_cases hge : s ≥ aspis_r0_block_writer_copies.P
  · have hge_nat : I2.pM25 ≤ s.val := by rw [← hp]; exact (UScalar.le_equiv _ _).mp hge
    have hsub : (Std.U32.wrapping_sub s aspis_r0_block_writer_copies.P).val = s.val - I2.pM25 := by
      change (s.bv - aspis_r0_block_writer_copies.P.bv).toNat = s.val - I2.pM25
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, UScalar.bv_toNat, UScalar.bv_toNat, hp]; exact hge_nat),
        UScalar.bv_toNat, UScalar.bv_toNat, hp]
    refine ⟨Std.U32.wrapping_sub s aspis_r0_block_writer_copies.P, ?_, by rw [hsub, hs]; omega⟩
    simp only [lift, bind_ok]
    exact if_pos hge
  · have hlt_nat : s.val < I2.pM25 := by
      rw [← hp]
      exact Nat.lt_of_not_ge (fun h => hge ((UScalar.le_equiv _ _).mpr h))
    refine ⟨s, ?_, hlt_nat⟩
    simp only [lift, bind_ok]
    exact if_neg hge

theorem node_pre_ok (platform : I1.PlatformWord64) (right : Array U32 8#usize)
    (hr : ∀ j < 8, (right[j]!).val < I2.pM25) :
    ∃ pre, aspis_r0_block_writer_copies.node_pre right = ok pre ∧
      ∀ j < 16, (pre[j]!).val < I2.pM25 := by
  have h8 : (8#usize).val = 8 := rfl
  have h16 : (16#usize).val = 16 := rfl
  have htweak : aspis_r0_block_writer_copies.TWEAK.val < I2.pM25 := by
    unfold aspis_r0_block_writer_copies.TWEAK I2.pM25; decide
  unfold aspis_r0_block_writer_copies.node_pre aspis_r0_block_writer_copies.node_pre_loop
  obtain ⟨pre1, hpre1, hpre1_canon⟩ := I2.loop_ok_inv30
    (fun st : (Array U32 16#usize) × Usize =>
      aspis_r0_block_writer_copies.node_pre_loop.body right st.1 st.2)
    (fun st => 8 - st.2.val)
    (fun st => st.2.val ≤ 8 ∧ ∀ j < 16, (st.1[j]!).val < I2.pM25)
    (fun p => ∀ j < 16, (p[j]!).val < I2.pM25)
    (Array.repeat 16#usize 0#u32, 0#usize)
    ⟨by change 0 ≤ 8; omega, fun j hj => by rw [array_repeat_get 16#usize 0#u32 j hj]; decide⟩ (by
      rintro ⟨pre, lane⟩ ⟨hle, hcan⟩
      dsimp only at hle hcan
      unfold aspis_r0_block_writer_copies.node_pre_loop.body
      by_cases hlt : lane.val < 8
      · have hl8 : lane < 8#usize := (UScalar.lt_equiv _ _).mpr (by rw [h8]; exact hlt)
        have hidx := I2.idx_ok29 right lane (by rw [h8]; exact hlt)
        have ha8 : (Std.Usize.wrapping_add 8#usize lane).val = 8 + lane.val :=
          usize_lit_add2 platform 8#usize lane 8 rfl (by omega)
        obtain ⟨pre', hupd⟩ := I2.upd_ex29 pre (Std.Usize.wrapping_add 8#usize lane)
          (right[lane.val]!) (by rw [h16, ha8]; omega)
        have hcan' : ∀ j < 16, (pre'[j]!).val < I2.pM25 := by
          intro j hj
          rw [array_upd_get_eq pre pre' _ _ (by rw [h16, ha8]; omega) hupd j hj]
          split
          · exact hr lane.val hlt
          · exact hcan j hj
        have hl1 : (Std.Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
          usize_add_one2 platform lane (by omega)
        refine ⟨.cont (pre', Std.Usize.wrapping_add lane 1#usize), ?_,
          ⟨by dsimp only; omega, hcan'⟩, by dsimp only; omega⟩
        rw [if_pos hl8, hidx, bind_ok]
        simp only [lift, bind_ok]
        rw [hupd, bind_ok]
      · have hnl8 : ¬ lane < 8#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h8] at this; exact this)
        exact ⟨.done pre, by rw [if_neg hnl8], hcan⟩)
  have hidx7 := I2.idx_ok29 right 7#usize (by decide)
  obtain ⟨v15, hv15, hv15_lt⟩ := bw_m31_add_ok (right[(7#usize).val]!)
    aspis_r0_block_writer_copies.TWEAK (hr 7 (by omega)) htweak
  obtain ⟨pre2, hupd2⟩ := I2.upd_ex29 pre1 15#usize v15 (by decide)
  refine ⟨pre2, ?_, ?_⟩
  · dsimp only
    rw [hpre1, bind_ok, hidx7, bind_ok, hv15, bind_ok, hupd2]
  · intro j hj
    rw [array_upd_get_eq pre1 pre2 15#usize v15 (by decide) hupd2 j hj]
    split
    · exact hv15_lt
    · exact hpre1_canon j hj

theorem node_absorb_ok (platform : I1.PlatformWord64) (left : Array U32 8#usize)
    (hl : ∀ j < 8, (left[j]!).val < I2.pM25) :
    ∃ ab, aspis_r0_block_writer_copies.node_absorb left = ok ab ∧
      ∀ j < 16, (ab[j]!).val < I2.pM25 := by
  have h8 : (8#usize).val = 8 := rfl
  have h16 : (16#usize).val = 16 := rfl
  unfold aspis_r0_block_writer_copies.node_absorb aspis_r0_block_writer_copies.node_absorb_loop
  exact I2.loop_ok_inv30
    (fun st : (Array U32 16#usize) × Usize =>
      aspis_r0_block_writer_copies.node_absorb_loop.body left st.1 st.2)
    (fun st => 8 - st.2.val)
    (fun st => st.2.val ≤ 8 ∧ ∀ j < 16, (st.1[j]!).val < I2.pM25)
    (fun p => ∀ j < 16, (p[j]!).val < I2.pM25)
    (Array.repeat 16#usize 0#u32, 0#usize)
    ⟨by change 0 ≤ 8; omega, fun j hj => by rw [array_repeat_get 16#usize 0#u32 j hj]; decide⟩ (by
      rintro ⟨ab, lane⟩ ⟨hle, hcan⟩
      dsimp only at hle hcan
      unfold aspis_r0_block_writer_copies.node_absorb_loop.body
      by_cases hlt : lane.val < 8
      · have hl8 : lane < 8#usize := (UScalar.lt_equiv _ _).mpr (by rw [h8]; exact hlt)
        have hidx := I2.idx_ok29 left lane (by rw [h8]; exact hlt)
        obtain ⟨ab', hupd⟩ := I2.upd_ex29 ab lane (left[lane.val]!) (by rw [h16]; omega)
        have hcan' : ∀ j < 16, (ab'[j]!).val < I2.pM25 := by
          intro j hj
          rw [array_upd_get_eq ab ab' _ _ (by rw [h16]; omega) hupd j hj]
          split
          · exact hl lane.val hlt
          · exact hcan j hj
        have hl1 : (Std.Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
          usize_add_one2 platform lane (by omega)
        refine ⟨.cont (ab', Std.Usize.wrapping_add lane 1#usize), ?_,
          ⟨by dsimp only; omega, hcan'⟩, by dsimp only; omega⟩
        rw [if_pos hl8, hidx, bind_ok, hupd, bind_ok]
        simp only [lift, bind_ok]
      · have hnl8 : ¬ lane < 8#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h8] at this; exact this)
        exact ⟨.done ab, by rw [if_neg hnl8], hcan⟩)

theorem sponge_init_ok (domain len : U32) (hd : domain.val < I2.pM25) (hl : len.val < I2.pM25) :
    ∃ pre, aspis_r0_block_writer_copies.sponge_init domain len = ok pre ∧
      ∀ j < 16, (pre[j]!).val < I2.pM25 := by
  unfold aspis_r0_block_writer_copies.sponge_init
  obtain ⟨st1, hst1⟩ := I2.upd_ex29 (Array.repeat 16#usize 0#u32) 8#usize domain (by decide)
  obtain ⟨st2, hst2⟩ := I2.upd_ex29 st1 9#usize len (by decide)
  refine ⟨st2, by dsimp only; rw [hst1, bind_ok, hst2], ?_⟩
  intro j hj
  rw [array_upd_get_eq st1 st2 9#usize len (by decide) hst2 j hj]
  split
  · exact hl
  · rw [array_upd_get_eq _ st1 8#usize domain (by decide) hst1 j hj]
    split
    · exact hd
    · rw [array_repeat_get 16#usize 0#u32 j hj]; decide

theorem sponge_absorb_ok (platform : I1.PlatformWord64)
    (chunk : Array U32 8#usize) (clen : Usize)
    (hc : ∀ j < 8, (chunk[j]!).val < I2.pM25) :
    ∃ ab, aspis_r0_block_writer_copies.sponge_absorb chunk clen = ok ab ∧
      ∀ j < 16, (ab[j]!).val < I2.pM25 := by
  have h8 : (8#usize).val = 8 := rfl
  have h16 : (16#usize).val = 16 := rfl
  unfold aspis_r0_block_writer_copies.sponge_absorb aspis_r0_block_writer_copies.sponge_absorb_loop
  exact I2.loop_ok_inv30
    (fun st : (Array U32 16#usize) × Usize =>
      aspis_r0_block_writer_copies.sponge_absorb_loop.body chunk clen st.1 st.2)
    (fun st => 8 - st.2.val)
    (fun st => st.2.val ≤ 8 ∧ ∀ j < 16, (st.1[j]!).val < I2.pM25)
    (fun p => ∀ j < 16, (p[j]!).val < I2.pM25)
    (Array.repeat 16#usize 0#u32, 0#usize)
    ⟨by change 0 ≤ 8; omega, fun j hj => by rw [array_repeat_get 16#usize 0#u32 j hj]; decide⟩ (by
      rintro ⟨ab, lane⟩ ⟨hle, hcan⟩
      dsimp only at hle hcan
      unfold aspis_r0_block_writer_copies.sponge_absorb_loop.body
      by_cases hlt : lane.val < 8
      · have hl8 : lane < 8#usize := (UScalar.lt_equiv _ _).mpr (by rw [h8]; exact hlt)
        have hl1 : (Std.Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
          usize_add_one2 platform lane (by omega)
        by_cases hlen : lane < clen
        · have hidx := I2.idx_ok29 chunk lane (by rw [h8]; exact hlt)
          obtain ⟨ab', hupd⟩ := I2.upd_ex29 ab lane (chunk[lane.val]!) (by rw [h16]; omega)
          have hcan' : ∀ j < 16, (ab'[j]!).val < I2.pM25 := by
            intro j hj
            rw [array_upd_get_eq ab ab' _ _ (by rw [h16]; omega) hupd j hj]
            split
            · exact hc lane.val hlt
            · exact hcan j hj
          refine ⟨.cont (ab', Std.Usize.wrapping_add lane 1#usize), ?_,
            ⟨by dsimp only; omega, hcan'⟩, by dsimp only; omega⟩
          rw [if_pos hl8, if_pos hlen, hidx, bind_ok, hupd, bind_ok]
          simp only [lift, bind_ok]
        · refine ⟨.cont (ab, Std.Usize.wrapping_add lane 1#usize), ?_,
            ⟨by dsimp only; omega, hcan⟩, by dsimp only; omega⟩
          rw [if_pos hl8, if_neg hlen, bind_ok]
          simp only [lift, bind_ok]
      · have hnl8 : ¬ lane < 8#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h8] at this; exact this)
        exact ⟨.done ab, by rw [if_neg hnl8], hcan⟩)

theorem write_block_ok (platform : I1.PlatformWord64)
    (pre ab : Array U32 16#usize) (rounds : Array (Array U32 16#usize) 11#usize) :
    ∃ blk, aspis_r0_block_writer_copies.write_block pre ab rounds = ok blk ∧
      (∀ j < 16, blk[j]! = pre[j]!) ∧ (∀ j < 16, blk[192 + j]! = ab[j]!) := by
  have h11 : (11#usize).val = 11 := rfl
  have h16 : (16#usize).val = 16 := rfl
  have h256 : (256#usize).val = 256 := rfl
  have hends : ∃ blk0, aspis_r0_block_writer_copies.write_block_ends
      (Array.repeat 256#usize 0#u32) pre ab = ok blk0 ∧
      (∀ j < 16, blk0[j]! = pre[j]!) ∧ (∀ j < 16, blk0[192 + j]! = ab[j]!) := by
    unfold aspis_r0_block_writer_copies.write_block_ends
      aspis_r0_block_writer_copies.write_block_ends_loop
    exact I2.loop_ok_inv30
      (fun st : (Array U32 256#usize) × Usize =>
        aspis_r0_block_writer_copies.write_block_ends_loop.body pre ab st.1 st.2)
      (fun st => 16 - st.2.val)
      (fun st => st.2.val ≤ 16 ∧
        (∀ j < st.2.val, st.1[j]! = pre[j]!) ∧
        (∀ j < st.2.val, st.1[192 + j]! = ab[j]!))
      (fun blk0 => (∀ j < 16, blk0[j]! = pre[j]!) ∧ (∀ j < 16, blk0[192 + j]! = ab[j]!))
      (Array.repeat 256#usize 0#u32, 0#usize)
      ⟨by change 0 ≤ 16; omega, fun j hj => by change j < 0 at hj; omega,
       fun j hj => by change j < 0 at hj; omega⟩ (by
        rintro ⟨blk, lane⟩ ⟨hle, hpre_eq, hab_eq⟩
        dsimp only at hle hpre_eq hab_eq
        unfold aspis_r0_block_writer_copies.write_block_ends_loop.body
        by_cases hlt : lane.val < 16
        · have hl16 : lane < 16#usize := (UScalar.lt_equiv _ _).mpr (by rw [h16]; exact hlt)
          have hidx1 := I2.idx_ok29 pre lane (by rw [h16]; exact hlt)
          obtain ⟨blk1, hupd1⟩ := I2.upd_ex29 blk lane (pre[lane.val]!) (by rw [h256]; omega)
          have hidx2 := I2.idx_ok29 ab lane (by rw [h16]; exact hlt)
          have ha192 : (Std.Usize.wrapping_add 192#usize lane).val = 192 + lane.val :=
            usize_lit_add2 platform 192#usize lane 192 rfl (by omega)
          obtain ⟨blk2, hupd2⟩ := I2.upd_ex29 blk1 (Std.Usize.wrapping_add 192#usize lane)
            (ab[lane.val]!) (by rw [h256, ha192]; omega)
          have hl1 : (Std.Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
            usize_add_one2 platform lane (by omega)
          have hpre' : ∀ j < lane.val + 1, blk2[j]! = pre[j]! := by
            intro j hj
            rw [array_upd_get_eq blk1 blk2 _ _ (by rw [h256, ha192]; omega) hupd2 j (by omega)]
            rw [if_neg (by rw [ha192]; omega)]
            rw [array_upd_get_eq blk blk1 _ _ (by rw [h256]; omega) hupd1 j (by omega)]
            by_cases hjl : j = lane.val
            · subst hjl; simp
            · rw [if_neg hjl]; exact hpre_eq j (by omega)
          have hab' : ∀ j < lane.val + 1, blk2[192 + j]! = ab[j]! := by
            intro j hj
            rw [array_upd_get_eq blk1 blk2 _ _ (by rw [h256, ha192]; omega) hupd2 (192 + j) (by omega)]
            by_cases hjl : j = lane.val
            · subst hjl; rw [if_pos (by rw [ha192])]
            · rw [if_neg (by rw [ha192]; omega)]
              rw [array_upd_get_eq blk blk1 _ _ (by rw [h256]; omega) hupd1 (192 + j) (by omega)]
              rw [if_neg (by omega)]
              exact hab_eq j (by omega)
          refine ⟨.cont (blk2, Std.Usize.wrapping_add lane 1#usize), ?_,
            ⟨by dsimp only; omega, by dsimp only; rw [hl1]; exact hpre',
             by dsimp only; rw [hl1]; exact hab'⟩, by dsimp only; omega⟩
          rw [if_pos hl16, hidx1, bind_ok, hupd1, bind_ok, hidx2, bind_ok]
          simp only [lift, bind_ok]
          rw [hupd2, bind_ok]
        · have hnl16 : ¬ lane < 16#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h16] at this; exact this)
          have hlane16 : lane.val = 16 := by omega
          rw [hlane16] at hpre_eq hab_eq
          exact ⟨.done blk, by rw [if_neg hnl16], ⟨hpre_eq, hab_eq⟩⟩)
  obtain ⟨blk0, hblk0, hpre0, hab0⟩ := hends
  have hrounds : ∃ blk, aspis_r0_block_writer_copies.write_block_rounds blk0 rounds = ok blk ∧
      (∀ j < 16, blk[j]! = pre[j]!) ∧ (∀ j < 16, blk[192 + j]! = ab[j]!) := by
    unfold aspis_r0_block_writer_copies.write_block_rounds
      aspis_r0_block_writer_copies.write_block_rounds_loop0
    exact I2.loop_ok_inv30
      (fun st : (Array U32 256#usize) × Usize =>
        aspis_r0_block_writer_copies.write_block_rounds_loop0.body rounds st.1 st.2)
      (fun st => 11 - st.2.val)
      (fun st => st.2.val ≤ 11 ∧
        (∀ j < 16, st.1[j]! = pre[j]!) ∧ (∀ j < 16, st.1[192 + j]! = ab[j]!))
      (fun blk => (∀ j < 16, blk[j]! = pre[j]!) ∧ (∀ j < 16, blk[192 + j]! = ab[j]!))
      (blk0, 0#usize) ⟨by change 0 ≤ 11; omega, hpre0, hab0⟩ (by
        rintro ⟨blk, r⟩ ⟨hrle, hpre_r, hab_r⟩
        dsimp only at hrle hpre_r hab_r
        unfold aspis_r0_block_writer_copies.write_block_rounds_loop0.body
        by_cases hrlt : r.val < 11
        · have hr11 : r < 11#usize := (UScalar.lt_equiv _ _).mpr (by rw [h11]; exact hrlt)
          have hinner : ∃ blk1, aspis_r0_block_writer_copies.write_block_rounds_loop0_loop0
              rounds blk r 0#usize = ok blk1 ∧
              (∀ j < 16, blk1[j]! = pre[j]!) ∧ (∀ j < 16, blk1[192 + j]! = ab[j]!) := by
            unfold aspis_r0_block_writer_copies.write_block_rounds_loop0_loop0
            exact I2.loop_ok_inv30
              (fun st : (Array U32 256#usize) × Usize =>
                aspis_r0_block_writer_copies.write_block_rounds_loop0_loop0.body rounds r st.1 st.2)
              (fun st => 16 - st.2.val)
              (fun st => st.2.val ≤ 16 ∧
                (∀ j < 16, st.1[j]! = pre[j]!) ∧ (∀ j < 16, st.1[192 + j]! = ab[j]!))
              (fun blk1 => (∀ j < 16, blk1[j]! = pre[j]!) ∧ (∀ j < 16, blk1[192 + j]! = ab[j]!))
              (blk, 0#usize) ⟨by change 0 ≤ 16; omega, hpre_r, hab_r⟩ (by
                rintro ⟨b, lane⟩ ⟨hlle, hpb, habb⟩
                dsimp only at hlle hpb habb
                unfold aspis_r0_block_writer_copies.write_block_rounds_loop0_loop0.body
                by_cases hllt : lane.val < 16
                · have hl16 : lane < 16#usize := (UScalar.lt_equiv _ _).mpr (by rw [h16]; exact hllt)
                  have hidxr := I2.idx_ok29 rounds r (by rw [h11]; exact hrlt)
                  have hidxl := I2.idx_ok29 (rounds[r.val]!) lane (by rw [h16]; exact hllt)
                  have hr1 : (Std.Usize.wrapping_add r 1#usize).val = r.val + 1 :=
                    usize_add_one2 platform r (by omega)
                  have hm16 : (Std.Usize.wrapping_mul (Std.Usize.wrapping_add r 1#usize) 16#usize).val =
                      (r.val + 1) * 16 := by
                    rw [usize_wrap_mul_val2 platform _ _ (by rw [hr1, h16]; omega), hr1, h16]
                  have hpos : (Std.Usize.wrapping_add
                      (Std.Usize.wrapping_mul (Std.Usize.wrapping_add r 1#usize) 16#usize) lane).val =
                      (r.val + 1) * 16 + lane.val := by
                    rw [usize_wrap_add_val2 platform _ _ (by rw [hm16]; omega), hm16]
                  obtain ⟨b1, hupd⟩ := I2.upd_ex29 b
                    (Std.Usize.wrapping_add
                      (Std.Usize.wrapping_mul (Std.Usize.wrapping_add r 1#usize) 16#usize) lane)
                    ((rounds[r.val]!)[lane.val]!) (by rw [h256, hpos]; omega)
                  have hpb1 : ∀ j < 16, b1[j]! = pre[j]! := by
                    intro j hj
                    rw [array_upd_get_eq b b1 _ _ (by rw [h256, hpos]; omega) hupd j (by omega)]
                    rw [if_neg (by rw [hpos]; omega)]
                    exact hpb j hj
                  have habb1 : ∀ j < 16, b1[192 + j]! = ab[j]! := by
                    intro j hj
                    rw [array_upd_get_eq b b1 _ _ (by rw [h256, hpos]; omega) hupd (192 + j) (by omega)]
                    rw [if_neg (by rw [hpos]; omega)]
                    exact habb j hj
                  have hl1 : (Std.Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
                    usize_add_one2 platform lane (by omega)
                  refine ⟨.cont (b1, Std.Usize.wrapping_add lane 1#usize), ?_,
                    ⟨by dsimp only; omega, hpb1, habb1⟩, by dsimp only; omega⟩
                  rw [if_pos hl16, hidxr, bind_ok, hidxl, bind_ok]
                  simp only [lift, bind_ok]
                  rw [hupd, bind_ok]
                · have hnl16 : ¬ lane < 16#usize := fun h => hllt (by have := (UScalar.lt_equiv _ _).mp h; rw [h16] at this; exact this)
                  exact ⟨.done b, by rw [if_neg hnl16], ⟨hpb, habb⟩⟩)
          obtain ⟨blk1, hblk1, hpb1, habb1⟩ := hinner
          have hr1 : (Std.Usize.wrapping_add r 1#usize).val = r.val + 1 :=
            usize_add_one2 platform r (by omega)
          refine ⟨.cont (blk1, Std.Usize.wrapping_add r 1#usize), ?_,
            ⟨by dsimp only; omega, hpb1, habb1⟩, by dsimp only; omega⟩
          rw [if_pos hr11, hblk1, bind_ok]
          simp only [lift, bind_ok]
        · have hnr11 : ¬ r < 11#usize := fun h => hrlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h11] at this; exact this)
          exact ⟨.done blk, by rw [if_neg hnr11], ⟨hpre_r, hab_r⟩⟩)
  obtain ⟨blk, hblk, hpre_f, hab_f⟩ := hrounds
  exact ⟨blk, by unfold aspis_r0_block_writer_copies.write_block; dsimp only; rw [hblk0, bind_ok, hblk],
    hpre_f, hab_f⟩

/-! ### `pair_forest_copy_builder` block / sponge / node primitives -/

theorem digest8_ok (s : Array U32 16#usize) :
    ∃ d, digest8 s = ok d ∧ ∀ j < 8, d[j]! = s[j]! := by
  have h8 : (8#usize).val = 8 := rfl
  have h16 : (16#usize).val = 16 := rfl
  unfold digest8
  have hspec := core.array.from_fn.spec_getElem! 8#usize
    digest8.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (inv := fun _ st => st = s) (post := fun j v => v = s[j]!)
    s rfl (by
      intro i st hi hst
      subst st
      rw [h8] at hi
      dsimp only [digest8.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
        digest8.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut]
      rw [I2.idx_ok29 s i (by rw [h16]; omega), bind_ok]
      simp only [WP.spec_ok]
      exact ⟨rfl, rfl⟩)
  obtain ⟨d, hd, hget⟩ := I2.spec_to_ok29 hspec
  exact ⟨d, hd, fun j hj => hget j (by rw [h8]; exact hj)⟩

theorem block_digest_r_ok (platform : I1.PlatformWord64) (pre ab : Array U32 16#usize) :
    ∃ d, block_digest_r pre ab = ok d ∧ ∀ j < 8, (d[j]!).val < I2.pM25 := by
  unfold block_digest_r perm
  obtain ⟨rounds, hrounds, hcan⟩ := perm_rounds_ok platform pre ab
  have hidx := I2.idx_ok29 rounds 10#usize (by decide)
  obtain ⟨d, hd, hdget⟩ := digest8_ok (rounds[(10#usize).val]!)
  refine ⟨d, by rw [hrounds, bind_ok, hidx, bind_ok, hd], ?_⟩
  intro j hj
  rw [hdget j hj]
  exact hcan 10 (by omega) j (by omega)

theorem sponge_step_ok (platform : I1.PlatformWord64)
    (pre : Array U32 16#usize) (chunk : Array U32 8#usize) (clen : Usize)
    (hc : ∀ j < 8, (chunk[j]!).val < I2.pM25) :
    ∃ s, sponge_step pre chunk clen = ok s ∧ ∀ j < 16, (s[j]!).val < I2.pM25 := by
  unfold sponge_step perm
  obtain ⟨ab, hab, _⟩ := sponge_absorb_ok platform chunk clen hc
  obtain ⟨rounds, hrounds, hcan⟩ := perm_rounds_ok platform pre ab
  have hidx := I2.idx_ok29 rounds 10#usize (by decide)
  refine ⟨rounds[(10#usize).val]!, by rw [hab, bind_ok, hrounds, bind_ok, hidx], ?_⟩
  intro j hj
  exact hcan 10 (by omega) j hj

theorem sponge_digest_r_ok (platform : I1.PlatformWord64)
    (pre : Array U32 16#usize) (chunk : Array U32 8#usize) (clen : Usize)
    (hc : ∀ j < 8, (chunk[j]!).val < I2.pM25) :
    ∃ d, sponge_digest_r pre chunk clen = ok d ∧ ∀ j < 8, (d[j]!).val < I2.pM25 := by
  unfold sponge_digest_r
  obtain ⟨ab, hab, _⟩ := sponge_absorb_ok platform chunk clen hc
  obtain ⟨d, hd, hcan⟩ := block_digest_r_ok platform pre ab
  exact ⟨d, by rw [hab, bind_ok, hd], hcan⟩

theorem node_digest_r_ok (platform : I1.PlatformWord64)
    (left right : Array U32 8#usize)
    (hl : ∀ j < 8, (left[j]!).val < I2.pM25)
    (hr : ∀ j < 8, (right[j]!).val < I2.pM25) :
    ∃ d, node_digest_r left right = ok d ∧ ∀ j < 8, (d[j]!).val < I2.pM25 := by
  unfold node_digest_r
  obtain ⟨pre, hpre, _⟩ := node_pre_ok platform right hr
  obtain ⟨ab, hab, _⟩ := node_absorb_ok platform left hl
  obtain ⟨d, hd, hcan⟩ := block_digest_r_ok platform pre ab
  exact ⟨d, by rw [hpre, bind_ok, hab, bind_ok, hd], hcan⟩

theorem note_c2r_ok (value asset : U32) (salt : Array U32 8#usize)
    (hv : value.val < I2.pM25) (ha : asset.val < I2.pM25)
    (hs : ∀ j < 8, (salt[j]!).val < I2.pM25) :
    ∃ c, note_c2r value asset salt = ok c ∧ ∀ j < 8, (c[j]!).val < I2.pM25 := by
  have h8 : (8#usize).val = 8 := rfl
  unfold note_c2r
  have hspec := core.array.from_fn.spec_getElem! 8#usize
    note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (inv := fun _ st => st = (value, asset, salt))
    (post := fun _ v => v.val < I2.pM25)
    (value, asset, salt) rfl (by
      intro i st hi hst
      subst st
      rw [h8] at hi
      dsimp only [note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
        note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut]
      change WP.spec (if i = 0#usize then ok (value, (value, asset, salt))
        else if i = 1#usize then ok (asset, (value, asset, salt))
        else do
          let i2 ← lift (Std.Usize.wrapping_sub i 2#usize)
          let i3 ← Array.index_usize salt i2
          ok (i3, (value, asset, salt))) _
      by_cases h0 : i = 0#usize
      · rw [if_pos h0, WP.spec_ok]; exact ⟨hv, rfl⟩
      · rw [if_neg h0]
        by_cases h1 : i = 1#usize
        · rw [if_pos h1, WP.spec_ok]; exact ⟨ha, rfl⟩
        · rw [if_neg h1]
          have hi_ge2 : 2 ≤ i.val := by
            have hne0 : i.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
            have hne1 : i.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
            omega
          have hsub2 : (Std.Usize.wrapping_sub i 2#usize).val = i.val - 2 :=
            usize_sub_lit2 i 2#usize 2 rfl hi_ge2
          have hidx := I2.idx_ok29 salt (Std.Usize.wrapping_sub i 2#usize) (by rw [h8, hsub2]; omega)
          simp only [lift, bind_ok]
          rw [hidx, bind_ok, WP.spec_ok]
          exact ⟨hs _ (by rw [hsub2]; omega), rfl⟩)
  obtain ⟨c, hc, hget⟩ := I2.spec_to_ok29 hspec
  exact ⟨c, hc, fun j hj => hget j (by rw [h8]; exact hj)⟩

theorem note_c3r_ok (salt : Array U32 8#usize) (hs : ∀ j < 8, (salt[j]!).val < I2.pM25) :
    ∃ c, note_c3r salt = ok c ∧ ∀ j < 8, (c[j]!).val < I2.pM25 := by
  have h8 : (8#usize).val = 8 := rfl
  unfold note_c3r
  have hspec := core.array.from_fn.spec_getElem! 8#usize
    note_c3r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (inv := fun _ st => st = salt)
    (post := fun _ v => v.val < I2.pM25)
    salt rfl (by
      intro i st hi hst
      subst st
      rw [h8] at hi
      dsimp only [note_c3r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
        note_c3r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut]
      by_cases h0 : i = 0#usize
      · rw [if_pos h0, I2.idx_ok29 salt 6#usize (by decide), bind_ok, WP.spec_ok]
        exact ⟨hs 6 (by omega), rfl⟩
      · rw [if_neg h0]
        by_cases h1 : i = 1#usize
        · rw [if_pos h1, I2.idx_ok29 salt 7#usize (by decide), bind_ok, WP.spec_ok]
          exact ⟨hs 7 (by omega), rfl⟩
        · rw [if_neg h1, WP.spec_ok]
          exact ⟨by decide, rfl⟩)
  obtain ⟨c, hc, hget⟩ := I2.spec_to_ok29 hspec
  exact ⟨c, hc, fun j hj => hget j (by rw [h8]; exact hj)⟩

theorem init_owner_ok :
    ∃ pre, init_owner = ok pre ∧ ∀ j < 16, (pre[j]!).val < I2.pM25 := by
  unfold init_owner
  exact sponge_init_ok 1095958529#u32 8#u32 (by decide) (by decide)

theorem init_note_ok :
    ∃ pre, init_note = ok pre ∧ ∀ j < 16, (pre[j]!).val < I2.pM25 := by
  unfold init_note
  exact sponge_init_ok 1095958531#u32 18#u32 (by decide) (by decide)

theorem init_nul_ok :
    ∃ pre, init_nul = ok pre ∧ ∀ j < 16, (pre[j]!).val < I2.pM25 := by
  unfold init_nul
  exact sponge_init_ok 1095958530#u32 16#u32 (by decide) (by decide)

theorem owner_d_ok (platform : I1.PlatformWord64) (w : RW)
    (hsk : ∀ j < 8, (w.sk[j]!).val < I2.pM25) :
    ∃ d, owner_d w = ok d ∧ ∀ j < 8, (d[j]!).val < I2.pM25 := by
  unfold owner_d
  obtain ⟨pre, hpre, _⟩ := init_owner_ok
  obtain ⟨d, hd, hcan⟩ := sponge_digest_r_ok platform pre w.sk 8#usize hsk
  exact ⟨d, by rw [hpre, bind_ok, hd], hcan⟩

#print axioms perm_rounds_ok
#print axioms write_block_ok
#print axioms node_digest_r_ok
#print axioms sponge_digest_r_ok
#print axioms owner_d_ok
end PTOP.R2L.Inhab2
end
