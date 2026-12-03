import R2LInhabCommon

noncomputable section
namespace PTOP.R2L.Inhab
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_trace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] Classical.propDecidable

theorem u32_wrap_add_one (x : U32) (hx : x.val < 100) :
    (Std.U32.wrapping_add x 1#u32).val = x.val + 1 := by
  let one : U32 := 1#u32
  change (x.bv + one.bv).toNat = x.val + 1
  rw [BitVec.toNat_add, UScalar.bv_toNat]
  have h1 : one.bv.toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega)]

theorem u32_wrap_sub_21 (x : U32) (hx1 : 21 ≤ x.val) (hx2 : x.val < 24) :
    (Std.U32.wrapping_sub x 21#u32).val = x.val - 21 := by
  let c21 : U32 := 21#u32
  change (x.bv - c21.bv).toNat = x.val - 21
  rw [BitVec.toNat_sub_of_le]
  · rw [UScalar.bv_toNat]; rfl
  · rw [BitVec.le_def, UScalar.bv_toNat]; exact hx1

/-- Step 12 (withdrawal): `PoolV1PairLeafWitnessV1.single_output` succeeds on any canonical digest. -/
theorem single_output_ok (platform : I1.PlatformWord64) (c : Digest)
    (hc : Compile.DigestTail c 0) :
    ∃ w, pair_tree_profile.PoolV1PairLeafWitnessV1.single_output c = ok (.Ok w) := by
  let a : Digest := Array.repeat 8#usize aspis_core.field.M31.ZERO
  have ha_get : ∀ j : Nat, j < 8 → a[j]! = aspis_core.field.M31.ZERO := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have ha_canon : Compile.DigestTail a 0 := by
    intro j _ hj
    rw [ha_get j hj]
    unfold aspis_core.field.M31.ZERO aspis_core.field.P
    decide
  let w0 : pair_tree_profile.PoolV1PairLeafWitnessV1 := {
      first_commitment := c,
      second_occupied := aspis_core.field.M31.ZERO,
      second_commitment := a,
      second_occupancy_inverse := aspis_core.field.M31.ZERO }
  have hwf : PairLeafWF w0 :=
    { first_canon := hc,
      second_canon := ha_canon,
      occupied_bool := Or.inl rfl,
      empty_zero := fun _ => ⟨rfl, ha_get⟩,
      occ_inv := fun h => by
        dsimp only [w0] at h
        unfold aspis_core.field.M31.ZERO aspis_core.field.M31.ONE at h
        exact absurd h (by decide) }
  refine ⟨w0, ?_⟩
  unfold pair_tree_profile.PoolV1PairLeafWitnessV1.single_output
  dsimp only
  rw [pair_leaf_validate_ok platform w0 hwf, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rfl

/-- Inner loop of Step 14 (withdrawal): `compile_forest_from_copies_loop0_loop0` returns `ok false`. -/
theorem loop0_inner_ok (platform : I1.PlatformWord64)
    (sibs : Array Digest 3#usize) (node : Usize) (hnode : node.val < 3)
    (hc : Compile.DigestTail sibs[node.val]! 0) :
    compile_forest_from_copies_loop0_loop0 sibs false node 0#usize = ok false := by
  unfold compile_forest_from_copies_loop0_loop0
  let row := sibs[node.val]!
  have hlen : (row.to_slice).len.val = 8 := by
    simp [Array.to_slice, Slice.len, row.property]
  obtain ⟨b, hb, hbf⟩ := I2.loop_ok_inv30
    (fun st : Bool × Usize =>
      compile_forest_from_copies_loop0_loop0.body sibs node st.1 st.2)
    (fun st => 8 - st.2.val)
    (fun st => st.1 = false ∧ st.2.val ≤ 8)
    (fun b => b = false) (false, 0#usize) ⟨rfl, by decide⟩ (by
      rintro ⟨nc, limb⟩ ⟨hnc, hle⟩
      dsimp only at hnc hle
      subst hnc
      unfold compile_forest_from_copies_loop0_loop0.body
      by_cases hlt_nat : limb.val < 8
      · have hlt : limb < (row.to_slice).len := (UScalar.lt_equiv _ _).mpr (by omega)
        have hge : ¬ row[limb.val]! ≥ aspis_core.field.P :=
          not_le_of_gt (hc limb.val (Nat.zero_le _) hlt_nat)
        have hge_f : decide (row[limb.val]! ≥ aspis_core.field.P) = false :=
          decide_eq_false hge
        have hnext : (Std.Usize.wrapping_add limb 1#usize).val = limb.val + 1 :=
          I2.usize_succ30 platform limb (by omega)
        refine ⟨.cont (false, Std.Usize.wrapping_add limb 1#usize), ?_,
          ⟨rfl, by dsimp only; omega⟩, by dsimp only; omega⟩
        simp only [I2.idx_ok29 sibs node hnode, bind_ok, lift, row, hlt, ↓reduceIte,
          Bool.false_eq_true, I2.idx_ok29 row limb hlt_nat, hge_f]
      · have hlt : ¬ limb < (row.to_slice).len := fun h =>
          hlt_nat (by have := (UScalar.lt_equiv _ _).mp h; omega)
        refine ⟨.done false, ?_, rfl⟩
        simp only [I2.idx_ok29 sibs node hnode, bind_ok, lift, row, hlt, ↓reduceIte])
  rw [hb, hbf]

/-- Step 14 (withdrawal): `compile_forest_from_copies_loop0` returns `ok false` on canonical super-root siblings. -/
theorem super_root_canon_loop0_ok (platform : I1.PlatformWord64)
    (sibs : Array Digest 3#usize) (hsib : Compile.DigestsTail sibs 0) :
    compile_forest_from_copies_loop0 sibs false 0#usize = ok false := by
  unfold compile_forest_from_copies_loop0
  have hlen : (sibs.to_slice).len.val = 3 := by
    simp [Array.to_slice, Slice.len, sibs.property]
  obtain ⟨b, hb, hbf⟩ := I2.loop_ok_inv30
    (fun st : Bool × Usize => compile_forest_from_copies_loop0.body sibs st.1 st.2)
    (fun st => 3 - st.2.val)
    (fun st => st.1 = false ∧ st.2.val ≤ 3)
    (fun b => b = false) (false, 0#usize) ⟨rfl, by decide⟩ (by
      rintro ⟨nc, node⟩ ⟨hnc, hle⟩
      dsimp only at hnc hle
      subst hnc
      unfold compile_forest_from_copies_loop0.body
      by_cases hlt_nat : node.val < 3
      · have hlt : node < (sibs.to_slice).len := (UScalar.lt_equiv _ _).mpr (by omega)
        have hinner := loop0_inner_ok platform sibs node hlt_nat (hsib node.val (Nat.zero_le _) hlt_nat)
        have hnext : (Std.Usize.wrapping_add node 1#usize).val = node.val + 1 :=
          I2.usize_succ30 platform node (by omega)
        refine ⟨.cont (false, Std.Usize.wrapping_add node 1#usize), ?_,
          ⟨rfl, by dsimp only; omega⟩, by dsimp only; omega⟩
        simp only [lift, bind_ok, hlt, ↓reduceIte, Bool.false_eq_true, hinner]
      · have hlt : ¬ node < (sibs.to_slice).len := fun h =>
          hlt_nat (by have := (UScalar.lt_equiv _ _).mp h; omega)
        refine ⟨.done false, ?_, rfl⟩
        simp only [lift, bind_ok, hlt, ↓reduceIte])
  rw [hb, hbf]

/-- Inner loop of Step 14 (transfer): `compile_forest_from_copies_loop2_loop0` returns `ok false`. -/
theorem loop2_inner_ok (platform : I1.PlatformWord64)
    (sibs : Array Digest 3#usize) (node : Usize) (hnode : node.val < 3)
    (hc : Compile.DigestTail sibs[node.val]! 0) :
    compile_forest_from_copies_loop2_loop0 sibs false node 0#usize = ok false := by
  unfold compile_forest_from_copies_loop2_loop0
  let row := sibs[node.val]!
  have hlen : (row.to_slice).len.val = 8 := by
    simp [Array.to_slice, Slice.len, row.property]
  obtain ⟨b, hb, hbf⟩ := I2.loop_ok_inv30
    (fun st : Bool × Usize =>
      compile_forest_from_copies_loop2_loop0.body sibs node st.1 st.2)
    (fun st => 8 - st.2.val)
    (fun st => st.1 = false ∧ st.2.val ≤ 8)
    (fun b => b = false) (false, 0#usize) ⟨rfl, by decide⟩ (by
      rintro ⟨nc, limb⟩ ⟨hnc, hle⟩
      dsimp only at hnc hle
      subst hnc
      unfold compile_forest_from_copies_loop2_loop0.body
      by_cases hlt_nat : limb.val < 8
      · have hlt : limb < (row.to_slice).len := (UScalar.lt_equiv _ _).mpr (by omega)
        have hge : ¬ row[limb.val]! ≥ aspis_core.field.P :=
          not_le_of_gt (hc limb.val (Nat.zero_le _) hlt_nat)
        have hge_f : decide (row[limb.val]! ≥ aspis_core.field.P) = false :=
          decide_eq_false hge
        have hnext : (Std.Usize.wrapping_add limb 1#usize).val = limb.val + 1 :=
          I2.usize_succ30 platform limb (by omega)
        refine ⟨.cont (false, Std.Usize.wrapping_add limb 1#usize), ?_,
          ⟨rfl, by dsimp only; omega⟩, by dsimp only; omega⟩
        simp only [I2.idx_ok29 sibs node hnode, bind_ok, lift, row, hlt, ↓reduceIte,
          Bool.false_eq_true, I2.idx_ok29 row limb hlt_nat, hge_f]
      · have hlt : ¬ limb < (row.to_slice).len := fun h =>
          hlt_nat (by have := (UScalar.lt_equiv _ _).mp h; omega)
        refine ⟨.done false, ?_, rfl⟩
        simp only [I2.idx_ok29 sibs node hnode, bind_ok, lift, row, hlt, ↓reduceIte])
  rw [hb, hbf]

/-- Step 14 (transfer): `compile_forest_from_copies_loop2` returns `ok false` on canonical super-root siblings. -/
theorem super_root_canon_loop2_ok (platform : I1.PlatformWord64)
    (sibs : Array Digest 3#usize) (hsib : Compile.DigestsTail sibs 0) :
    compile_forest_from_copies_loop2 sibs false 0#usize = ok false := by
  unfold compile_forest_from_copies_loop2
  have hlen : (sibs.to_slice).len.val = 3 := by
    simp [Array.to_slice, Slice.len, sibs.property]
  obtain ⟨b, hb, hbf⟩ := I2.loop_ok_inv30
    (fun st : Bool × Usize => compile_forest_from_copies_loop2.body sibs st.1 st.2)
    (fun st => 3 - st.2.val)
    (fun st => st.1 = false ∧ st.2.val ≤ 3)
    (fun b => b = false) (false, 0#usize) ⟨rfl, by decide⟩ (by
      rintro ⟨nc, node⟩ ⟨hnc, hle⟩
      dsimp only at hnc hle
      subst hnc
      unfold compile_forest_from_copies_loop2.body
      by_cases hlt_nat : node.val < 3
      · have hlt : node < (sibs.to_slice).len := (UScalar.lt_equiv _ _).mpr (by omega)
        have hinner := loop2_inner_ok platform sibs node hlt_nat (hsib node.val (Nat.zero_le _) hlt_nat)
        have hnext : (Std.Usize.wrapping_add node 1#usize).val = node.val + 1 :=
          I2.usize_succ30 platform node (by omega)
        refine ⟨.cont (false, Std.Usize.wrapping_add node 1#usize), ?_,
          ⟨rfl, by dsimp only; omega⟩, by dsimp only; omega⟩
        simp only [lift, bind_ok, hlt, ↓reduceIte, Bool.false_eq_true, hinner]
      · have hlt : ¬ node < (sibs.to_slice).len := fun h =>
          hlt_nat (by have := (UScalar.lt_equiv _ _).mp h; omega)
        refine ⟨.done false, ?_, rfl⟩
        simp only [lift, bind_ok, hlt, ↓reduceIte])
  rw [hb, hbf]

/-- Step 17b: `pair_trace.value_bits` is unconditionally total on every `U32`. -/
theorem value_bits_ok (platform : I1.PlatformWord64) (v : U32) :
    ∃ out, pair_trace.value_bits v = ok out := by
  unfold pair_trace.value_bits pair_trace.value_bits_loop
  have hbits : pair_trace.POOL_V1_PAIR_VALUE_BITS = 30#usize := by
    unfold pair_trace.POOL_V1_PAIR_VALUE_BITS; rfl
  obtain ⟨out, hout, _⟩ := I2.loop_ok_inv30
    (fun st : (Array aspis_core.field.M31 30#usize) × U32 =>
      pair_trace.value_bits_loop.body v st.1 st.2)
    (fun st => 30 - st.2.val)
    (fun st => st.2.val ≤ 30)
    (fun _ => True) (Array.repeat 30#usize aspis_core.field.M31.ZERO, 0#u32) (by simp) (by
      rintro ⟨arr, bit⟩ hle
      dsimp only at hle
      unfold pair_trace.value_bits_loop.body
      have hcast : (UScalar.cast .Usize bit).val = bit.val := by
        simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, platform]
        rw [Nat.mod_eq_of_lt (by omega)]
      by_cases hlt_nat : bit.val < 30
      · have hlt : UScalar.cast .Usize bit < pair_trace.POOL_V1_PAIR_VALUE_BITS := by
          rw [hbits]; exact (UScalar.lt_equiv _ _).mpr (by rw [hcast]; exact hlt_nat)
        obtain ⟨arr1, harr1⟩ := I2.upd_ex29 arr (UScalar.cast .Usize bit)
          (Std.U32.wrapping_shr v bit &&& 1#u32) (by rw [hcast]; exact hlt_nat)
        have hnext : (Std.U32.wrapping_add bit 1#u32).val = bit.val + 1 :=
          u32_wrap_add_one bit (by omega)
        refine ⟨.cont (arr1, Std.U32.wrapping_add bit 1#u32), ?_,
          by dsimp only; omega, by dsimp only; omega⟩
        simp only [lift, bind_ok, hlt, ↓reduceIte, harr1]
      · have hlt : ¬ UScalar.cast .Usize bit < pair_trace.POOL_V1_PAIR_VALUE_BITS := by
          rw [hbits]; intro h
          have h' := (UScalar.lt_equiv _ _).mp h
          rw [hcast] at h'
          exact hlt_nat h'
        refine ⟨.done arr, ?_, trivial⟩
        simp only [lift, bind_ok, hlt, ↓reduceIte])
  exact ⟨out, hout⟩

/-- Step 17a (withdrawal): `compile_forest_from_copies_loop1` is unconditionally total. -/
theorem directions_loop1_ok (platform : I1.PlatformWord64)
    (dirs : Array Bool 3#usize) (sel : Bool)
    (mem : payment_relation.PoolV1MembershipWitnessV1)
    (init : Array aspis_core.field.M31 24#usize) :
    ∃ out, compile_forest_from_copies_loop1 dirs sel mem init 0#u32 = ok out := by
  unfold compile_forest_from_copies_loop1
  have h24 : pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 = 24#usize := by
    unfold pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1; rfl
  obtain ⟨out, hout, _⟩ := I2.loop_ok_inv30
    (fun st : payment_relation.PoolV1MembershipWitnessV1 ×
        (Array aspis_core.field.M31 24#usize) × U32 =>
      compile_forest_from_copies_loop1.body dirs sel st.1 st.2.1 st.2.2)
    (fun st => 24 - st.2.2.val)
    (fun st => st.2.2.val ≤ 24)
    (fun _ => True) (mem, init, 0#u32) (by simp) (by
      rintro ⟨m, arr, lvl⟩ hle
      dsimp only at hle
      unfold compile_forest_from_copies_loop1.body
      have hcast : (UScalar.cast .Usize lvl).val = lvl.val := by
        simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, platform]
        rw [Nat.mod_eq_of_lt (by omega)]
      by_cases hlt_nat : lvl.val < 24
      · have hlt : UScalar.cast .Usize lvl <
            pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 := by
          rw [h24]; exact (UScalar.lt_equiv _ _).mpr (by rw [hcast]; exact hlt_nat)
        have hnext : (Std.U32.wrapping_add lvl 1#u32).val = lvl.val + 1 :=
          u32_wrap_add_one lvl (by omega)
        by_cases h0 : lvl = 0#u32
        · obtain ⟨arr1, harr1⟩ := I2.upd_ex29 arr (UScalar.cast .Usize lvl)
            (core.convert.num.FromU32Bool.from sel) (by rw [hcast]; exact hlt_nat)
          refine ⟨.cont (m, arr1, Std.U32.wrapping_add lvl 1#u32), ?_,
            by dsimp only; omega, by dsimp only; omega⟩
          simp only [lift, bind_ok, hlt, ↓reduceIte, h0]
          rw [h0] at harr1
          simp [h24, harr1]
        · by_cases h20 : lvl ≤ 20#u32
          · obtain ⟨arr1, harr1⟩ := I2.upd_ex29 arr (UScalar.cast .Usize lvl)
              (Std.U32.wrapping_shr m.index (Std.U32.wrapping_sub lvl 1#u32) &&& 1#u32)
              (by rw [hcast]; exact hlt_nat)
            refine ⟨.cont (m, arr1, Std.U32.wrapping_add lvl 1#u32), ?_,
              by dsimp only; omega, by dsimp only; omega⟩
            simp only [lift, bind_ok, hlt, ↓reduceIte, h0, h20]
            simp [harr1]
          · have hl_gt20 : lvl.val > 20 := by
              have : ¬ lvl.val ≤ (20#u32).val := fun h => h20 ((UScalar.le_equiv _ _).mpr h)
              have h20v : (20#u32).val = 20 := rfl
              omega
            have hsub_val : (Std.U32.wrapping_sub lvl 21#u32).val = lvl.val - 21 :=
              u32_wrap_sub_21 lvl (by omega) hlt_nat
            have hsub_cast : (UScalar.cast .Usize (Std.U32.wrapping_sub lvl 21#u32)).val < 3 := by
              simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, platform, hsub_val]
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            let b1 := dirs[(UScalar.cast .Usize (Std.U32.wrapping_sub lvl 21#u32)).val]!
            obtain ⟨arr1, harr1⟩ := I2.upd_ex29 arr (UScalar.cast .Usize lvl)
              (core.convert.num.FromU32Bool.from b1) (by rw [hcast]; exact hlt_nat)
            dsimp only [b1] at harr1
            refine ⟨.cont (m, arr1, Std.U32.wrapping_add lvl 1#u32), ?_,
              by dsimp only; omega, by dsimp only; omega⟩
            simp only [lift, bind_ok, hlt, ↓reduceIte, h0, h20, I2.idx_ok29 dirs _ hsub_cast]
            change (arr.update (UScalar.cast .Usize lvl) (core.convert.num.FromU32Bool.from b1) >>=
              fun a1 => ok (ControlFlow.cont (m, a1, Std.U32.wrapping_add lvl 1#u32))) = _
            rw [harr1, bind_tc_eq, bind_ok]
      · have hlt : ¬ UScalar.cast .Usize lvl <
            pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 := by
          rw [h24]; intro h
          have h' := (UScalar.lt_equiv _ _).mp h
          rw [hcast] at h'
          exact hlt_nat h'
        refine ⟨.done arr, ?_, trivial⟩
        simp only [lift, bind_ok, hlt, ↓reduceIte])
  exact ⟨out, hout⟩

/-- Step 17a (transfer): `compile_forest_from_copies_loop3` is unconditionally total. -/
theorem directions_loop3_ok (platform : I1.PlatformWord64)
    (dirs : Array Bool 3#usize) (sel : Bool)
    (mem : payment_relation.PoolV1MembershipWitnessV1)
    (init : Array aspis_core.field.M31 24#usize) :
    ∃ out, compile_forest_from_copies_loop3 dirs sel mem init 0#u32 = ok out := by
  unfold compile_forest_from_copies_loop3
  have h24 : pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 = 24#usize := by
    unfold pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1; rfl
  obtain ⟨out, hout, _⟩ := I2.loop_ok_inv30
    (fun st : payment_relation.PoolV1MembershipWitnessV1 ×
        (Array aspis_core.field.M31 24#usize) × U32 =>
      compile_forest_from_copies_loop3.body dirs sel st.1 st.2.1 st.2.2)
    (fun st => 24 - st.2.2.val)
    (fun st => st.2.2.val ≤ 24)
    (fun _ => True) (mem, init, 0#u32) (by simp) (by
      rintro ⟨m, arr, lvl⟩ hle
      dsimp only at hle
      unfold compile_forest_from_copies_loop3.body
      have hcast : (UScalar.cast .Usize lvl).val = lvl.val := by
        simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, platform]
        rw [Nat.mod_eq_of_lt (by omega)]
      by_cases hlt_nat : lvl.val < 24
      · have hlt : UScalar.cast .Usize lvl <
            pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 := by
          rw [h24]; exact (UScalar.lt_equiv _ _).mpr (by rw [hcast]; exact hlt_nat)
        have hnext : (Std.U32.wrapping_add lvl 1#u32).val = lvl.val + 1 :=
          u32_wrap_add_one lvl (by omega)
        by_cases h0 : lvl = 0#u32
        · obtain ⟨arr1, harr1⟩ := I2.upd_ex29 arr (UScalar.cast .Usize lvl)
            (core.convert.num.FromU32Bool.from sel) (by rw [hcast]; exact hlt_nat)
          refine ⟨.cont (m, arr1, Std.U32.wrapping_add lvl 1#u32), ?_,
            by dsimp only; omega, by dsimp only; omega⟩
          simp only [lift, bind_ok, hlt, ↓reduceIte, h0]
          rw [h0] at harr1
          simp [h24, harr1]
        · by_cases h20 : lvl ≤ 20#u32
          · obtain ⟨arr1, harr1⟩ := I2.upd_ex29 arr (UScalar.cast .Usize lvl)
              (Std.U32.wrapping_shr m.index (Std.U32.wrapping_sub lvl 1#u32) &&& 1#u32)
              (by rw [hcast]; exact hlt_nat)
            refine ⟨.cont (m, arr1, Std.U32.wrapping_add lvl 1#u32), ?_,
              by dsimp only; omega, by dsimp only; omega⟩
            simp only [lift, bind_ok, hlt, ↓reduceIte, h0, h20]
            simp [harr1]
          · have hl_gt20 : lvl.val > 20 := by
              have : ¬ lvl.val ≤ (20#u32).val := fun h => h20 ((UScalar.le_equiv _ _).mpr h)
              have h20v : (20#u32).val = 20 := rfl
              omega
            have hsub_val : (Std.U32.wrapping_sub lvl 21#u32).val = lvl.val - 21 :=
              u32_wrap_sub_21 lvl (by omega) hlt_nat
            have hsub_cast : (UScalar.cast .Usize (Std.U32.wrapping_sub lvl 21#u32)).val < 3 := by
              simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, platform, hsub_val]
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            let b1 := dirs[(UScalar.cast .Usize (Std.U32.wrapping_sub lvl 21#u32)).val]!
            obtain ⟨arr1, harr1⟩ := I2.upd_ex29 arr (UScalar.cast .Usize lvl)
              (core.convert.num.FromU32Bool.from b1) (by rw [hcast]; exact hlt_nat)
            dsimp only [b1] at harr1
            refine ⟨.cont (m, arr1, Std.U32.wrapping_add lvl 1#u32), ?_,
              by dsimp only; omega, by dsimp only; omega⟩
            simp only [lift, bind_ok, hlt, ↓reduceIte, h0, h20, I2.idx_ok29 dirs _ hsub_cast]
            change (arr.update (UScalar.cast .Usize lvl) (core.convert.num.FromU32Bool.from b1) >>=
              fun a1 => ok (ControlFlow.cont (m, a1, Std.U32.wrapping_add lvl 1#u32))) = _
            rw [harr1, bind_tc_eq, bind_ok]
      · have hlt : ¬ UScalar.cast .Usize lvl <
            pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 := by
          rw [h24]; intro h
          have h' := (UScalar.lt_equiv _ _).mp h
          rw [hcast] at h'
          exact hlt_nat h'
        refine ⟨.done arr, ?_, trivial⟩
        simp only [lift, bind_ok, hlt, ↓reduceIte])
  exact ⟨out, hout⟩

#print axioms single_output_ok
#print axioms super_root_canon_loop0_ok
#print axioms super_root_canon_loop2_ok
#print axioms value_bits_ok
#print axioms directions_loop1_ok
#print axioms directions_loop3_ok
end PTOP.R2L.Inhab
end
