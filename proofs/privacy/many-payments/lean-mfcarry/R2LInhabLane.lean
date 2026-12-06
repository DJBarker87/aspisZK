import R2LInhabGuards

noncomputable section
namespace PTOP.R2L.Inhab
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] Classical.propDecidable

theorem pM25_eq_P_val : I2.pM25 = (aspis_core.field.P).val := by
  unfold I2.pM25 aspis_core.field.P; rfl

theorem m31_zero_not_ge_P : ¬ aspis_core.field.M31.ZERO ≥ aspis_core.field.P := by
  unfold aspis_core.field.M31.ZERO aspis_core.field.P; decide

theorem m31_one_not_ge_P : ¬ aspis_core.field.M31.ONE ≥ aspis_core.field.P := by
  unfold aspis_core.field.M31.ONE aspis_core.field.P; decide

theorem m31_sub_one_zero :
    aspis_core.field.M31.sub aspis_core.field.M31.ONE aspis_core.field.M31.ZERO =
      ok aspis_core.field.M31.ONE := by
  simp only [aspis_core.field.M31.sub, aspis_core.field.M31.ONE, aspis_core.field.M31.ZERO,
    aspis_core.field.P, lift, bind_ok]
  rw [if_pos (by decide)]
  exact congrArg ok (UScalar.eq_of_val_eq (by decide))

theorem m31_sub_zero_one :
    aspis_core.field.M31.sub aspis_core.field.M31.ZERO aspis_core.field.M31.ONE =
      ok 2147483646#u32 := by
  simp only [aspis_core.field.M31.sub, aspis_core.field.M31.ONE, aspis_core.field.M31.ZERO,
    aspis_core.field.P, lift, bind_ok]
  rw [if_neg (by decide)]
  exact congrArg ok (UScalar.eq_of_val_eq (by decide))

theorem m31_sub_one_one :
    aspis_core.field.M31.sub aspis_core.field.M31.ONE aspis_core.field.M31.ONE =
      ok aspis_core.field.M31.ZERO := by
  simp only [aspis_core.field.M31.sub, aspis_core.field.M31.ONE, aspis_core.field.M31.ZERO,
    aspis_core.field.P, lift, bind_ok]
  rw [if_pos (by decide)]
  exact congrArg ok (UScalar.eq_of_val_eq (by decide))

theorem m31_eq_zero_one :
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
      aspis_core.field.M31.ZERO aspis_core.field.M31.ONE = ok false := by
  unfold aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
    aspis_core.field.M31.ZERO aspis_core.field.M31.ONE
  rfl

theorem m31_eq_one_one :
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
      aspis_core.field.M31.ONE aspis_core.field.M31.ONE = ok true := by
  unfold aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq aspis_core.field.M31.ONE
  rfl

/-- Helper: `M31.mul 0 x = ok 0`. -/
theorem m31_mul_zero_left (x : aspis_core.field.M31) :
    aspis_core.field.M31.mul aspis_core.field.M31.ZERO x = ok aspis_core.field.M31.ZERO := by
  obtain ⟨z, hz⟩ := I2.mul_ex29 aspis_core.field.M31.ZERO x
  have hval := (I2.stmt_mul_val29 aspis_core.field.M31.ZERO x z hz).1
  have hz0 : z = aspis_core.field.M31.ZERO := by
    apply UScalar.eq_of_val_eq
    simpa [aspis_core.field.M31.ZERO] using hval
  rwa [hz0] at hz

/-- Helper: `M31.mul x 0 = ok 0`. -/
theorem m31_mul_zero_right (x : aspis_core.field.M31) :
    aspis_core.field.M31.mul x aspis_core.field.M31.ZERO = ok aspis_core.field.M31.ZERO := by
  obtain ⟨z, hz⟩ := I2.mul_ex29 x aspis_core.field.M31.ZERO
  have hval := (I2.stmt_mul_val29 x aspis_core.field.M31.ZERO z hz).1
  have hz0 : z = aspis_core.field.M31.ZERO := by
    apply UScalar.eq_of_val_eq
    simpa [aspis_core.field.M31.ZERO] using hval
  rwa [hz0] at hz

/-- Helper: `M31.mul s inv = ok 1` when `(s.val * inv.val) % pM25 = 1`. -/
theorem m31_mul_inv_one (s inv : aspis_core.field.M31)
    (h : (s.val * inv.val) % I2.pM25 = 1) :
    aspis_core.field.M31.mul s inv = ok aspis_core.field.M31.ONE := by
  obtain ⟨z, hz⟩ := I2.mul_ex29 s inv
  have hval := (I2.stmt_mul_val29 s inv z hz).1
  have hz1 : z = aspis_core.field.M31.ONE := by
    apply UScalar.eq_of_val_eq
    rw [hval, h]
    unfold aspis_core.field.M31.ONE; rfl
  rwa [hz1] at hz

/-- Helper: `M31.ne` on equal elements returns `ok false`. -/
theorem m31_ne_self (x : aspis_core.field.M31) :
    core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31 x x =
      ok false := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_tc_eq, bind_ok]

/-- `pair_tree_profile.digest_is_canonical` returns `ok true` on canonical digests. -/
theorem pair_digest_canonical_ok (platform : I1.PlatformWord64)
    (d : Array aspis_core.field.M31 8#usize) (hc : Compile.DigestTail d 0) :
    pair_tree_profile.digest_is_canonical d = ok true := by
  unfold pair_tree_profile.digest_is_canonical pair_tree_profile.digest_is_canonical_loop
  have hlen : (d.to_slice).len.val = 8 := by
    simp [Array.to_slice, Slice.len, d.property]
  obtain ⟨b, hb, hbt⟩ := I2.loop_ok_inv30
    (fun i : Usize => pair_tree_profile.digest_is_canonical_loop.body d i)
    (fun i => 8 - i.val)
    (fun i => i.val ≤ 8 ∧ Compile.DigestTail d i.val)
    (fun b => b = true) 0#usize ⟨by decide, hc⟩ (by
      intro i ⟨hi, hci⟩
      unfold pair_tree_profile.digest_is_canonical_loop.body
      by_cases hlt_nat : i.val < 8
      · have hlt : i < (d.to_slice).len := (UScalar.lt_equiv _ _).mpr (by omega)
        have hge : ¬ d[i.val]! ≥ aspis_core.field.P :=
          not_le_of_gt (hci i.val (Nat.le_refl _) hlt_nat)
        have hnext_val : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          I2.usize_succ30 platform i (by omega)
        have hci' : Compile.DigestTail d (Std.Usize.wrapping_add i 1#usize).val := by
          intro j hj1 hj2
          rw [hnext_val] at hj1
          exact hci j (by omega) hj2
        refine ⟨.cont (Std.Usize.wrapping_add i 1#usize), ?_, ⟨by omega, hci'⟩, by omega⟩
        simp only [lift, bind_ok, hlt, ↓reduceIte, I2.idx_ok29 d i hlt_nat, hge]
      · have hlt : ¬ i < (d.to_slice).len := fun h =>
          hlt_nat (by have := (UScalar.lt_equiv _ _).mp h; omega)
        refine ⟨.done true, ?_, rfl⟩
        simp only [lift, bind_ok, hlt, ↓reduceIte])
  rw [hb, hbt]

/-- Data-only well-formedness for a pair-leaf witness (`PoolV1PairLeafWitnessV1`). -/
structure PairLeafWF (self : pair_tree_profile.PoolV1PairLeafWitnessV1) : Prop where
  first_canon : Compile.DigestTail self.first_commitment 0
  second_canon : Compile.DigestTail self.second_commitment 0
  occupied_bool : self.second_occupied = aspis_core.field.M31.ZERO ∨
    self.second_occupied = aspis_core.field.M31.ONE
  empty_zero : self.second_occupied = aspis_core.field.M31.ZERO →
    self.second_occupancy_inverse = aspis_core.field.M31.ZERO ∧
    ∀ j : Nat, j < 8 → self.second_commitment[j]! = aspis_core.field.M31.ZERO
  occ_inv : self.second_occupied = aspis_core.field.M31.ONE →
    self.second_occupancy_inverse < aspis_core.field.P ∧
    self.second_commitment[7]! ≠ aspis_core.field.M31.ZERO ∧
    (self.second_commitment[7]!.val * self.second_occupancy_inverse.val) % I2.pM25 = 1

/-- `PoolV1PairLeafWitnessV1.validate` returns `ok (.Ok ())` under `PairLeafWF`. -/
theorem pair_leaf_validate_ok (platform : I1.PlatformWord64)
    (self : pair_tree_profile.PoolV1PairLeafWitnessV1) (wf : PairLeafWF self) :
    pair_tree_profile.PoolV1PairLeafWitnessV1.validate self = ok (.Ok ()) := by
  unfold pair_tree_profile.PoolV1PairLeafWitnessV1.validate
  rw [pair_digest_canonical_ok platform _ (PairLeafWF.first_canon wf), bind_ok]
  simp only [↓reduceIte]
  rw [pair_digest_canonical_ok platform _ (PairLeafWF.second_canon wf), bind_ok]
  simp only [↓reduceIte]
  rcases PairLeafWF.occupied_bool wf with h0 | h1
  · obtain ⟨hinv, hcom⟩ := PairLeafWF.empty_zero wf h0
    have hsent : pair_tree_profile.PoolV1PairLeafWitnessV1.second_sentinel self =
        ok aspis_core.field.M31.ZERO := by
      unfold pair_tree_profile.PoolV1PairLeafWitnessV1.second_sentinel
        pair_tree_profile.POOL_V1_PAIR_SECOND_SENTINEL_LANE
      rw [I2.idx_ok29 self.second_commitment 7#usize (by decide)]
      exact congrArg ok (hcom 7 (by decide))
    have hc0 : self.second_commitment[(0#usize).val]! = aspis_core.field.M31.ZERO := hcom 0 (by decide)
    have hc1 : self.second_commitment[(1#usize).val]! = aspis_core.field.M31.ZERO := hcom 1 (by decide)
    have hc2 : self.second_commitment[(2#usize).val]! = aspis_core.field.M31.ZERO := hcom 2 (by decide)
    have hc3 : self.second_commitment[(3#usize).val]! = aspis_core.field.M31.ZERO := hcom 3 (by decide)
    have hc4 : self.second_commitment[(4#usize).val]! = aspis_core.field.M31.ZERO := hcom 4 (by decide)
    have hc5 : self.second_commitment[(5#usize).val]! = aspis_core.field.M31.ZERO := hcom 5 (by decide)
    have hc6 : self.second_commitment[(6#usize).val]! = aspis_core.field.M31.ZERO := hcom 6 (by decide)
    have hc7 : self.second_commitment[(7#usize).val]! = aspis_core.field.M31.ZERO := hcom 7 (by decide)
    simp only [h0, hinv, m31_zero_not_ge_P, ↓reduceIte, m31_sub_one_zero, m31_sub_zero_one,
      bind_ok, m31_mul_zero_left, m31_mul_zero_right, m31_ne_self, hsent,
      I2.idx_ok29 self.second_commitment 0#usize (by decide),
      I2.idx_ok29 self.second_commitment 1#usize (by decide),
      I2.idx_ok29 self.second_commitment 2#usize (by decide),
      I2.idx_ok29 self.second_commitment 3#usize (by decide),
      I2.idx_ok29 self.second_commitment 4#usize (by decide),
      I2.idx_ok29 self.second_commitment 5#usize (by decide),
      I2.idx_ok29 self.second_commitment 6#usize (by decide),
      I2.idx_ok29 self.second_commitment 7#usize (by decide),
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, Bool.false_eq_true, m31_eq_zero_one]
  · obtain ⟨hinv_lt', hsent_nz, hmul_one⟩ := PairLeafWF.occ_inv wf h1
    have hinv_lt : ¬ self.second_occupancy_inverse ≥ aspis_core.field.P := not_le_of_gt hinv_lt'
    have hsent : pair_tree_profile.PoolV1PairLeafWitnessV1.second_sentinel self =
        ok self.second_commitment[(7#usize).val]! := by
      unfold pair_tree_profile.PoolV1PairLeafWitnessV1.second_sentinel
        pair_tree_profile.POOL_V1_PAIR_SECOND_SENTINEL_LANE
      exact I2.idx_ok29 self.second_commitment 7#usize (by decide)
    have hmul : aspis_core.field.M31.mul self.second_commitment[(7#usize).val]!
        self.second_occupancy_inverse = ok aspis_core.field.M31.ONE :=
      m31_mul_inv_one _ _ hmul_one
    have hsent_eq0 : aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
        self.second_commitment[(7#usize).val]! aspis_core.field.M31.ZERO = ok false := by
      unfold aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
      have hnz : self.second_commitment[(7#usize).val]! ≠ aspis_core.field.M31.ZERO := hsent_nz
      simp only [hnz, decide_false]
    simp only [h1, m31_one_not_ge_P, hinv_lt, ↓reduceIte, m31_sub_one_one, bind_ok,
      m31_mul_zero_left, m31_mul_zero_right, m31_ne_self, hsent, hmul,
      I2.idx_ok29 self.second_commitment 0#usize (by decide),
      I2.idx_ok29 self.second_commitment 1#usize (by decide),
      I2.idx_ok29 self.second_commitment 2#usize (by decide),
      I2.idx_ok29 self.second_commitment 3#usize (by decide),
      I2.idx_ok29 self.second_commitment 4#usize (by decide),
      I2.idx_ok29 self.second_commitment 5#usize (by decide),
      I2.idx_ok29 self.second_commitment 6#usize (by decide),
      I2.idx_ok29 self.second_commitment 7#usize (by decide),
      Bool.false_eq_true, m31_eq_one_one, hsent_eq0]

/-- `PoolV1PairLeafWitnessV1.require_selected_spendable` returns `ok (.Ok ())`. -/
theorem pair_leaf_spendable_ok (platform : I1.PlatformWord64)
    (self : pair_tree_profile.PoolV1PairLeafWitnessV1) (second_slot : Bool)
    (wf : PairLeafWF self)
    (hsel : second_slot = true → self.second_occupied = aspis_core.field.M31.ONE) :
    pair_tree_profile.PoolV1PairLeafWitnessV1.require_selected_spendable self second_slot =
      ok (.Ok ()) := by
  unfold pair_tree_profile.PoolV1PairLeafWitnessV1.require_selected_spendable
  rw [pair_leaf_validate_ok platform self wf, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  cases second_slot with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]
  | true =>
    simp only [↓reduceIte, hsel rfl, m31_ne_self, bind_ok, Bool.false_eq_true]

/-- Helper: `DigestTail d 0` from `< pM25` on all 8 lanes. -/
theorem digest_tail_of_lt_pM25 (d : Array aspis_core.field.M31 8#usize)
    (h : ∀ j, j < 8 → (d[j]!).val < I2.pM25) : Compile.DigestTail d 0 := by
  intro j _ hj
  have hlt := h j hj
  rw [pM25_eq_P_val] at hlt
  exact (UScalar.lt_equiv _ _).mpr hlt

/-- `PoolV1PairLeafWitnessV1.leaf_digest` returns `ok (.Ok d)` with canonical `d`. -/
theorem pair_leaf_digest_ok (platform : I1.PlatformWord64)
    (self : pair_tree_profile.PoolV1PairLeafWitnessV1) (wf : PairLeafWF self) :
    ∃ d, pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest self = ok (.Ok d) ∧
      Compile.DigestTail d 0 := by
  have hR7 : (self.second_commitment[7]!).val < I2.pM25 := by
    rw [pM25_eq_P_val]
    exact (UScalar.lt_equiv _ _).mp (PairLeafWF.second_canon wf 7 (by omega) (by decide))
  obtain ⟨d, hd, hcanon⟩ := I2.compress_ok29 platform self.first_commitment self.second_commitment hR7
  refine ⟨d, ?_, digest_tail_of_lt_pM25 d (fun j hj => (hcanon j hj).2)⟩
  unfold pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest format.pool_v1_tree_parent
  rw [pair_leaf_validate_ok platform self wf, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hd]

/-- Step 2 loop: `lane_root_loop` returns `ok anchor` with canonical `anchor`. -/
theorem lane_root_loop_ok (platform : I1.PlatformWord64)
    (pvmwv : payment_relation.PoolV1MembershipWitnessV1)
    (hsib : Compile.DigestsTail pvmwv.siblings 0)
    (current : Array aspis_core.field.M31 8#usize) (hcur0 : Compile.DigestTail current 0) :
    ∃ anchor, pair_forest_trace.lane_root_loop { start := 0#u32, «end» := 20#u32 } pvmwv current =
      ok anchor ∧ Compile.DigestTail anchor 0 := by
  unfold pair_forest_trace.lane_root_loop
  exact I2.loop_ok_inv30
    (fun st : (core.ops.range.Range U32) × (Array aspis_core.field.M31 8#usize) =>
      pair_forest_trace.lane_root_loop.body pvmwv st.1 st.2)
    (fun st => 20 - st.1.start.val)
    (fun st => st.1.«end» = 20#u32 ∧ st.1.start.val ≤ 20 ∧ Compile.DigestTail st.2 0)
    (fun anchor => Compile.DigestTail anchor 0)
    ({ start := 0#u32, «end» := 20#u32 }, current) ⟨rfl, by simp, hcur0⟩ (by
      rintro ⟨iter, cur⟩ ⟨hend, hle, hcur⟩
      unfold pair_forest_trace.lane_root_loop.body
      by_cases hlt_nat : iter.start.val < 20
      · have hlt_v : iter.start.val < iter.«end».val := by rw [hend]; exact hlt_nat
        have hmax : iter.start.val < U32.max := by scalar_tac
        have hnext : ∃ iter1 : core.ops.range.Range U32,
            core.iter.range.IteratorRange.next core.iter.range.StepU32 iter = ok (some iter.start, iter1) ∧
            iter1.«end» = 20#u32 ∧ iter1.start.val = iter.start.val + 1 := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdU32.lt, core.clone.impls.CloneU32.clone,
            hlt_v, hmax]
          exact hend
        obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
        have hcast_val : (UScalar.cast .Usize iter.start).val = iter.start.val := by
          simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, platform]
          rw [Nat.mod_eq_of_lt (by omega)]
        have hcast_lt : (UScalar.cast .Usize iter.start).val < 20 := by omega
        let sib := pvmwv.siblings[(UScalar.cast .Usize iter.start).val]!
        have hsib_cur : Compile.DigestTail sib 0 := by
          dsimp only [sib]; rw [hcast_val]
          exact hsib iter.start.val (Nat.zero_le _) hlt_nat
        have hcur7 : (cur[7]!).val < I2.pM25 := by
          rw [pM25_eq_P_val]
          exact (UScalar.lt_equiv _ _).mp (hcur 7 (by omega) (by decide))
        have hsib7 : (sib[7]!).val < I2.pM25 := by
          rw [pM25_eq_P_val]
          exact (UScalar.lt_equiv _ _).mp (hsib_cur 7 (by omega) (by decide))
        by_cases hbit : (Std.U32.wrapping_shr pvmwv.index iter.start &&& 1#u32) = 0#u32
        · obtain ⟨next_cur, hcomp, hcanon⟩ := I2.compress_ok29 platform cur sib hsib7
          dsimp only [sib] at hcomp
          rw [hcast_val] at hcomp
          simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hcomp
          refine ⟨.cont (iter1, next_cur), ?_,
            ⟨hend1, by dsimp only; omega, digest_tail_of_lt_pM25 next_cur (fun j hj => (hcanon j hj).2)⟩,
            by dsimp only; omega⟩
          simp [hnext_eq, lift, I2.idx_ok29 pvmwv.siblings _ hcast_lt,
            hbit, format.pool_v1_tree_parent, hcomp]
        · obtain ⟨next_cur, hcomp, hcanon⟩ := I2.compress_ok29 platform sib cur hcur7
          dsimp only [sib] at hcomp
          rw [hcast_val] at hcomp
          simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hcomp
          refine ⟨.cont (iter1, next_cur), ?_,
            ⟨hend1, by dsimp only; omega, digest_tail_of_lt_pM25 next_cur (fun j hj => (hcanon j hj).2)⟩,
            by dsimp only; omega⟩
          simp [hnext_eq, lift, I2.idx_ok29 pvmwv.siblings _ hcast_lt,
            hbit, format.pool_v1_tree_parent, hcomp]
      · have hge : ¬ iter.start.val < iter.«end».val := by rw [hend]; exact hlt_nat
        refine ⟨.done cur, ?_, hcur⟩
        simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
          core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
          core.cmp.impls.PartialOrdU32.lt, hge])

/-- Step 2: `lane_root` returns `ok (.Ok anchor)` with canonical `anchor`. -/
theorem lane_root_ok (platform : I1.PlatformWord64)
    (input : pair_trace.PoolV1PairInputNoteWitnessV1)
    (hleaf : PairLeafWF input.pair_leaf)
    (hsib : Compile.DigestsTail input.membership.siblings 0) :
    ∃ anchor, pair_forest_trace.lane_root input = ok (.Ok anchor) ∧
      Compile.DigestTail anchor 0 := by
  obtain ⟨leaf, hld, hlc⟩ := pair_leaf_digest_ok platform input.pair_leaf hleaf
  obtain ⟨anchor, hloop, hanc⟩ :=
    lane_root_loop_ok platform input.membership hsib leaf hlc
  refine ⟨anchor, ?_, hanc⟩
  unfold pair_forest_trace.lane_root
  rw [hld, bind_ok]
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok, hloop]

#print axioms pair_digest_canonical_ok
#print axioms pair_leaf_validate_ok
#print axioms pair_leaf_spendable_ok
#print axioms pair_leaf_digest_ok
#print axioms lane_root_ok
end PTOP.R2L.Inhab
end
