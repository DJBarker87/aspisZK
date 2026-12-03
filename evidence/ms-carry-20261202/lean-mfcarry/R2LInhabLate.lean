import R2LInhabTwoOut

noncomputable section
namespace PTOP.R2L.Inhab
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] Classical.propDecidable

private theorem usize_wrap_add_one (platform : I1.PlatformWord64) (x : Usize) (hx : x.val < 100) :
    (Std.Usize.wrapping_add x 1#usize).val = x.val + 1 := by
  let one : Usize := 1#usize
  change (x.bv + one.bv).toNat = x.val + 1
  rw [BitVec.toNat_add, UScalar.bv_toNat]
  have h1 : one.bv.toNat = 1 := rfl
  rw [h1, platform, Nat.mod_eq_of_lt (by omega)]

private theorem u64_wrap_add_one (x : U64) (hx : x.val < 2000000) :
    (Std.U64.wrapping_add x 1#u64).val = x.val + 1 := by
  let one : U64 := 1#u64
  change (x.bv + one.bv).toNat = x.val + 1
  rw [BitVec.toNat_add, UScalar.bv_toNat]
  have h1 : one.bv.toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem u64_shr_and_one (x : U64) (i : U32) (hi : i.val < 64) :
    ((Std.U64.wrapping_shr x i) &&& 1#u64).val = (x.val / 2 ^ i.val) % 2 := by
  have h1 : (Std.U64.wrapping_shr x i).val = x.val / 2 ^ i.val := by
    change (x.bv >>> (i.bv.toNat % 64)).toNat = x.val / 2 ^ i.val
    rw [BitVec.toNat_ushiftRight, UScalar.bv_toNat, UScalar.bv_toNat,
      Nat.mod_eq_of_lt hi, Nat.shiftRight_eq_div_pow]
  rw [I2.and1_val27, h1]

private theorem digestsTail_update {n : Usize} (a b : Array Digest n) (i : Usize) (v : Digest)
    (hi : i.val < n.val) (ha : Compile.DigestsTail a 0) (hv : Compile.DigestTail v 0)
    (hupd : Array.update a i v = ok b) :
    Compile.DigestsTail b 0 := by
  have hl : a.val.length = n.val := a.property
  obtain ⟨out, hout, houtset⟩ := I2.spec_to_ok29 (Array.update_spec a i v (by simp [hl, hi]))
  rw [hupd] at hout
  have hbo : b = out := Result.ok_injective hout
  subst hbo
  subst houtset
  intro k _ hk
  have hget : (a.set i v)[k]! = if k = i.val then v else a[k]! := by
    simp only [Array.getElem!_Nat_eq, Array.set_val_eq]
    by_cases hki : k = i.val
    · subst hki
      simp only [↓reduceIte, List.getElem!_eq_getElem?_getD,
        List.getElem?_set_self (by omega : i.val < a.val.length), Option.getD_some]
    · simp only [hki, ↓reduceIte, List.getElem!_eq_getElem?_getD,
        List.getElem?_set_ne (Ne.symm hki)]
  rw [hget]
  split
  · exact hv
  · exact ha k (Nat.zero_le _) hk

/-- `pool_v1_tree_parent` succeeds on any canonical right digest and produces a canonical digest. -/
theorem pool_v1_tree_parent_ok (platform : I1.PlatformWord64) (l r : Digest)
    (hr : Compile.DigestTail r 0) :
    ∃ out, format.pool_v1_tree_parent l r = ok out ∧ Compile.DigestTail out 0 := by
  have hr7 : (r[7]!).val < I2.pM25 := by
    rw [pM25_eq_P_val]
    exact (UScalar.lt_equiv _ _).mp (hr 7 (by omega) (by decide))
  obtain ⟨out, hcomp, hcanon⟩ := I2.compress_ok29 platform l r hr7
  refine ⟨out, ?_, digest_tail_of_lt_pM25 out (fun j hj => (hcanon j hj).2)⟩
  unfold format.pool_v1_tree_parent
  exact hcomp

/-- `pair_empty_roots` always succeeds and returns 21 canonical digests. -/
theorem pair_empty_roots_ok (platform : I1.PlatformWord64) :
    ∃ empty, pair_trace.pair_empty_roots = ok empty ∧ Compile.DigestsTail empty 0 := by
  have h20 : (20#usize).val = 20 := rfl
  have h21 : (21#usize).val = 21 := rfl
  let zero : Digest := Array.repeat 8#usize aspis_core.field.M31.ZERO
  have hzero_canon : Compile.DigestTail zero 0 := by
    intro j _ hj
    have hget : zero[j]! = aspis_core.field.M31.ZERO := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hget]
    unfold aspis_core.field.M31.ZERO aspis_core.field.P
    decide
  let roots0 : Array Digest 21#usize := Array.repeat 21#usize zero
  have hroots0_canon : Compile.DigestsTail roots0 0 := by
    intro k _ hk
    have hk21 : k < 21 := by rw [← h21]; exact hk
    have hget : roots0[k]! = zero := by
      rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD]
      change (List.replicate 21 zero)[k]?.getD default = zero
      rw [List.getElem?_replicate, if_pos hk21]; rfl
    rw [hget]; exact hzero_canon
  obtain ⟨a, ha, ha_canon⟩ := pool_v1_tree_parent_ok platform zero zero hzero_canon
  obtain ⟨a1, ha1⟩ := I2.upd_ex29 roots0 0#usize a (by decide)
  have ha1_canon : Compile.DigestsTail a1 0 :=
    digestsTail_update roots0 a1 0#usize a (by decide) hroots0_canon ha_canon ha1
  have hloop : ∃ empty,
      pair_trace.pair_empty_roots_loop
        { start := 0#usize, «end» := pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH } a1 = ok empty ∧
      Compile.DigestsTail empty 0 := by
    unfold pair_trace.pair_empty_roots_loop
    exact I2.loop_ok_inv30
      (fun st : (core.ops.range.Range Usize) × (Array Digest 21#usize) =>
        pair_trace.pair_empty_roots_loop.body st.1 st.2)
      (fun st => 20 - st.1.start.val)
      (fun st => st.1.«end» = 20#usize ∧ st.1.start.val ≤ 20 ∧ Compile.DigestsTail st.2 0)
      (fun empty => Compile.DigestsTail empty 0)
      ({ start := 0#usize, «end» := pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH }, a1)
      ⟨by unfold pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH; rfl, by simp, ha1_canon⟩ (by
        rintro ⟨iter, roots⟩ ⟨hend, hle, hrc⟩
        dsimp only at hend hle hrc
        unfold pair_trace.pair_empty_roots_loop.body
        have hmax : iter.start.val < UScalar.max UScalarTy.Usize := by
          simp only [UScalar.max, UScalarTy.numBits, platform]; omega
        by_cases hlt_nat : iter.start.val < 20
        · have hlt_v : iter.start.val < iter.«end».val := by rw [hend, h20]; exact hlt_nat
          have hnext : ∃ iter1 : core.ops.range.Range Usize,
              core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
                ok (some iter.start, iter1) ∧
              iter1.«end» = 20#usize ∧ iter1.start.val = iter.start.val + 1 := by
            simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
              core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
              core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone,
              hlt_v, hmax]
            exact hend
          obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
          have hcur_canon : Compile.DigestTail (roots[iter.start.val]!) 0 :=
            hrc iter.start.val (Nat.zero_le _) (by rw [h21]; omega)
          obtain ⟨par, hpar, hpar_canon⟩ :=
            pool_v1_tree_parent_ok platform (roots[iter.start.val]!) (roots[iter.start.val]!) hcur_canon
          have hadd : (Std.Usize.wrapping_add iter.start 1#usize).val = iter.start.val + 1 :=
            usize_wrap_add_one platform iter.start (by omega)
          obtain ⟨roots1, hupd⟩ := I2.upd_ex29 roots (Std.Usize.wrapping_add iter.start 1#usize) par
            (by rw [h21]; omega)
          have hrc1 : Compile.DigestsTail roots1 0 :=
            digestsTail_update roots roots1 _ par (by rw [h21]; omega) hrc hpar_canon hupd
          refine ⟨.cont (iter1, roots1), ?_, ⟨hend1, by rw [hstart1]; omega, hrc1⟩, by dsimp only; omega⟩
          simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hpar
          rw [hnext_eq, bind_ok]
          simp [I2.idx_ok29 roots iter.start (by rw [h21]; omega), hpar, lift, hupd]
        · have hnlt : ¬ iter.start.val < iter.«end».val := by rw [hend, h20]; omega
          have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
              ok (none, iter) := by
            simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
              core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
              core.cmp.impls.PartialOrdUsize.lt, hnlt]
          refine ⟨.done roots, ?_, hrc⟩
          rw [hnext, bind_ok]; simp)
  obtain ⟨empty, hempty, hcanon⟩ := hloop
  refine ⟨empty, ?_, hcanon⟩
  unfold pair_trace.pair_empty_roots
  dsimp only [zero, roots0] at ha ha1
  simp only [ha, bind_ok, ha1, hempty]

theorem pool_v1_leaf_capacity_eq :
    incremental_merkle.POOL_V1_LEAF_CAPACITY = ok 1048576#u64 := by
  unfold incremental_merkle.POOL_V1_LEAF_CAPACITY format.POOL_V1_TREE_DEPTH
  change UScalar.shiftLeft_UScalar 1#u64 20#usize = ok 1048576#u64
  unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
  have hlt : (20#usize).val < UScalarTy.U64.numBits := by decide
  simp only [hlt, ↓reduceIte]
  rfl

theorem root_history_location_ok (platform : I1.PlatformWord64) (seq : U64) :
    ∃ loc, root_history.root_history_location seq = ok loc := by
  have hcap : root_history.POOL_V1_ROOT_HISTORY_CAPACITY = ok 256#usize := by
    unfold root_history.POOL_V1_ROOT_HISTORY_CAPACITY root_history.POOL_V1_ROOT_HISTORY_CAPACITY_LOG2
    change UScalar.shiftLeft_UScalar 1#usize 8#u8 = ok 256#usize
    unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
    have hlt : (8#u8).val < UScalarTy.Usize.numBits := by
      simp only [UScalarTy.numBits, platform]; decide
    simp only [hlt, ↓reduceIte]
    congr 1
    apply UScalar.eq_of_val_eq
    change ((1#usize).bv <<< (8#u8).val).toNat = (256#usize).val
    rw [BitVec.toNat_shiftLeft, UScalar.bv_toNat]
    have h1 : (1#usize).val = 1 := rfl
    have h8 : (8#u8).val = 8 := rfl
    have h256 : (256#usize).val = 256 := rfl
    rw [h1, h8, h256, UScalarTy.Usize_numBits_eq, platform]
    decide
  have hcast : (UScalar.cast .U64 256#usize) = 256#u64 := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq]
    decide
  have hdiv : ∃ q, seq / 256#u64 = ok q := by
    change ∃ q, UScalar.div seq 256#u64 = ok q
    unfold UScalar.div
    simp
  have hrem : ∃ r, seq % 256#u64 = ok r := by
    change ∃ r, UScalar.rem seq 256#u64 = ok r
    unfold UScalar.rem
    simp
  obtain ⟨q, hq⟩ := hdiv
  obtain ⟨r, hr⟩ := hrem
  refine ⟨{ page_number := q, slot := UScalar.cast .U16 r }, ?_⟩
  unfold root_history.root_history_location
  rw [hcap, bind_ok]
  simp only [lift, bind_ok, hcast, hq, hr]

/-- `reconstruct_nonfull_root_from_level` succeeds whenever `next_leaf_index < 2^20` and `start_level ≤ 20`. -/
theorem reconstruct_nonfull_root_from_level_ok (platform : I1.PlatformWord64)
    (self : incremental_merkle.IncrementalMerkleTreeV1)
    (empty : Array Digest 21#usize) (start_level : Usize)
    (hcap : self.next_leaf_index.val < 1048576)
    (hstart : start_level.val ≤ 20)
    (hempty : Compile.DigestsTail empty 0)
    (hfront : Compile.DigestsTail self.frontier 0) :
    ∃ root,
      incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level self empty start_level =
        ok (.Ok root) ∧
      Compile.DigestTail root 0 := by
  have h20 : (20#usize).val = 20 := rfl
  have h21 : (21#usize).val = 21 := rfl
  have h1048576 : (1048576#u64).val = 1048576 := rfl
  have hnode0_canon : Compile.DigestTail (empty[start_level.val]!) 0 :=
    hempty start_level.val (Nat.zero_le _) (by rw [h21]; omega)
  have hloop : ∃ root,
      incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
        { start := start_level, «end» := format.POOL_V1_TREE_DEPTH }
        self.next_leaf_index self.frontier empty (empty[start_level.val]!) = ok root ∧
      Compile.DigestTail root 0 := by
    unfold incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
    exact I2.loop_ok_inv30
      (fun st : (core.ops.range.Range Usize) × Digest =>
        incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
          self.next_leaf_index self.frontier empty st.1 st.2)
      (fun st => 20 - st.1.start.val)
      (fun st => st.1.«end» = 20#usize ∧ st.1.start.val ≤ 20 ∧ Compile.DigestTail st.2 0)
      (fun root => Compile.DigestTail root 0)
      ({ start := start_level, «end» := format.POOL_V1_TREE_DEPTH }, empty[start_level.val]!)
      ⟨by unfold format.POOL_V1_TREE_DEPTH; rfl, hstart, hnode0_canon⟩ (by
        rintro ⟨iter, node⟩ ⟨hend, hle, hnc⟩
        dsimp only at hend hle hnc
        unfold incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
        have hmax : iter.start.val < UScalar.max UScalarTy.Usize := by
          simp only [UScalar.max, UScalarTy.numBits, platform]; omega
        by_cases hlt_nat : iter.start.val < 20
        · have hlt_v : iter.start.val < iter.«end».val := by rw [hend, h20]; exact hlt_nat
          have hnext : ∃ iter1 : core.ops.range.Range Usize,
              core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
                ok (some iter.start, iter1) ∧
              iter1.«end» = 20#usize ∧ iter1.start.val = iter.start.val + 1 := by
            simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
              core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
              core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone,
              hlt_v, hmax]
            exact hend
          obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
          by_cases hbit :
              (Std.U64.wrapping_shr self.next_leaf_index (UScalar.cast .U32 iter.start) &&& 1#u64) = 0#u64
          · have hec : Compile.DigestTail (empty[iter.start.val]!) 0 :=
              hempty iter.start.val (Nat.zero_le _) (by rw [h21]; omega)
            obtain ⟨node1, hpar, hnc1⟩ := pool_v1_tree_parent_ok platform node (empty[iter.start.val]!) hec
            refine ⟨.cont (iter1, node1), ?_, ⟨hend1, by rw [hstart1]; omega, hnc1⟩, by dsimp only; omega⟩
            simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hpar
            rw [hnext_eq, bind_ok]
            simp [lift, hbit, I2.idx_ok29 empty iter.start (by rw [h21]; omega), hpar]
          · obtain ⟨node1, hpar, hnc1⟩ := pool_v1_tree_parent_ok platform (self.frontier[iter.start.val]!) node hnc
            refine ⟨.cont (iter1, node1), ?_, ⟨hend1, by rw [hstart1]; omega, hnc1⟩, by dsimp only; omega⟩
            simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hpar
            rw [hnext_eq, bind_ok]
            simp [lift, hbit, I2.idx_ok29 self.frontier iter.start (by rw [h20]; omega), hpar]
        · have hnlt : ¬ iter.start.val < iter.«end».val := by rw [hend, h20]; omega
          have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
              ok (none, iter) := by
            simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
              core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
              core.cmp.impls.PartialOrdUsize.lt, hnlt]
          refine ⟨.done node, ?_, hnc⟩
          rw [hnext, bind_ok]; simp)
  obtain ⟨root, hroot, hrc⟩ := hloop
  refine ⟨root, ?_, hrc⟩
  unfold incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
  rw [pool_v1_leaf_capacity_eq, bind_ok]
  have hge : ¬ self.next_leaf_index ≥ 1048576#u64 := by
    intro h; have := (UScalar.le_equiv _ _).mp h; rw [h1048576] at this; omega
  have hgt : ¬ start_level > format.POOL_V1_TREE_DEPTH := by
    unfold format.POOL_V1_TREE_DEPTH
    intro h; have := (UScalar.lt_equiv _ _).mp h; rw [h20] at this; omega
  simp only [hge, hgt, ↓reduceIte]
  rw [I2.idx_ok29 empty start_level (by rw [h21]; omega), bind_ok, hroot, bind_ok]

/-- `validate_with_empty_roots` returns `ok (.Ok ())` on a canonical non-full tree snapshot. -/
theorem validate_with_empty_roots_ok (platform : I1.PlatformWord64)
    (self : incremental_merkle.IncrementalMerkleTreeV1)
    (empty : Array Digest 21#usize)
    (hcap : self.next_leaf_index.val < 1048576)
    (hfront_empty : ∀ l : Nat, l < 20 → (self.next_leaf_index.val / 2 ^ l) % 2 = 0 →
      self.frontier[l]! = empty[l]!)
    (hroot0 : self.next_leaf_index = 0#u64 → self.root = empty[20]!)
    (hroot_nz : self.next_leaf_index ≠ 0#u64 →
      incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root self empty = ok (.Ok self.root)) :
    incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots self empty = ok (.Ok ()) := by
  have h20 : (20#usize).val = 20 := rfl
  have h21 : (21#usize).val = 21 := rfl
  have h1048576 : (1048576#u64).val = 1048576 := rfl
  have hloop :
      incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots_loop
        self.next_leaf_index self.frontier empty true 0#usize = ok true := by
    unfold incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots_loop
    obtain ⟨res, hres, htrue⟩ := I2.loop_ok_inv30
      (fun st : Bool × Usize =>
        incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots_loop.body
          self.next_leaf_index self.frontier empty st.1 st.2)
      (fun st => 20 - st.2.val)
      (fun st => st.1 = true ∧ st.2.val ≤ 20)
      (fun r => r = true)
      (true, 0#usize) ⟨rfl, by simp⟩ (by
        rintro ⟨can, lvl⟩ ⟨hcan, hle⟩
        dsimp only at hcan hle
        subst hcan
        unfold incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots_loop.body
        by_cases hlt_nat : lvl.val < 20
        · have hlt : lvl < format.POOL_V1_TREE_DEPTH := by
            unfold format.POOL_V1_TREE_DEPTH
            exact (UScalar.lt_equiv _ _).mpr (by rw [h20]; exact hlt_nat)
          have hcast_val : (UScalar.cast .U32 lvl).val = lvl.val := by
            simp only [UScalar.cast_val_eq, UScalarTy.numBits]
            rw [Nat.mod_eq_of_lt (by omega)]
          have hbit_val :
              ((Std.U64.wrapping_shr self.next_leaf_index (UScalar.cast .U32 lvl)) &&& 1#u64).val =
                (self.next_leaf_index.val / 2 ^ lvl.val) % 2 := by
            rw [u64_shr_and_one _ _ (by omega), hcast_val]
          have hadd : (Std.Usize.wrapping_add lvl 1#usize).val = lvl.val + 1 :=
            usize_wrap_add_one platform lvl (by omega)
          refine ⟨.cont (true, Std.Usize.wrapping_add lvl 1#usize), ?_,
            ⟨rfl, by dsimp only; omega⟩, by dsimp only; omega⟩
          simp only [↓reduceIte, hlt, lift, bind_ok]
          by_cases hnz :
              ((Std.U64.wrapping_shr self.next_leaf_index (UScalar.cast .U32 lvl) &&& 1#u64) != 0#u64) = true
          · simp only [hnz, ↓reduceIte, bind_ok]
          · have hbit0 : (self.next_leaf_index.val / 2 ^ lvl.val) % 2 = 0 := by
              rw [← hbit_val]
              simp only [bne_iff_ne, ne_eq, not_not] at hnz
              rw [hnz]; rfl
            have heq_slot : self.frontier[lvl.val]! = empty[lvl.val]! :=
              hfront_empty lvl.val hlt_nat hbit0
            have harreq :
                core.array.equality.PartialEqArray.eq
                  aspis_core.field.M31.Insts.CoreCmpPartialEqM31
                  (empty[lvl.val]!) (empty[lvl.val]!) = ok true := by
              unfold core.array.equality.PartialEqArray.eq
              simp only [↓reduceIte]
              exact m31_allM_self _
            simp only [hnz, Bool.false_eq_true, ↓reduceIte]
            rw [I2.idx_ok29 self.frontier lvl (by rw [h20]; omega), bind_ok,
              I2.idx_ok29 empty lvl (by rw [h21]; omega), bind_ok,
              heq_slot, harreq, bind_ok]
        · have hnlt : ¬ lvl < format.POOL_V1_TREE_DEPTH := by
            unfold format.POOL_V1_TREE_DEPTH
            intro h; have := (UScalar.lt_equiv _ _).mp h; rw [h20] at this; omega
          refine ⟨.done true, ?_, rfl⟩
          simp only [↓reduceIte, hnlt])
    rw [hres, htrue]
  unfold incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots
  rw [pool_v1_leaf_capacity_eq, bind_ok]
  have hgt : ¬ self.next_leaf_index > 1048576#u64 := by
    intro h; have := (UScalar.lt_equiv _ _).mp h; rw [h1048576] at this; omega
  simp only [hgt, ↓reduceIte]
  rw [hloop, bind_ok]
  simp only [↓reduceIte]
  by_cases h0 : self.next_leaf_index = 0#u64
  · simp only [h0, ↓reduceIte]
    unfold format.POOL_V1_TREE_DEPTH
    rw [I2.idx_ok29 empty 20#usize (by decide), bind_ok]
    rw [h20, ← hroot0 h0, m31_array_ne_self, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · have hlt_cap : self.next_leaf_index < 1048576#u64 :=
      (UScalar.lt_equiv _ _).mpr (by rw [h1048576]; exact hcap)
    simp only [h0, ↓reduceIte, hlt_cap]
    rw [hroot_nz h0, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [m31_array_ne_self, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]

/-- `append_one_core_v1` succeeds whenever `leaf_index < 2^20` and inputs are canonical. -/
theorem append_one_core_v1_ok (platform : I1.PlatformWord64)
    (leaf_index : U64) (source_frontier : Array Digest 20#usize)
    (leaf : Digest) (empty : Array Digest 21#usize)
    (hcap : leaf_index.val < 1048576)
    (hfront : Compile.DigestsTail source_frontier 0)
    (hleaf : Compile.DigestTail leaf 0)
    (hempty : Compile.DigestsTail empty 0) :
    ∃ next receipt,
      incremental_merkle.append_one_core_v1 leaf_index source_frontier leaf empty =
        ok (.Ok (next, receipt)) := by
  have h20 : (20#usize).val = 20 := rfl
  have h21 : (21#usize).val = 21 := rfl
  have hloop : ∃ res : (Array Digest 20#usize) × Digest × Usize,
      incremental_merkle.append_one_core_v1_loop leaf_index empty source_frontier leaf 0#usize = ok res ∧
      res.2.2.val ≤ 20 ∧
      Compile.DigestsTail res.1 0 ∧
      Compile.DigestTail res.2.1 0 ∧
      (res.2.2.val < 20 → (leaf_index.val / 2 ^ res.2.2.val) % 2 = 0) := by
    unfold incremental_merkle.append_one_core_v1_loop
    exact I2.loop_ok_inv30
      (fun st : (Array Digest 20#usize) × Digest × Usize =>
        incremental_merkle.append_one_core_v1_loop.body leaf_index empty st.1 st.2.1 st.2.2)
      (fun st => 20 - st.2.2.val)
      (fun st => st.2.2.val ≤ 20 ∧ Compile.DigestsTail st.1 0 ∧ Compile.DigestTail st.2.1 0)
      (fun res => res.2.2.val ≤ 20 ∧ Compile.DigestsTail res.1 0 ∧ Compile.DigestTail res.2.1 0 ∧
        (res.2.2.val < 20 → (leaf_index.val / 2 ^ res.2.2.val) % 2 = 0))
      (source_frontier, leaf, 0#usize)
      ⟨by simp, hfront, hleaf⟩ (by
        rintro ⟨fr, car, cl⟩ ⟨hle, hfrc, hcc⟩
        dsimp only at hle hfrc hcc
        unfold incremental_merkle.append_one_core_v1_loop.body
        by_cases hlt_nat : cl.val < 20
        · have hlt : cl < format.POOL_V1_TREE_DEPTH := by
            unfold format.POOL_V1_TREE_DEPTH
            exact (UScalar.lt_equiv _ _).mpr (by rw [h20]; exact hlt_nat)
          have hcast_val : (UScalar.cast .U32 cl).val = cl.val := by
            simp only [UScalar.cast_val_eq, UScalarTy.numBits]; rw [Nat.mod_eq_of_lt (by omega)]
          have hbit_val :
              ((Std.U64.wrapping_shr leaf_index (UScalar.cast .U32 cl)) &&& 1#u64).val =
                (leaf_index.val / 2 ^ cl.val) % 2 := by
            rw [u64_shr_and_one _ _ (by omega), hcast_val]
          by_cases hbit1 :
              (Std.U64.wrapping_shr leaf_index (UScalar.cast .U32 cl) &&& 1#u64) = 1#u64
          · obtain ⟨car1, hpar, hcc1⟩ := pool_v1_tree_parent_ok platform (fr[cl.val]!) car hcc
            have hec : Compile.DigestTail (empty[cl.val]!) 0 :=
              hempty cl.val (Nat.zero_le _) (by rw [h21]; omega)
            obtain ⟨fr1, hupd⟩ := I2.upd_ex29 fr cl (empty[cl.val]!) (by rw [h20]; omega)
            have hfrc1 : Compile.DigestsTail fr1 0 :=
              digestsTail_update fr fr1 cl (empty[cl.val]!) (by rw [h20]; omega) hfrc hec hupd
            have hadd : (Std.Usize.wrapping_add cl 1#usize).val = cl.val + 1 :=
              usize_wrap_add_one platform cl (by omega)
            refine ⟨.cont (fr1, car1, Std.Usize.wrapping_add cl 1#usize), ?_,
              ⟨by dsimp only; omega, hfrc1, hcc1⟩, by dsimp only; omega⟩
            simp only [hlt, ↓reduceIte, lift, bind_ok, hbit1]
            rw [I2.idx_ok29 fr cl (by rw [h20]; omega), bind_ok, hpar, bind_ok,
              I2.idx_ok29 empty cl (by rw [h21]; omega), bind_ok, hupd, bind_ok]
          · have hbit0 : (leaf_index.val / 2 ^ cl.val) % 2 = 0 := by
              have hne1 : ((Std.U64.wrapping_shr leaf_index (UScalar.cast .U32 cl)) &&& 1#u64).val ≠ 1 := by
                intro h1
                apply hbit1
                apply UScalar.eq_of_val_eq
                exact h1
              rw [← hbit_val]
              have hlt2 : ((Std.U64.wrapping_shr leaf_index (UScalar.cast .U32 cl)) &&& 1#u64).val < 2 := by
                rw [hbit_val]; exact Nat.mod_lt _ (by omega)
              omega
            refine ⟨.done (fr, car, cl), ?_, ⟨hle, hfrc, hcc, fun _ => hbit0⟩⟩
            simp only [hlt, ↓reduceIte, lift, bind_ok, hbit1]
        · have hnlt : ¬ cl < format.POOL_V1_TREE_DEPTH := by
            unfold format.POOL_V1_TREE_DEPTH
            intro h; have := (UScalar.lt_equiv _ _).mp h; rw [h20] at this; omega
          refine ⟨.done (fr, car, cl), ?_, ⟨hle, hfrc, hcc, fun h => absurd h hlt_nat⟩⟩
          simp only [hnlt, ↓reduceIte])
  obtain ⟨⟨fr, root, cl⟩, hloop_eq, hcl_le, hfr_canon, hroot_canon, hcl_bit0⟩ := hloop
  dsimp only at hcl_le hfr_canon hroot_canon hcl_bit0
  unfold incremental_merkle.append_one_core_v1
  rw [pool_v1_leaf_capacity_eq, bind_ok]
  have hne_cap : leaf_index ≠ 1048576#u64 := by
    intro h; rw [h] at hcap; exact absurd hcap (by decide)
  simp only [hne_cap, ↓reduceIte, hloop_eq, bind_ok, lift]
  have hnext_val : (Std.U64.wrapping_add leaf_index 1#u64).val = leaf_index.val + 1 :=
    u64_wrap_add_one leaf_index (by omega)
  by_cases hfull : cl = format.POOL_V1_TREE_DEPTH
  · obtain ⟨loc, hloc⟩ := root_history_location_ok platform (Std.U64.wrapping_add leaf_index 1#u64)
    refine ⟨{ next_leaf_index := Std.U64.wrapping_add leaf_index 1#u64, root := root, frontier := fr },
      { leaf_index := leaf_index, root_sequence := Std.U64.wrapping_add leaf_index 1#u64, root := root, history := loc }, ?_⟩
    simp [hfull, hloc]
  · have hcl_lt : cl.val < 20 := by
      have hne20 : cl.val ≠ 20 := by
        intro h20'; apply hfull; unfold format.POOL_V1_TREE_DEPTH; apply UScalar.eq_of_val_eq; rw [h20]; exact h20'
      omega
    have hbit0 := hcl_bit0 hcl_lt
    have hmax_all1 : ∀ c : Nat, c < 20 → (1048575 / 2 ^ c) % 2 = 1 := by decide
    have hli_lt : leaf_index.val < 1048575 := by
      by_contra hge
      have heq : leaf_index.val = 1048575 := by omega
      rw [heq] at hbit0
      have h1 := hmax_all1 cl.val hcl_lt
      omega
    obtain ⟨fr1, hupd⟩ := I2.upd_ex29 fr cl root (by rw [h20]; exact hcl_lt)
    have hfr1_canon : Compile.DigestsTail fr1 0 :=
      digestsTail_update fr fr1 cl root (by rw [h20]; exact hcl_lt) hfr_canon hroot_canon hupd
    let a0 : Digest := Array.repeat 8#usize aspis_core.field.M31.ZERO
    obtain ⟨root1, hrecon, _⟩ := reconstruct_nonfull_root_from_level_ok platform
      { next_leaf_index := Std.U64.wrapping_add leaf_index 1#u64, root := a0, frontier := fr1 }
      empty cl (by dsimp only; omega) hcl_le hempty hfr1_canon
    obtain ⟨loc, hloc⟩ := root_history_location_ok platform (Std.U64.wrapping_add leaf_index 1#u64)
    refine ⟨{ next_leaf_index := Std.U64.wrapping_add leaf_index 1#u64, root := root1, frontier := fr1 },
      { leaf_index := leaf_index, root_sequence := Std.U64.wrapping_add leaf_index 1#u64, root := root1, history := loc }, ?_⟩
    dsimp only [a0] at hrecon
    simp [hfull, hupd, hrecon, hloc]

/-- Step 13: `late_append` returns `ok (.Ok after)` under canonical snapshot & matching `append_root`. -/
theorem late_append_ok (platform : I1.PlatformWord64)
    (records : pair_forest_copy_builder.CopyRecords)
    (snapshot : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (output_pair : Digest)
    (empty : Array Digest 21#usize)
    (hempty_eq : pair_trace.pair_empty_roots = ok empty)
    (hempty_canon : Compile.DigestsTail empty 0)
    (hseq : snapshot.sequence = snapshot.next_pair_index)
    (hcap : snapshot.next_pair_index.val < 1048576)
    (hfront_canon : Compile.DigestsTail snapshot.frontier 0)
    (hleaf_canon : Compile.DigestTail output_pair 0)
    (hfront_empty : ∀ l : Nat, l < 20 → (snapshot.next_pair_index.val / 2 ^ l) % 2 = 0 →
      snapshot.frontier[l]! = empty[l]!)
    (hroot0 : snapshot.next_pair_index = 0#u64 → snapshot.current_root = empty[20]!)
    (hroot_nz : snapshot.next_pair_index ≠ 0#u64 →
      incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root
        { next_leaf_index := snapshot.next_pair_index, root := snapshot.current_root, frontier := snapshot.frontier }
        empty = ok (.Ok snapshot.current_root))
    (happend_root : ∀ next receipt,
      incremental_merkle.append_one_core_v1 snapshot.next_pair_index snapshot.frontier output_pair empty =
        ok (.Ok (next, receipt)) →
      pair_forest_copy_builder.CopyRecords.append_root records = ok next.root) :
    ∃ after, pair_forest_trace.late_append records snapshot output_pair = ok (.Ok after) := by
  let tree0 : incremental_merkle.IncrementalMerkleTreeV1 :=
    { next_leaf_index := snapshot.next_pair_index,
      root := snapshot.current_root,
      frontier := snapshot.frontier }
  have hval : incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots tree0 empty =
      ok (.Ok ()) :=
    validate_with_empty_roots_ok platform tree0 empty hcap hfront_empty hroot0 hroot_nz
  have hfrom_val :
      incremental_merkle.ValidatedIncrementalMerkleTreeV1.from_parts
        snapshot.next_pair_index snapshot.current_root snapshot.frontier empty =
      ok (.Ok { inner := tree0, empty := empty }) := by
    unfold incremental_merkle.ValidatedIncrementalMerkleTreeV1.from_parts
    rw [hval, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rfl
  have hfrom :
      incremental_merkle.IncrementalMerkleTreeV1.from_parts_with_empty_roots
        snapshot.next_pair_index snapshot.current_root snapshot.frontier empty =
      ok (.Ok tree0) := by
    unfold incremental_merkle.IncrementalMerkleTreeV1.from_parts_with_empty_roots
    rw [hfrom_val, bind_ok]
    simp only [incremental_merkle.ValidatedIncrementalMerkleTreeV1.into_inner, bind_ok]
  obtain ⟨next, receipt, happ⟩ :=
    append_one_core_v1_ok platform snapshot.next_pair_index snapshot.frontier output_pair empty
      hcap hfront_canon hleaf_canon hempty_canon
  have happ_wrap :
      incremental_merkle.IncrementalMerkleTreeV1.append_one_with_empty_roots tree0 output_pair empty =
      ok (.Ok (next, receipt)) := by
    unfold incremental_merkle.IncrementalMerkleTreeV1.append_one_with_empty_roots
    rw [hfrom_val, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    unfold incremental_merkle.ValidatedIncrementalMerkleTreeV1.append_one
    rw [happ, bind_ok]
    simp [core.result.Result.map,
      incremental_merkle.IncrementalMerkleTreeV1.append_one_with_empty_roots.closure.Insts.CoreOpsFunctionFnOnceTuplePairValidatedIncrementalMerkleTreeV1AppendOneV1PairIncrementalMerkleTreeV1AppendOneV1.call_once,
      incremental_merkle.ValidatedIncrementalMerkleTreeV1.into_inner]
  have hneq_seq : (snapshot.sequence != snapshot.next_pair_index) = false := by
    simp [hseq]
  have hmap_err_ok : ∀ {α : Type} (v : α),
      core.result.Result.map_err
        P.Insts.CoreOpsFunctionFnOnceTuplePoolV1TreeErrorPoolV1PairTraceErrorV1
        (core.result.Result.Ok v)
        (pair_trace.PoolV1PairTraceErrorV1.Tree.constructor) = ok (.Ok v) := by
    intro α v
    unfold core.result.Result.map_err
    rfl
  refine ⟨{ next_pair_index := next.next_leaf_index, next_root := next.root, next_frontier := next.frontier }, ?_⟩
  unfold pair_forest_trace.late_append
  simp [hneq_seq, hempty_eq, hfrom, hmap_err_ok, core.result.Result.Insts.CoreOpsTry.branch,
    happ_wrap, happend_root next receipt happ, m31_array_ne_self]

#print axioms pair_empty_roots_ok
#print axioms validate_with_empty_roots_ok
#print axioms append_one_core_v1_ok
#print axioms late_append_ok
end PTOP.R2L.Inhab
