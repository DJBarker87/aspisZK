import Prover4Base

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## Merkle Tree, Recomputed Subtrees, and Fast Batch Leaf Hashing (`MerkleTreeRefine`)

Refines against `AspisV2Prover/Funs.lean` (`4dced9af`):
1. `reduce_binary_level_inplace_refines_wide`: wide (`next_len ≤ 8192`) version of
   `ProverMerkle.reduce_binary_level_inplace_refines`.
2. `PrunedArityTree.from_top_leaves` and `PrunedArityTree.root` (both `fast_sha = true` and `false`).
3. `LocalSubtree.new` (both `fast_sha = true` and `false`).
4. `salt_at`, `speed_kernels.sha256_fast.salt_into`, and the fast batch leaf-hashing kernels
   (`hash_c1_leaves_batch`, `hash_c2_leaves_batch`, `hash_folded_active_g_batch`,
   `hash_folded_inactive_g_batch`), proving exact agreement with `private_leaf_hash_with_digest`.
-/

/-- Combined oracle hypothesis: `Digest32` and `speed_kernels.sha256_fast.sha256` both realize
the same oracle `O : Bytes → Block`. -/
structure SingleOracle {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) : Prop where
  digest : DigestSpec inst hash O
  fast : FastOracle O
  isSha256 : O = sha256Real

/-! ### 1. Exact constant evaluations -/

theorem usize_lt_pow_w (n : ℕ) (h : n ≤ 2 ^ 31) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : (2 ^ 31 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  omega

private theorem list_take2_replicate_set2 {n : ℕ} (hn : 2 ≤ n) (a b c : U8) :
    (((List.replicate n c).set 0 a).set 1 b).take 2 = [a, b] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [List.replicate_succ, List.replicate_succ,
      List.set_cons_zero, List.set_cons_succ, List.set_cons_zero]
  rfl

theorem slice_index_usize_eq {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.val.length) :
    Slice.index_usize s i = Result.ok (s.val[i.val]'hi) := by
  unfold Slice.index_usize
  change (match s.val[i.val]? with | none => Result.fail Error.arrayOutOfBounds | some x => Result.ok x) = _
  rw [List.getElem?_eq_getElem hi]

theorem vec_index_usize_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (v.val[i.val]'hi) := by
  change Slice.index_usize v.slice i = Result.ok (v.val[i.val]'hi)
  exact slice_index_usize_eq v.slice i hi

theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

private theorem usize_mul_ok (a b c : Usize) (h : a.val * b.val = c.val) (hmax : c.val ≤ 2 ^ 31) :
    a * b = Result.ok c := by
  change UScalar.tryMk .Usize (a.val * b.val) = Result.ok c
  have hcb : UScalar.check_bounds .Usize (a.val * b.val) = true := by
    unfold UScalar.check_bounds; simp only [decide_eq_true_eq]
    rw [h]; exact usize_lt_pow_w _ hmax
  simp only [UScalar.tryMk, UScalar.tryMkOpt, hcb, ↓reduceDIte, Result.ofOption]
  apply congrArg Result.ok; apply UScalar.val_eq_imp; exact h

private theorem usize_add_ok (a b c : Usize) (h : a.val + b.val = c.val) (hmax : c.val ≤ 2 ^ 31) :
    a + b = Result.ok c := by
  change UScalar.tryMk .Usize (a.val + b.val) = Result.ok c
  have hcb : UScalar.check_bounds .Usize (a.val + b.val) = true := by
    unfold UScalar.check_bounds; simp only [decide_eq_true_eq]
    rw [h]; exact usize_lt_pow_w _ hmax
  simp only [UScalar.tryMk, UScalar.tryMkOpt, hcb, ↓reduceDIte, Result.ofOption]
  apply congrArg Result.ok; apply UScalar.val_eq_imp; exact h

theorem fibre_count_eq : aspis_core.r0.FIBRE_COUNT = Result.ok 2097152#usize :=
  V2.ProverRefine3.fibre_count_eq

theorem subtree_leaves_eq : f5w24_prover.SUBTREE_LEAVES = Result.ok 256#usize :=
  V2.ProverRefine3.subtree_leaves_eq_256

theorem top_leaves_eq : f5w24_prover.TOP_LEAVES = Result.ok 8192#usize := by
  unfold f5w24_prover.TOP_LEAVES f5w24_prover.SUBTREE_BITS
  rw [bind_lift, fibre_count_eq, bind_ok]
  have hcast : UScalar.cast .U32 8#usize = 8#u32 := by
    apply UScalar.val_eq_imp
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change 8 < 2 ^ 32; decide)]; rfl
  rw [hcast]
  change UScalar.shiftRight_UScalar 2097152#usize 8#u32 = Result.ok 8192#usize
  unfold UScalar.shiftRight_UScalar UScalar.shiftRight
  have hlt : (8#u32).val < UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  simp only [hlt, ↓reduceIte]
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  change ((2097152#usize).bv >>> (8 : ℕ)).toNat = 8192
  rw [BitVec.toNat_ushiftRight]
  change 2097152 >>> 8 = 8192; decide

theorem c1_point_bytes_eq : f5w24_format.C1_POINT_BYTES = Result.ok 128#usize := by
  unfold f5w24_format.C1_POINT_BYTES f5w24_format.BASE_COLS f5w24_format.F_BYTES
  rw [usize_mul_ok 27#usize 4#usize 108#usize (by decide) (by decide), bind_ok]
  exact usize_add_ok 108#usize 20#usize 128#usize (by decide) (by decide)

theorem c1_leaf_bytes_eq : f5w24_format.C1_LEAF_BYTES = Result.ok 512#usize := by
  unfold f5w24_format.C1_LEAF_BYTES
  rw [c1_point_bytes_eq, bind_ok]
  exact usize_mul_ok 4#usize 128#usize 512#usize (by decide) (by decide)

theorem c2_point_bytes_eq : f5w24_format.C2_POINT_BYTES = Result.ok 40#usize := by
  unfold f5w24_format.C2_POINT_BYTES f5w24_format.F_BYTES
  exact usize_mul_ok 2#usize 20#usize 40#usize (by decide) (by decide)

theorem c2_leaf_bytes_eq : f5w24_format.C2_LEAF_BYTES = Result.ok 160#usize := by
  unfold f5w24_format.C2_LEAF_BYTES
  rw [c2_point_bytes_eq, bind_ok]
  exact usize_mul_ok 4#usize 40#usize 160#usize (by decide) (by decide)

theorem folded_leaf_bytes_eq : f5w24_format.FOLDED_LEAF_BYTES = Result.ok 160#usize := by
  unfold f5w24_format.FOLDED_LEAF_BYTES f5w24_format.G_BYTES
  exact usize_mul_ok 4#usize 40#usize 160#usize (by decide) (by decide)

theorem c1_leaf_bytes_k_eq : speed_kernels.C1_LEAF_BYTES_K = Result.ok 512#usize := by
  unfold speed_kernels.C1_LEAF_BYTES_K
  rw [usize_mul_ok 27#usize 4#usize 108#usize (by decide) (by decide), bind_ok,
      usize_add_ok 108#usize 20#usize 128#usize (by decide) (by decide), bind_ok]
  exact usize_mul_ok 4#usize 128#usize 512#usize (by decide) (by decide)

theorem c2_leaf_bytes_k_eq : speed_kernels.C2_LEAF_BYTES_K = Result.ok 160#usize := by
  unfold speed_kernels.C2_LEAF_BYTES_K
  exact usize_mul_ok 4#usize 40#usize 160#usize (by decide) (by decide)

theorem folded_g_leaf_bytes_k_eq : speed_kernels.FOLDED_G_LEAF_BYTES_K = Result.ok 160#usize := by
  unfold speed_kernels.FOLDED_G_LEAF_BYTES_K
  exact usize_mul_ok 4#usize 40#usize 160#usize (by decide) (by decide)

/-! ### 2. Full binary Merkle layer abstraction -/

/-- The binary Merkle node at height `d` (`0` = leaves, `21` = root) and index `j`. -/
def fullMerkleLayer (O : Bytes → Block) (leaves : ℕ → Block) : ℕ → ℕ → Block
  | 0, j => leaves j
  | d + 1, j => merkleNode O (fullMerkleLayer O leaves d (2 * j))
                             (fullMerkleLayer O leaves d (2 * j + 1))

/-- List of `width` consecutive nodes at layer `d` starting from `base`. -/
def fullMerkleRow (O : Bytes → Block) (leaves : ℕ → Block) (d base width : ℕ) : List Block :=
  (List.range width).map (fun j => fullMerkleLayer O leaves d (base + j))

theorem fullMerkleRow_length (O : Bytes → Block) (leaves : ℕ → Block) (d base width : ℕ) :
    (fullMerkleRow O leaves d base width).length = width := by
  simp [fullMerkleRow]

theorem fullMerkleRow_getElem (O : Bytes → Block) (leaves : ℕ → Block) (d base width j : ℕ)
    (hj : j < width) :
    (fullMerkleRow O leaves d base width)[j]'(by rw [fullMerkleRow_length]; exact hj) =
      fullMerkleLayer O leaves d (base + j) := by
  simp [fullMerkleRow]

def zeroBlock4 : Block := Array.repeat 32#usize 0#u8

/-- Local in-place level state matching `ProverMerkle.partialLevel` with explicit `zeroBlock4`. -/
def partialLevelW (O : Bytes → Block) (p : ℕ) (orig : List Block) : List Block :=
  (List.range p).map (fun j =>
    merkleNode O (orig[2 * j]?.getD zeroBlock4) (orig[2 * j + 1]?.getD zeroBlock4)) ++
  orig.drop p

theorem partialLevelW_take_fullMerkleRow (O : Bytes → Block) (leaves : ℕ → Block)
    (d base m : ℕ) :
    (partialLevelW O m (fullMerkleRow O leaves d (2 * base) (2 * m))).take m =
      fullMerkleRow O leaves (d + 1) base m := by
  unfold partialLevelW fullMerkleRow
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  apply List.ext_getElem (by simp)
  intro i hi _
  have him : i < m := by simp at hi; exact hi
  simp only [List.getElem_map, List.getElem_range]
  have h1 : 2 * i < (List.map (fun j => fullMerkleLayer O leaves d (2 * base + j)) (List.range (2 * m))).length := by
    simp; omega
  have h2 : 2 * i + 1 < (List.map (fun j => fullMerkleLayer O leaves d (2 * base + j)) (List.range (2 * m))).length := by
    simp; omega
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some]
  simp only [List.getElem_map, List.getElem_range, fullMerkleLayer]
  congr 1 <;> congr 1 <;> omega

/-! ### 3. Wide `reduce_binary_level_inplace` and `chunks_exact` (up to `next_len ≤ 8192`) -/

theorem usize_step_next_lt_w (p lim : Usize) (hp : p.val < lim.val) (hlim : lim.val ≤ 2 ^ 25) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := p, «end» := lim } =
      Result.ok (some p, {
        start := UScalar.ofNatCore (p.val + 1) (usize_lt_pow_w (p.val + 1) (by omega)),
        «end» := lim }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt p lim = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, hp]
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone p = Result.ok p := rfl
  rw [hlt, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok]
  have hfc : core.iter.range.UScalarStep.forward_checked p 1#usize =
      Result.ok (some (UScalar.ofNatCore (p.val + 1) (usize_lt_pow_w (p.val + 1) (by omega)))) := by
    unfold core.iter.range.UScalarStep.forward_checked
    have hltmax : p.val + 1 ≤ UScalar.max .Usize := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalar.max, h] <;> omega
    simp [hltmax]
  rw [hfc, bind_ok]

theorem usize_step_next_eq_w (lim : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := lim, «end» := lim } =
      Result.ok (none, { start := lim, «end» := lim }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt lim lim = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]
  rw [hlt, bind_ok]; simp

private theorem partialLevelW_length (O : Bytes → Block) (p : ℕ) (orig : List Block)
    (hp : p ≤ orig.length) :
    (partialLevelW O p orig).length = orig.length := by
  simp only [partialLevelW, List.length_append, List.length_map, List.length_range, List.length_drop]
  omega

private theorem partialLevelW_get_ge (O : Bytes → Block) (p idx : ℕ) (orig : List Block)
    (hp : p ≤ idx) :
    (partialLevelW O p orig)[idx]? = orig[idx]? := by
  unfold partialLevelW
  have hlen : ((List.range p).map (fun j =>
      merkleNode O (orig[2 * j]?.getD zeroBlock4) (orig[2 * j + 1]?.getD zeroBlock4))).length = p := by simp
  rw [List.getElem?_append_right (by omega), hlen, List.getElem?_drop]
  congr 1; omega

private theorem partialLevelW_set (O : Bytes → Block) (p : ℕ) (orig : List Block)
    (h2p : 2 * p + 1 < orig.length) :
    (partialLevelW O p orig).set p
      (merkleNode O (orig[2 * p]?.getD zeroBlock4) (orig[2 * p + 1]?.getD zeroBlock4)) =
      partialLevelW O (p + 1) orig := by
  unfold partialLevelW
  set f : ℕ → Block := fun j =>
    merkleNode O (orig[2 * j]?.getD zeroBlock4) (orig[2 * j + 1]?.getD zeroBlock4)
  have hlen : ((List.range p).map f).length = p := by simp
  rw [List.set_append, ite_eq_right (fun hc => by omega), hlen, Nat.sub_self]
  have hdrop : orig.drop p = orig[p] :: orig.drop (p + 1) :=
    List.drop_eq_getElem_cons (by omega)
  rw [hdrop, List.set_cons_zero, List.range_succ, List.map_append, List.map_singleton,
    List.append_assoc, List.singleton_append]

theorem slice_index_block_w (buf : Slice Block) (i : Usize) (hi : i.val < buf.val.length) :
    Slice.index_usize buf i = Result.ok (buf.val[i.val]?.getD zeroBlock4) := by
  unfold Slice.index_usize
  have hlt : i.val < buf.length := hi
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  simp [hlt]

theorem slice_update_block_w (buf : Slice Block) (i : Usize) (x : Block)
    (hi : i.val < buf.val.length) :
    ∃ buf' : Slice Block, Slice.update buf i x = Result.ok buf' ∧ buf'.val = buf.val.set i.val x := by
  have hlt : i.val < buf.length := hi
  have hlen : (buf.val.set i.val x).length ≤ Usize.max := by
    rw [List.length_set]; exact buf.property
  refine ⟨Slice.from (buf.val.set i.val x) hlen, ?_, by simp⟩
  unfold Slice.update; simp [hlt]

/-- Wide version of `ProverMerkle.reduce_binary_level_inplace_refines` supporting `next_len ≤ 8192`
(covering all 13 top-tree levels of `PrunedArityTree.from_top_leaves` as well as `LocalSubtree`). -/
theorem reduce_binary_level_inplace_refines_wide (O : Bytes → Block) (hF : FastOracle O)
    (buf : Slice Block) (next_len : Usize)
    (h2n : 2 * next_len.val ≤ buf.val.length) (hlim : next_len.val ≤ 8192) :
    ∃ buf' : Slice Block,
      speed_kernels.sha256_fast.reduce_binary_level_inplace buf next_len = Result.ok buf' ∧
      buf'.val = partialLevelW O next_len.val buf.val := by
  have hloop : ∀ (k : ℕ) (p : Usize), p.val + k = next_len.val →
      ∀ (cur : Slice Block), cur.val = partialLevelW O p.val buf.val →
      ∀ (inp : Array U8 66#usize), inp.val.take 2 = [82#u8, 2#u8] →
      ∃ out : Slice Block,
        speed_kernels.sha256_fast.reduce_binary_level_inplace_loop
          { start := p, «end» := next_len } cur inp = Result.ok out ∧
        out.val = partialLevelW O next_len.val buf.val := by
    intro k; induction k with
    | zero =>
      intro p hp cur hcur inp _
      have hpeq : p = next_len := UScalar.val_eq_imp p next_len (by omega)
      subst hpeq
      refine ⟨cur, ?_, by rw [hcur]⟩
      have hbody : speed_kernels.sha256_fast.reduce_binary_level_inplace_loop.body
          { start := p, «end» := p } cur inp = Result.ok (ControlFlow.done cur) := by
        unfold speed_kernels.sha256_fast.reduce_binary_level_inplace_loop.body
        rw [usize_step_next_eq_w p, prod_bind_ok]
      conv_lhs => unfold speed_kernels.sha256_fast.reduce_binary_level_inplace_loop; rw [loop]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro p hp cur hcur inp hinp
      have hplt : p.val < next_len.val := by omega
      have h2p_lt : 2 * p.val + 1 < buf.val.length := by omega
      have hcur_len : cur.val.length = buf.val.length := by
        rw [hcur]; exact partialLevelW_length O p.val buf.val (by omega)
      let p' : Usize := UScalar.ofNatCore (p.val + 1) (usize_lt_pow_w (p.val + 1) (by omega))
      let i0 : Usize := Usize.wrapping_mul 2#usize p
      let i1 : Usize := Usize.wrapping_add i0 1#usize
      have hi0_val : i0.val = 2 * p.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w (2 * p.val) (by omega))
      have hi1_val : i1.val = 2 * p.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, hi0_val]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w (2 * p.val + 1) (by omega))
      let leftB := buf.val[2 * p.val]?.getD zeroBlock4
      let rightB := buf.val[2 * p.val + 1]?.getD zeroBlock4
      have hidx0 : Slice.index_usize cur i0 = Result.ok leftB := by
        rw [slice_index_block_w cur i0 (by omega), hcur, hi0_val,
          partialLevelW_get_ge O p.val (2 * p.val) buf.val (by omega)]
      have hidx1 : Slice.index_usize cur i1 = Result.ok rightB := by
        rw [slice_index_block_w cur i1 (by omega), hcur, hi1_val,
          partialLevelW_get_ge O p.val (2 * p.val + 1) buf.val (by omega)]
      obtain ⟨s, b1, hi_1, hc_1, hr_1⟩ := range_copy inp 2#usize 34#usize leftB
        (by decide) (by decide) (by decide)
      let inp1 := b1 (Array.to_slice leftB)
      obtain ⟨s3, b2, hi_2, hc_2, hr_2⟩ := range_copy inp1 34#usize 66#usize rightB
        (by decide) (by decide) (by decide)
      let inp2 := b2 (Array.to_slice rightB)
      have hinp1_val : inp1.val = [82#u8, 2#u8] ++ leftB.val ++ inp.val.drop 34 := by
        change (b1 (Array.to_slice leftB)).val = _
        change (b1 (Array.to_slice leftB)).val = inp.val.take 2 ++ leftB.val ++ inp.val.drop 34 at hr_1
        rw [hr_1, hinp]
      have hinp2_val : inp2.val = [82#u8, 2#u8] ++ leftB.val ++ rightB.val := by
        change (b2 (Array.to_slice rightB)).val = _
        change (b2 (Array.to_slice rightB)).val = inp1.val.take 34 ++ rightB.val ++ inp1.val.drop 66 at hr_2
        have hlen34 : ([82#u8, 2#u8] ++ leftB.val).length = 34 := by simp [leftB.property]
        have hlen66 : inp.val.length = 66 := inp.property
        rw [hr_2, hinp1_val, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
          List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop, hlen34]
        simp
      have hinp2_pref : inp2.val.take 2 = [82#u8, 2#u8] := by rw [hinp2_val]; rfl
      have hinp2_bytes : bytes inp2.val = [82, 2] ++ octets (value leftB) ++ octets (value rightB) := by
        rw [hinp2_val, bytes_append, bytes_append, octets_value, octets_value]; rfl
      obtain ⟨cur1, hupd_ok, hupd_val⟩ := slice_update_block_w cur p (merkleNode O leftB rightB) (by omega)
      have hcur1 : cur1.val = partialLevelW O p'.val buf.val := by
        rw [hupd_val, hcur]; exact partialLevelW_set O p.val buf.val h2p_lt
      obtain ⟨out, hrest, hout⟩ := ih p' (by change p.val + 1 + k = next_len.val; omega) cur1 hcur1 inp2 hinp2_pref
      have hbody : speed_kernels.sha256_fast.reduce_binary_level_inplace_loop.body
          { start := p, «end» := next_len } cur inp =
          Result.ok (ControlFlow.cont ({ start := p', «end» := next_len }, cur1, inp2)) := by
        unfold speed_kernels.sha256_fast.reduce_binary_level_inplace_loop.body
        rw [usize_step_next_lt_w p next_len hplt (by omega), prod_bind_ok]; dsimp only
        rw [hi_1, prod_bind_ok, bind_lift, show Usize.wrapping_mul 2#usize p = i0 from rfl, hidx0, bind_ok,
            bind_lift, hc_1, bind_ok, show b1 (Array.to_slice leftB) = inp1 from rfl, hi_2, prod_bind_ok,
            bind_lift, bind_lift,
            show Usize.wrapping_add i0 1#usize = i1 from rfl, hidx1, bind_ok, bind_lift, hc_2, bind_ok,
            bind_lift, show b2 (Array.to_slice rightB) = inp2 from rfl, hF, Array.val_to_slice, hinp2_bytes,
            bind_ok,
            show O ([82, 2] ++ octets (value leftB) ++ octets (value rightB)) = merkleNode O leftB rightB from rfl,
            hupd_ok, bind_ok]
      refine ⟨out, ?_, hout⟩
      conv_lhs => unfold speed_kernels.sha256_fast.reduce_binary_level_inplace_loop; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hrest
  obtain ⟨inp1, ei1, ri1⟩ := set_byte (Array.repeat 66#usize 0#u8) 0#usize 82#u8 (by decide)
  obtain ⟨inp2, ei2, ri2⟩ := set_byte inp1 1#usize 2#u8 (by decide)
  have hpref : inp2.val.take 2 = [82#u8, 2#u8] := by
    rw [ri2, ri1, Array.repeat_val, show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl]
    exact list_take2_replicate_set2 (by decide) 82#u8 2#u8 0#u8
  obtain ⟨out, hres, hout⟩ := hloop next_len.val 0#usize (by simp) buf (by simp [partialLevelW]) inp2 hpref
  refine ⟨out, ?_, hout⟩
  unfold speed_kernels.sha256_fast.reduce_binary_level_inplace
  dsimp only; rw [ei1, bind_ok, ei2, bind_ok]; exact hres

private theorem toChunksExact_two (l : List Block) (m : ℕ) (hlen : l.length = 2 * m) :
    (List.toChunksExact 2 (by decide) l).1 =
      (List.range m).map (fun i => [l[2 * i]?, l[2 * i + 1]?].map (·.getD zeroBlock4)) := by
  induction m generalizing l with
  | zero =>
    cases l with
    | nil => unfold List.toChunksExact; simp
    | cons _ _ => simp at hlen
  | succ m ih =>
    rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · have hrest : rest.length = 2 * m := by simp at hlen; omega
      unfold List.toChunksExact
      have hge : ¬ (a :: b :: rest).length < 2 := by simp
      simp only [hge, ↓reduceDIte, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
      rw [ih rest hrest, List.range_succ_eq_map, List.map_cons, List.map_map]
      apply congrArg₂ List.cons
      · simp
      · apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply, show 2 * (i + 1) = 2 * i + 2 by omega, List.getElem?_cons_succ]

private theorem chunks_exact_two_refines (s : Slice Block) (m : ℕ) (hlen : s.val.length = 2 * m) :
    ∃ ce : core.slice.iter.ChunksExact Block,
      core.slice.Slice.chunks_exact s 2#usize = Result.ok ce ∧
      ∃ hlen_c : ce.chunks.length = m,
      ∀ (i : ℕ) (hi : i < m),
        (ce.chunks[i]'(by rw [hlen_c]; exact hi)).val =
          [s.val[2 * i]'(by omega), s.val[2 * i + 1]'(by omega)] := by
  unfold core.slice.Slice.chunks_exact
  have hpos : (2#usize).val > 0 := by decide
  rw [dite_eq_left hpos]
  set ce : core.slice.iter.ChunksExact Block :=
    { chunks := (List.toChunksExact (2#usize).val hpos s.val).1.attach.map fun ⟨c, hc⟩ =>
        Slice.from c (by
          have hcl := List.toChunksExact_chunk_length hpos s.val c hc
          have hm : (2#usize).val ≤ Usize.max := by
            have := usize_max_ge_big (2 ^ 30) le_rfl; change 2 ≤ Usize.max; omega
          exact hcl.trans hm),
      remainder := Slice.from (List.toChunksExact (2#usize).val hpos s.val).2 (by
        have := List.toChunksExact_remainder_length hpos s.val
        have := s.property; omega) }
  have h1 : (List.toChunksExact (2#usize).val hpos s.val).1 =
      (List.range m).map (fun i => [s.val[2 * i]?, s.val[2 * i + 1]?].map (·.getD zeroBlock4)) :=
    toChunksExact_two s.val m hlen
  have hlen_c : ce.chunks.length = m := by
    simp only [ce, List.length_map, List.length_attach, h1, List.length_range]
  refine ⟨ce, rfl, hlen_c, ?_⟩
  intro i hi
  have hi' : i < (List.toChunksExact (2#usize).val hpos s.val).1.length := by
    rw [h1, List.length_map, List.length_range]; exact hi
  simp only [ce, List.getElem_map, List.getElem_attach, Slice.from_val]
  have heq : (List.toChunksExact (2#usize).val hpos s.val).1[i]'hi' =
      [s.val[2 * i]'(by omega), s.val[2 * i + 1]'(by omega)] := by
    have h1' : (List.toChunksExact (2#usize).val hpos s.val).1[i]'hi' =
        ((List.range m).map (fun i => [s.val[2 * i]?, s.val[2 * i + 1]?].map (·.getD zeroBlock4)))[i]'(by simp; exact hi) := by
      congr 1
    rw [h1', List.getElem_map, List.getElem_range]
    simp [List.getElem?_eq_getElem (show 2 * i < s.val.length by omega),
          List.getElem?_eq_getElem (show 2 * i + 1 < s.val.length by omega)]
  exact heq

theorem push_vec_ok {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 25) :
    ∃ v' : alloc.vec.Vec T, alloc.vec.Vec.push v x = Result.ok v' ∧ v'.val = v.val ++ [x] := by
  have hlt : v.val.length < Usize.max := by
    have := usize_max_ge_big (2 ^ 30) le_rfl; omega
  refine ⟨alloc.vec.Vec.from (v.val ++ [x]) (by simp; omega), ?_, by simp⟩
  unfold alloc.vec.Vec.push; simp [show v.length < Usize.max from hlt]

theorem wp_spec_eq_ok {α : Type} {r : Aeneas.Std.Result α} {x : α}
    (hs : Aeneas.Std.WP.spec r (fun y => x = y)) : r = Aeneas.Std.Result.ok x := by
  induction r using Aeneas.Std.Result.cases with
  | ret y => rw [Aeneas.Std.WP.spec_ok] at hs; subst hs; rfl
  | vis e k => rw [Aeneas.Std.WP.spec_vis] at hs; exact False.elim hs
  | div => rw [Aeneas.Std.WP.spec_div] at hs; exact False.elim hs

theorem vec_clone_block (v : alloc.vec.Vec Block) :
    alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize core.clone.CloneU8) v = Result.ok v := by
  have hblock : ∀ b : Block, (core.clone.CloneArray 32#usize core.clone.CloneU8).clone b = Result.ok b := fun b =>
    wp_spec_eq_ok (core.array.CloneArray.clone_spec core.clone.CloneU8 b (fun x _ => rfl))
  have hslice : Slice.clone (core.clone.CloneArray 32#usize core.clone.CloneU8).clone v.slice = Result.ok v.slice :=
    wp_spec_eq_ok (Slice.clone_spec (s := v.slice) (fun b _ => hblock b))
  unfold alloc.vec.CloneVec.clone
  rw [hslice]
  simp only [Bind.bind, bind_ok]

/-! ### 4. `PrunedArityTree.from_top_leaves` and `root` -/

/-- Exact invariant of a `PrunedArityTree` committed to `leaves : ℕ → Block` under oracle `O`. -/
structure TreeCommitted (O : Bytes → Block) (leaves : ℕ → Block)
    (tree : f5w24_prover.PrunedArityTree) : Prop where
  levels_len : tree.levels.val.length = 14
  level_row : ∀ (d : ℕ) (hd : d ≤ 13),
    (tree.levels.val[d]'(by rw [levels_len]; omega)).val =
      fullMerkleRow O leaves (8 + d) 0 (8192 / 2 ^ d)

private theorem from_top_leaves_scalar_loop_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (chunks : List (Slice Block)) (rem : Slice Block)
    (acc : alloc.vec.Vec Block)
    (hbd : acc.val.length + chunks.length ≤ 8192)
    (h2 : ∀ c ∈ chunks, c.val.length = 2) :
    ∃ out : alloc.vec.Vec Block,
      f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0 inst
        { chunks, remainder := rem } hash (Array.make 2#usize [82#u8, 2#u8]) acc = Result.ok out ∧
      out.val = acc.val ++ chunks.map (fun c =>
        merkleNode O (c.val[0]?.getD zeroBlock4) (c.val[1]?.getD zeroBlock4)) := by
  induction chunks generalizing acc with
  | nil =>
    refine ⟨acc, ?_, by simp⟩
    have hbody : f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0.body inst hash
        (Array.make 2#usize [82#u8, 2#u8]) { chunks := [], remainder := rem } acc =
        Result.ok (ControlFlow.done acc) := by
      unfold f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0.body
        core.slice.iter.IteratorChunksExact.next
      rw [prod_bind_ok]
    conv_lhs => unfold f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0; rw [loop]
    dsimp only; rw [hbody, bind_ok]
  | cons c rest ih =>
    have hc2 : c.val.length = 2 := h2 c List.mem_cons_self
    have hrest2 : ∀ c' ∈ rest, c'.val.length = 2 := fun c' hc' => h2 c' (List.mem_cons_of_mem _ hc')
    let b0 := c.val[0]'(by omega)
    let b1 := c.val[1]'(by omega)
    have hi0 : Slice.index_usize c 0#usize = Result.ok b0 :=
      slice_index_usize_eq c 0#usize (by change 0 < c.val.length; omega)
    have hi1 : Slice.index_usize c 1#usize = Result.ok b1 :=
      slice_index_usize_eq c 1#usize (by change 1 < c.val.length; omega)
    have hdig : inst.digest hash
        (Array.to_slice (Array.make 3#usize [Array.to_slice (Array.make 2#usize [82#u8, 2#u8]),
          Array.to_slice b0, Array.to_slice b1])) = Result.ok (merkleNode O b0 b1) := by
      rw [hO.1, key_three, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice]
      simp only [merkleNode, octets_value, ProverRefine2.bytes, Array.make_val,
        List.map_cons, List.map_nil, ProverRefine2.byte]
      rfl
    obtain ⟨acc1, hpush, hacc1⟩ := push_vec_ok acc (merkleNode O b0 b1) (by omega)
    have hbd1 : acc1.val.length + rest.length ≤ 8192 := by
      rw [hacc1, List.length_append]; simp at hbd ⊢; omega
    obtain ⟨out, hout, hout_val⟩ := ih acc1 hbd1 hrest2
    refine ⟨out, ?_, ?_⟩
    · have hbody : f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0.body inst hash
          (Array.make 2#usize [82#u8, 2#u8]) { chunks := c :: rest, remainder := rem } acc =
          Result.ok (ControlFlow.cont ({ chunks := rest, remainder := rem }, acc1)) := by
        unfold f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0.body
          core.slice.iter.IteratorChunksExact.next
        rw [prod_bind_ok]; dsimp only
        rw [bind_lift, hi0, bind_ok, bind_lift, hi1, bind_ok, bind_lift, bind_lift,
            hdig, bind_ok, hpush, bind_ok]
      conv_lhs => unfold f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hout
    · have hget0 : c.val[0]?.getD zeroBlock4 = b0 := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hget1 : c.val[1]?.getD zeroBlock4 = b1 := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hout_val, hacc1, List.append_assoc, List.singleton_append, List.map_cons, hget0, hget1]

theorem from_top_leaves_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : SingleOracle inst hash O) (htrunc : VecTruncateSpec)
    (leaves : ℕ → Block) (top_leaves : alloc.vec.Vec Block) (fast_sha : Bool)
    (htop : top_leaves.val = fullMerkleRow O leaves 8 0 8192) :
    ∃ tree : f5w24_prover.PrunedArityTree,
      f5w24_prover.PrunedArityTree.from_top_leaves inst hash top_leaves fast_sha =
        Result.ok (some tree) ∧
      TreeCommitted O leaves tree := by
  have houter : ∀ (k : ℕ) (d : Usize) (_ : d.val + k = 13)
      (levels : alloc.vec.Vec (alloc.vec.Vec Block))
      (hlen : levels.val.length = d.val + 1)
      (hinv : ∀ (j : ℕ) (hj : j ≤ d.val),
        (levels.val[j]'(by omega)).val = fullMerkleRow O leaves (8 + j) 0 (8192 / 2 ^ j)),
      ∃ out : alloc.vec.Vec (alloc.vec.Vec Block),
        f5w24_prover.PrunedArityTree.from_top_leaves_loop0 inst
          { start := d, «end» := f5w24_prover.TOP_TREE_LEVELS } hash fast_sha
          (Array.make 2#usize [82#u8, 2#u8]) levels = Result.ok out ∧
        ∃ hlen_out : out.val.length = 14,
          ∀ (j : ℕ) (hj : j ≤ 13),
            (out.val[j]'(by omega)).val = fullMerkleRow O leaves (8 + j) 0 (8192 / 2 ^ j) := by
    intro k; induction k with
    | zero =>
      intro d hd levels hlen hinv
      have hdeq : d = f5w24_prover.TOP_TREE_LEVELS :=
        UScalar.val_eq_imp d f5w24_prover.TOP_TREE_LEVELS (by unfold f5w24_prover.TOP_TREE_LEVELS; change d.val = 13; omega)
      subst hdeq
      refine ⟨levels, ?_, by unfold f5w24_prover.TOP_TREE_LEVELS at hlen; exact hlen,
        fun j hj => hinv j (by unfold f5w24_prover.TOP_TREE_LEVELS; exact hj)⟩
      have hbody : f5w24_prover.PrunedArityTree.from_top_leaves_loop0.body inst hash fast_sha
          (Array.make 2#usize [82#u8, 2#u8])
          { start := f5w24_prover.TOP_TREE_LEVELS, «end» := f5w24_prover.TOP_TREE_LEVELS } levels =
          Result.ok (ControlFlow.done levels) := by
        unfold f5w24_prover.PrunedArityTree.from_top_leaves_loop0.body
        rw [usize_step_next_eq_w, prod_bind_ok]
      conv_lhs => unfold f5w24_prover.PrunedArityTree.from_top_leaves_loop0; rw [loop]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro d hd levels hlen hinv
      have hd_lt : d.val < 13 := by omega
      have hlim_eq : f5w24_prover.TOP_TREE_LEVELS.val = 13 := by unfold f5w24_prover.TOP_TREE_LEVELS; rfl
      let d1 : Usize := UScalar.ofNatCore (d.val + 1) (usize_lt_pow_w (d.val + 1) (by omega))
      have hnext := usize_step_next_lt_w d f5w24_prover.TOP_TREE_LEVELS (by omega) (by omega)
      let prev := levels.val[d.val]'(by omega)
      have hprev_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Block)) levels d =
          Result.ok prev := vec_index_usize_eq levels d (by omega)
      have hprev_val : prev.val = fullMerkleRow O leaves (8 + d.val) 0 (8192 / 2 ^ d.val) :=
        hinv d.val le_rfl
      have hpow_dvd : 2 * (8192 / 2 ^ (d.val + 1)) = 8192 / 2 ^ d.val := by
        have h13 : 8192 = 2 ^ 13 := by decide
        rw [h13, Nat.pow_div (by omega) (by decide), Nat.pow_div (by omega) (by decide)]
        have : 13 - d.val = (13 - (d.val + 1)) + 1 := by omega
        rw [this, pow_succ']
      have hprev_len : prev.val.length = 8192 / 2 ^ d.val := by rw [hprev_val, fullMerkleRow_length]
      have hprev_le : 8192 / 2 ^ d.val ≤ 8192 := Nat.div_le_self _ _
      let next_len : Usize := UScalar.ofNatCore (8192 / 2 ^ (d.val + 1)) (usize_lt_pow_w _ (by omega))
      have hdiv : alloc.vec.Vec.len prev / f5w24_prover.TREE_ARITY_LOCAL = Result.ok next_len := by
        have har : f5w24_prover.TREE_ARITY_LOCAL = 2#usize := by unfold f5w24_prover.TREE_ARITY_LOCAL; rfl
        rw [har]; change UScalar.div (alloc.vec.Vec.len prev) 2#usize = Result.ok next_len
        unfold UScalar.div
        have h2ne : ((2#usize).bv != 0) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h
          have hval := congrArg BitVec.toNat h
          have h2 : (2#usize).bv.toNat = 2 := rfl
          have h0 : (0 : BitVec UScalarTy.Usize.numBits).toNat = 0 := BitVec.toNat_zero
          omega
        simp only [h2ne, ↓reduceIte]
        apply congrArg Result.ok; apply UScalar.val_eq_imp
        have hudiv : ((alloc.vec.Vec.len prev).bv.udiv (2#usize).bv).toNat =
            (alloc.vec.Vec.len prev).bv.toNat / (2#usize).bv.toNat := BitVec.toNat_udiv
        change ((alloc.vec.Vec.len prev).bv.udiv (2#usize).bv).toNat = 8192 / 2 ^ (d.val + 1)
        rw [hudiv]
        change prev.val.length / 2 = 8192 / 2 ^ (d.val + 1)
        rw [hprev_len, ← hpow_dvd, Nat.mul_div_cancel_left _ (by decide)]
      have hstep_body : ∃ (nxt : alloc.vec.Vec Block) (levels1 : alloc.vec.Vec (alloc.vec.Vec Block)),
          f5w24_prover.PrunedArityTree.from_top_leaves_loop0.body inst hash fast_sha
            (Array.make 2#usize [82#u8, 2#u8])
            { start := d, «end» := f5w24_prover.TOP_TREE_LEVELS } levels =
            Result.ok (ControlFlow.cont ({ start := d1, «end» := f5w24_prover.TOP_TREE_LEVELS }, levels1)) ∧
          levels1.val = levels.val ++ [nxt] ∧
          nxt.val = fullMerkleRow O leaves (8 + (d.val + 1)) 0 (8192 / 2 ^ (d.val + 1)) := by
        cases fast_sha
        · have har : f5w24_prover.TREE_ARITY_LOCAL = 2#usize := by unfold f5w24_prover.TREE_ARITY_LOCAL; rfl
          obtain ⟨ce, hce, hce_len, hce_get⟩ := chunks_exact_two_refines (alloc.vec.Vec.deref prev)
            (8192 / 2 ^ (d.val + 1)) (by rw [vec_deref_val]; omega)
          obtain ⟨nxt, hnxt, hnxt_val⟩ := from_top_leaves_scalar_loop_refines inst hash O hO.digest
            ce.chunks ce.remainder (alloc.vec.Vec.with_capacity Block next_len)
            (by simp [alloc.vec.Vec.with_capacity, hce_len]; omega)
            (fun c hc => by
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
              rw [hce_get i (by omega)]; rfl)
          obtain ⟨levels1, hpush_lv, hlv1_val⟩ := push_vec_ok levels nxt (by omega)
          refine ⟨nxt, levels1, ?_, hlv1_val, ?_⟩
          · unfold f5w24_prover.PrunedArityTree.from_top_leaves_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [hprev_idx, bind_ok, hdiv, bind_ok]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [har, hce, bind_ok, hnxt, bind_ok, hpush_lv, bind_ok]
          · rw [hnxt_val]; simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.from_val, List.nil_append]
            apply List.ext_getElem (by rw [List.length_map, hce_len, fullMerkleRow_length])
            intro i hi _
            have hi' : i < 8192 / 2 ^ (d.val + 1) := by rw [List.length_map, hce_len] at hi; exact hi
            rw [List.getElem_map, fullMerkleRow_getElem _ _ _ _ _ _ hi']
            have hcg := hce_get i hi'
            simp only [hcg, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            have hget0 : (alloc.vec.Vec.deref prev).val[2 * i]'(by rw [vec_deref_val]; omega) =
                fullMerkleLayer O leaves (8 + d.val) (2 * i) := by
              simp only [vec_deref_val, hprev_val, fullMerkleRow, List.getElem_map, List.getElem_range, zero_add]
            have hget1 : (alloc.vec.Vec.deref prev).val[2 * i + 1]'(by rw [vec_deref_val]; omega) =
                fullMerkleLayer O leaves (8 + d.val) (2 * i + 1) := by
              simp only [vec_deref_val, hprev_val, fullMerkleRow, List.getElem_map, List.getElem_range, zero_add]
            rw [hget0, hget1, show 8 + (d.val + 1) = (8 + d.val) + 1 by omega, fullMerkleLayer, zero_add]
        · have hcl := vec_clone_block prev
          obtain ⟨s1, hs1, hs1_val⟩ := reduce_binary_level_inplace_refines_wide O hO.fast
            (alloc.vec.Vec.deref_mut prev).1 next_len
            (by change 2 * (8192 / 2 ^ (d.val + 1)) ≤ prev.val.length; omega)
            (by change 8192 / 2 ^ (d.val + 1) ≤ 8192; omega)
          let tmp1 := (alloc.vec.Vec.deref_mut prev).2 s1
          have htmp1_val : tmp1.val = partialLevelW O (8192 / 2 ^ (d.val + 1)) prev.val := by
            change s1.val = _; exact hs1_val
          obtain ⟨nxt, hnxt, hnxt_val⟩ := htrunc tmp1 next_len
          obtain ⟨levels1, hpush_lv, hlv1_val⟩ := push_vec_ok levels nxt (by omega)
          refine ⟨nxt, levels1, ?_, hlv1_val, ?_⟩
          · unfold f5w24_prover.PrunedArityTree.from_top_leaves_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [hprev_idx, bind_ok, hdiv, bind_ok]
            simp only [↓reduceIte]
            rw [hcl, bind_ok, show lift (alloc.vec.Vec.deref_mut prev) = Result.ok ((alloc.vec.Vec.deref_mut prev).1, (alloc.vec.Vec.deref_mut prev).2) from rfl,
                prod_bind_ok, hs1, bind_ok, show (alloc.vec.Vec.deref_mut prev).2 s1 = tmp1 from rfl,
                hnxt, bind_ok, hpush_lv, bind_ok]
          · rw [hnxt_val, htmp1_val, hprev_val]
            have h0 := partialLevelW_take_fullMerkleRow O leaves (8 + d.val) 0 (8192 / 2 ^ (d.val + 1))
            rw [Nat.mul_zero, hpow_dvd] at h0
            rw [show 8 + (d.val + 1) = (8 + d.val) + 1 by omega]
            exact h0
      obtain ⟨nxt, levels1, hbody, hlv1_val, hnxt_val⟩ := hstep_body
      have hlv1_len : levels1.val.length = d1.val + 1 := by
        rw [hlv1_val, List.length_append]; change levels.val.length + 1 = d.val + 1 + 1; omega
      have hlv1_inv : ∀ (j : ℕ) (hj : j ≤ d1.val),
          (levels1.val[j]'(by omega)).val = fullMerkleRow O leaves (8 + j) 0 (8192 / 2 ^ j) := by
        intro j hj
        have hj' : j ≤ d.val + 1 := hj
        by_cases hle : j ≤ d.val
        · have heq : levels1.val[j]'(by omega) = levels.val[j]'(by omega) := by
            simp only [hlv1_val]; rw [List.getElem_append_left (by omega)]
          rw [heq]; exact hinv j hle
        · have hjeq : j = d.val + 1 := by omega
          subst hjeq
          have heq : levels1.val[d.val + 1]'(by omega) = nxt := by
            simp only [hlv1_val]; rw [List.getElem_append_right (by omega)]; simp [hlen]
          rw [heq]; exact hnxt_val
      obtain ⟨out, hout, hout_len, hout_inv⟩ := ih d1 (by change d.val + 1 + k = 13; omega) levels1 hlv1_len hlv1_inv
      refine ⟨out, ?_, hout_len, hout_inv⟩
      conv_lhs => unfold f5w24_prover.PrunedArityTree.from_top_leaves_loop0; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hout
  let lv0 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Block)
    (Usize.wrapping_add f5w24_prover.TOP_TREE_LEVELS 1#usize)
  obtain ⟨lv1, hpush0, hlv1⟩ := push_vec_ok lv0 top_leaves (by simp [lv0, alloc.vec.Vec.with_capacity])
  have hlv1_len : lv1.val.length = 1 := by rw [hlv1]; simp [lv0, alloc.vec.Vec.with_capacity]
  have hlv1_inv : ∀ (j : ℕ) (hj : j ≤ 0),
      (lv1.val[j]'(by omega)).val = fullMerkleRow O leaves (8 + j) 0 (8192 / 2 ^ j) := by
    intro j hj; have : j = 0 := by omega
    subst this; simp [hlv1, lv0, alloc.vec.Vec.with_capacity, htop]
  obtain ⟨out, hout, hout_len, hout_inv⟩ := houter 13 0#usize (by decide) lv1 hlv1_len hlv1_inv
  refine ⟨{ levels := out }, ?_, ⟨hout_len, hout_inv⟩⟩
  unfold f5w24_prover.PrunedArityTree.from_top_leaves
  rw [top_leaves_eq, bind_ok]
  have hlen_eq : alloc.vec.Vec.len top_leaves = 8192#usize := by
    apply UScalar.val_eq_imp; change top_leaves.val.length = 8192
    rw [htop, fullMerkleRow_length]
  rw [hlen_eq]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_lift]
  have hcast : UScalar.cast .U8 f5w24_prover.TREE_ARITY_LOCAL = 2#u8 := by
    unfold f5w24_prover.TREE_ARITY_LOCAL
    apply UScalar.val_eq_imp
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change 2 < 2 ^ 8; decide)]; rfl
  rw [hcast]
  rw [show alloc.vec.Vec.with_capacity (alloc.vec.Vec Block) (Usize.wrapping_add f5w24_prover.TOP_TREE_LEVELS 1#usize) = lv0 from rfl,
      hpush0, bind_ok, hout, bind_ok]

theorem tree_root_refines (O : Bytes → Block) (leaves : ℕ → Block)
    (tree : f5w24_prover.PrunedArityTree) (hc : TreeCommitted O leaves tree) :
    f5w24_prover.PrunedArityTree.root tree = Result.ok (fullMerkleLayer O leaves 21 0) := by
  unfold f5w24_prover.PrunedArityTree.root
  have h13 : f5w24_prover.TOP_TREE_LEVELS.val = 13 := by unfold f5w24_prover.TOP_TREE_LEVELS; rfl
  have htop_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Block))
      tree.levels f5w24_prover.TOP_TREE_LEVELS =
      Result.ok (tree.levels.val[13]'(by rw [hc.levels_len]; omega)) := by
    rw [vec_index_usize_eq tree.levels f5w24_prover.TOP_TREE_LEVELS (by rw [hc.levels_len, h13]; omega)]
    congr 1; simp [h13]
  rw [htop_idx, bind_ok]
  have hrow := hc.level_row 13 le_rfl
  have hlen1 : (tree.levels.val[13]'(by rw [hc.levels_len]; omega)).val.length = 1 := by
    rw [hrow, fullMerkleRow_length]; decide
  rw [vec_index_usize_eq _ 0#usize (by change 0 < _; omega)]
  apply congrArg Result.ok
  simp only [hrow, fullMerkleRow, List.getElem_map, List.getElem_range]
  rfl

/-! ### 5. `LocalSubtree.new` -/

/-- Exact invariant of a recomputed `LocalSubtree` for subtree `sid < 8192`. -/
structure LocalSubtreeCommitted (O : Bytes → Block) (leaves : ℕ → Block)
    (sid : U32) (ls : f5w24_prover.LocalSubtree) : Prop where
  id_eq : ls.subtree_id = sid
  root_eq : ls.root = fullMerkleLayer O leaves 8 sid.val
  levels_len : ls.levels.val.length = 8
  level_row : ∀ (d : ℕ) (hd : d < 8),
    (ls.levels.val[d]'(by rw [levels_len]; omega)).val =
      fullMerkleRow O leaves d (2 ^ (8 - d) * sid.val) (256 / 2 ^ d)

private theorem local_subtree_scalar_loop_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (chunks : List (Slice Block)) (rem : Slice Block)
    (acc : alloc.vec.Vec Block)
    (hbd : acc.val.length + chunks.length ≤ 256)
    (h2 : ∀ c ∈ chunks, c.val.length = 2) :
    ∃ out : alloc.vec.Vec Block,
      f5w24_prover.LocalSubtree.new_loop0_loop0 inst
        { chunks, remainder := rem } hash (Array.make 2#usize [82#u8, 2#u8]) acc = Result.ok out ∧
      out.val = acc.val ++ chunks.map (fun c =>
        merkleNode O (c.val[0]?.getD zeroBlock4) (c.val[1]?.getD zeroBlock4)) := by
  induction chunks generalizing acc with
  | nil =>
    refine ⟨acc, ?_, by simp⟩
    have hbody : f5w24_prover.LocalSubtree.new_loop0_loop0.body inst hash
        (Array.make 2#usize [82#u8, 2#u8]) { chunks := [], remainder := rem } acc =
        Result.ok (ControlFlow.done acc) := by
      unfold f5w24_prover.LocalSubtree.new_loop0_loop0.body
        core.slice.iter.IteratorChunksExact.next
      rw [prod_bind_ok]
    conv_lhs => unfold f5w24_prover.LocalSubtree.new_loop0_loop0; rw [loop]
    dsimp only; rw [hbody, bind_ok]
  | cons c rest ih =>
    have hc2 : c.val.length = 2 := h2 c List.mem_cons_self
    have hrest2 : ∀ c' ∈ rest, c'.val.length = 2 := fun c' hc' => h2 c' (List.mem_cons_of_mem _ hc')
    let b0 := c.val[0]'(by omega)
    let b1 := c.val[1]'(by omega)
    have hi0 : Slice.index_usize c 0#usize = Result.ok b0 :=
      slice_index_usize_eq c 0#usize (by change 0 < c.val.length; omega)
    have hi1 : Slice.index_usize c 1#usize = Result.ok b1 :=
      slice_index_usize_eq c 1#usize (by change 1 < c.val.length; omega)
    have hdig : inst.digest hash
        (Array.to_slice (Array.make 3#usize [Array.to_slice (Array.make 2#usize [82#u8, 2#u8]),
          Array.to_slice b0, Array.to_slice b1])) = Result.ok (merkleNode O b0 b1) := by
      rw [hO.1, key_three, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice]
      simp only [merkleNode, octets_value, ProverRefine2.bytes, Array.make_val,
        List.map_cons, List.map_nil, ProverRefine2.byte]
      rfl
    obtain ⟨acc1, hpush, hacc1⟩ := push_vec_ok acc (merkleNode O b0 b1) (by omega)
    have hbd1 : acc1.val.length + rest.length ≤ 256 := by
      rw [hacc1, List.length_append]; simp at hbd ⊢; omega
    obtain ⟨out, hout, hout_val⟩ := ih acc1 hbd1 hrest2
    refine ⟨out, ?_, ?_⟩
    · have hbody : f5w24_prover.LocalSubtree.new_loop0_loop0.body inst hash
          (Array.make 2#usize [82#u8, 2#u8]) { chunks := c :: rest, remainder := rem } acc =
          Result.ok (ControlFlow.cont ({ chunks := rest, remainder := rem }, acc1)) := by
        unfold f5w24_prover.LocalSubtree.new_loop0_loop0.body
          core.slice.iter.IteratorChunksExact.next
        rw [prod_bind_ok]; dsimp only
        rw [bind_lift, hi0, bind_ok, bind_lift, hi1, bind_ok, bind_lift, bind_lift,
            hdig, bind_ok, hpush, bind_ok]
      conv_lhs => unfold f5w24_prover.LocalSubtree.new_loop0_loop0; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hout
    · have hget0 : c.val[0]?.getD zeroBlock4 = b0 := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hget1 : c.val[1]?.getD zeroBlock4 = b1 := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hout_val, hacc1, List.append_assoc, List.singleton_append, List.map_cons, hget0, hget1]

theorem local_subtree_new_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : SingleOracle inst hash O) (htrunc : VecTruncateSpec)
    (leaves : ℕ → Block) (sid : U32) (sub_leaves : alloc.vec.Vec Block) (fast_sha : Bool)
    (hsub : sub_leaves.val = fullMerkleRow O leaves 0 (256 * sid.val) 256) :
    ∃ ls : f5w24_prover.LocalSubtree,
      f5w24_prover.LocalSubtree.new inst hash sid sub_leaves fast_sha = Result.ok ls ∧
      LocalSubtreeCommitted O leaves sid ls := by
  have houter : ∀ (k : ℕ) (d : Usize) (_ : d.val + k = 7)
      (levels : alloc.vec.Vec (alloc.vec.Vec Block))
      (hlen : levels.val.length = d.val + 1)
      (hinv : ∀ (j : ℕ) (hj : j ≤ d.val),
        (levels.val[j]'(by omega)).val = fullMerkleRow O leaves j (2 ^ (8 - j) * sid.val) (256 / 2 ^ j)),
      ∃ out : alloc.vec.Vec (alloc.vec.Vec Block),
        f5w24_prover.LocalSubtree.new_loop0 inst
          { start := d, «end» := 7#usize } hash fast_sha
          (Array.make 2#usize [82#u8, 2#u8]) levels = Result.ok out ∧
        ∃ hlen_out : out.val.length = 8,
          ∀ (j : ℕ) (hj : j < 8),
            (out.val[j]'(by omega)).val = fullMerkleRow O leaves j (2 ^ (8 - j) * sid.val) (256 / 2 ^ j) := by
    intro k; induction k with
    | zero =>
      intro d hd levels hlen hinv
      have hdeq : d = 7#usize := UScalar.val_eq_imp d 7#usize (by change d.val = 7; omega)
      subst hdeq
      refine ⟨levels, ?_, hlen, fun j hj => hinv j (by omega)⟩
      have hbody : f5w24_prover.LocalSubtree.new_loop0.body inst hash fast_sha
          (Array.make 2#usize [82#u8, 2#u8]) { start := 7#usize, «end» := 7#usize } levels =
          Result.ok (ControlFlow.done levels) := by
        unfold f5w24_prover.LocalSubtree.new_loop0.body
        rw [usize_step_next_eq_w, prod_bind_ok]
      conv_lhs => unfold f5w24_prover.LocalSubtree.new_loop0; rw [loop]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro d hd levels hlen hinv
      have hd_lt : d.val < 7 := by omega
      let d1 : Usize := UScalar.ofNatCore (d.val + 1) (usize_lt_pow_w (d.val + 1) (by omega))
      have hnext := usize_step_next_lt_w d 7#usize (by change d.val < 7; omega) (by decide)
      let prev := levels.val[d.val]'(by omega)
      have hprev_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Block)) levels d =
          Result.ok prev := vec_index_usize_eq levels d (by omega)
      have hprev_val : prev.val = fullMerkleRow O leaves d.val (2 ^ (8 - d.val) * sid.val) (256 / 2 ^ d.val) :=
        hinv d.val le_rfl
      have hpow_dvd : 2 * (256 / 2 ^ (d.val + 1)) = 256 / 2 ^ d.val := by
        have h8 : 256 = 2 ^ 8 := by decide
        rw [h8, Nat.pow_div (by omega) (by decide), Nat.pow_div (by omega) (by decide)]
        have : 8 - d.val = (8 - (d.val + 1)) + 1 := by omega
        rw [this, pow_succ']
      have hbase_eq : 2 * (2 ^ (8 - (d.val + 1)) * sid.val) = 2 ^ (8 - d.val) * sid.val := by
        have : 8 - d.val = (8 - (d.val + 1)) + 1 := by omega
        rw [this, pow_succ']; ring
      have hprev_len : prev.val.length = 256 / 2 ^ d.val := by rw [hprev_val, fullMerkleRow_length]
      have hprev_le : 256 / 2 ^ d.val ≤ 256 := Nat.div_le_self _ _
      let next_len : Usize := UScalar.ofNatCore (256 / 2 ^ (d.val + 1)) (usize_lt_pow_w _ (by omega))
      have hdiv : alloc.vec.Vec.len prev / f5w24_prover.TREE_ARITY_LOCAL = Result.ok next_len := by
        have har : f5w24_prover.TREE_ARITY_LOCAL = 2#usize := by unfold f5w24_prover.TREE_ARITY_LOCAL; rfl
        rw [har]; change UScalar.div (alloc.vec.Vec.len prev) 2#usize = Result.ok next_len
        unfold UScalar.div
        have h2ne : ((2#usize).bv != 0) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h
          have hval := congrArg BitVec.toNat h
          have h2 : (2#usize).bv.toNat = 2 := rfl
          have h0 : (0 : BitVec UScalarTy.Usize.numBits).toNat = 0 := BitVec.toNat_zero
          omega
        simp only [h2ne, ↓reduceIte]
        apply congrArg Result.ok; apply UScalar.val_eq_imp
        have hudiv : ((alloc.vec.Vec.len prev).bv.udiv (2#usize).bv).toNat =
            (alloc.vec.Vec.len prev).bv.toNat / (2#usize).bv.toNat := BitVec.toNat_udiv
        change ((alloc.vec.Vec.len prev).bv.udiv (2#usize).bv).toNat = 256 / 2 ^ (d.val + 1)
        rw [hudiv]
        change prev.val.length / 2 = 256 / 2 ^ (d.val + 1)
        rw [hprev_len, ← hpow_dvd, Nat.mul_div_cancel_left _ (by decide)]
      have hstep_body : ∃ (nxt : alloc.vec.Vec Block) (levels1 : alloc.vec.Vec (alloc.vec.Vec Block)),
          f5w24_prover.LocalSubtree.new_loop0.body inst hash fast_sha
            (Array.make 2#usize [82#u8, 2#u8]) { start := d, «end» := 7#usize } levels =
            Result.ok (ControlFlow.cont ({ start := d1, «end» := 7#usize }, levels1)) ∧
          levels1.val = levels.val ++ [nxt] ∧
          nxt.val = fullMerkleRow O leaves (d.val + 1) (2 ^ (8 - (d.val + 1)) * sid.val) (256 / 2 ^ (d.val + 1)) := by
        cases fast_sha
        · have har : f5w24_prover.TREE_ARITY_LOCAL = 2#usize := by unfold f5w24_prover.TREE_ARITY_LOCAL; rfl
          obtain ⟨ce, hce, hce_len, hce_get⟩ := chunks_exact_two_refines (alloc.vec.Vec.deref prev)
            (256 / 2 ^ (d.val + 1)) (by rw [vec_deref_val]; omega)
          obtain ⟨nxt, hnxt, hnxt_val⟩ := local_subtree_scalar_loop_refines inst hash O hO.digest
            ce.chunks ce.remainder (alloc.vec.Vec.with_capacity Block next_len)
            (by simp [alloc.vec.Vec.with_capacity, hce_len]; omega)
            (fun c hc => by
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
              rw [hce_get i (by omega)]; rfl)
          obtain ⟨levels1, hpush_lv, hlv1_val⟩ := push_vec_ok levels nxt (by omega)
          refine ⟨nxt, levels1, ?_, hlv1_val, ?_⟩
          · unfold f5w24_prover.LocalSubtree.new_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [hprev_idx, bind_ok, hdiv, bind_ok]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [har, hce, bind_ok, hnxt, bind_ok, hpush_lv, bind_ok]
          · rw [hnxt_val]; simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.from_val, List.nil_append]
            apply List.ext_getElem (by rw [List.length_map, hce_len, fullMerkleRow_length])
            intro i hi _
            have hi' : i < 256 / 2 ^ (d.val + 1) := by rw [List.length_map, hce_len] at hi; exact hi
            rw [List.getElem_map, fullMerkleRow_getElem _ _ _ _ _ _ hi']
            have hcg := hce_get i hi'
            simp only [hcg, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            have hget0 : (alloc.vec.Vec.deref prev).val[2 * i]'(by rw [vec_deref_val]; omega) =
                fullMerkleLayer O leaves d.val (2 ^ (8 - d.val) * sid.val + 2 * i) := by
              simp only [vec_deref_val, hprev_val, fullMerkleRow, List.getElem_map, List.getElem_range]
            have hget1 : (alloc.vec.Vec.deref prev).val[2 * i + 1]'(by rw [vec_deref_val]; omega) =
                fullMerkleLayer O leaves d.val (2 ^ (8 - d.val) * sid.val + (2 * i + 1)) := by
              simp only [vec_deref_val, hprev_val, fullMerkleRow, List.getElem_map, List.getElem_range]
            rw [hget0, hget1, fullMerkleLayer]
            congr 1 <;> congr 1 <;> omega
        · have hcl := vec_clone_block prev
          obtain ⟨s1, hs1, hs1_val⟩ := reduce_binary_level_inplace_refines_wide O hO.fast
            (alloc.vec.Vec.deref_mut prev).1 next_len
            (by change 2 * (256 / 2 ^ (d.val + 1)) ≤ prev.val.length; omega)
            (by change 256 / 2 ^ (d.val + 1) ≤ 8192; omega)
          let tmp1 := (alloc.vec.Vec.deref_mut prev).2 s1
          have htmp1_val : tmp1.val = partialLevelW O (256 / 2 ^ (d.val + 1)) prev.val := by
            change s1.val = _; exact hs1_val
          obtain ⟨nxt, hnxt, hnxt_val⟩ := htrunc tmp1 next_len
          obtain ⟨levels1, hpush_lv, hlv1_val⟩ := push_vec_ok levels nxt (by omega)
          refine ⟨nxt, levels1, ?_, hlv1_val, ?_⟩
          · unfold f5w24_prover.LocalSubtree.new_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [hprev_idx, bind_ok, hdiv, bind_ok]
            simp only [↓reduceIte]
            rw [hcl, bind_ok, show lift (alloc.vec.Vec.deref_mut prev) = Result.ok ((alloc.vec.Vec.deref_mut prev).1, (alloc.vec.Vec.deref_mut prev).2) from rfl,
                prod_bind_ok, hs1, bind_ok, show (alloc.vec.Vec.deref_mut prev).2 s1 = tmp1 from rfl,
                hnxt, bind_ok, hpush_lv, bind_ok]
          · rw [hnxt_val, htmp1_val, hprev_val, ← hbase_eq, ← hpow_dvd]
            exact partialLevelW_take_fullMerkleRow O leaves d.val (2 ^ (8 - (d.val + 1)) * sid.val) (256 / 2 ^ (d.val + 1))
      obtain ⟨nxt, levels1, hbody, hlv1_val, hnxt_val⟩ := hstep_body
      have hlv1_len : levels1.val.length = d1.val + 1 := by
        rw [hlv1_val, List.length_append]; change levels.val.length + 1 = d.val + 1 + 1; omega
      have hlv1_inv : ∀ (j : ℕ) (hj : j ≤ d1.val),
          (levels1.val[j]'(by omega)).val = fullMerkleRow O leaves j (2 ^ (8 - j) * sid.val) (256 / 2 ^ j) := by
        intro j hj
        have hj' : j ≤ d.val + 1 := hj
        by_cases hle : j ≤ d.val
        · have heq : levels1.val[j]'(by omega) = levels.val[j]'(by omega) := by
            simp only [hlv1_val]; rw [List.getElem_append_left (by omega)]
          rw [heq]; exact hinv j hle
        · have hjeq : j = d.val + 1 := by omega
          subst hjeq
          have heq : levels1.val[d.val + 1]'(by omega) = nxt := by
            simp only [hlv1_val]; rw [List.getElem_append_right (by omega)]; simp [hlen]
          rw [heq]; exact hnxt_val
      obtain ⟨out, hout, hout_len, hout_inv⟩ := ih d1 (by change d.val + 1 + k = 7; omega) levels1 hlv1_len hlv1_inv
      refine ⟨out, ?_, hout_len, hout_inv⟩
      conv_lhs => unfold f5w24_prover.LocalSubtree.new_loop0; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hout
  let lv0 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Block) f5w24_prover.KEEP_LEVEL
  obtain ⟨lv1, hpush0, hlv1⟩ := push_vec_ok lv0 sub_leaves (by simp [lv0, alloc.vec.Vec.with_capacity])
  have hlv1_len : lv1.val.length = 1 := by rw [hlv1]; simp [lv0, alloc.vec.Vec.with_capacity]
  have hlv1_inv : ∀ (j : ℕ) (hj : j ≤ 0),
      (lv1.val[j]'(by omega)).val = fullMerkleRow O leaves j (2 ^ (8 - j) * sid.val) (256 / 2 ^ j) := by
    intro j hj; have : j = 0 := by omega
    subst this; simp [hlv1, lv0, alloc.vec.Vec.with_capacity, hsub]
  obtain ⟨levels2, hlevels2, hlv2_len, hlv2_inv⟩ := houter 7 0#usize (by decide) lv1 hlv1_len hlv1_inv
  let top := levels2.val[7]'(by omega)
  have htop_val : top.val = [fullMerkleLayer O leaves 7 (2 * sid.val), fullMerkleLayer O leaves 7 (2 * sid.val + 1)] := by
    have h7 := hlv2_inv 7 (by decide)
    simpa [fullMerkleRow, List.range_succ] using h7
  have htop_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Block))
      levels2 7#usize = Result.ok top := vec_index_usize_eq levels2 7#usize (by change 7 < levels2.val.length; omega)
  let rootB := fullMerkleLayer O leaves 8 sid.val
  refine ⟨{ subtree_id := sid, levels := levels2, root := rootB }, ?_, ⟨rfl, rfl, hlv2_len, hlv2_inv⟩⟩
  unfold f5w24_prover.LocalSubtree.new
  simp only [bind_lift]
  have hcast : UScalar.cast .U8 f5w24_prover.TREE_ARITY_LOCAL = 2#u8 := by
    unfold f5w24_prover.TREE_ARITY_LOCAL
    apply UScalar.val_eq_imp
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change 2 < 2 ^ 8; decide)]; rfl
  have hsub7 : Usize.wrapping_sub f5w24_prover.KEEP_LEVEL 1#usize = 7#usize := by
    unfold f5w24_prover.KEEP_LEVEL
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_sub_val_eq]
    have hlt_s : 7 < UScalar.size .Usize := by rw [UScalar.size_def]; exact usize_lt_pow_w 7 (by decide)
    have : 8 + (UScalar.size .Usize - 1) = 7 + UScalar.size .Usize := by omega
    change (8 + (UScalar.size .Usize - 1)) % UScalar.size .Usize = 7
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_s]
  rw [hcast, hsub7]
  rw [show alloc.vec.Vec.with_capacity (alloc.vec.Vec Block) f5w24_prover.KEEP_LEVEL = lv0 from rfl,
      hpush0, bind_ok, hlevels2, bind_ok, htop_idx, bind_ok]
  cases fast_sha
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have har : f5w24_prover.TREE_ARITY_LOCAL = 2#usize := by unfold f5w24_prover.TREE_ARITY_LOCAL; rfl
    rw [har]
    have hg : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Block) top { «end» := 2#usize } =
        Result.ok (Slice.from top.val top.property) := by
      have h2le : 2 ≤ top.slice.val.length := by change 2 ≤ top.val.length; rw [htop_val]; simp
      simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, h2le]
      apply Slice.ext; simp only [Slice.from_val]; change top.val.take 2 = top.val; rw [htop_val]; rfl
    rw [hg, bind_ok]
    have ha0 : Slice.index_usize (Slice.from top.val top.property) 0#usize =
        Result.ok (fullMerkleLayer O leaves 7 (2 * sid.val)) := by
      rw [slice_index_usize_eq _ 0#usize (by simp [htop_val])]
      simp [htop_val]
    have ha1 : Slice.index_usize (Slice.from top.val top.property) 1#usize =
        Result.ok (fullMerkleLayer O leaves 7 (2 * sid.val + 1)) := by
      rw [slice_index_usize_eq _ 1#usize (by simp [htop_val])]
      simp [htop_val]
    rw [ha0, bind_ok, ha1, bind_ok]
    have hdig : inst.digest hash (Array.to_slice (Array.make 3#usize
        [Array.to_slice (Array.make 2#usize [82#u8, 2#u8]),
         Array.to_slice (fullMerkleLayer O leaves 7 (2 * sid.val)),
         Array.to_slice (fullMerkleLayer O leaves 7 (2 * sid.val + 1))])) = Result.ok rootB := by
      rw [hO.digest.1, key_three, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice]
      simp only [rootB, fullMerkleLayer, merkleNode, octets_value, ProverRefine2.bytes, Array.make_val,
        List.map_cons, List.map_nil, ProverRefine2.byte]; rfl
    rw [hdig, bind_ok]
  · simp only [↓reduceIte]
    rw [vec_clone_block, bind_ok]
    obtain ⟨s1, hs1, hs1_val⟩ := reduce_binary_level_inplace_refines_wide O hO.fast
      top.slice 1#usize
      (by change 2 * 1 ≤ top.val.length; rw [htop_val]; simp) (by decide)
    change (do
      let s1' ← speed_kernels.sha256_fast.reduce_binary_level_inplace top.slice 1#usize
      let root ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Block) ({ slice := s1' } : alloc.vec.Vec Block) 0#usize
      Result.ok ({ subtree_id := sid, levels := levels2, root } : f5w24_prover.LocalSubtree)) = _
    rw [hs1]; simp only [Bind.bind, bind_ok]
    have hs1_0 : ({ slice := s1 } : alloc.vec.Vec Block).val =
        [rootB, fullMerkleLayer O leaves 7 (2 * sid.val + 1)] := by
      change s1.val = _
      rw [hs1_val]
      change partialLevelW O 1 top.val = _
      rw [htop_val]; rfl
    rw [vec_index_usize_eq _ 0#usize (by change 0 < ({ slice := s1 } : alloc.vec.Vec Block).val.length; rw [hs1_0]; simp)]
    simp [bind_ok, hs1_0]

/-! ### 6. Salt derivation and fast batch leaf hashing -/

/-- Pure salt block derived from `salt_seed` and leaf index `u` under oracle `O`. -/
def saltBlock (O : Bytes → Block) (salt_seed : Block) (u : ℕ) : Block :=
  O (octets (value salt_seed) ++ le32 u)

/-- Pure private Merkle leaf digest matching `private_leaf_hash_with_digest` and the fast SHA batch kernels. -/
def leafDigest (O : Bytes → Block) (tag : U8) (salt_seed : Block) (u : ℕ) (payload : Bytes) : Block :=
  O ([16, byte tag] ++ payload ++ octets (value (saltBlock O salt_seed u)))

theorem salt_at_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (salt_seed : Block) (u : Usize) (hu : u.val < 2 ^ 32) :
    f5w24_prover.salt_at inst hash salt_seed u = Result.ok (saltBlock O salt_seed u.val) := by
  unfold f5w24_prover.salt_at
  simp only [bind_lift, hO.1, key_two, Array.val_to_slice, word_bytes]
  have hcast : (UScalar.cast .U32 u).val = u.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change u.val < 2 ^ 32; exact hu)
  rw [hcast, ← octets_value]; rfl

theorem salt_into_refines (O : Bytes → Block) (hF : FastOracle O)
    (salt_buf : Array U8 36#usize) (salt_seed : Block) (u : U32)
    (hpref : salt_buf.val.take 32 = salt_seed.val) :
    ∃ salt_buf1 : Array U8 36#usize,
      speed_kernels.sha256_fast.salt_into salt_buf u = Result.ok (saltBlock O salt_seed u.val, salt_buf1) ∧
      salt_buf1.val.take 32 = salt_seed.val := by
  let a := core.num.U32.to_le_bytes u
  obtain ⟨s, b, hi, hc, hr⟩ := range_copy salt_buf 32#usize 36#usize a (by decide) (by decide) (by decide)
  let salt_buf1 := b (Array.to_slice a)
  have hv : salt_buf1.val = salt_seed.val ++ a.val := by
    change (b (Array.to_slice a)).val = _
    change (b (Array.to_slice a)).val = salt_buf.val.take 32 ++ a.val ++ salt_buf.val.drop 36 at hr
    rw [hr, hpref, List.drop_eq_nil_of_le (by rw [salt_buf.property]; decide), List.append_nil]
  refine ⟨salt_buf1, ?_, ?_⟩
  · unfold speed_kernels.sha256_fast.salt_into
    rw [hi, prod_bind_ok, bind_lift, bind_lift, show core.num.U32.to_le_bytes u = a from rfl, hc, bind_ok,
        bind_lift, hF, Array.val_to_slice, show b (Array.to_slice a) = salt_buf1 from rfl, hv,
        bytes_append, ← octets_value, word_bytes, bind_ok]; rfl
  · rw [hv, List.take_append_of_le_length (by rw [salt_seed.property]; decide),
        List.take_of_length_le (by rw [salt_seed.property]; decide)]

private theorem copy_from_slice_range_from {n : Usize} (arr : Array U8 n) (start : Usize)
    {k : Usize} (src : Array U8 k) (hsum : start.val + k.val = n.val) :
    ∃ (s : Slice U8) (b : Slice U8 → Array U8 n),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) arr { start := start } = Result.ok (s, b) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice src) = Result.ok (Array.to_slice src) ∧
      (b (Array.to_slice src)).val = arr.val.take start.val ++ src.val := by
  have hz : arr.val.length = n.val := arr.property
  have hs : src.val.length = k.val := src.property
  have hle : start.val ≤ n.val := by omega
  have hsub : n.val - start.val = k.val := by omega
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
    Array.to_slice, Array.from_slice, core.slice.Slice.copy_from_slice,
    Slice.len, Slice.length, hle, hsub, hz, hs]
  simp [List.setSlice!, hz, hs, hsub, hsum]

private theorem slice_index_range_u8 (s : Slice U8) (lo hi : Usize)
    (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ s.val.length) (res : Slice U8)
    (hres : res.val = s.val.slice lo.val hi.val) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      s { start := lo, «end» := hi } = Result.ok res := by
  have h1' : lo ≤ hi := h1
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    show hi.val ≤ s.length from h2, h1', and_self, ↓reduceIte]
  apply congrArg Result.ok
  apply Slice.ext; simp [hres]

private theorem array_copy_slice_range {n : Usize} (arr : Array U8 n) (lo hi : Usize)
    (src : Slice U8) (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ n.val)
    (hlen : src.val.length = hi.val - lo.val) :
    ∃ (s : Slice U8) (b : Slice U8 → Array U8 n),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) arr { start := lo, «end» := hi } = Result.ok (s, b) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = Result.ok src ∧
      (b src).val = arr.val.take lo.val ++ src.val ++ arr.val.drop hi.val := by
  have hz : arr.val.length = n.val := arr.property
  have hle : src.val.length ≤ n.val - lo.val := by omega
  have heq : lo.val + src.val.length = hi.val := by omega
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    Array.to_slice, Array.from_slice, core.slice.Slice.copy_from_slice,
    Slice.len, Slice.length, List.slice, h1, h2, hlen, hz]
  simp [List.setSlice!, hz, List.append_assoc, hle, heq]; omega

private theorem init_salt_buf (salt_seed : Block) :
    ∃ salt_buf1 : Array U8 36#usize,
      (do
        let salt_buf := Array.repeat 36#usize 0#u8
        let (s, index_mut_back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice U8)) salt_buf { start := 0#usize, «end» := 32#usize }
        let s1 ← lift (Array.to_slice salt_seed)
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        Result.ok (index_mut_back s2)) = Result.ok salt_buf1 ∧
      salt_buf1.val.take 32 = salt_seed.val := by
  obtain ⟨s, b, hi, hc, hr⟩ := range_copy (Array.repeat 36#usize 0#u8) 0#usize 32#usize salt_seed
    (by decide) (by decide) (by decide)
  refine ⟨b (Array.to_slice salt_seed), ?_, ?_⟩
  · dsimp only; rw [hi, prod_bind_ok, bind_lift, hc, bind_ok]
  · change (b (Array.to_slice salt_seed)).val = _ at hr
    rw [hr]; simp [salt_seed.property]

private theorem usize_wrapping_add_small (a b c : Usize) (h : a.val + b.val = c.val) (hc : c.val ≤ 2 ^ 31) :
    Usize.wrapping_add a b = c := by
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_add_val_eq, UScalar.size_def, h]
  exact Nat.mod_eq_of_lt (usize_lt_pow_w _ hc)

/-- Refinement of `speed_kernels.sha256_fast.hash_c1_leaves_batch` to `leafDigest`. -/
theorem hash_c1_leaves_batch_refines (O : Bytes → Block) (hF : FastOracle O)
    (tag : U8) (salt_seed : Block) (start_u : Usize)
    (leaf_bufs : Slice U8) (out : Slice Block)
    (hstart : start_u.val + out.val.length ≤ 2 ^ 21)
    (hbufs : leaf_bufs.val.length = 512 * out.val.length) :
    ∃ out' : Slice Block,
      speed_kernels.sha256_fast.hash_c1_leaves_batch tag salt_seed start_u leaf_bufs out = Result.ok out' ∧
      ∃ hlen' : out'.val.length = out.val.length,
        ∀ (u : ℕ) (hu : u < out.val.length),
          out'.val[u]'(by omega) =
            leafDigest O tag salt_seed (start_u.val + u) (bytes (leaf_bufs.val.slice (512 * u) (512 * (u + 1)))) := by
  have hloop : ∀ (k : ℕ) (u : Usize) (_ : u.val + k = out.val.length)
      (cur : Slice Block) (hcur_len : cur.val.length = out.val.length)
      (hcur_inv : ∀ (j : ℕ) (hj : j < u.val),
        cur.val[j]'(by omega) = leafDigest O tag salt_seed (start_u.val + j)
          (bytes (leaf_bufs.val.slice (512 * j) (512 * (j + 1)))))
      (salt_buf : Array U8 36#usize) (hsb : salt_buf.val.take 32 = salt_seed.val)
      (msg : Array U8 546#usize) (hmsg : msg.val.take 2 = [16#u8, tag]),
      ∃ out' : Slice Block,
        speed_kernels.sha256_fast.hash_c1_leaves_batch_loop
          { start := u, «end» := Slice.len out } start_u leaf_bufs cur salt_buf msg = Result.ok out' ∧
        ∃ hlen' : out'.val.length = out.val.length,
          ∀ (j : ℕ) (hj : j < out.val.length),
            out'.val[j]'(by omega) = leafDigest O tag salt_seed (start_u.val + j)
              (bytes (leaf_bufs.val.slice (512 * j) (512 * (j + 1)))) := by
    intro k; induction k with
    | zero =>
      intro u hu cur hcur_len hcur_inv salt_buf _ msg _
      have hueq : u = Slice.len out := UScalar.val_eq_imp _ _ (by change u.val = out.val.length; omega)
      subst hueq
      refine ⟨cur, ?_, hcur_len, hcur_inv⟩
      have hbody : speed_kernels.sha256_fast.hash_c1_leaves_batch_loop.body start_u leaf_bufs
          { start := Slice.len out, «end» := Slice.len out } cur salt_buf msg =
          Result.ok (ControlFlow.done cur) := by
        unfold speed_kernels.sha256_fast.hash_c1_leaves_batch_loop.body
        rw [usize_step_next_eq_w, prod_bind_ok]
      conv_lhs => unfold speed_kernels.sha256_fast.hash_c1_leaves_batch_loop; rw [loop]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro u hu cur hcur_len hcur_inv salt_buf hsb msg hmsg
      have hult : u.val < out.val.length := by omega
      let u1 : Usize := UScalar.ofNatCore (u.val + 1) (usize_lt_pow_w (u.val + 1) (by omega))
      have hu1_val : u1.val = u.val + 1 := rfl
      have hnext := usize_step_next_lt_w u (Slice.len out) hult (by change out.val.length ≤ 2 ^ 25; omega)
      let idx_us := Usize.wrapping_add start_u u
      have hidx_us : idx_us.val = start_u.val + u.val := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      let idx_u32 := UScalar.cast .U32 idx_us
      have hidx_u32 : idx_u32.val = start_u.val + u.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change idx_us.val < 2 ^ 32; omega), hidx_us]
      obtain ⟨salt_buf1, hsalt_ok, hsb1⟩ := salt_into_refines O hF salt_buf salt_seed idx_u32 hsb
      let saltB := saltBlock O salt_seed (start_u.val + u.val)
      have hsalt_ok' : speed_kernels.sha256_fast.salt_into salt_buf idx_u32 = Result.ok (saltB, salt_buf1) := by
        rw [hsalt_ok, hidx_u32]
      let lo_off := Usize.wrapping_mul u 512#usize
      let hi_off := Usize.wrapping_mul (Usize.wrapping_add u 1#usize) 512#usize
      have hlo : lo_off.val = 512 * u.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
        have : u.val * 512 = 512 * u.val := Nat.mul_comm _ _
        change (u.val * 512) % _ = _; rw [this, Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))]
      have hhi : hi_off.val = 512 * (u.val + 1) := by
        have hu1v : (Usize.wrapping_add u 1#usize).val = u.val + 1 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def]
          have h1v : (1#usize).val = 1 := rfl
          rw [h1v]
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hu1v]
        have : (u.val + 1) * 512 = 512 * (u.val + 1) := Nat.mul_comm _ _
        change ((u.val + 1) * 512) % _ = _; rw [this, Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))]
      let payList := leaf_bufs.val.slice (512 * u.val) (512 * (u.val + 1))
      have hpay_len : payList.length = 512 := by simp [payList, List.slice, hbufs]; omega
      let paySlice : Slice U8 := Slice.from payList (by have := usize_max_ge_big (2 ^ 30) le_rfl; omega)
      have hsl_get : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          leaf_bufs { start := lo_off, «end» := hi_off } = Result.ok paySlice :=
        slice_index_range_u8 leaf_bufs lo_off hi_off (by omega) (by omega) paySlice (by simp [paySlice, payList, hlo, hhi])
      obtain ⟨s, b1, hi1, hc1, hr1⟩ := array_copy_slice_range msg 2#usize 514#usize paySlice
        (by decide) (by decide) (by simp only [paySlice, Slice.from_val, hpay_len]; decide)
      let msg1 := b1 paySlice
      have hmsg1_val : msg1.val = [16#u8, tag] ++ payList ++ msg.val.drop 514 := by
        change (b1 paySlice).val = _; rw [hr1]
        simp only [paySlice, Slice.from_val, show (2#usize).val = 2 from rfl, show (514#usize).val = 514 from rfl, hmsg]
      obtain ⟨s3, b2, hi2, hc2, hr2⟩ := copy_from_slice_range_from msg1 514#usize saltB (by decide)
      let msg2 := b2 (Array.to_slice saltB)
      have hmsg2_val : msg2.val = [16#u8, tag] ++ payList ++ saltB.val := by
        change (b2 (Array.to_slice saltB)).val = _
        rw [hr2]; change msg1.val.take 514 ++ saltB.val = _
        rw [hmsg1_val, List.take_append_of_le_length (by simp [hpay_len]), List.take_of_length_le (by simp [hpay_len])]
      have hmsg2_pref : msg2.val.take 2 = [16#u8, tag] := by rw [hmsg2_val]; rfl
      have hsha : speed_kernels.sha256_fast.sha256 (Array.to_slice msg2) =
          Result.ok (leafDigest O tag salt_seed (start_u.val + u.val) (bytes payList)) := by
        rw [hF, Array.val_to_slice, hmsg2_val, bytes_append, bytes_append, ← octets_value]; rfl
      obtain ⟨cur1, hupd, hcur1_val⟩ := slice_update_block_w cur u
        (leafDigest O tag salt_seed (start_u.val + u.val) (bytes payList)) (by omega)
      have hcur1_len : cur1.val.length = out.val.length := by rw [hcur1_val, List.length_set, hcur_len]
      have hcur1_inv : ∀ (j : ℕ) (hj : j < u1.val),
          cur1.val[j]'(by omega) = leafDigest O tag salt_seed (start_u.val + j)
            (bytes (leaf_bufs.val.slice (512 * j) (512 * (j + 1)))) := by
        intro j hj
        by_cases hltj : j < u.val
        · simp only [hcur1_val, List.getElem_set_ne (by omega : u.val ≠ j)]; exact hcur_inv j hltj
        · have hjeq : j = u.val := by omega
          subst hjeq; simp only [hcur1_val, List.getElem_set_self, payList]
      obtain ⟨out', hrest, hout'_len, hout'_inv⟩ :=
        ih u1 (by omega) cur1 hcur1_len hcur1_inv salt_buf1 hsb1 msg2 hmsg2_pref
      refine ⟨out', ?_, hout'_len, hout'_inv⟩
      have h514 : Usize.wrapping_add 2#usize 512#usize = 514#usize :=
        usize_wrapping_add_small 2#usize 512#usize 514#usize (by decide) (by decide)
      have hbody : speed_kernels.sha256_fast.hash_c1_leaves_batch_loop.body start_u leaf_bufs
          { start := u, «end» := Slice.len out } cur salt_buf msg =
          Result.ok (ControlFlow.cont ({ start := u1, «end» := Slice.len out }, cur1, salt_buf1, msg2)) := by
        unfold speed_kernels.sha256_fast.hash_c1_leaves_batch_loop.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, bind_lift,
            show UScalar.cast .U32 (Usize.wrapping_add start_u u) = idx_u32 from rfl,
            hsalt_ok', prod_bind_ok, c1_leaf_bytes_k_eq, bind_ok, bind_lift, h514,
            hi1, prod_bind_ok, bind_lift, bind_lift, bind_lift,
            show Usize.wrapping_mul u 512#usize = lo_off from rfl,
            show Usize.wrapping_mul (Usize.wrapping_add u 1#usize) 512#usize = hi_off from rfl,
            hsl_get, bind_ok, hc1, bind_ok, bind_lift,
            show b1 paySlice = msg1 from rfl, hi2, prod_bind_ok, bind_lift, hc2, bind_ok, bind_lift,
            show b2 (Array.to_slice saltB) = msg2 from rfl, hsha, bind_ok, hupd, bind_ok]
      conv_lhs => unfold speed_kernels.sha256_fast.hash_c1_leaves_batch_loop; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hrest
  obtain ⟨sb1, hsb_init, hsb1⟩ := init_salt_buf salt_seed
  obtain ⟨m1, em1, rm1⟩ := set_byte (Array.repeat 546#usize 0#u8) 0#usize 16#u8 (by decide)
  obtain ⟨m2, em2, rm2⟩ := set_byte m1 1#usize tag (by decide)
  have hm2_pref : m2.val.take 2 = [16#u8, tag] := by
    rw [rm2, rm1, Array.repeat_val, show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl]
    exact list_take2_replicate_set2 (by decide) 16#u8 tag 0#u8
  obtain ⟨out', hout', hout'_len, hout'_inv⟩ := hloop out.val.length 0#usize (by simp) out rfl
    (fun _ hj => by change _ < 0 at hj; omega) sb1 hsb1 m2 hm2_pref
  refine ⟨out', ?_, hout'_len, hout'_inv⟩
  unfold speed_kernels.sha256_fast.hash_c1_leaves_batch
  obtain ⟨s0, b0, hi0, hc0, hr0⟩ := range_copy (Array.repeat 36#usize 0#u8) 0#usize 32#usize salt_seed
    (by decide) (by decide) (by decide)
  have hsb_eq : b0 (Array.to_slice salt_seed) = sb1 := by
    have h1 : Result.ok (b0 (Array.to_slice salt_seed)) = Result.ok sb1 := by
      rw [← hsb_init]; dsimp only; rw [hi0, prod_bind_ok, bind_lift, hc0, bind_ok]
    exact Aeneas.Std.Result.ok_injective h1
  dsimp only
  rw [hi0, prod_bind_ok, bind_lift, hc0, bind_ok, em1, bind_ok, em2, bind_ok, hsb_eq]
  exact hout'

/-- Refinement of `speed_kernels.sha256_fast.hash_c2_leaves_batch` to `leafDigest`. -/
theorem hash_c2_leaves_batch_refines (O : Bytes → Block) (hF : FastOracle O)
    (tag : U8) (salt_seed : Block) (start_u : Usize)
    (leaf_bufs : Slice U8) (out : Slice Block)
    (hstart : start_u.val + out.val.length ≤ 2 ^ 21)
    (hbufs : leaf_bufs.val.length = 160 * out.val.length) :
    ∃ out' : Slice Block,
      speed_kernels.sha256_fast.hash_c2_leaves_batch tag salt_seed start_u leaf_bufs out = Result.ok out' ∧
      ∃ hlen' : out'.val.length = out.val.length,
        ∀ (u : ℕ) (hu : u < out.val.length),
          out'.val[u]'(by omega) =
            leafDigest O tag salt_seed (start_u.val + u) (bytes (leaf_bufs.val.slice (160 * u) (160 * (u + 1)))) := by
  have hloop : ∀ (k : ℕ) (u : Usize) (_ : u.val + k = out.val.length)
      (cur : Slice Block) (hcur_len : cur.val.length = out.val.length)
      (hcur_inv : ∀ (j : ℕ) (hj : j < u.val),
        cur.val[j]'(by omega) = leafDigest O tag salt_seed (start_u.val + j)
          (bytes (leaf_bufs.val.slice (160 * j) (160 * (j + 1)))))
      (salt_buf : Array U8 36#usize) (hsb : salt_buf.val.take 32 = salt_seed.val)
      (msg : Array U8 194#usize) (hmsg : msg.val.take 2 = [16#u8, tag]),
      ∃ out' : Slice Block,
        speed_kernels.sha256_fast.hash_c2_leaves_batch_loop
          { start := u, «end» := Slice.len out } start_u leaf_bufs cur salt_buf msg = Result.ok out' ∧
        ∃ hlen' : out'.val.length = out.val.length,
          ∀ (j : ℕ) (hj : j < out.val.length),
            out'.val[j]'(by omega) = leafDigest O tag salt_seed (start_u.val + j)
              (bytes (leaf_bufs.val.slice (160 * j) (160 * (j + 1)))) := by
    intro k; induction k with
    | zero =>
      intro u hu cur hcur_len hcur_inv salt_buf _ msg _
      have hueq : u = Slice.len out := UScalar.val_eq_imp _ _ (by change u.val = out.val.length; omega)
      subst hueq
      refine ⟨cur, ?_, hcur_len, hcur_inv⟩
      have hbody : speed_kernels.sha256_fast.hash_c2_leaves_batch_loop.body start_u leaf_bufs
          { start := Slice.len out, «end» := Slice.len out } cur salt_buf msg =
          Result.ok (ControlFlow.done cur) := by
        unfold speed_kernels.sha256_fast.hash_c2_leaves_batch_loop.body
        rw [usize_step_next_eq_w, prod_bind_ok]
      conv_lhs => unfold speed_kernels.sha256_fast.hash_c2_leaves_batch_loop; rw [loop]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro u hu cur hcur_len hcur_inv salt_buf hsb msg hmsg
      have hult : u.val < out.val.length := by omega
      let u1 : Usize := UScalar.ofNatCore (u.val + 1) (usize_lt_pow_w (u.val + 1) (by omega))
      have hu1_val : u1.val = u.val + 1 := rfl
      have hnext := usize_step_next_lt_w u (Slice.len out) hult (by change out.val.length ≤ 2 ^ 25; omega)
      let idx_us := Usize.wrapping_add start_u u
      have hidx_us : idx_us.val = start_u.val + u.val := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      let idx_u32 := UScalar.cast .U32 idx_us
      have hidx_u32 : idx_u32.val = start_u.val + u.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change idx_us.val < 2 ^ 32; omega), hidx_us]
      obtain ⟨salt_buf1, hsalt_ok, hsb1⟩ := salt_into_refines O hF salt_buf salt_seed idx_u32 hsb
      let saltB := saltBlock O salt_seed (start_u.val + u.val)
      have hsalt_ok' : speed_kernels.sha256_fast.salt_into salt_buf idx_u32 = Result.ok (saltB, salt_buf1) := by
        rw [hsalt_ok, hidx_u32]
      let lo_off := Usize.wrapping_mul u 160#usize
      let hi_off := Usize.wrapping_mul (Usize.wrapping_add u 1#usize) 160#usize
      have hlo : lo_off.val = 160 * u.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
        have : u.val * 160 = 160 * u.val := Nat.mul_comm _ _
        change (u.val * 160) % _ = _; rw [this, Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))]
      have hhi : hi_off.val = 160 * (u.val + 1) := by
        have hu1v : (Usize.wrapping_add u 1#usize).val = u.val + 1 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def]
          have h1v : (1#usize).val = 1 := rfl
          rw [h1v]
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hu1v]
        have : (u.val + 1) * 160 = 160 * (u.val + 1) := Nat.mul_comm _ _
        change ((u.val + 1) * 160) % _ = _; rw [this, Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))]
      let payList := leaf_bufs.val.slice (160 * u.val) (160 * (u.val + 1))
      have hpay_len : payList.length = 160 := by simp [payList, List.slice, hbufs]; omega
      let paySlice : Slice U8 := Slice.from payList (by have := usize_max_ge_big (2 ^ 30) le_rfl; omega)
      have hsl_get : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          leaf_bufs { start := lo_off, «end» := hi_off } = Result.ok paySlice :=
        slice_index_range_u8 leaf_bufs lo_off hi_off (by omega) (by omega) paySlice (by simp [paySlice, payList, hlo, hhi])
      obtain ⟨s, b1, hi1, hc1, hr1⟩ := array_copy_slice_range msg 2#usize 162#usize paySlice
        (by decide) (by decide) (by simp only [paySlice, Slice.from_val, hpay_len]; decide)
      let msg1 := b1 paySlice
      have hmsg1_val : msg1.val = [16#u8, tag] ++ payList ++ msg.val.drop 162 := by
        change (b1 paySlice).val = _; rw [hr1]
        simp only [paySlice, Slice.from_val, show (2#usize).val = 2 from rfl, show (162#usize).val = 162 from rfl, hmsg]
      obtain ⟨s3, b2, hi2, hc2, hr2⟩ := copy_from_slice_range_from msg1 162#usize saltB (by decide)
      let msg2 := b2 (Array.to_slice saltB)
      have hmsg2_val : msg2.val = [16#u8, tag] ++ payList ++ saltB.val := by
        change (b2 (Array.to_slice saltB)).val = _
        rw [hr2]; change msg1.val.take 162 ++ saltB.val = _
        rw [hmsg1_val, List.take_append_of_le_length (by simp [hpay_len]), List.take_of_length_le (by simp [hpay_len])]
      have hmsg2_pref : msg2.val.take 2 = [16#u8, tag] := by rw [hmsg2_val]; rfl
      have hsha : speed_kernels.sha256_fast.sha256 (Array.to_slice msg2) =
          Result.ok (leafDigest O tag salt_seed (start_u.val + u.val) (bytes payList)) := by
        rw [hF, Array.val_to_slice, hmsg2_val, bytes_append, bytes_append, ← octets_value]; rfl
      obtain ⟨cur1, hupd, hcur1_val⟩ := slice_update_block_w cur u
        (leafDigest O tag salt_seed (start_u.val + u.val) (bytes payList)) (by omega)
      have hcur1_len : cur1.val.length = out.val.length := by rw [hcur1_val, List.length_set, hcur_len]
      have hcur1_inv : ∀ (j : ℕ) (hj : j < u1.val),
          cur1.val[j]'(by omega) = leafDigest O tag salt_seed (start_u.val + j)
            (bytes (leaf_bufs.val.slice (160 * j) (160 * (j + 1)))) := by
        intro j hj
        by_cases hltj : j < u.val
        · simp only [hcur1_val, List.getElem_set_ne (by omega : u.val ≠ j)]; exact hcur_inv j hltj
        · have hjeq : j = u.val := by omega
          subst hjeq; simp only [hcur1_val, List.getElem_set_self, payList]
      obtain ⟨out', hrest, hout'_len, hout'_inv⟩ :=
        ih u1 (by omega) cur1 hcur1_len hcur1_inv salt_buf1 hsb1 msg2 hmsg2_pref
      refine ⟨out', ?_, hout'_len, hout'_inv⟩
      have h162 : Usize.wrapping_add 2#usize 160#usize = 162#usize :=
        usize_wrapping_add_small 2#usize 160#usize 162#usize (by decide) (by decide)
      have hbody : speed_kernels.sha256_fast.hash_c2_leaves_batch_loop.body start_u leaf_bufs
          { start := u, «end» := Slice.len out } cur salt_buf msg =
          Result.ok (ControlFlow.cont ({ start := u1, «end» := Slice.len out }, cur1, salt_buf1, msg2)) := by
        unfold speed_kernels.sha256_fast.hash_c2_leaves_batch_loop.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, bind_lift,
            show UScalar.cast .U32 (Usize.wrapping_add start_u u) = idx_u32 from rfl,
            hsalt_ok', prod_bind_ok, c2_leaf_bytes_k_eq, bind_ok, bind_lift, h162,
            hi1, prod_bind_ok, bind_lift, bind_lift, bind_lift,
            show Usize.wrapping_mul u 160#usize = lo_off from rfl,
            show Usize.wrapping_mul (Usize.wrapping_add u 1#usize) 160#usize = hi_off from rfl,
            hsl_get, bind_ok, hc1, bind_ok, bind_lift,
            show b1 paySlice = msg1 from rfl, hi2, prod_bind_ok, bind_lift, hc2, bind_ok, bind_lift,
            show b2 (Array.to_slice saltB) = msg2 from rfl, hsha, bind_ok, hupd, bind_ok]
      conv_lhs => unfold speed_kernels.sha256_fast.hash_c2_leaves_batch_loop; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hrest
  obtain ⟨sb1, hsb_init, hsb1⟩ := init_salt_buf salt_seed
  obtain ⟨m1, em1, rm1⟩ := set_byte (Array.repeat 194#usize 0#u8) 0#usize 16#u8 (by decide)
  obtain ⟨m2, em2, rm2⟩ := set_byte m1 1#usize tag (by decide)
  have hm2_pref : m2.val.take 2 = [16#u8, tag] := by
    rw [rm2, rm1, Array.repeat_val, show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl]
    exact list_take2_replicate_set2 (by decide) 16#u8 tag 0#u8
  obtain ⟨out', hout', hout'_len, hout'_inv⟩ := hloop out.val.length 0#usize (by simp) out rfl
    (fun _ hj => by change _ < 0 at hj; omega) sb1 hsb1 m2 hm2_pref
  refine ⟨out', ?_, hout'_len, hout'_inv⟩
  unfold speed_kernels.sha256_fast.hash_c2_leaves_batch
  obtain ⟨s0, b0, hi0, hc0, hr0⟩ := range_copy (Array.repeat 36#usize 0#u8) 0#usize 32#usize salt_seed
    (by decide) (by decide) (by decide)
  have hsb_eq : b0 (Array.to_slice salt_seed) = sb1 := by
    have h1 : Result.ok (b0 (Array.to_slice salt_seed)) = Result.ok sb1 := by
      rw [← hsb_init]; dsimp only; rw [hi0, prod_bind_ok, bind_lift, hc0, bind_ok]
    exact Aeneas.Std.Result.ok_injective h1
  dsimp only
  rw [hi0, prod_bind_ok, bind_lift, hc0, bind_ok, em1, bind_ok, em2, bind_ok, hsb_eq]
  exact hout'

/-- Refinement of `speed_kernels.sha256_fast.hash_folded_active_g_batch` (tag `114 = 0x72`). -/
theorem hash_folded_active_g_batch_refines (O : Bytes → Block) (hF : FastOracle O)
    (salt_seed : Block) (start_u : Usize) (leaf_bufs : Slice U8) (out : Slice Block)
    (hstart : start_u.val + out.val.length ≤ 2 ^ 21)
    (hbufs : leaf_bufs.val.length = 160 * out.val.length) :
    ∃ out' : Slice Block,
      speed_kernels.sha256_fast.hash_folded_active_g_batch salt_seed start_u leaf_bufs out = Result.ok out' ∧
      ∃ hlen' : out'.val.length = out.val.length,
        ∀ (u : ℕ) (hu : u < out.val.length),
          out'.val[u]'(by omega) =
            leafDigest O 114#u8 salt_seed (start_u.val + u) (bytes (leaf_bufs.val.slice (160 * u) (160 * (u + 1)))) :=
  hash_c2_leaves_batch_refines O hF 114#u8 salt_seed start_u leaf_bufs out hstart hbufs

/-- Refinement of `speed_kernels.sha256_fast.hash_folded_inactive_g_batch` (160 zero bytes, tag `114`). -/
theorem hash_folded_inactive_g_batch_refines (O : Bytes → Block) (hF : FastOracle O)
    (salt_seed : Block) (start_u : Usize) (out : Slice Block)
    (hstart : start_u.val + out.val.length ≤ 2 ^ 21) :
    ∃ out' : Slice Block,
      speed_kernels.sha256_fast.hash_folded_inactive_g_batch salt_seed start_u out = Result.ok out' ∧
      ∃ hlen' : out'.val.length = out.val.length,
        ∀ (u : ℕ) (hu : u < out.val.length),
          out'.val[u]'(by omega) = leafDigest O 114#u8 salt_seed (start_u.val + u) (List.replicate 160 0) := by
  have hloop : ∀ (k : ℕ) (u : Usize) (_ : u.val + k = out.val.length)
      (cur : Slice Block) (hcur_len : cur.val.length = out.val.length)
      (hcur_inv : ∀ (j : ℕ) (hj : j < u.val),
        cur.val[j]'(by omega) = leafDigest O 114#u8 salt_seed (start_u.val + j) (List.replicate 160 0))
      (salt_buf : Array U8 36#usize) (hsb : salt_buf.val.take 32 = salt_seed.val)
      (msg : Array U8 194#usize) (hmsg : msg.val.take 162 = [16#u8, 114#u8] ++ List.replicate 160 0#u8),
      ∃ out' : Slice Block,
        speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop
          { start := u, «end» := Slice.len out } start_u cur salt_buf msg = Result.ok out' ∧
        ∃ hlen' : out'.val.length = out.val.length,
          ∀ (j : ℕ) (hj : j < out.val.length),
            out'.val[j]'(by omega) = leafDigest O 114#u8 salt_seed (start_u.val + j) (List.replicate 160 0) := by
    intro k; induction k with
    | zero =>
      intro u hu cur hcur_len hcur_inv salt_buf _ msg _
      have hueq : u = Slice.len out := UScalar.val_eq_imp _ _ (by change u.val = out.val.length; omega)
      subst hueq
      refine ⟨cur, ?_, hcur_len, hcur_inv⟩
      have hbody : speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop.body start_u
          { start := Slice.len out, «end» := Slice.len out } cur salt_buf msg =
          Result.ok (ControlFlow.done cur) := by
        unfold speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop.body
        rw [usize_step_next_eq_w, prod_bind_ok]
      conv_lhs => unfold speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop; rw [loop]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro u hu cur hcur_len hcur_inv salt_buf hsb msg hmsg
      have hult : u.val < out.val.length := by omega
      let u1 : Usize := UScalar.ofNatCore (u.val + 1) (usize_lt_pow_w (u.val + 1) (by omega))
      have hu1_val : u1.val = u.val + 1 := rfl
      have hnext := usize_step_next_lt_w u (Slice.len out) hult (by change out.val.length ≤ 2 ^ 25; omega)
      let idx_us := Usize.wrapping_add start_u u
      have hidx_us : idx_us.val = start_u.val + u.val := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      let idx_u32 := UScalar.cast .U32 idx_us
      have hidx_u32 : idx_u32.val = start_u.val + u.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change idx_us.val < 2 ^ 32; omega), hidx_us]
      obtain ⟨salt_buf1, hsalt_ok, hsb1⟩ := salt_into_refines O hF salt_buf salt_seed idx_u32 hsb
      let saltB := saltBlock O salt_seed (start_u.val + u.val)
      have hsalt_ok' : speed_kernels.sha256_fast.salt_into salt_buf idx_u32 = Result.ok (saltB, salt_buf1) := by
        rw [hsalt_ok, hidx_u32]
      obtain ⟨s, b, hi, hc, hr⟩ := copy_from_slice_range_from msg 162#usize saltB (by decide)
      let msg1 := b (Array.to_slice saltB)
      have hmsg1_val : msg1.val = ([16#u8, 114#u8] ++ List.replicate 160 0#u8) ++ saltB.val := by
        change (b (Array.to_slice saltB)).val = _; rw [hr]; change msg.val.take 162 ++ saltB.val = _; rw [hmsg]
      have hmsg1_pref : msg1.val.take 162 = [16#u8, 114#u8] ++ List.replicate 160 0#u8 := by
        rw [hmsg1_val, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hsha : speed_kernels.sha256_fast.sha256 (Array.to_slice msg1) =
          Result.ok (leafDigest O 114#u8 salt_seed (start_u.val + u.val) (List.replicate 160 0)) := by
        rw [hF, Array.val_to_slice, hmsg1_val, bytes_append, bytes_append, ← octets_value]
        have hrep : bytes (List.replicate 160 0#u8) = List.replicate 160 0 := by
          simp [ProverRefine2.bytes, ProverRefine2.byte]
        rw [hrep]; rfl
      obtain ⟨cur1, hupd, hcur1_val⟩ := slice_update_block_w cur u
        (leafDigest O 114#u8 salt_seed (start_u.val + u.val) (List.replicate 160 0)) (by omega)
      have hcur1_len : cur1.val.length = out.val.length := by rw [hcur1_val, List.length_set, hcur_len]
      have hcur1_inv : ∀ (j : ℕ) (hj : j < u1.val),
          cur1.val[j]'(by omega) = leafDigest O 114#u8 salt_seed (start_u.val + j) (List.replicate 160 0) := by
        intro j hj
        by_cases hltj : j < u.val
        · simp only [hcur1_val, List.getElem_set_ne (by omega : u.val ≠ j)]; exact hcur_inv j hltj
        · have hjeq : j = u.val := by omega
          subst hjeq; simp only [hcur1_val, List.getElem_set_self]
      obtain ⟨out', hrest, hout'_len, hout'_inv⟩ :=
        ih u1 (by omega) cur1 hcur1_len hcur1_inv salt_buf1 hsb1 msg1 hmsg1_pref
      refine ⟨out', ?_, hout'_len, hout'_inv⟩
      have h162 : Usize.wrapping_add 2#usize 160#usize = 162#usize :=
        usize_wrapping_add_small 2#usize 160#usize 162#usize (by decide) (by decide)
      have hbody : speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop.body start_u
          { start := u, «end» := Slice.len out } cur salt_buf msg =
          Result.ok (ControlFlow.cont ({ start := u1, «end» := Slice.len out }, cur1, salt_buf1, msg1)) := by
        unfold speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, bind_lift,
            show UScalar.cast .U32 (Usize.wrapping_add start_u u) = idx_u32 from rfl,
            hsalt_ok', prod_bind_ok, folded_g_leaf_bytes_k_eq, bind_ok, bind_lift, h162,
            hi, prod_bind_ok, bind_lift, hc, bind_ok, bind_lift,
            show b (Array.to_slice saltB) = msg1 from rfl, hsha, bind_ok, hupd, bind_ok]
      conv_lhs => unfold speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hrest
  obtain ⟨sb1, hsb_init, hsb1⟩ := init_salt_buf salt_seed
  obtain ⟨m1, em1, rm1⟩ := set_byte (Array.repeat 194#usize 0#u8) 0#usize 16#u8 (by decide)
  obtain ⟨m2, em2, rm2⟩ := set_byte m1 1#usize 114#u8 (by decide)
  have hm2_pref : m2.val.take 162 = [16#u8, 114#u8] ++ List.replicate 160 0#u8 := by
    rw [rm2, rm1, Array.repeat_val, show (194#usize).val = 192 + 2 from rfl,
        show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
        List.replicate_succ, List.replicate_succ, List.set_cons_zero, List.set_cons_succ, List.set_cons_zero]
    simp [List.take_succ_cons]
  obtain ⟨out', hout', hout'_len, hout'_inv⟩ := hloop out.val.length 0#usize (by simp) out rfl
    (fun _ hj => by change _ < 0 at hj; omega) sb1 hsb1 m2 hm2_pref
  refine ⟨out', ?_, hout'_len, hout'_inv⟩
  unfold speed_kernels.sha256_fast.hash_folded_inactive_g_batch
  obtain ⟨s0, b0, hi0, hc0, hr0⟩ := range_copy (Array.repeat 36#usize 0#u8) 0#usize 32#usize salt_seed
    (by decide) (by decide) (by decide)
  have hsb_eq : b0 (Array.to_slice salt_seed) = sb1 := by
    have h1 : Result.ok (b0 (Array.to_slice salt_seed)) = Result.ok sb1 := by
      rw [← hsb_init]; dsimp only; rw [hi0, prod_bind_ok, bind_lift, hc0, bind_ok]
    exact Aeneas.Std.Result.ok_injective h1
  dsimp only
  rw [hi0, prod_bind_ok, bind_lift, hc0, bind_ok, em1, bind_ok, em2, bind_ok, hsb_eq]
  exact hout'

#print axioms reduce_binary_level_inplace_refines_wide
#print axioms from_top_leaves_refines
#print axioms tree_root_refines
#print axioms local_subtree_new_refines
#print axioms salt_at_refines
#print axioms salt_into_refines
#print axioms hash_c1_leaves_batch_refines
#print axioms hash_c2_leaves_batch_refines
#print axioms hash_folded_active_g_batch_refines
#print axioms hash_folded_inactive_g_batch_refines

end
end V2.ProverRefine4
