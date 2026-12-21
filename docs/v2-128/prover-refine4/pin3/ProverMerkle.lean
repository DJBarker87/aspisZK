import ProverBase

namespace V2.ProverRefine2
open Aeneas Aeneas.Std AspisV2Prover V2.Sound
open V2.Sound.RO V2.Sound.RO.Exchange
noncomputable section

/-! ## Prover-side Merkle recomputation, fast/scalar equivalence, and LogUp pole behavior

Proves:
1. `private_leaf_hash_refines`: `private_leaf_hash_with_digest` hashes
   `[0x10, tag] ++ payload ++ salt`, matching `P4/Merkle.lean` and `P8/TreeInputs.lean`.
2. `reduce_binary_level_inplace_refines` & `reduce_subtree_root_scalar_level_refines`: both the
   fast SHA-256 kernel (`speed_kernels.sha256_fast.reduce_binary_level_inplace`) and the scalar
   `Digest32` loop (`reduce_subtree_root_loop0_loop0`) compute the exact binary parent hash
   `O ([0x52, 0x02] ++ left ++ right)`.
3. `reduce_subtree_root_fast_eq_scalar`: under `SingleOracle O`, for every 256-leaf subtree
   buffer, `reduce_subtree_root Host () buf true` and `reduce_subtree_root Host () buf false`
   produce the exact same 8-level binary Merkle root `merkleRoot O 8 buf.val`.
4. `from_top_leaves_scalar_step_refines`: `PrunedArityTree.from_top_leaves_loop0_loop0.body`
   computes the identical `[0x52, 0x02] ++ g[0] ++ g[1]` parent hash.
5. `multiproof_recomputed_root_mismatch_skips`: `PrunedArityTree.multiproof_recomputed_loop1.body`
   refuses to push a recomputed subtree whose root differs from `self.levels[0][sid]`.
6. `copy_helper_zero_denom_skips` (A5): characterizes `build_copy_helper_f5w24_loop1.body`
   when a LogUp denominator vanishes (`pd = 0` or `cd = 0`).
-/

private theorem monad_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f

private theorem monad_bind_lift {α β : Type} (x : α) (f : α → Result β) :
    (lift x >>= f) = f x := bind_lift x f

private def zeroBlock : Block := Array.repeat 32#usize 0#u8

private theorem dom_leaf_val :
    byte aspis_core.state_only_private_merkle.DOM_LEAF = 16 := by
  unfold aspis_core.state_only_private_merkle.DOM_LEAF byte; rfl

/-- Headline refinement for `private_leaf_hash_with_digest`: hashes
`[0x10, tag] ++ value ++ salt`, matching `P4/Merkle` and `P8/TreeInputs`. -/
theorem private_leaf_hash_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (tree_tag : U8) (payload : Slice U8) (salt : Block) :
    aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
      inst hash tree_tag payload salt =
      Result.ok (O ([16, byte tree_tag] ++ bytes payload.val ++ octets (value salt))) := by
  unfold aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
  simp only [bind_lift, hO.1, key_three, Array.val_to_slice, octets_value]
  have hpref : bytes (Array.make 2#usize
      [aspis_core.state_only_private_merkle.DOM_LEAF, tree_tag]).val = [16, byte tree_tag] := by
    simp only [Array.make_val, bytes, List.map_cons, List.map_nil, dom_leaf_val]
  rw [hpref]

/-- Binary Merkle parent hash: `O ([0x52, 0x02] ++ octets (value l) ++ octets (value r))`
(`0x52 = 'R'`, arity `2`), matching `P4/Merkle.lean` and `P10/Merkle.lean`. -/
def merkleNode (O : Bytes → Block) (l r : Block) : Block :=
  O ([82, 2] ++ octets (value l) ++ octets (value r))

/-- Pure functional one-level binary Merkle reduction of the first `2 * n` entries of `xs`,
replacing prefix indices `0..n-1` with `merkleNode O xs[2*p] xs[2*p+1]` and leaving the tail. -/
def merkleStepList (O : Bytes → Block) (n : ℕ) (xs : List Block) : List Block :=
  (List.range n).map (fun p =>
    merkleNode O (xs[2 * p]?.getD zeroBlock)
                 (xs[2 * p + 1]?.getD zeroBlock)) ++
  xs.drop n

/-- Pure functional `d`-level binary Merkle reduction starting from active width `len`. -/
def merkleLevels (O : Bytes → Block) : ℕ → ℕ → List Block → List Block
  | 0, _, xs => xs
  | d + 1, len, xs => merkleLevels O d (len / 2) (merkleStepList O (len / 2) xs)

private theorem merkleStepList_length (O : Bytes → Block) (n : ℕ) (xs : List Block)
    (hn : n ≤ xs.length) :
    (merkleStepList O n xs).length = xs.length := by
  simp only [merkleStepList, List.length_append, List.length_map, List.length_range,
    List.length_drop]
  omega

private theorem usize_lt_pow_m (n : ℕ) (h : n ≤ 512) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : (512 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  omega

private theorem usize_step_next_lt (p lim : Usize) (hp : p.val < lim.val) (hlim : lim.val ≤ 256) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := p, «end» := lim } =
      Result.ok (some p, {
        start := UScalar.ofNatCore (p.val + 1) (usize_lt_pow_m (p.val + 1) (by omega)),
        «end» := lim }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt p lim = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, hp]
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone p = Result.ok p := by
    simp [liftFun1, core.clone.impls.CloneUsize.clone]
  rw [hlt, bind_ok]
  simp only [↓reduceIte]
  rw [hcl, bind_ok]
  have hfc : core.iter.range.UScalarStep.forward_checked p 1#usize =
      Result.ok (some (UScalar.ofNatCore (p.val + 1) (usize_lt_pow_m (p.val + 1) (by omega)))) := by
    unfold core.iter.range.UScalarStep.forward_checked
    have hltmax : p.val < UScalar.max .Usize := by
      have h1 : (256 : ℕ) < UScalar.max .Usize := by
        cases System.Platform.numBits_eq <;> simp_all [UScalar.max, UScalarTy.numBits]
      omega
    simp [hltmax]
  rw [hfc, bind_ok]

private theorem usize_step_next_eq (lim : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := lim, «end» := lim } =
      Result.ok (none, { start := lim, «end» := lim }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt lim lim = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]
  rw [hlt, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- Partial in-place level state: prefix `[0, p)` already holds `merkleNode O orig[2*j] orig[2*j+1]`,
while `[p, orig.length)` still holds `orig[j]`. -/
def partialLevel (O : Bytes → Block) (p : ℕ) (orig : List Block) : List Block :=
  (List.range p).map (fun j =>
    merkleNode O (orig[2 * j]?.getD zeroBlock)
                 (orig[2 * j + 1]?.getD zeroBlock)) ++
  orig.drop p

private theorem partialLevel_zero (O : Bytes → Block) (orig : List Block) :
    partialLevel O 0 orig = orig := by
  simp [partialLevel]

private theorem partialLevel_get_ge (O : Bytes → Block) (p idx : ℕ) (orig : List Block)
    (hp : p ≤ idx) :
    (partialLevel O p orig)[idx]? = orig[idx]? := by
  unfold partialLevel
  have hlen : ((List.range p).map (fun j =>
      merkleNode O (orig[2 * j]?.getD zeroBlock)
                   (orig[2 * j + 1]?.getD zeroBlock))).length = p := by
    simp
  rw [List.getElem?_append_right (by omega), hlen, List.getElem?_drop]
  congr 1; omega

private theorem partialLevel_set (O : Bytes → Block) (p : ℕ) (orig : List Block)
    (h2p : 2 * p + 1 < orig.length) :
    (partialLevel O p orig).set p
      (merkleNode O (orig[2 * p]?.getD zeroBlock)
                    (orig[2 * p + 1]?.getD zeroBlock)) =
      partialLevel O (p + 1) orig := by
  unfold partialLevel
  set f : ℕ → Block := fun j =>
    merkleNode O (orig[2 * j]?.getD zeroBlock)
                 (orig[2 * j + 1]?.getD zeroBlock)
  have hlen : ((List.range p).map f).length = p := by simp
  rw [List.set_append, ite_eq_right (fun hc => by omega), hlen, Nat.sub_self]
  have hdrop : orig.drop p = orig[p] :: orig.drop (p + 1) :=
    List.drop_eq_getElem_cons (by omega)
  rw [hdrop, List.set_cons_zero, List.range_succ, List.map_append, List.map_singleton,
    List.append_assoc, List.singleton_append]

private theorem slice_index_block (buf : Slice Block) (i : Usize) (hi : i.val < buf.val.length) :
    Slice.index_usize buf i = Result.ok (buf.val[i.val]?.getD zeroBlock) := by
  unfold Slice.index_usize
  have hlt : i.val < buf.length := hi
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  simp [hlt]

private theorem slice_update_block (buf : Slice Block) (i : Usize) (x : Block)
    (hi : i.val < buf.val.length) :
    ∃ buf' : Slice Block,
      Slice.update buf i x = Result.ok buf' ∧
      buf'.val = buf.val.set i.val x := by
  have hlt : i.val < buf.length := hi
  have hlen : (buf.val.set i.val x).length ≤ Usize.max := by
    rw [List.length_set]; exact buf.property
  refine ⟨Slice.from (buf.val.set i.val x) hlen, ?_, by simp⟩
  unfold Slice.update
  simp [hlt]

private theorem reduce_binary_level_loop_refines (O : Bytes → Block) (hF : FastOracle O)
    (orig : List Block) (next_len : Usize) (h2n : 2 * next_len.val ≤ orig.length)
    (hlim : next_len.val ≤ 256) :
    ∀ (k : ℕ) (p : Usize), p.val + k = next_len.val →
      ∀ (buf : Slice Block), buf.val = partialLevel O p.val orig →
      ∀ (inp : Array U8 66#usize), inp.val.take 2 = [82#u8, 2#u8] →
    ∃ buf' : Slice Block,
      speed_kernels.sha256_fast.reduce_binary_level_inplace_loop
        { start := p, «end» := next_len } buf inp = Result.ok buf' ∧
      buf'.val = merkleStepList O next_len.val orig := by
  intro k
  induction k with
  | zero =>
    intro p hp buf hbuf inp _
    have hpeq : p = next_len := UScalar.val_eq_imp p next_len (by omega)
    subst hpeq
    refine ⟨buf, ?_, by rw [hbuf]; rfl⟩
    have hbody : speed_kernels.sha256_fast.reduce_binary_level_inplace_loop.body
        { start := p, «end» := p } buf inp = Result.ok (ControlFlow.done buf) := by
      unfold speed_kernels.sha256_fast.reduce_binary_level_inplace_loop.body
      rw [usize_step_next_eq p, bind_ok]
      rfl
    unfold speed_kernels.sha256_fast.reduce_binary_level_inplace_loop
    rw [loop]
    dsimp only
    rw [hbody, bind_ok]
  | succ k ih =>
    intro p hp buf hbuf inp hinp
    have hplt : p.val < next_len.val := by omega
    have h2p_lt : 2 * p.val + 1 < orig.length := by omega
    have hbuf_len : buf.val.length = orig.length := by
      rw [hbuf]; exact merkleStepList_length O p.val orig (by omega)
    let p' : Usize := UScalar.ofNatCore (p.val + 1) (usize_lt_pow_m (p.val + 1) (by omega))
    let i0 : Usize := Usize.wrapping_mul 2#usize p
    let i1 : Usize := Usize.wrapping_add i0 1#usize
    have hi0_val : i0.val = 2 * p.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
      exact Nat.mod_eq_of_lt (usize_lt_pow_m (2 * p.val) (by omega))
    have hi1_val : i1.val = 2 * p.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def, hi0_val]
      exact Nat.mod_eq_of_lt (usize_lt_pow_m (2 * p.val + 1) (by omega))
    let leftB := orig[2 * p.val]?.getD zeroBlock
    let rightB := orig[2 * p.val + 1]?.getD zeroBlock
    have hidx0 : Slice.index_usize buf i0 = Result.ok leftB := by
      rw [slice_index_block buf i0 (by omega), hbuf, hi0_val,
        partialLevel_get_ge O p.val (2 * p.val) orig (by omega)]
    have hidx1 : Slice.index_usize buf i1 = Result.ok rightB := by
      rw [slice_index_block buf i1 (by omega), hbuf, hi1_val,
        partialLevel_get_ge O p.val (2 * p.val + 1) orig (by omega)]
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
    have hinp2_pref : inp2.val.take 2 = [82#u8, 2#u8] := by
      rw [hinp2_val]; rfl
    have hinp2_bytes : bytes inp2.val = [82, 2] ++ octets (value leftB) ++ octets (value rightB) := by
      rw [hinp2_val, bytes_append, bytes_append, octets_value, octets_value]; rfl
    obtain ⟨buf1, hupd_ok, hupd_val⟩ := slice_update_block buf p (merkleNode O leftB rightB)
      (by omega)
    have hbuf1 : buf1.val = partialLevel O p'.val orig := by
      rw [hupd_val, hbuf]
      exact partialLevel_set O p.val orig h2p_lt
    obtain ⟨buf', hrest, hbuf'⟩ := ih p' (by change p.val + 1 + k = next_len.val; omega) buf1 hbuf1 inp2 hinp2_pref
    have hbody : speed_kernels.sha256_fast.reduce_binary_level_inplace_loop.body
        { start := p, «end» := next_len } buf inp =
        Result.ok (ControlFlow.cont ({ start := p', «end» := next_len }, buf1, inp2)) := by
      unfold speed_kernels.sha256_fast.reduce_binary_level_inplace_loop.body
      rw [usize_step_next_lt p next_len hplt hlim, bind_ok]
      dsimp only
      dsimp only [i0, i1, inp1, inp2] at hidx0 hidx1 hi_2 hc_2 hinp2_bytes
      simp only [hi_1, bind_ok, bind_lift, hidx0, hc_1, hi_2, hidx1, hc_2, Aeneas.Std.uncurry]
      rw [hF, Array.val_to_slice, hinp2_bytes, bind_ok]
      change Std.bind (Slice.update buf p (merkleNode O leftB rightB)) _ = _
      rw [hupd_ok, bind_ok]
    refine ⟨buf', ?_, hbuf'⟩
    unfold speed_kernels.sha256_fast.reduce_binary_level_inplace_loop
    rw [loop]
    dsimp only
    rw [hbody, bind_ok]
    exact hrest

/-- Headline refinement for `speed_kernels.sha256_fast.reduce_binary_level_inplace`: under
`FastOracle O`, computes `merkleStepList O next_len.val buf.val` in place. -/
theorem reduce_binary_level_inplace_refines (O : Bytes → Block) (hF : FastOracle O)
    (buf : Slice Block) (next_len : Usize)
    (h2n : 2 * next_len.val ≤ buf.val.length) (hlim : next_len.val ≤ 256) :
    ∃ buf' : Slice Block,
      speed_kernels.sha256_fast.reduce_binary_level_inplace buf next_len = Result.ok buf' ∧
      buf'.val = merkleStepList O next_len.val buf.val := by
  obtain ⟨inp1, ei1, ri1⟩ := set_byte (Array.repeat 66#usize 0#u8) 0#usize 82#u8 (by decide)
  obtain ⟨inp2, ei2, ri2⟩ := set_byte inp1 1#usize 2#u8 (by decide)
  have hpref : inp2.val.take 2 = [82#u8, 2#u8] := by
    rw [ri2, ri1, Array.repeat_val]; rfl
  obtain ⟨buf', hloop, hval⟩ := reduce_binary_level_loop_refines O hF buf.val next_len h2n hlim
    next_len.val 0#usize (by simp) buf (partialLevel_zero O buf.val).symm inp2 hpref
  refine ⟨buf', ?_, hval⟩
  unfold speed_kernels.sha256_fast.reduce_binary_level_inplace
  dsimp only
  rw [ei1, bind_ok, ei2, bind_ok]
  exact hloop

private theorem reduce_subtree_scalar_inner_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (orig : List Block) (next_len : Usize) (h2n : 2 * next_len.val ≤ orig.length)
    (hlim : next_len.val ≤ 256) :
    ∀ (k : ℕ) (p : Usize), p.val + k = next_len.val →
      ∀ (buf : Slice Block), buf.val = partialLevel O p.val orig →
    ∃ buf' : Slice Block,
      f5w24_prover.reduce_subtree_root_loop0_loop0 inst
        { start := p, «end» := next_len } hash buf (Array.make 2#usize [82#u8, 2#u8]) =
      Result.ok buf' ∧
      buf'.val = merkleStepList O next_len.val orig := by
  intro k
  induction k with
  | zero =>
    intro p hp buf hbuf
    have hpeq : p = next_len := UScalar.val_eq_imp p next_len (by omega)
    subst hpeq
    refine ⟨buf, ?_, by rw [hbuf]; rfl⟩
    have hbody : f5w24_prover.reduce_subtree_root_loop0_loop0.body inst hash
        (Array.make 2#usize [82#u8, 2#u8]) { start := p, «end» := p } buf =
        Result.ok (ControlFlow.done buf) := by
      unfold f5w24_prover.reduce_subtree_root_loop0_loop0.body
      rw [usize_step_next_eq p, bind_ok]
      rfl
    unfold f5w24_prover.reduce_subtree_root_loop0_loop0
    rw [loop]
    dsimp only
    rw [hbody, bind_ok]
  | succ k ih =>
    intro p hp buf hbuf
    have hplt : p.val < next_len.val := by omega
    have h2p_lt : 2 * p.val + 1 < orig.length := by omega
    have hbuf_len : buf.val.length = orig.length := by
      rw [hbuf]; exact merkleStepList_length O p.val orig (by omega)
    let p' : Usize := UScalar.ofNatCore (p.val + 1) (usize_lt_pow_m (p.val + 1) (by omega))
    have har : f5w24_prover.TREE_ARITY_LOCAL = 2#usize := by
      unfold f5w24_prover.TREE_ARITY_LOCAL; rfl
    let base : Usize := Usize.wrapping_mul p 2#usize
    let hi : Usize := Usize.wrapping_add base 2#usize
    have hbase_val : base.val = 2 * p.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
      have hcomm : p.val * (2#usize).val = 2 * p.val := by change p.val * 2 = 2 * p.val; omega
      rw [hcomm]; exact Nat.mod_eq_of_lt (usize_lt_pow_m (2 * p.val) (by omega))
    have hhi_val : hi.val = 2 * p.val + 2 := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def, hbase_val]
      exact Nat.mod_eq_of_lt (usize_lt_pow_m (2 * p.val + 2) (by omega))
    let leftB := orig[2 * p.val]?.getD zeroBlock
    let rightB := orig[2 * p.val + 1]?.getD zeroBlock
    have hslice_g : ∃ g : Slice Block,
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Block) buf
          { start := base, «end» := hi } = Result.ok g ∧
        g.val = [leftB, rightB] := by
      have hmax : (List.slice base.val hi.val buf.val).length ≤ Usize.max := by
        have hb : buf.val.length ≤ Usize.max := buf.property
        rw [List.slice, List.length_take, List.length_drop]; omega
      refine ⟨Slice.from (List.slice base.val hi.val buf.val) hmax, ?_, ?_⟩
      · unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
          core.slice.index.SliceIndexRangeUsizeSlice.index
        have h1 : base.val ≤ hi.val ∧ hi.val ≤ buf.length := by change _ ∧ hi.val ≤ buf.val.length; omega
        simp [h1]
      · have hsf : (Slice.from (List.slice base.val hi.val buf.val) hmax).val =
            List.slice base.val hi.val buf.val := by simp
        rw [hsf, List.slice, hbase_val, hhi_val, Nat.add_sub_cancel_left]
        have hleft : leftB = orig[2 * p.val] := by
          dsimp only [leftB]; rw [List.getElem?_eq_getElem (by omega)]; rfl
        have hright : rightB = orig[2 * p.val + 1] := by
          dsimp only [rightB]; rw [List.getElem?_eq_getElem (by omega)]; rfl
        have he0 : buf.val[2 * p.val]? = some leftB := by
          rw [hbuf, partialLevel_get_ge O p.val (2 * p.val) orig (by omega),
            List.getElem?_eq_getElem (by omega), hleft]
        have he1 : buf.val[2 * p.val + 1]? = some rightB := by
          rw [hbuf, partialLevel_get_ge O p.val (2 * p.val + 1) orig (by omega),
            List.getElem?_eq_getElem (by omega), hright]
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
        simp only [List.take_succ_cons, List.take_zero]
        have h0 : buf.val[2 * p.val] = leftB := by
          have := he0; rw [List.getElem?_eq_getElem (by omega)] at this; exact Option.some.inj this
        have h1 : buf.val[2 * p.val + 1] = rightB := by
          have := he1; rw [List.getElem?_eq_getElem (by omega)] at this; exact Option.some.inj this
        rw [h0, h1]
    obtain ⟨g, hg_ok, hg_val⟩ := hslice_g
    have hg0 : Slice.index_usize g 0#usize = Result.ok leftB := by
      unfold Slice.index_usize; simp [hg_val]
    have hg1 : Slice.index_usize g 1#usize = Result.ok rightB := by
      unfold Slice.index_usize; simp [hg_val]
    obtain ⟨buf1, hupd_ok, hupd_val⟩ := slice_update_block buf p (merkleNode O leftB rightB)
      (by omega)
    have hbuf1 : buf1.val = partialLevel O p'.val orig := by
      rw [hupd_val, hbuf]; exact partialLevel_set O p.val orig h2p_lt
    obtain ⟨buf', hrest, hbuf'⟩ := ih p' (by change p.val + 1 + k = next_len.val; omega) buf1 hbuf1
    have hbody : f5w24_prover.reduce_subtree_root_loop0_loop0.body inst hash
        (Array.make 2#usize [82#u8, 2#u8]) { start := p, «end» := next_len } buf =
        Result.ok (ControlFlow.cont ({ start := p', «end» := next_len }, buf1)) := by
      unfold f5w24_prover.reduce_subtree_root_loop0_loop0.body
      rw [usize_step_next_lt p next_len hplt hlim, bind_ok]
      change (do
        let base1 ← lift (Usize.wrapping_mul p f5w24_prover.TREE_ARITY_LOCAL)
        let i ← lift (Usize.wrapping_add base1 f5w24_prover.TREE_ARITY_LOCAL)
        let g ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Block) buf
          { start := base1, «end» := i }
        let s ← lift (Array.to_slice (Array.make 2#usize [82#u8, 2#u8]))
        let a ← Slice.index_usize g 0#usize
        let s1 ← lift (Array.to_slice a)
        let a1 ← Slice.index_usize g 1#usize
        let s2 ← lift (Array.to_slice a1)
        let s3 ← lift (Array.make 3#usize [s, s1, s2]).to_slice
        let a2 ← inst.digest hash s3
        let s4 ← Slice.update buf p a2
        Result.ok (ControlFlow.cont (({ start := p', «end» := next_len } : core.ops.range.Range Usize), s4))) = _
      simp only [har, monad_bind_lift]
      dsimp only [base, hi] at hg_ok
      rw [hg_ok, monad_bind_ok, hg0, monad_bind_ok, hg1, monad_bind_ok, hO.1, key_three,
        Array.val_to_slice, Array.val_to_slice, Array.val_to_slice]
      have hbytes : bytes (Array.make 2#usize [82#u8, 2#u8]).val ++ bytes leftB.val ++ bytes rightB.val =
          [82, 2] ++ octets (value leftB) ++ octets (value rightB) := by
        rw [octets_value, octets_value]; rfl
      rw [hbytes, monad_bind_ok]
      change (Slice.update buf p (merkleNode O leftB rightB) >>= _) = _
      rw [hupd_ok, monad_bind_ok]
    refine ⟨buf', ?_, hbuf'⟩
    unfold f5w24_prover.reduce_subtree_root_loop0_loop0
    rw [loop]
    dsimp only
    rw [hbody, bind_ok]
    exact hrest

private theorem div_two_usize (len : Usize) (hlen : len.val ≤ 256) :
    len / 2#usize = Result.ok (UScalar.ofNatCore (len.val / 2) (usize_lt_pow_m (len.val / 2) (by omega))) := by
  change UScalar.div len 2#usize = _
  unfold UScalar.div
  have h2ne : ((2#usize).bv != 0) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h
    have hval := congrArg BitVec.toNat h
    have h2 : (2#usize).bv.toNat = 2 := rfl
    have h0 : (0 : BitVec UScalarTy.Usize.numBits).toNat = 0 := BitVec.toNat_zero
    omega
  simp only [h2ne, ↓reduceIte]
  congr 1

private theorem reduce_fast_levels_refines (O : Bytes → Block) (hF : FastOracle O) :
    ∀ (d : ℕ) (step : Usize), step.val + d = 8 →
      ∀ (buf : Slice Block) (len : Usize),
      len.val = 2 ^ d → 2 ^ d ≤ buf.val.length →
    ∃ buf' : Slice Block,
      speed_kernels.reduce_subtree_root_fast_loop
        { start := step, «end» := f5w24_prover.KEEP_LEVEL } buf 2#usize len = Result.ok buf' ∧
      buf'.val = merkleLevels O d (2 ^ d) buf.val := by
  have hkeep : f5w24_prover.KEEP_LEVEL = 8#usize := by unfold f5w24_prover.KEEP_LEVEL; rfl
  have h8 : (8#usize).val = 8 := rfl
  intro d
  induction d with
  | zero =>
    intro step hstep buf len _ _
    have hseq : step = f5w24_prover.KEEP_LEVEL := UScalar.val_eq_imp step _ (by rw [hkeep, h8]; omega)
    subst hseq
    refine ⟨buf, ?_, rfl⟩
    have hbody : speed_kernels.reduce_subtree_root_fast_loop.body 2#usize
        { start := f5w24_prover.KEEP_LEVEL, «end» := f5w24_prover.KEEP_LEVEL } buf len =
        Result.ok (ControlFlow.done buf) := by
      unfold speed_kernels.reduce_subtree_root_fast_loop.body
      rw [usize_step_next_eq f5w24_prover.KEEP_LEVEL, bind_ok]
      rfl
    unfold speed_kernels.reduce_subtree_root_fast_loop
    rw [loop]
    dsimp only
    rw [hbody, bind_ok]
  | succ d ih =>
    intro step hstep buf len hlen_eq hbuf_len
    have hpow : 2 ^ (d + 1) ≤ 256 := by
      have : d + 1 ≤ 8 := by omega
      calc 2 ^ (d + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) this
        _ = 256 := by decide
    have hlt : step.val < f5w24_prover.KEEP_LEVEL.val := by rw [hkeep, h8]; omega
    let step' : Usize := UScalar.ofNatCore (step.val + 1) (usize_lt_pow_m (step.val + 1) (by omega))
    let next_len : Usize := UScalar.ofNatCore (len.val / 2) (usize_lt_pow_m (len.val / 2) (by omega))
    have hnl : next_len.val = 2 ^ d := by
      change len.val / 2 = 2 ^ d; rw [hlen_eq, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
    have hdiv := div_two_usize len (by omega)
    obtain ⟨buf1, hred, hbuf1⟩ := reduce_binary_level_inplace_refines O hF buf next_len
      (by rw [hnl]; rw [Nat.pow_succ] at hbuf_len; omega) (by rw [hnl]; omega)
    have hbuf1_len : 2 ^ d ≤ buf1.val.length := by
      rw [hbuf1, merkleStepList_length O next_len.val buf.val (by rw [hnl]; rw [Nat.pow_succ] at hbuf_len; omega)]
      rw [Nat.pow_succ] at hbuf_len; omega
    obtain ⟨buf', hrest, hbuf'⟩ := ih step' (by change step.val + 1 + d = 8; omega) buf1 next_len hnl hbuf1_len
    have hbody : speed_kernels.reduce_subtree_root_fast_loop.body 2#usize
        { start := step, «end» := f5w24_prover.KEEP_LEVEL } buf len =
        Result.ok (ControlFlow.cont ({ start := step', «end» := f5w24_prover.KEEP_LEVEL }, buf1, next_len)) := by
      unfold speed_kernels.reduce_subtree_root_fast_loop.body
      rw [usize_step_next_lt step f5w24_prover.KEEP_LEVEL hlt (by rw [hkeep, h8]; omega), bind_ok]
      change (do
        let next_len1 ← len / 2#usize
        let buf2 ← speed_kernels.sha256_fast.reduce_binary_level_inplace buf next_len1
        Result.ok (ControlFlow.cont (({ start := step', «end» := f5w24_prover.KEEP_LEVEL } : core.ops.range.Range Usize), buf2, next_len1))) = _
      rw [hdiv, monad_bind_ok, hred, monad_bind_ok]
    refine ⟨buf', ?_, ?_⟩
    · unfold speed_kernels.reduce_subtree_root_fast_loop
      rw [loop]
      dsimp only
      rw [hbody, bind_ok]
      exact hrest
    · rw [hbuf', hbuf1, hnl]
      have hdiv2 : 2 ^ (d + 1) / 2 = 2 ^ d := by
        rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
      change merkleLevels O d (2 ^ d) (merkleStepList O (2 ^ d) buf.val) =
        merkleLevels O d (2 ^ (d + 1) / 2) (merkleStepList O (2 ^ (d + 1) / 2) buf.val)
      rw [hdiv2]

private theorem reduce_scalar_levels_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) :
    ∀ (d : ℕ) (step : Usize), step.val + d = 8 →
      ∀ (buf : Slice Block) (len : Usize),
      len.val = 2 ^ d → 2 ^ d ≤ buf.val.length →
    ∃ buf' : Slice Block,
      f5w24_prover.reduce_subtree_root_loop0 inst
        { start := step, «end» := f5w24_prover.KEEP_LEVEL } hash buf
        (Array.make 2#usize [82#u8, 2#u8]) len = Result.ok buf' ∧
      buf'.val = merkleLevels O d (2 ^ d) buf.val := by
  have hkeep : f5w24_prover.KEEP_LEVEL = 8#usize := by unfold f5w24_prover.KEEP_LEVEL; rfl
  have h8 : (8#usize).val = 8 := rfl
  have har : f5w24_prover.TREE_ARITY_LOCAL = 2#usize := by unfold f5w24_prover.TREE_ARITY_LOCAL; rfl
  intro d
  induction d with
  | zero =>
    intro step hstep buf len _ _
    have hseq : step = f5w24_prover.KEEP_LEVEL := UScalar.val_eq_imp step _ (by rw [hkeep, h8]; omega)
    subst hseq
    refine ⟨buf, ?_, rfl⟩
    have hbody : f5w24_prover.reduce_subtree_root_loop0.body inst hash
        (Array.make 2#usize [82#u8, 2#u8])
        { start := f5w24_prover.KEEP_LEVEL, «end» := f5w24_prover.KEEP_LEVEL } buf len =
        Result.ok (ControlFlow.done buf) := by
      unfold f5w24_prover.reduce_subtree_root_loop0.body
      rw [usize_step_next_eq f5w24_prover.KEEP_LEVEL, bind_ok]
      rfl
    unfold f5w24_prover.reduce_subtree_root_loop0
    rw [loop]
    dsimp only
    rw [hbody, bind_ok]
  | succ d ih =>
    intro step hstep buf len hlen_eq hbuf_len
    have hpow : 2 ^ (d + 1) ≤ 256 := by
      have : d + 1 ≤ 8 := by omega
      calc 2 ^ (d + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) this
        _ = 256 := by decide
    have hlt : step.val < f5w24_prover.KEEP_LEVEL.val := by rw [hkeep, h8]; omega
    let step' : Usize := UScalar.ofNatCore (step.val + 1) (usize_lt_pow_m (step.val + 1) (by omega))
    let next_len : Usize := UScalar.ofNatCore (len.val / 2) (usize_lt_pow_m (len.val / 2) (by omega))
    have hnl : next_len.val = 2 ^ d := by
      change len.val / 2 = 2 ^ d; rw [hlen_eq, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
    have hdiv := div_two_usize len (by omega)
    obtain ⟨buf1, hred, hbuf1⟩ := reduce_subtree_scalar_inner_refines inst hash O hO buf.val next_len
      (by rw [hnl]; rw [Nat.pow_succ] at hbuf_len; omega) (by rw [hnl]; omega)
      next_len.val 0#usize (by simp) buf (partialLevel_zero O buf.val).symm
    have hbuf1_len : 2 ^ d ≤ buf1.val.length := by
      rw [hbuf1, merkleStepList_length O next_len.val buf.val (by rw [hnl]; rw [Nat.pow_succ] at hbuf_len; omega)]
      rw [Nat.pow_succ] at hbuf_len; omega
    obtain ⟨buf', hrest, hbuf'⟩ := ih step' (by change step.val + 1 + d = 8; omega) buf1 next_len hnl hbuf1_len
    have hbody : f5w24_prover.reduce_subtree_root_loop0.body inst hash
        (Array.make 2#usize [82#u8, 2#u8]) { start := step, «end» := f5w24_prover.KEEP_LEVEL } buf len =
        Result.ok (ControlFlow.cont ({ start := step', «end» := f5w24_prover.KEEP_LEVEL }, buf1, next_len)) := by
      unfold f5w24_prover.reduce_subtree_root_loop0.body
      rw [usize_step_next_lt step f5w24_prover.KEEP_LEVEL hlt (by rw [hkeep, h8]; omega), bind_ok]
      change (do
        let next_len1 ← len / f5w24_prover.TREE_ARITY_LOCAL
        let buf2 ← f5w24_prover.reduce_subtree_root_loop0_loop0 inst
          { start := 0#usize, «end» := next_len1 } hash buf (Array.make 2#usize [82#u8, 2#u8])
        Result.ok (ControlFlow.cont (({ start := step', «end» := f5w24_prover.KEEP_LEVEL } : core.ops.range.Range Usize), buf2, next_len1))) = _
      rw [har, hdiv, monad_bind_ok, hred, monad_bind_ok]
    refine ⟨buf', ?_, ?_⟩
    · unfold f5w24_prover.reduce_subtree_root_loop0
      rw [loop]
      dsimp only
      rw [hbody, bind_ok]
      exact hrest
    · rw [hbuf', hbuf1, hnl]
      have hdiv2 : 2 ^ (d + 1) / 2 = 2 ^ d := by
        rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
      change merkleLevels O d (2 ^ d) (merkleStepList O (2 ^ d) buf.val) =
        merkleLevels O d (2 ^ (d + 1) / 2) (merkleStepList O (2 ^ (d + 1) / 2) buf.val)
      rw [hdiv2]

private theorem subtree_leaves_eq : f5w24_prover.SUBTREE_LEAVES = Result.ok 256#usize := by
  unfold f5w24_prover.SUBTREE_LEAVES f5w24_prover.SUBTREE_BITS
  have hcast : (UScalar.cast .U32 8#usize) = 8#u32 := by
    apply UScalar.val_eq_imp
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide)]
    rfl
  simp only [bind_lift, hcast]
  change UScalar.shiftLeft 1#usize 8#u32 = Result.ok 256#usize
  unfold UScalar.shiftLeft
  have hlt : (8#u32).val < UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  simp only [hlt, ↓reduceIte]
  congr 1; apply UScalar.val_eq_imp
  change ((1#usize).bv <<< 8).toNat = 256
  rw [BitVec.toNat_shiftLeft, show (1#usize).bv.toNat = 1 from rfl]
  have hpow : 256 < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow_m 256 (by omega)
  exact Nat.mod_eq_of_lt (by simpa using hpow)

/-- Headline Merkle recomputation & single-oracle equivalence theorem: under `SingleOracle O`,
for any 256-leaf subtree slice `buf`, `reduce_subtree_root` with `fast_sha = true` (fast
SHA-256 kernel) and `fast_sha = false` (scalar `Digest32`) return the exact same 8-level
binary Merkle root `merkleLevels O 8 256 buf.val[0]`. -/
theorem reduce_subtree_root_fast_eq_scalar (O : Bytes → Block) (hS : SingleOracle O)
    (buf : Slice Block) (hbuf : buf.val.length = 256) :
    let expected := (merkleLevels O 8 256 buf.val)[0]?.getD zeroBlock
    ∃ buf_fast buf_scalar : Slice Block,
      f5w24_prover.reduce_subtree_root f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
        buf true = Result.ok (expected, buf_fast) ∧
      f5w24_prover.reduce_subtree_root f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
        buf false = Result.ok (expected, buf_scalar) ∧
      buf_fast.val = buf_scalar.val := by
  dsimp only
  have har : f5w24_prover.TREE_ARITY_LOCAL = 2#usize := by unfold f5w24_prover.TREE_ARITY_LOCAL; rfl
  have hlen_u : Slice.len buf = 256#usize := UScalar.val_eq_imp _ _ hbuf
  obtain ⟨bf, hbf_ok, hbf_val⟩ := reduce_fast_levels_refines O hS.fast 8 0#usize rfl buf 256#usize
    rfl (by omega)
  obtain ⟨bs, hbs_ok, hbs_val⟩ := reduce_scalar_levels_refines
    f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () O (host_digest_spec hS.host)
    8 0#usize rfl buf 256#usize rfl (by omega)
  have hmlen : ∀ (d : ℕ) (xs : List Block), 2 ^ d ≤ xs.length →
      (merkleLevels O d (2 ^ d) xs).length = xs.length := by
    intro d
    induction d with
    | zero => intro xs _; rfl
    | succ d ih =>
      intro xs hxs
      unfold merkleLevels
      have hdiv : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
      rw [hdiv]
      have hl1 : (merkleStepList O (2 ^ d) xs).length = xs.length :=
        merkleStepList_length O (2 ^ d) xs (by rw [Nat.pow_succ] at hxs; omega)
      rw [ih _ (by rw [hl1]; rw [Nat.pow_succ] at hxs; omega), hl1]
  have hbf_len : bf.val.length = 256 := by rw [hbf_val, hmlen 8 buf.val (by omega), hbuf]
  have hbs_len : bs.val.length = 256 := by rw [hbs_val, hmlen 8 buf.val (by omega), hbuf]
  have h0_val : (0#usize).val = 0 := rfl
  have h256 : (2 : ℕ) ^ 8 = 256 := rfl
  have hidx_f : Slice.index_usize bf 0#usize =
      Result.ok ((merkleLevels O 8 256 buf.val)[0]?.getD zeroBlock) := by
    rw [slice_index_block bf 0#usize (by omega), hbf_val, h0_val, h256]
  have hidx_s : Slice.index_usize bs 0#usize =
      Result.ok ((merkleLevels O 8 256 buf.val)[0]?.getD zeroBlock) := by
    rw [slice_index_block bs 0#usize (by omega), hbs_val, h0_val, h256]
  refine ⟨bf, bs, ?_, ?_, by rw [hbf_val, hbs_val]⟩
  · unfold f5w24_prover.reduce_subtree_root speed_kernels.reduce_subtree_root_fast
    simp only [↓reduceIte, har, hlen_u]
    rw [hbf_ok, bind_ok, hidx_f, bind_ok]
  · unfold f5w24_prover.reduce_subtree_root
    simp only [Bool.false_eq_true, ↓reduceIte, har, bind_lift, subtree_leaves_eq, bind_ok]
    have hc2 : (UScalar.cast .U8 2#usize) = 2#u8 := by
      apply UScalar.val_eq_imp
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide)]
      rfl
    rw [hc2, hbs_ok, bind_ok, hidx_s, bind_ok]

/-- Headline refinement for `PrunedArityTree.from_top_leaves_loop0_loop0.body`: each 2-block
chunk `[l, r]` hashes with prefix `[0x52, 0x02]` to `merkleNode O l r` and appends it to `v`. -/
theorem from_top_leaves_scalar_step_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (iter iter1 : core.slice.iter.ChunksExact Block) (g : Slice Block) (l r : Block)
    (hnext : core.slice.iter.IteratorChunksExact.next iter = Result.ok (some g, iter1))
    (hg : g.val = [l, r])
    (v : alloc.vec.Vec Block) (hv : v.val.length < Usize.max) :
    ∃ v1 : alloc.vec.Vec Block,
      f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0.body
        inst hash (Array.make 2#usize [82#u8, 2#u8]) iter v =
        Result.ok (ControlFlow.cont (iter1, v1)) ∧
      v1.val = v.val ++ [merkleNode O l r] := by
  have hg0 : Slice.index_usize g 0#usize = Result.ok l := by
    unfold Slice.index_usize; simp [hg]
  have hg1 : Slice.index_usize g 1#usize = Result.ok r := by
    unfold Slice.index_usize; simp [hg]
  have hbytes : bytes (Array.make 2#usize [82#u8, 2#u8]).val ++ bytes l.val ++ bytes r.val =
      [82, 2] ++ octets (value l) ++ octets (value r) := by
    rw [octets_value, octets_value]; rfl
  have hpush : ∃ v1 : alloc.vec.Vec Block,
      alloc.vec.Vec.push v (merkleNode O l r) = Result.ok v1 ∧
      v1.val = v.val ++ [merkleNode O l r] := by
    have hlt : v.length < Usize.max := hv
    have hle : (v.val ++ [merkleNode O l r]).length ≤ Usize.max := by
      rw [List.length_append, List.length_singleton]; omega
    refine ⟨alloc.vec.Vec.from (v.val ++ [merkleNode O l r]) hle, ?_, by simp⟩
    unfold alloc.vec.Vec.push
    simp [hlt]
  obtain ⟨v1, hpush_ok, hpush_val⟩ := hpush
  refine ⟨v1, ?_, hpush_val⟩
  unfold f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0.body
  rw [hnext, bind_ok]
  change (do
    let s ← lift (Array.to_slice (Array.make 2#usize [82#u8, 2#u8]))
    let a ← Slice.index_usize g 0#usize
    let s1 ← lift (Array.to_slice a)
    let a1 ← Slice.index_usize g 1#usize
    let s2 ← lift (Array.to_slice a1)
    let s3 ← lift (Array.to_slice (Array.make 3#usize [s, s1, s2]))
    let a2 ← inst.digest hash s3
    let v2 ← alloc.vec.Vec.push v a2
    Result.ok (ControlFlow.cont (iter1, v2))) = _
  simp only [monad_bind_lift, hg0, monad_bind_ok, hg1, hO.1, key_three,
    Array.val_to_slice, hbytes]
  change (alloc.vec.Vec.push v (merkleNode O l r) >>= _) = _
  rw [hpush_ok, monad_bind_ok]

private theorem listN_toList_inj {α : Type} : ∀ {n : ℕ} {a b : Data.ListN.ListN α n},
    a.toList = b.toList → a = b
  | 0, .nil, .nil, _ => rfl
  | _ + 1, .cons _ _, .cons _ _, h => by
    have hxy := List.cons.inj h
    rw [hxy.1, listN_toList_inj hxy.2]

private theorem array_val_inj {α : Type} {n : Usize} {a b : Array α n} (h : a.val = b.val) :
    a = b := by
  cases a
  cases b
  congr 1
  exact listN_toList_inj h

private theorem allM_u8_ne_false {a b : List U8} (hlen : a.length = b.length)
    (hne : a ≠ b) :
    List.allM (fun x : U8 × U8 => do
      let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x.1 x.2
      Result.ok (decide (¬b = true))) (a.zip b) = Result.ok false := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.allM_cons]
      have hxy : (do
          let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x y
          Result.ok (decide (¬b = true))) = Result.ok (decide (x = y)) := by
        unfold liftFun2 core.cmp.impls.PartialEqU8.ne
        by_cases h : x = y <;> simp [h]
      rw [hxy, monad_bind_ok]
      by_cases h : x = y
      · subst h
        have hxs : xs ≠ ys := fun he => hne (by rw [he])
        simp only [decide_true, ↓reduceIte]
        exact ih (by simpa using hlen) hxs
      · simp [h]; rfl

/-- Headline prover-side Merkle recomputation consistency theorem: in
`PrunedArityTree.multiproof_recomputed_loop1.body`, if a recomputed local subtree's root differs
from `self.levels[0][sid]`, the prover refuses to append it and leaves `locals` unchanged. -/
theorem multiproof_recomputed_root_mismatch_skips {H FLeaves : Type}
    (inst : aspis_core.digest.Digest32 H)
    (fnInst : core.ops.function.Fn FLeaves U32
      (core.result.Result (alloc.vec.Vec Block) verifier.Error))
    (self : f5w24_prover.PrunedArityTree) (hash : H) (fast_sha : Bool)
    (build_subtree_leaves : FLeaves) (sub_ids : alloc.vec.Vec U32)
    (iter iter1 : core.ops.range.Range Usize) (idx : Usize) (sid : U32)
    (leaves : alloc.vec.Vec Block) (loc : f5w24_prover.LocalSubtree)
    (lvl0 : alloc.vec.Vec Block) (expectedRoot : Block)
    (locals : alloc.vec.Vec f5w24_prover.LocalSubtree)
    (hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
      Result.ok (some idx, iter1))
    (hsid : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) sub_ids idx =
      Result.ok sid)
    (hcall : fnInst.call build_subtree_leaves sid = Result.ok (core.result.Result.Ok leaves))
    (hloc : f5w24_prover.LocalSubtree.new inst hash sid leaves fast_sha = Result.ok loc)
    (hlvl0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Block))
      self.levels 0#usize = Result.ok lvl0)
    (hexp : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Block) lvl0
      (UScalar.cast .Usize sid) = Result.ok expectedRoot)
    (hmismatch : loc.root ≠ expectedRoot) :
    f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1.body
      inst fnInst self hash fast_sha build_subtree_leaves sub_ids iter locals =
      Result.ok (ControlFlow.cont (iter1, locals)) := by
  unfold f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1.body
  rw [hnext, bind_ok]
  change (do
    let sid1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) sub_ids idx
    let r ← fnInst.call build_subtree_leaves sid1
    match r with
    | core.result.Result.Ok leaves1 => do
      let «local» ← f5w24_prover.LocalSubtree.new inst hash sid1 leaves1 fast_sha
      let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Block))
        self.levels 0#usize
      let i ← lift (UScalar.cast .Usize sid1)
      let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Block) v i
      let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 «local».root a
      if b then do
        let locals1 ← alloc.vec.Vec.push locals «local»
        Result.ok (ControlFlow.cont (iter1, locals1))
      else Result.ok (ControlFlow.cont (iter1, locals))
    | core.result.Result.Err _ => Result.ok (ControlFlow.cont (iter1, locals))) = _
  rw [hsid, monad_bind_ok, hcall, monad_bind_ok]
  change (do
    let «local» ← f5w24_prover.LocalSubtree.new inst hash sid leaves fast_sha
    let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Block))
      self.levels 0#usize
    let i ← lift (UScalar.cast .Usize sid)
    let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Block) v i
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 «local».root a
    if b then do
      let locals1 ← alloc.vec.Vec.push locals «local»
      Result.ok (ControlFlow.cont (iter1, locals1))
    else Result.ok (ControlFlow.cont (iter1, locals))) = _
  rw [hloc, monad_bind_ok, hlvl0, monad_bind_ok]
  simp only [monad_bind_lift]
  rw [hexp, monad_bind_ok]
  have hneq_val : loc.root.val ≠ expectedRoot.val := fun hv =>
    hmismatch (array_val_inj hv)
  have heq_false : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
      loc.root expectedRoot = Result.ok false := by
    unfold core.array.equality.PartialEqArray.eq
    simp only [loc.root.property, expectedRoot.property, ↓reduceIte]
    exact allM_u8_ne_false (by rw [loc.root.property, expectedRoot.property]) hneq_val
  rw [heq_false, monad_bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem quintic_ne_zero_self :
    core.cmp.PartialEq.ne.trait_default
      aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic
      aspis_core.field.quintic.Quintic.ZERO
      aspis_core.field.quintic.Quintic.ZERO = Result.ok false := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic
    aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq
    core.array.equality.PartialEqArray.eq
    aspis_core.field.quintic.Quintic.ZERO
  simp [Array.repeat_val, List.allM, liftFun2, core.cmp.impls.PartialEqU32.ne]

/-- Pattern-value dispatch in V2-PIN-3 `build_copy_helper_f5w24_loop1.body` (replaces the
PIN-2 `closure.call`). -/
def pin3_pat_eval
    (trace_state : Array (alloc.vec.Vec aspis_core.field.M31) 24#usize)
    (powers : Array aspis_core.field.quintic.Quintic 24#usize)
    (row : Usize) (pat : U8) : Result aspis_core.field.quintic.Quintic :=
  match pat with
  | 0#uscalar =>
    aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum
      trace_state powers row 0#usize 24#usize
  | 1#uscalar =>
    aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum
      trace_state powers row 0#usize 10#usize
  | 2#uscalar =>
    aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum
      trace_state powers row 1#usize 10#usize
  | 3#uscalar =>
    aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum
      trace_state powers row 2#usize 10#usize
  | 4#uscalar =>
    aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum
      trace_state powers row 10#usize 10#usize
  | 5#uscalar =>
    aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum
      trace_state powers row 10#usize 4#usize
  | 6#uscalar =>
    aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum
      trace_state powers row 0#usize 6#usize
  | 7#uscalar => do
    let q ← Array.index_usize powers 0#usize
    let v ← Array.index_usize trace_state 0#usize
    let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v row
    aspis_core.field.quintic.Quintic.mul_m31 q m
  | 8#uscalar => do
    let q ← Array.index_usize powers 0#usize
    let v ← Array.index_usize trace_state 1#usize
    let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v row
    aspis_core.field.quintic.Quintic.mul_m31 q m
  | 9#uscalar => do
    let q ← Array.index_usize powers 0#usize
    let v ← Array.index_usize trace_state 2#usize
    let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v row
    aspis_core.field.quintic.Quintic.mul_m31 q m
  | 10#uscalar => do
    let q ← Array.index_usize powers 0#usize
    let v ← Array.index_usize trace_state 6#usize
    let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v row
    aspis_core.field.quintic.Quintic.mul_m31 q m
  | 11#uscalar => do
    let q ← Array.index_usize powers 0#usize
    let v ← Array.index_usize trace_state 10#usize
    let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v row
    aspis_core.field.quintic.Quintic.mul_m31 q m
  | 12#uscalar => do
    let q ← Array.index_usize powers 0#usize
    let v ← Array.index_usize trace_state 12#usize
    let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v row
    aspis_core.field.quintic.Quintic.mul_m31 q m
  | 13#uscalar =>
    aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum
      trace_state powers row 14#usize 4#usize
  | 14#uscalar =>
    aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum
      trace_state powers row 18#usize 6#usize
  | 15#uscalar => do
    let q ← Array.index_usize powers 0#usize
    let v ← Array.index_usize trace_state 9#usize
    let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v row
    aspis_core.field.quintic.Quintic.mul_m31 q m
  | _ => Result.ok aspis_core.field.quintic.Quintic.ZERO

/-- Headline LogUp pole-skip characterization (V2-PIN-3): in
`build_copy_helper_f5w24_loop1.body`, when an active link `idx < 139` (including Faerie Gold
salted links 135..136 and row-1019 sentinel links 137..138) has both producer and consumer
denominators equal to `Quintic.ZERO` (`chi = p_ep = c_ep`), the prover skips both `1/0`
inversions and continues with `helper` unchanged rather than aborting. -/
theorem copy_helper_double_pole_skips
    (trace_state : Array (alloc.vec.Vec aspis_core.field.M31) 24#usize)
    (append_index : U64)
    (variant : aspis_statement.pool_v1.f5w24_copy.Variant24)
    (chi : aspis_core.field.quintic.Quintic)
    (powers : Array aspis_core.field.quintic.Quintic 24#usize)
    (off_head off_tail : aspis_core.field.quintic.Quintic)
    (helper : Array aspis_core.field.quintic.Quintic 1024#usize)
    (idx : Usize)
    (link : aspis_statement.pool_v1.f5w24_copy.CopyLink24)
    (tag q q1 p_base p_ep c_ep : aspis_core.field.quintic.Quintic)
    (hlt : idx < aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT)
    (hlink : Array.index_usize aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24 idx =
      Result.ok link)
    (hact : aspis_statement.pool_v1.f5w24_copy.link_weight_24 link.wk link.wl append_index variant =
      Result.ok true)
    (htag : aspis_core.field.quintic.Quintic.from_m31 link.tag = Result.ok tag)
    (hq : pin3_pat_eval trace_state powers (core.convert.num.FromUsizeU16.from link.p_row) link.p_pat =
      Result.ok q)
    (hq1 : pin3_pat_eval trace_state powers (core.convert.num.FromUsizeU16.from link.c_row) link.c_pat =
      Result.ok q1)
    (hp_base : aspis_core.field.quintic.Quintic.add tag q = Result.ok p_base)
    (hp_ep : aspis_core.field.quintic.Quintic.add p_base
      (if link.tag = aspis_statement.pool_v1.f5w24_copy.RECIPIENT_SALT_HEAD_TAG then off_head
       else if link.tag = aspis_statement.pool_v1.f5w24_copy.RECIPIENT_SALT_TAIL_TAG then off_tail
       else aspis_core.field.quintic.Quintic.ZERO) = Result.ok p_ep)
    (hc_ep : aspis_core.field.quintic.Quintic.add tag q1 = Result.ok c_ep)
    (hpd : aspis_core.field.quintic.Quintic.sub chi p_ep = Result.ok aspis_core.field.quintic.Quintic.ZERO)
    (hcd : aspis_core.field.quintic.Quintic.sub chi c_ep = Result.ok aspis_core.field.quintic.Quintic.ZERO) :
    aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24_loop1.body
      trace_state append_index variant chi powers off_head off_tail helper idx =
      Result.ok (ControlFlow.cont (helper, Usize.wrapping_add idx 1#usize)) := by
  unfold aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24_loop1.body
  rw [ite_eq_left hlt, hlink, bind_ok, hact, bind_ok]
  simp only [↓reduceIte, htag, bind_ok, bind_lift]
  have hp_off :
      (if link.tag = aspis_statement.pool_v1.f5w24_copy.RECIPIENT_SALT_HEAD_TAG
       then Result.ok off_head
       else if link.tag = aspis_statement.pool_v1.f5w24_copy.RECIPIENT_SALT_TAIL_TAG
       then Result.ok off_tail
       else Result.ok aspis_core.field.quintic.Quintic.ZERO) =
      Result.ok (if link.tag = aspis_statement.pool_v1.f5w24_copy.RECIPIENT_SALT_HEAD_TAG then off_head
       else if link.tag = aspis_statement.pool_v1.f5w24_copy.RECIPIENT_SALT_TAIL_TAG then off_tail
       else aspis_core.field.quintic.Quintic.ZERO) := by
    split_ifs <;> rfl
  refine Eq.trans ?_ (show (do
      let helper1 ← do
        let p_pat_val ← pin3_pat_eval trace_state powers (core.convert.num.FromUsizeU16.from link.p_row) link.p_pat
        let c_pat_val ← pin3_pat_eval trace_state powers (core.convert.num.FromUsizeU16.from link.c_row) link.c_pat
        let p_off ←
          if link.tag = aspis_statement.pool_v1.f5w24_copy.RECIPIENT_SALT_HEAD_TAG then Result.ok off_head
          else if link.tag = aspis_statement.pool_v1.f5w24_copy.RECIPIENT_SALT_TAIL_TAG then Result.ok off_tail
          else Result.ok aspis_core.field.quintic.Quintic.ZERO
        let q ← aspis_core.field.quintic.Quintic.add tag p_pat_val
        let p_ep ← aspis_core.field.quintic.Quintic.add q p_off
        let c_ep ← aspis_core.field.quintic.Quintic.add tag c_pat_val
        let pd ← aspis_core.field.quintic.Quintic.sub chi p_ep
        let cd ← aspis_core.field.quintic.Quintic.sub chi c_ep
        let b1 ← core.cmp.PartialEq.ne.trait_default
          aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic pd aspis_core.field.quintic.Quintic.ZERO
        let helper2 ←
          if b1 then do
            let q1 ← Array.index_usize helper (core.convert.num.FromUsizeU16.from link.p_row)
            let o ← aspis_core.field.quintic.Quintic.try_inv pd
            let q2 ← core.option.Option.unwrap o
            let q3 ← aspis_core.field.quintic.Quintic.add q1 q2
            Array.update helper (core.convert.num.FromUsizeU16.from link.p_row) q3
          else Result.ok helper
        let b2 ← core.cmp.PartialEq.ne.trait_default
          aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic cd aspis_core.field.quintic.Quintic.ZERO
        if b2 then do
          let q1 ← Array.index_usize helper2 (core.convert.num.FromUsizeU16.from link.c_row)
          let o ← aspis_core.field.quintic.Quintic.try_inv cd
          let q2 ← core.option.Option.unwrap o
          let q3 ← aspis_core.field.quintic.Quintic.sub q1 q2
          Array.update helper2 (core.convert.num.FromUsizeU16.from link.c_row) q3
        else Result.ok helper2
      let idx1 ← lift (Usize.wrapping_add idx 1#usize)
      Result.ok (ControlFlow.cont (helper1, idx1))) =
      Result.ok (ControlFlow.cont (helper, Usize.wrapping_add idx 1#usize)) by
    rw [hq, bind_ok, hq1, bind_ok, hp_off, bind_ok, hp_base, bind_ok, hp_ep, bind_ok,
        hc_ep, bind_ok, hpd, bind_ok, hcd, bind_ok, quintic_ne_zero_self, bind_ok,
        ite_eq_right Bool.false_ne_true, bind_ok, bind_ok,
        ite_eq_right Bool.false_ne_true, bind_ok, bind_lift])
  clear hp_off
  congr 1; funext helper1; rw [bind_lift]

#print axioms private_leaf_hash_refines
#print axioms reduce_binary_level_inplace_refines
#print axioms reduce_subtree_root_fast_eq_scalar
#print axioms from_top_leaves_scalar_step_refines
#print axioms multiproof_recomputed_root_mismatch_skips
#print axioms copy_helper_double_pole_skips

end
end V2.ProverRefine2
