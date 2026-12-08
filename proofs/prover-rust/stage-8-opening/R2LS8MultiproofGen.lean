import PlatformWord
import R2LS8NodeCount

/-!
# R2LS8MultiproofGen: `multiproof.BinaryTree.multiproof` Wire Byte Equality

Proves that `multiproof.BinaryTree.multiproof tree indices = ok (some out)` with
`out.val.map sourceByte = multiproofBytes openings (indices.val.map UScalar.val)` and
`out.val.length = 32 * binTotalCount (indices.val.map UScalar.val) 18`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Causal
open PTOP.R2L.S57

private theorem vec_push_u32 (v : alloc.vec.Vec U32) (x : U32)
    (h : v.val.length < Usize.max) :
    ∃ v' : alloc.vec.Vec U32, alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  have hsp := alloc.vec.Vec.push_spec v x h
  obtain ⟨v', hv', hv'v⟩ := I2.spec_to_ok29 hsp
  exact ⟨v', hv', by simpa [List.concat_eq_append] using hv'v⟩

private theorem two_mul_lor_one (k : Nat) : (2 * k) ||| 1 = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_lor]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    simp only [Nat.testBit_succ]
    have h1 : (2 * k) / 2 = k := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    have h3 : 1 / 2 = 0 := rfl
    rw [h1, h2, h3, Nat.zero_testBit, Bool.or_false]

private theorem u32_shl1_val (p : U32) (hp : p.val < 2 ^ 18) :
    (U32.wrapping_shl p 1#u32).val = 2 * p.val := by
  change (p.bv <<< ((1#u32).bv.toNat % 32)).toNat = 2 * p.val
  rw [show (1#u32).bv.toNat % 32 = 1 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (p.val * 2 ^ 1) % 2 ^ 32 = 2 * p.val
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem u32_shl1_or0_val (p : U32) (hp : p.val < 2 ^ 18) :
    ((U32.wrapping_shl p 1#u32) ||| 0#u32).val = 2 * p.val := by
  have h := u32_shl1_val p hp
  change ((U32.wrapping_shl p 1#u32).bv ||| 0#32).toNat = 2 * p.val
  rw [BitVec.or_zero]; exact h

private theorem u32_shl1_or1_val (p : U32) (hp : p.val < 2 ^ 18) :
    ((U32.wrapping_shl p 1#u32) ||| 1#u32).val = 2 * p.val + 1 := by
  have h := u32_shl1_val p hp
  change ((U32.wrapping_shl p 1#u32).bv ||| 1#32).toNat = 2 * p.val + 1
  rw [BitVec.toNat_or]
  change (U32.wrapping_shl p 1#u32).val ||| 1 = 2 * p.val + 1
  rw [h]; exact two_mul_lor_one p.val

private theorem lookupSiblingNode_eq_nodeVal
    (nodeVal : Nat → Nat → State)
    (openings : List PVSim.Causal.TreeOpening8)
    (depth x : Nat) (hd : depth < 18)
    (hopen_sib : ∀ op ∈ openings, ∀ d < 18,
      (op.siblings[d]?).getD zero = nodeVal d (PVSim.Causal.siblingIndex8 (op.position / 2 ^ d)))
    (hanc : ∃ op ∈ openings, x = op.position / 2 ^ depth) :
    lookupSiblingNode openings depth (PVSim.Causal.siblingIndex8 x) =
      nodeVal depth (PVSim.Causal.siblingIndex8 x) := by
  unfold lookupSiblingNode
  cases hfind : openings.find? (fun op => PVSim.Causal.siblingIndex8 (op.position / 2 ^ depth) ==
      PVSim.Causal.siblingIndex8 x) with
  | none =>
    obtain ⟨op0, hop0, rfl⟩ := hanc
    have hnone := List.find?_eq_none.mp hfind op0 hop0
    simp at hnone
  | some op =>
    dsimp only
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    rw [hopen_sib op hmem depth hd, hpred]

private theorem bin_node_call_mut (_platform : I1.PlatformWord64)
    (tree : multiproof.BinaryTree) (nodeVal : Nat → Nat → State)
    (htree_len : tree.levels.val.length = 19)
    (htree_lv : ∀ d < 19, (tree.levels.val[d]!).val.length = 2 ^ (18 - d))
    (htree_at : ∀ d < 19, ∀ p < 2 ^ (18 - d),
      (tree.levels.val[d]!).val[p]! = sourceState (nodeVal d p))
    (depth child : U32) (hd : depth.val < 18) (hc : child.val < 2 ^ (18 - depth.val)) :
    multiproof.BinaryTree.multiproof.closure.Insts.CoreOpsFunctionFnMutPairU32U32ArrayU832.call_mut
      tree (depth, child) = ok (sourceState (nodeVal depth.val child.val), tree) := by
  have hd_cast : (UScalar.cast .Usize depth).val = depth.val :=
    PlatformWord.cast_u32_to_usize_val depth
  have hc_cast : (UScalar.cast .Usize child).val = child.val :=
    PlatformWord.cast_u32_to_usize_val child
  have hi1 := vec_index_usize_pub tree.levels (UScalar.cast .Usize depth) (by omega)
  have hi2 := vec_index_usize_pub tree.levels.val[depth.val]! (UScalar.cast .Usize child)
    (by rw [htree_lv depth.val (by omega)]; omega)
  rw [hd_cast] at hi1; rw [hc_cast] at hi2
  change (do let a ← multiproof.BinaryTree.node tree depth child; ok (a, tree)) = _
  unfold multiproof.BinaryTree.node
  simp only [lift, bind_tc_eq, bind_ok, hi1, hi2, htree_at depth.val (by omega) child.val hc]

private theorem generate_inner_step_spec (platform : I1.PlatformWord64)
    (tree : multiproof.BinaryTree) (nodeVal : Nat → Nat → State)
    (htree_len : tree.levels.val.length = 19)
    (htree_lv : ∀ d < 19, (tree.levels.val[d]!).val.length = 2 ^ (18 - d))
    (htree_at : ∀ d < 19, ∀ p < 2 ^ (18 - d),
      (tree.levels.val[d]!).val[p]! = sourceState (nodeVal d p))
    (level : alloc.vec.Vec U32) (depth : U32) (hd : depth.val < 18)
    (i : Usize) (hi : i.val < level.val.length)
    (hxi_lt : level.val[i.val]!.val < 2 ^ (18 - depth.val))
    (out : alloc.vec.Vec U8) (hfit : out.val.length + 32 ≤ Usize.max) :
    let x := level.val[i.val]!.val
    let parent := U32.wrapping_shr level.val[i.val]! 1#u32
    let paired := i.val + 1 < level.val.length ∧ x % 2 = 0 ∧ level.val[i.val + 1]!.val = x + 1
    ∃ (out' : alloc.vec.Vec U8) (i' : Usize),
      multiproof.generate_loop0_loop0_loop0
        multiproof.BinaryTree.multiproof.closure.Insts.CoreOpsFunctionFnMutPairU32U32ArrayU832
        { start := 0#u32, «end» := 2#u32 } .Two tree out level depth i parent = ok (tree, out', i') ∧
      (if paired then
        i'.val = i.val + 2 ∧ out' = out
      else
        i'.val = i.val + 1 ∧
        out'.val.map sourceByte = out.val.map sourceByte ++
          bytes (nodeVal depth.val (PVSim.Causal.siblingIndex8 x)) ∧
        out'.val.length = out.val.length + 32) := by
  intro x parent paired
  have h1v : (1#usize).val = 1 := rfl
  have hlen_le := level.property
  have hpv : parent.val = x / 2 := u32_shr_one_val level.val[i.val]!
  have hp_lt : parent.val < 2 ^ 18 := by
    have : 2 ^ (18 - depth.val) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc0v : ((U32.wrapping_shl parent 1#u32) ||| 0#u32).val = 2 * (x / 2) := by
    rw [u32_shl1_or0_val parent hp_lt, hpv]
  have hc1v : ((U32.wrapping_shl parent 1#u32) ||| 1#u32).val = 2 * (x / 2) + 1 := by
    rw [u32_shl1_or1_val parent hp_lt, hpv]
  have hpow2 : 2 ^ (18 - depth.val) = 2 * 2 ^ (17 - depth.val) := by
    have : 18 - depth.val = (17 - depth.val) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hc0_lt : ((U32.wrapping_shl parent 1#u32) ||| 0#u32).val < 2 ^ (18 - depth.val) := by omega
  have hc1_lt : ((U32.wrapping_shl parent 1#u32) ||| 1#u32).val < 2 ^ (18 - depth.val) := by omega
  have hnext0 : core.iter.range.IteratorRange.next core.iter.range.StepU32
      { start := 0#u32, «end» := 2#u32 } = ok (some 0#u32, { start := 1#u32, «end» := 2#u32 }) := by
    have h := step_u32_next platform 0#u32 2#u32 (by decide)
    exact h
  have hnext1 : core.iter.range.IteratorRange.next core.iter.range.StepU32
      { start := 1#u32, «end» := 2#u32 } = ok (some 1#u32, { start := 2#u32, «end» := 2#u32 }) := by
    have h := step_u32_next platform 1#u32 2#u32 (by decide)
    exact h
  have hdone2 : core.iter.range.IteratorRange.next core.iter.range.StepU32
      { start := 2#u32, «end» := 2#u32 } = ok (none, { start := 2#u32, «end» := 2#u32 }) :=
    step_u32_done 2#u32 2#u32 (by decide)
  have hi_lt : i < alloc.vec.Vec.len level := by change i.val < level.val.length; omega
  have hidx_i := vec_index_usize_pub level i hi
  have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
    rw [Usize.wrapping_add_val_eq, h1v]
    exact Nat.mod_eq_of_lt (lt_uscalar_usize_size_of_le_max (by omega))
  have hmap_ss : ∀ st : State, (Array.to_slice (sourceState st)).val.map sourceByte = bytes st :=
    fun st => by simpa [Array.to_slice] using sourceState_bytes st
  have hlen_ss : ∀ st : State, (Array.to_slice (sourceState st)).val.length = 32 :=
    fun st => by have := (sourceState st).property; simpa [Array.to_slice, show (32#usize).val = 32 from rfl] using this
  by_cases heven : x % 2 = 0
  · -- x is even: slot 0 matches level[i] = x, advancing i to i+1
    have hc0_eq : level.val[i.val]! = ((U32.wrapping_shl parent 1#u32) ||| 0#u32) := by
      apply UScalar.eq_of_val_eq; rw [hc0v]; change x = 2 * (x / 2); omega
    have hb0 : multiproof.generate_loop0_loop0_loop0.body
        multiproof.BinaryTree.multiproof.closure.Insts.CoreOpsFunctionFnMutPairU32U32ArrayU832
        .Two level depth parent { start := 0#u32, «end» := 2#u32 } tree out i =
        ok (.cont ({ start := 1#u32, «end» := 2#u32 }, tree, out, Usize.wrapping_add i 1#usize)) := by
      unfold multiproof.generate_loop0_loop0_loop0.body multiproof.Arity.bits
      rw [bind_pair_ok (hm := hnext0)]
      simp only [bind_ok, lift, hi_lt, ↓reduceIte, hidx_i, hc0_eq]
    unfold multiproof.generate_loop0_loop0_loop0
    rw [loop.eq_def]; dsimp only; rw [hb0, bind_ok]; dsimp only
    set i1 := Usize.wrapping_add i 1#usize
    by_cases hpair : i.val + 1 < level.val.length ∧ level.val[i.val + 1]!.val = x + 1
    · -- Slot 1 also matches level[i+1] = x+1!
      have hi1_lt : i1 < alloc.vec.Vec.len level := by change i1.val < level.val.length; omega
      have hidx_i1 := vec_index_usize_pub level i1 (by omega)
      rw [hi1v] at hidx_i1
      have hc1_eq : level.val[i.val + 1]! = ((U32.wrapping_shl parent 1#u32) ||| 1#u32) := by
        apply UScalar.eq_of_val_eq; rw [hc1v]; omega
      have hi2v : (Usize.wrapping_add i1 1#usize).val = i.val + 2 := by
        rw [Usize.wrapping_add_val_eq, h1v, hi1v]
        exact Nat.mod_eq_of_lt (lt_uscalar_usize_size_of_le_max (by omega))
      have hb1 : multiproof.generate_loop0_loop0_loop0.body
          multiproof.BinaryTree.multiproof.closure.Insts.CoreOpsFunctionFnMutPairU32U32ArrayU832
          .Two level depth parent { start := 1#u32, «end» := 2#u32 } tree out i1 =
          ok (.cont ({ start := 2#u32, «end» := 2#u32 }, tree, out, Usize.wrapping_add i1 1#usize)) := by
        unfold multiproof.generate_loop0_loop0_loop0.body multiproof.Arity.bits
        rw [bind_pair_ok (hm := hnext1)]
        simp only [bind_ok, lift, hi1_lt, ↓reduceIte, hidx_i1, hc1_eq]
      rw [loop.eq_def]; dsimp only; rw [hb1, bind_ok]; dsimp only
      rw [loop.eq_def]; dsimp only [multiproof.generate_loop0_loop0_loop0.body]
      rw [bind_pair_ok (hm := hdone2)]; simp only [bind_ok]
      have hp_true : paired := ⟨hpair.1, heven, hpair.2⟩
      exact ⟨out, Usize.wrapping_add i1 1#usize, rfl, by rw [if_pos hp_true]; exact ⟨hi2v, rfl⟩⟩
    · -- Slot 1 does NOT match: emit node(depth, x+1) = node(depth, siblingIndex8 x)
      have hcall1 := bin_node_call_mut platform tree nodeVal htree_len htree_lv htree_at
        depth ((U32.wrapping_shl parent 1#u32) ||| 1#u32) hd hc1_lt
      have hsib : ((U32.wrapping_shl parent 1#u32) ||| 1#u32).val = PVSim.Causal.siblingIndex8 x := by
        unfold PVSim.Causal.siblingIndex8; rw [hc1v]; simp [heven]; omega
      rw [hsib] at hcall1
      obtain ⟨out1, hout1, hout1v⟩ := vec_extend_from_slice_u8_spec out
        (Array.to_slice (sourceState (nodeVal depth.val (PVSim.Causal.siblingIndex8 x))))
        (by rw [hlen_ss]; omega)
      have hb1 : multiproof.generate_loop0_loop0_loop0.body
          multiproof.BinaryTree.multiproof.closure.Insts.CoreOpsFunctionFnMutPairU32U32ArrayU832
          .Two level depth parent { start := 1#u32, «end» := 2#u32 } tree out i1 =
          ok (.cont ({ start := 2#u32, «end» := 2#u32 }, tree, out1, i1)) := by
        unfold multiproof.generate_loop0_loop0_loop0.body multiproof.Arity.bits
        rw [bind_pair_ok (hm := hnext1)]
        by_cases hi1_lt : i1 < alloc.vec.Vec.len level
        · have hi1_n : i.val + 1 < level.val.length := by change i1.val < level.val.length at hi1_lt; omega
          have hidx_i1 := vec_index_usize_pub level i1 (by omega)
          rw [hi1v] at hidx_i1
          have hne1 : level.val[i.val + 1]! ≠ ((U32.wrapping_shl parent 1#u32) ||| 1#u32) := by
            intro heq; have := congrArg UScalar.val heq; rw [hc1v] at this; exact hpair ⟨hi1_n, by omega⟩
          simp only [bind_ok, lift, hi1_lt, ↓reduceIte, hidx_i1, hne1]
          rw [bind_pair_ok (hm := hcall1)]
          simp only [bind_ok, lift, hout1]
        · simp only [bind_ok, lift, hi1_lt, ↓reduceIte]
          rw [bind_pair_ok (hm := hcall1)]
          simp only [bind_ok, lift, hout1]
      rw [loop.eq_def]; dsimp only; rw [hb1, bind_ok]; dsimp only
      rw [loop.eq_def]; dsimp only [multiproof.generate_loop0_loop0_loop0.body]
      rw [bind_pair_ok (hm := hdone2)]; simp only [bind_ok]
      have hp_false : ¬paired := fun ⟨h1, _, h2⟩ => hpair ⟨h1, h2⟩
      refine ⟨out1, i1, rfl, ?_⟩
      simp only [hp_false, ↓reduceIte]
      refine ⟨hi1v, ?_, by rw [hout1v, List.length_append, hlen_ss]⟩
      rw [hout1v, List.map_append, hmap_ss]
  · -- x is odd: slot 0 emits node(depth, x-1) = node(depth, siblingIndex8 x); slot 1 matches level[i] = x
    have hne0 : level.val[i.val]! ≠ ((U32.wrapping_shl parent 1#u32) ||| 0#u32) := by
      intro heq; have := congrArg UScalar.val heq; rw [hc0v] at this; change x = 2 * (x / 2) at this; omega
    have hcall0 := bin_node_call_mut platform tree nodeVal htree_len htree_lv htree_at
      depth ((U32.wrapping_shl parent 1#u32) ||| 0#u32) hd hc0_lt
    have hsib : ((U32.wrapping_shl parent 1#u32) ||| 0#u32).val = PVSim.Causal.siblingIndex8 x := by
      unfold PVSim.Causal.siblingIndex8; rw [hc0v]; simp [heven]; omega
    rw [hsib] at hcall0
    obtain ⟨out1, hout1, hout1v⟩ := vec_extend_from_slice_u8_spec out
      (Array.to_slice (sourceState (nodeVal depth.val (PVSim.Causal.siblingIndex8 x))))
      (by rw [hlen_ss]; omega)
    have hb0 : multiproof.generate_loop0_loop0_loop0.body
        multiproof.BinaryTree.multiproof.closure.Insts.CoreOpsFunctionFnMutPairU32U32ArrayU832
        .Two level depth parent { start := 0#u32, «end» := 2#u32 } tree out i =
        ok (.cont ({ start := 1#u32, «end» := 2#u32 }, tree, out1, i)) := by
      unfold multiproof.generate_loop0_loop0_loop0.body multiproof.Arity.bits
      rw [bind_pair_ok (hm := hnext0)]
      simp only [bind_ok, lift, hi_lt, ↓reduceIte, hidx_i, hne0]
      rw [bind_pair_ok (hm := hcall0)]
      simp only [bind_ok, lift, hout1]
    unfold multiproof.generate_loop0_loop0_loop0
    rw [loop.eq_def]; dsimp only; rw [hb0, bind_ok]; dsimp only
    have hc1_eq : level.val[i.val]! = ((U32.wrapping_shl parent 1#u32) ||| 1#u32) := by
      apply UScalar.eq_of_val_eq; rw [hc1v]; change x = 2 * (x / 2) + 1; omega
    have hb1 : multiproof.generate_loop0_loop0_loop0.body
        multiproof.BinaryTree.multiproof.closure.Insts.CoreOpsFunctionFnMutPairU32U32ArrayU832
        .Two level depth parent { start := 1#u32, «end» := 2#u32 } tree out1 i =
        ok (.cont ({ start := 2#u32, «end» := 2#u32 }, tree, out1, Usize.wrapping_add i 1#usize)) := by
      unfold multiproof.generate_loop0_loop0_loop0.body multiproof.Arity.bits
      rw [bind_pair_ok (hm := hnext1)]
      simp only [bind_ok, lift, hi_lt, ↓reduceIte, hidx_i, hc1_eq]
    rw [loop.eq_def]; dsimp only; rw [hb1, bind_ok]; dsimp only
    rw [loop.eq_def]; dsimp only [multiproof.generate_loop0_loop0_loop0.body]
    rw [bind_pair_ok (hm := hdone2)]; simp only [bind_ok]
    have hp_false : ¬paired := fun ⟨_, h, _⟩ => heven h
    refine ⟨out1, Usize.wrapping_add i 1#usize, rfl, ?_⟩
    simp only [hp_false, ↓reduceIte]
    refine ⟨hi1v, ?_, by rw [hout1v, List.length_append, hlen_ss]⟩
    rw [hout1v, List.map_append, hmap_ss]

private theorem generate_level_spec (platform : I1.PlatformWord64)
    (tree : multiproof.BinaryTree) (nodeVal : Nat → Nat → State)
    (openings : List PVSim.Causal.TreeOpening8)
    (htree_len : tree.levels.val.length = 19)
    (htree_lv : ∀ d < 19, (tree.levels.val[d]!).val.length = 2 ^ (18 - d))
    (htree_at : ∀ d < 19, ∀ p < 2 ^ (18 - d),
      (tree.levels.val[d]!).val[p]! = sourceState (nodeVal d p))
    (hopen_sib : ∀ op ∈ openings, ∀ d < 18,
      (op.siblings[d]?).getD zero = nodeVal d (PVSim.Causal.siblingIndex8 (op.position / 2 ^ d)))
    (level : alloc.vec.Vec U32) (depth : U32) (hd : depth.val < 18)
    (hlevel_lt : ∀ x ∈ level.val, x.val < 2 ^ (18 - depth.val))
    (hlevel_anc : ∀ x ∈ level.val.map UScalar.val, ∃ op ∈ openings, x = op.position / 2 ^ depth.val) :
    ∀ (rem : Nat) (out : alloc.vec.Vec U8) (next : alloc.vec.Vec U32) (i : Usize),
      i.val + rem = level.val.length →
      out.val.length + 32 * rem ≤ Usize.max →
      next.val.length + rem < Usize.max →
      ∃ (out' : alloc.vec.Vec U8) (next' : alloc.vec.Vec U32),
        multiproof.generate_loop0_loop0
          multiproof.BinaryTree.multiproof.closure.Insts.CoreOpsFunctionFnMutPairU32U32ArrayU832
          .Two tree out level depth next i = ok (tree, out', next') ∧
        out'.val.map sourceByte = out.val.map sourceByte ++
          (multiproofLevelStep openings depth.val ((level.val.drop i.val).map UScalar.val)).1 ∧
        next'.val.map UScalar.val = next.val.map UScalar.val ++
          binStepParents ((level.val.drop i.val).map UScalar.val) ∧
        out'.val.length = out.val.length + 32 * binStepCount ((level.val.drop i.val).map UScalar.val) := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
    intro out next i hir hfit_out hfit_next
    cases rem with
    | zero =>
      have hnotlt : ¬(i < alloc.vec.Vec.len level) := by change ¬(i.val < level.val.length); omega
      unfold multiproof.generate_loop0_loop0
      rw [loop.eq_def]; dsimp only [multiproof.generate_loop0_loop0.body]
      simp only [hnotlt, ↓reduceIte, bind_ok]
      have hdrop_nil : level.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      exact ⟨out, next, rfl, by simp [hdrop_nil, multiproofLevelStep],
        by simp [hdrop_nil, binStepParents], by simp [hdrop_nil, binStepCount]⟩
    | succ rem' =>
      have hi_lt : i < alloc.vec.Vec.len level := by change i.val < level.val.length; omega
      have hidx_i := vec_index_usize_pub level i (by omega)
      set x := level.val[i.val]!.val
      set parent := U32.wrapping_shr level.val[i.val]! 1#u32
      have hpv : parent.val = x / 2 := u32_shr_one_val level.val[i.val]!
      have hxi_lt : x < 2 ^ (18 - depth.val) := by
        change level.val[i.val]!.val < _; rw [getElem!_pos level.val i.val (by omega)]
        exact hlevel_lt _ (List.getElem_mem _)
      have hxi_anc : ∃ op ∈ openings, x = op.position / 2 ^ depth.val := by
        apply hlevel_anc; rw [List.mem_map]
        refine ⟨level.val[i.val]!, ?_, rfl⟩
        rw [getElem!_pos level.val i.val (by omega)]; exact List.getElem_mem _
      have hlookup := lookupSiblingNode_eq_nodeVal nodeVal openings depth.val x hd hopen_sib hxi_anc
      have hwidth : multiproof.Arity.width .Two = ok 2#usize := by
        unfold multiproof.Arity.width multiproof.Arity.bits
        simp only [bind_ok]; apply congrArg ok; apply UScalar.eq_of_val_eq
        have h1v : (1#usize).val = 1 := rfl
        have h2v : (2#usize).val = 2 := rfl
        have h1u : (1#u32).val = 1 := rfl
        have hshl := PlatformWord.usize_wrapping_shl_val 1#usize 1#u32 (by rw [h1u]; omega) (by rw [h1v, h1u]; omega)
        simp [hshl, h1v, h1u, h2v]
      have hcast2 : UScalar.cast .U32 2#usize = 2#u32 := by
        apply UScalar.eq_of_val_eq
        have h2v : (2#usize).val = 2 := rfl
        rw [PlatformWord.cast_usize_to_u32_val 2#usize (by rw [h2v]; omega), h2v]
        rfl
      obtain ⟨out1, i1, hinner, hinner_spec⟩ := generate_inner_step_spec platform tree nodeVal
        htree_len htree_lv htree_at level depth hd i (by omega) hxi_lt out (by omega)
      obtain ⟨next1, hnext1, hnext1v⟩ := vec_push_u32 next parent (by omega)
      have hbody : multiproof.generate_loop0_loop0.body
          multiproof.BinaryTree.multiproof.closure.Insts.CoreOpsFunctionFnMutPairU32U32ArrayU832
          .Two level depth tree out next i = ok (.cont (tree, out1, next1, i1)) := by
        unfold multiproof.generate_loop0_loop0.body multiproof.Arity.bits
        dsimp only [parent] at hinner hnext1
        simp only [hi_lt, ↓reduceIte, hidx_i, bind_ok, lift, hwidth, hcast2]
        rw [hinner, bind_ok]
        simp only [hnext1, bind_ok]
        rfl
      unfold multiproof.generate_loop0_loop0
      rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]; dsimp only
      have hdrop_cons : (level.val.drop i.val).map UScalar.val =
          x :: (level.val.drop (i.val + 1)).map UScalar.val := by
        rw [List.drop_eq_getElem_cons (by omega), List.map_cons, ← getElem!_pos level.val i.val (by omega)]
      cases rem' with
      | zero =>
        -- Last element: [x]
        have hnotpaired : ¬(i.val + 1 < level.val.length ∧ x % 2 = 0 ∧ level.val[i.val + 1]!.val = x + 1) := by
          intro ⟨h1, _⟩; omega
        rw [if_neg hnotpaired] at hinner_spec
        obtain ⟨hi1v, hout1_map, hout1_len⟩ := hinner_spec
        have hnotlt1 : ¬(i1 < alloc.vec.Vec.len level) := by change ¬(i1.val < level.val.length); omega
        rw [loop.eq_def]; dsimp only [multiproof.generate_loop0_loop0.body]
        simp only [hnotlt1, ↓reduceIte, bind_ok]
        have hdrop1 : level.val.drop (i.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
        refine ⟨out1, next1, rfl, ?_, ?_, ?_⟩
        · rw [hdrop_cons, hdrop1, List.map_nil, hout1_map]
          unfold multiproofLevelStep; dsimp only; rw [hlookup]
        · rw [hdrop_cons, hdrop1, List.map_nil, hnext1v, List.map_append]
          simp [binStepParents, hpv]
        · rw [hdrop_cons, hdrop1, List.map_nil]
          simp [binStepCount, hout1_len]
      | succ rem'' =>
        set y := level.val[i.val + 1]!.val
        have hdrop_cons2 : (level.val.drop i.val).map UScalar.val =
            x :: y :: (level.val.drop (i.val + 2)).map UScalar.val := by
          rw [hdrop_cons, List.drop_eq_getElem_cons (by omega), List.map_cons,
              ← getElem!_pos level.val (i.val + 1) (by omega)]
        by_cases hpair : x % 2 = 0 ∧ y = x + 1
        · have hpaired : i.val + 1 < level.val.length ∧ x % 2 = 0 ∧ level.val[i.val + 1]!.val = x + 1 :=
            ⟨by omega, hpair.1, hpair.2⟩
          rw [if_pos hpaired] at hinner_spec
          obtain ⟨hi1v, hout1_eq⟩ := hinner_spec
          rw [hout1_eq]
          obtain ⟨out', next', hrec, hrec_map, hrec_next, hrec_len⟩ :=
            ih rem'' (by omega) out next1 i1 (by omega) (by omega) (by rw [hnext1v]; simp; omega)
          refine ⟨out', next', hrec, ?_, ?_, ?_⟩
          · rw [hdrop_cons2, hrec_map, hi1v]
            conv_rhs => unfold multiproofLevelStep
            simp only [hpair, and_self, ↓reduceIte]
          · rw [hdrop_cons2, hrec_next, hnext1v, List.map_append, hi1v, List.append_assoc]
            conv_rhs => unfold binStepParents
            simp only [hpair, and_self, ↓reduceIte, List.map_cons, List.map_nil, hpv, List.singleton_append]
          · rw [hdrop_cons2, hrec_len, hi1v]
            conv_rhs => unfold binStepCount
            simp only [hpair, and_self, ↓reduceIte]
        · have hnotpaired : ¬(i.val + 1 < level.val.length ∧ x % 2 = 0 ∧ level.val[i.val + 1]!.val = x + 1) :=
            fun ⟨_, h1, h2⟩ => hpair ⟨h1, h2⟩
          rw [if_neg hnotpaired] at hinner_spec
          obtain ⟨hi1v, hout1_map, hout1_len⟩ := hinner_spec
          obtain ⟨out', next', hrec, hrec_map, hrec_next, hrec_len⟩ :=
            ih (rem'' + 1) (by omega) out1 next1 i1 (by omega) (by omega) (by rw [hnext1v]; simp; omega)
          have hdrop1 : (level.val.drop (i.val + 1)).map UScalar.val =
              y :: (level.val.drop (i.val + 2)).map UScalar.val := by
            rw [List.drop_eq_getElem_cons (by omega), List.map_cons,
                ← getElem!_pos level.val (i.val + 1) (by omega)]
          refine ⟨out', next', hrec, ?_, ?_, ?_⟩
          · rw [hdrop_cons2, hrec_map, hout1_map, hi1v, hdrop1, List.append_assoc]
            conv_rhs => unfold multiproofLevelStep
            simp only [hpair, ↓reduceIte]; rw [hlookup]
          · rw [hdrop_cons2, hrec_next, hnext1v, List.map_append, hi1v, hdrop1, List.append_assoc]
            conv_rhs => unfold binStepParents
            simp only [hpair, ↓reduceIte, List.map_cons, List.map_nil, hpv, List.singleton_append]
          · rw [hdrop_cons2, hrec_len, hout1_len, hi1v, hdrop1]
            conv_rhs => unfold binStepCount
            simp only [hpair, ↓reduceIte]; omega

private theorem generate_outer_spec (platform : I1.PlatformWord64)
    (tree : multiproof.BinaryTree) (nodeVal : Nat → Nat → State)
    (openings : List PVSim.Causal.TreeOpening8)
    (htree_len : tree.levels.val.length = 19)
    (htree_lv : ∀ d < 19, (tree.levels.val[d]!).val.length = 2 ^ (18 - d))
    (htree_at : ∀ d < 19, ∀ p < 2 ^ (18 - d),
      (tree.levels.val[d]!).val[p]! = sourceState (nodeVal d p))
    (hopen_sib : ∀ op ∈ openings, ∀ d < 18,
      (op.siblings[d]?).getD zero = nodeVal d (PVSim.Causal.siblingIndex8 (op.position / 2 ^ d)))
    (l0 : List Nat) (hpw0 : l0.Pairwise (· < ·)) (hne0 : l0 ≠ []) (hle0 : l0.length ≤ 16)
    (hlt0 : ∀ x ∈ l0, x < 2 ^ 18)
    (hcov0 : ∀ x ∈ l0, ∃ op ∈ openings, op.position = x) :
    ∀ (rem : Nat) (d : U32) (out : alloc.vec.Vec U8) (level : alloc.vec.Vec U32),
      d.val + rem = 18 →
      level.val.map UScalar.val = binLevels l0 d.val →
      out.val.length = 32 * binTotalCount l0 d.val →
      ∃ out' : alloc.vec.Vec U8,
        multiproof.generate_loop0
          multiproof.BinaryTree.multiproof.closure.Insts.CoreOpsFunctionFnMutPairU32U32ArrayU832
          { start := d, «end» := 18#u32 } .Two tree out level = ok out' ∧
        out'.val.map sourceByte =
          ((List.range rem).foldl
            (fun (acc : Bytes × List Nat) j =>
              let (emitted, nextLevel) := multiproofLevelStep openings (d.val + j) acc.2
              (acc.1 ++ emitted, nextLevel))
            (out.val.map sourceByte, binLevels l0 d.val)).1 ∧
        out'.val.length = 32 * binTotalCount l0 18
  | 0, d, out, level, hdr, _, hout_len => by
    have hdone := step_u32_done d 18#u32 (by change ¬(d.val < 18); omega)
    unfold multiproof.generate_loop0
    rw [loop.eq_def]; dsimp only [multiproof.generate_loop0.body]
    rw [bind_pair_ok (hm := hdone)]; simp only [bind_ok]
    exact ⟨out, rfl, by simp, by rw [hout_len, show d.val = 18 by omega]⟩
  | rem + 1, d, out, level, hdr, hlv_eq, hout_len => by
    have hmax : 2 ^ 32 - 1 ≤ Usize.max := usize_max_eq64 platform
    have h0v : (0#usize).val = 0 := rfl
    have hnext := step_u32_next platform d 18#u32 (by change d.val < 18; omega)
    have ⟨_, _, hle_d, hlt_d, hanc_d⟩ := binLevels_props l0 18 hpw0 hne0 hlt0 d.val
    have hlv_len : level.val.length = (binLevels l0 d.val).length := by
      have := congrArg List.length hlv_eq; simpa using this
    have hcnt_le : binTotalCount l0 d.val ≤ 16 * d.val := by
      clear hdr hlv_eq hout_len hnext hle_d hlt_d hanc_d hlv_len
      induction d.val with
      | zero => simp [binTotalCount]
      | succ k ih =>
        unfold binTotalCount at ih ⊢
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        have hstep := binStepCount_telescoping (binLevels l0 k)
        have ⟨_, _, hlek, _, _⟩ := binLevels_props l0 18 hpw0 hne0 hlt0 k
        have hlek1 := binStepParents_len_le (binLevels l0 k)
        omega
    have hlevel_lt : ∀ x ∈ level.val, x.val < 2 ^ (18 - d.val) := by
      intro x hx
      have hxm : x.val ∈ binLevels l0 d.val := by rw [← hlv_eq]; exact List.mem_map_of_mem hx
      have h := hlt_d x.val hxm
      simpa [show d.val ≤ 18 by omega] using h
    have hlevel_anc : ∀ x ∈ level.val.map UScalar.val, ∃ op ∈ openings, x = op.position / 2 ^ d.val := by
      intro x hx
      rw [hlv_eq] at hx
      obtain ⟨y, hy, rfl⟩ := hanc_d x hx
      obtain ⟨op, hop, rfl⟩ := hcov0 y hy
      exact ⟨op, hop, rfl⟩
    obtain ⟨out1, next1, hlv1, hlv1_map, hlv1_next, hlv1_len⟩ :=
      generate_level_spec platform tree nodeVal openings htree_len htree_lv htree_at hopen_sib
        level d (by omega) hlevel_lt hlevel_anc level.val.length out (alloc.vec.Vec.new U32) 0#usize
        (by omega) (by omega) (by simp [alloc.vec.Vec.new]; omega)
    have hbody : multiproof.generate_loop0.body
        multiproof.BinaryTree.multiproof.closure.Insts.CoreOpsFunctionFnMutPairU32U32ArrayU832
        .Two { start := d, «end» := 18#u32 } tree out level =
        ok (.cont ({ start := U32.ofNatCore (d.val + 1) (by change d.val + 1 < 2 ^ 32; omega), «end» := 18#u32 },
          tree, out1, next1)) := by
      unfold multiproof.generate_loop0.body
      rw [bind_pair_ok (hm := hnext)]
      simp [hlv1]
    unfold multiproof.generate_loop0
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    set d1 := U32.ofNatCore (d.val + 1) (by change d.val + 1 < 2 ^ 32; omega)
    have hd1v : d1.val = d.val + 1 := U32.ofNatCore_val_eq _
    have hnext1_eq : next1.val.map UScalar.val = binLevels l0 d1.val := by
      rw [hlv1_next, h0v, List.drop_zero, hlv_eq, hd1v]
      simp [alloc.vec.Vec.new, binLevels]
    have hout1_len : out1.val.length = 32 * binTotalCount l0 d1.val := by
      rw [hlv1_len, hout_len, h0v, List.drop_zero, hlv_eq, hd1v]
      unfold binTotalCount
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      omega
    obtain ⟨out', hout', hout'_map, hout'_len⟩ :=
      generate_outer_spec platform tree nodeVal openings htree_len htree_lv htree_at hopen_sib
        l0 hpw0 hne0 hle0 hlt0 hcov0 rem d1 out1 next1 (by omega) hnext1_eq hout1_len
    refine ⟨out', hout', ?_, hout'_len⟩
    rw [hout'_map, hlv1_map, h0v, List.drop_zero, hlv_eq, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    have hstep_snd := multiproofLevelStep_snd openings d.val (binLevels l0 d.val)
    dsimp only
    rw [Nat.add_zero, hstep_snd, show binStepParents (binLevels l0 d.val) = binLevels l0 d1.val by rw [hd1v]; rfl]
    congr 1
    apply congrArg (fun f => List.foldl f _ _)
    funext acc j
    simp only [hd1v, show d.val + 1 + j = d.val + (j + 1) by omega]

/-- Full wire-byte specification of `multiproof.BinaryTree.multiproof`: succeeds with `some out`,
its bytes match `R2LS8Payload.multiproofBytes openings (indices.val.map UScalar.val)`, and its
length equals `32 * binTotalCount (indices.val.map UScalar.val) 18`. -/
theorem binary_tree_multiproof_spec (platform : I1.PlatformWord64)
    (tree : multiproof.BinaryTree) (nodeVal : Nat → Nat → State)
    (openings : List PVSim.Causal.TreeOpening8)
    (htree_len : tree.levels.val.length = 19)
    (htree_lv : ∀ d < 19, (tree.levels.val[d]!).val.length = 2 ^ (18 - d))
    (htree_at : ∀ d < 19, ∀ p < 2 ^ (18 - d),
      (tree.levels.val[d]!).val[p]! = sourceState (nodeVal d p))
    (hopen_sib : ∀ op ∈ openings, ∀ d < 18,
      (op.siblings[d]?).getD zero = nodeVal d (PVSim.Causal.siblingIndex8 (op.position / 2 ^ d)))
    (indices : Slice U32)
    (hpos : 1 ≤ indices.val.length) (hle : indices.val.length ≤ 16)
    (hpw : (indices.val.map UScalar.val).Pairwise (· < ·))
    (hlt : ∀ x ∈ indices.val, x.val < 2 ^ 18)
    (hcov : ∀ x ∈ indices.val.map UScalar.val, ∃ op ∈ openings, op.position = x) :
    ∃ out : alloc.vec.Vec U8,
      multiproof.BinaryTree.multiproof tree indices = ok (some out) ∧
      out.val.map sourceByte = multiproofBytes openings (indices.val.map UScalar.val) ∧
      out.val.length = 32 * binTotalCount (indices.val.map UScalar.val) 18 := by
  obtain ⟨count, hcnt_ok, hcnt_val⟩ := node_count_spec platform indices hpos hle hpw hlt
  have hto_vec_sp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 indices (fun _ _ => rfl)
  obtain ⟨lv0, hlv0_ok, hlv0_eq⟩ := I2.spec_to_ok29 hto_vec_sp
  have hlv0_val : lv0.val = indices.val := congrArg Slice.val hlv0_eq.symm
  have hlevels : multiproof.Arity.levels .Two = ok 18#u32 := by
    unfold multiproof.Arity.levels multiproof.Arity.bits multiproof.LEAF_BITS
    simp only [bind_ok]; rfl
  have hne0 : indices.val.map UScalar.val ≠ [] := by
    intro h; have h1 := List.map_eq_nil_iff.mp h; rw [h1] at hpos; simp at hpos
  have hlt0 : ∀ x ∈ indices.val.map UScalar.val, x < 2 ^ 18 := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨u, hu, rfl⟩ := hx; exact hlt u hu
  set emptyOut := alloc.vec.Vec.with_capacity U8 (Usize.wrapping_mul 32#usize count)
  have hempty : emptyOut.val = [] := rfl
  obtain ⟨out, hout_ok, hout_map, hout_len⟩ :=
    generate_outer_spec platform tree nodeVal openings htree_len htree_lv htree_at hopen_sib
      (indices.val.map UScalar.val) hpw hne0 (by simp; exact hle) hlt0 hcov
      18 0#u32 emptyOut lv0 (by decide) (by rw [hlv0_val]; rfl) (by simp [hempty, binTotalCount])
  have hcnt_le : count.val ≤ 16 * 18 := by
    rw [hcnt_val]
    have : ∀ k, binTotalCount (indices.val.map UScalar.val) k ≤ 16 * k := by
      intro k; induction k with
      | zero => simp [binTotalCount]
      | succ m ihm =>
        unfold binTotalCount at ihm ⊢
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        have hstep := binStepCount_telescoping (binLevels (indices.val.map UScalar.val) m)
        have ⟨_, _, hlem, _, _⟩ := binLevels_props (indices.val.map UScalar.val) 18 hpw hne0 hlt0 m
        have hlem1 := binStepParents_len_le (binLevels (indices.val.map UScalar.val) m)
        simp at hlem; omega
    exact this 18
  have h32v : (32#usize).val = 32 := rfl
  have hmul_val : (Usize.wrapping_mul 32#usize count).val = 32 * count.val :=
    (usize_mul_val_pub platform 32#usize count (by rw [h32v]; omega)).trans (by rw [h32v])
  have hlen_eq : alloc.vec.Vec.len out = Usize.wrapping_mul 32#usize count := by
    apply UScalar.eq_of_val_eq
    change out.val.length = (Usize.wrapping_mul 32#usize count).val
    rw [hout_len, hmul_val, hcnt_val]
  refine ⟨out, ?_, ?_, hout_len⟩
  · unfold multiproof.BinaryTree.multiproof multiproof.generate
    dsimp only [emptyOut] at hout_ok
    simp only [hcnt_ok, bind_ok, lift, hlv0_ok, hlevels, hout_ok, hlen_eq, ↓reduceIte]
  · rw [hout_map, hempty, List.map_nil]
    unfold multiproofBytes
    simp only [binLevels, show (0#u32).val = 0 from rfl, Nat.zero_add]

#print axioms binary_tree_multiproof_spec

end PTOP.R2L.S8
end
