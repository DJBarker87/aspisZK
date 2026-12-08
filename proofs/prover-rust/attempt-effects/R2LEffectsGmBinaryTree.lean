import R2LEffectsGmProofPrimitives
import R2LEffectsGmSourceD
import PlatformWord

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_core.state_only_private_merkle
open aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem usize_wrapping_add_one_val (i : Usize) (h : i.val + 1 < UScalar.size .Usize) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  change (i.val + 1) % UScalar.size .Usize = i.val + 1
  exact Nat.mod_eq_of_lt h

private theorem usize_wrapping_add_two_val (i : Usize) (h : i.val + 2 < UScalar.size .Usize) :
    (Usize.wrapping_add i 2#usize).val = i.val + 2 := by
  rw [Usize.wrapping_add_val_eq]
  change (i.val + 2) % UScalar.size .Usize = i.val + 2
  exact Nat.mod_eq_of_lt h

/-- Complete Program for `multiproof.binary_parent_level_loop`, preserving every
`binary_parent` oracle read in pair order. -/
def binaryParentLevelLoopProgram {A : Type} (level : Slice (Array U8 32#usize)) :
    Nat → alloc.vec.Vec (Array U8 32#usize) → Usize →
    (alloc.vec.Vec (Array U8 32#usize) → Program Bytes State (Result A)) →
    Program Bytes State (Result A)
  | 0, next, _, cont => cont next
  | n + 1, next, i, cont =>
    resultProgram (Slice.index_usize level i) fun a =>
      resultProgram (Slice.index_usize level (Usize.wrapping_add i 1#usize)) fun a1 =>
        binaryParentProgram a a1 fun a2 =>
          resultProgram (alloc.vec.Vec.push next a2) fun next1 =>
            binaryParentLevelLoopProgram level n next1 (Usize.wrapping_add i 2#usize) cont

theorem binary_parent_level_loop_source_program {A : Type} (oracle : Hash)
    (level : Slice (Array U8 32#usize))
    (hmax : (Slice.len level).val + 1 < UScalar.size .Usize) (n : Nat) :
    ∀ (next : alloc.vec.Vec (Array U8 32#usize)) (i : Usize)
      (cont : alloc.vec.Vec (Array U8 32#usize) → Program Bytes State (Result A)),
      i.val ≤ (Slice.len level).val →
      ((Slice.len level).val - i.val) / 2 = n →
      Aeneas.Std.bind
        (multiproof.binary_parent_level_loop oracleDigest oracle level next i)
        (fun out => (eval oracle (cont out)).2) =
        (eval oracle (binaryParentLevelLoopProgram level n next i cont)).2 := by
  induction n with
  | zero =>
    intro next i cont hi hn
    have h1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_val i (by omega)
    have hnot : ¬(Usize.wrapping_add i 1#usize < Slice.len level) := by
      change ¬(Usize.wrapping_add i 1#usize).val < (Slice.len level).val
      omega
    unfold multiproof.binary_parent_level_loop binaryParentLevelLoopProgram
    rw [loop]
    dsimp only
    rw [show multiproof.binary_parent_level_loop.body oracleDigest oracle level next i =
        ok (ControlFlow.done next) by
      unfold multiproof.binary_parent_level_loop.body
      simp only [lift, bind_tc_eq, bind_ok, if_neg hnot]]
    simp only [bind_tc_eq, bind_ok]
  | succ n ih =>
    intro next i cont hi hn
    have h1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_val i (by omega)
    have h2 : (Usize.wrapping_add i 2#usize).val = i.val + 2 :=
      usize_wrapping_add_two_val i (by omega)
    have hlt : Usize.wrapping_add i 1#usize < Slice.len level := by
      change (Usize.wrapping_add i 1#usize).val < (Slice.len level).val
      omega
    unfold multiproof.binary_parent_level_loop
    rw [loop]
    dsimp only
    rw [show multiproof.binary_parent_level_loop.body oracleDigest oracle level next i =
        (do
          let a ← Slice.index_usize level i
          let a1 ← Slice.index_usize level (Usize.wrapping_add i 1#usize)
          let a2 ← multiproof.binary_parent oracleDigest oracle a a1
          let next1 ← alloc.vec.Vec.push next a2
          ok (ControlFlow.cont (next1, Usize.wrapping_add i 2#usize))) by
      unfold multiproof.binary_parent_level_loop.body
      simp only [lift, bind_tc_eq, bind_ok, if_pos hlt]]
    simp only [binaryParentLevelLoopProgram, result_program_eval, bind_tc_eq, Std.bind_assoc]
    apply effect_bind_congr
    intro a
    apply effect_bind_congr
    intro a1
    rw [← binary_parent_source_program oracle a a1]
    apply effect_bind_congr
    intro a2
    simp only [result_program_eval, Std.bind_assoc]
    apply effect_bind_congr
    intro next1
    simp only [bind_tc_eq, bind_ok]
    exact ih next1 (Usize.wrapping_add i 2#usize) cont (by omega) (by omega)

theorem binary_parent_level_loop_len {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (level : Slice (Array U8 32#usize))
    (hmax : (Slice.len level).val + 1 < UScalar.size .Usize) (n : Nat) :
    ∀ (next : alloc.vec.Vec (Array U8 32#usize)) (i : Usize)
      (out : alloc.vec.Vec (Array U8 32#usize)),
      i.val ≤ (Slice.len level).val →
      ((Slice.len level).val - i.val) / 2 = n →
      multiproof.binary_parent_level_loop dg hash level next i = ok out →
      out.val.length = next.val.length + n := by
  induction n with
  | zero =>
    intro next i out hi hn hok
    have h1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_val i (by omega)
    have hnot : ¬(Usize.wrapping_add i 1#usize < Slice.len level) := by
      change ¬(Usize.wrapping_add i 1#usize).val < (Slice.len level).val
      omega
    unfold multiproof.binary_parent_level_loop at hok
    rw [loop] at hok
    dsimp only at hok
    rw [show multiproof.binary_parent_level_loop.body dg hash level next i =
        ok (ControlFlow.done next) by
      unfold multiproof.binary_parent_level_loop.body
      simp only [lift, bind_tc_eq, bind_ok, if_neg hnot]] at hok
    simp only [bind_tc_eq, bind_ok, ok.injEq] at hok
    subst hok
    omega
  | succ n ih =>
    intro next i out hi hn hok
    have h1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_val i (by omega)
    have h2 : (Usize.wrapping_add i 2#usize).val = i.val + 2 :=
      usize_wrapping_add_two_val i (by omega)
    have hlt : Usize.wrapping_add i 1#usize < Slice.len level := by
      change (Usize.wrapping_add i 1#usize).val < (Slice.len level).val
      omega
    unfold multiproof.binary_parent_level_loop at hok
    rw [loop] at hok
    dsimp only at hok
    rw [show multiproof.binary_parent_level_loop.body dg hash level next i =
        (do
          let a ← Slice.index_usize level i
          let a1 ← Slice.index_usize level (Usize.wrapping_add i 1#usize)
          let a2 ← multiproof.binary_parent dg hash a a1
          let next1 ← alloc.vec.Vec.push next a2
          ok (ControlFlow.cont (next1, Usize.wrapping_add i 2#usize))) by
      unfold multiproof.binary_parent_level_loop.body
      simp only [lift, bind_tc_eq, bind_ok, if_pos hlt]] at hok
    simp only [bind_tc_eq, Std.bind_assoc] at hok
    obtain ⟨a, _, hok⟩ := I1.bind_returns _ _ _ hok
    obtain ⟨a1, _, hok⟩ := I1.bind_returns _ _ _ hok
    obtain ⟨a2, _, hok⟩ := I1.bind_returns _ _ _ hok
    obtain ⟨next1, hpush, hok⟩ := I1.bind_returns _ _ _ hok
    simp only [bind_ok] at hok
    have hlen1 : next1.val.length = next.val.length + 1 := by
      unfold alloc.vec.Vec.push at hpush
      dsimp only at hpush
      split at hpush
      · cases Result.ok_injective hpush
        simp [List.length_append]
      · simp at hpush
    have hout := ih next1 (Usize.wrapping_add i 2#usize) out (by omega) (by omega) hok
    omega

/-- Complete Program for `multiproof.binary_parent_level`. -/
def binaryParentLevelProgram {A : Type} (level : Slice (Array U8 32#usize))
    (cont : alloc.vec.Vec (Array U8 32#usize) → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  resultProgram (Slice.len level / 2#usize) fun i1 =>
    binaryParentLevelLoopProgram level ((Slice.len level).val / 2)
      (alloc.vec.Vec.with_capacity (Array U8 32#usize) i1) 0#usize cont

theorem binary_parent_level_source_program {A : Type} (oracle : Hash)
    (level : Slice (Array U8 32#usize))
    (hmax : (Slice.len level).val + 1 < UScalar.size .Usize)
    (cont : alloc.vec.Vec (Array U8 32#usize) → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (multiproof.binary_parent_level oracleDigest oracle level)
      (fun out => (eval oracle (cont out)).2) =
      (eval oracle (binaryParentLevelProgram level cont)).2 := by
  unfold multiproof.binary_parent_level binaryParentLevelProgram
  simp only [result_program_eval, bind_tc_eq, Std.bind_assoc]
  apply effect_bind_congr
  intro i1
  exact binary_parent_level_loop_source_program oracle level hmax ((Slice.len level).val / 2)
    (alloc.vec.Vec.with_capacity (Array U8 32#usize) i1) 0#usize cont (by simp) (by simp)

theorem binary_parent_level_len {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (level : Slice (Array U8 32#usize))
    (hmax : (Slice.len level).val + 1 < UScalar.size .Usize)
    (out : alloc.vec.Vec (Array U8 32#usize))
    (hok : multiproof.binary_parent_level dg hash level = ok out) :
    out.val.length = (Slice.len level).val / 2 := by
  unfold multiproof.binary_parent_level at hok
  obtain ⟨i1, _, hok⟩ := I1.bind_returns _ _ _ hok
  have h := binary_parent_level_loop_len dg hash level hmax ((Slice.len level).val / 2)
    (alloc.vec.Vec.with_capacity (Array U8 32#usize) i1) 0#usize out (by simp) (by simp) hok
  simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using h

/-- Level-length bound invariant for `BinaryTree.new_loop`. -/
def LevelsBounded (levels : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize))) : Prop :=
  ∀ v ∈ levels.val, v.val.length + 1 < UScalar.size .Usize

private theorem vec_index_mem {α : Type} (v : alloc.vec.Vec α) (i : Usize) (x : α)
    (hok : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    x ∈ v.val := by
  unfold alloc.vec.Vec.index at hok
  dsimp only [core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref] at hok
  unfold core.slice.index.Usize.index Slice.index_usize at hok
  split at hok
  · simp at hok
  · rename_i y hy
    cases Result.ok_injective hok
    exact List.mem_of_getElem? hy

private theorem vec_push_levels_bounded
    (levels levels1 : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize)))
    (next : alloc.vec.Vec (Array U8 32#usize))
    (hlevels : LevelsBounded levels)
    (hnext : next.val.length + 1 < UScalar.size .Usize)
    (hpush : alloc.vec.Vec.push levels next = ok levels1) :
    LevelsBounded levels1 := by
  unfold alloc.vec.Vec.push at hpush
  dsimp only at hpush
  split at hpush
  · cases Result.ok_injective hpush
    intro v hv
    simp [List.concat_eq_append] at hv
    rcases hv with hv | rfl
    · exact hlevels v hv
    · exact hnext
  · simp at hpush

/-- Complete Program for `multiproof.BinaryTree.new_loop`. -/
def binaryTreeNewLoopProgram {A : Type} :
    Nat → core.ops.range.Range Usize →
    alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize)) →
    (alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize)) → Program Bytes State (Result A)) →
    Program Bytes State (Result A)
  | 0, _, levels, cont => cont levels
  | n + 1, iter, levels, cont =>
    resultProgram (core.iter.range.IteratorRange.next core.iter.range.StepUsize iter) fun p =>
      match p.1 with
      | none => cont levels
      | some depth =>
        resultProgram
          (alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec (Array U8 32#usize)))
            levels depth) fun v =>
          binaryParentLevelProgram (alloc.vec.Vec.deref v) fun next =>
            resultProgram (alloc.vec.Vec.push levels next) fun levels1 =>
              binaryTreeNewLoopProgram n p.2 levels1 cont

theorem binary_tree_new_loop_source_program {A : Type} (oracle : Hash) (n : Nat) :
    ∀ (iter : core.ops.range.Range Usize)
      (levels : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize)))
      (cont : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize)) → Program Bytes State (Result A)),
      iter.start.val + n = iter.«end».val →
      LevelsBounded levels →
      Aeneas.Std.bind
        (multiproof.BinaryTree.new_loop oracleDigest iter oracle levels)
        (fun out => (eval oracle (cont out)).2) =
        (eval oracle (binaryTreeNewLoopProgram n iter levels cont)).2 := by
  induction n with
  | zero =>
    intro iter levels cont hn _
    have hnlt : ¬iter.start.val < iter.«end».val := by omega
    have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
        ok (none, iter) := by
      simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
        core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
        core.cmp.impls.PartialOrdUsize.lt, hnlt]
    unfold multiproof.BinaryTree.new_loop binaryTreeNewLoopProgram
    rw [loop]
    dsimp only
    rw [show multiproof.BinaryTree.new_loop.body oracleDigest oracle iter levels =
        ok (ControlFlow.done levels) by
      unfold multiproof.BinaryTree.new_loop.body
      rw [hnext, bind_ok]
      rfl]
    simp only [bind_ok]
  | succ n ih =>
    intro iter levels cont hn hlevels
    have hlt : iter.start.val < iter.«end».val := by omega
    have hmax : iter.start.val < UScalar.max .Usize := by
      have hb := iter.«end».hBounds
      simp only [UScalar.max, Usize.max, Usize.size, Usize.numBits, UScalarTy.numBits] at hb ⊢
      omega
    have hnext : ∃ iter1 : core.ops.range.Range Usize,
        core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
          ok (some iter.start, iter1) ∧
        iter1.«end» = iter.«end» ∧ iter1.start.val = iter.start.val + 1 := by
      simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
        core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
        core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone,
        hlt, hmax]
    obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
    unfold multiproof.BinaryTree.new_loop binaryTreeNewLoopProgram
    rw [loop]
    dsimp only
    rw [show multiproof.BinaryTree.new_loop.body oracleDigest oracle iter levels =
        (do
          let v ← alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec (Array U8 32#usize)))
            levels iter.start
          let next ← multiproof.binary_parent_level oracleDigest oracle (alloc.vec.Vec.deref v)
          let levels1 ← alloc.vec.Vec.push levels next
          ok (ControlFlow.cont (iter1, levels1))) by
      unfold multiproof.BinaryTree.new_loop.body
      rw [hnext_eq, bind_ok]
      rfl]
    simp only [result_program_eval, hnext_eq, bind_tc_eq, bind_ok, Std.bind_assoc]
    apply effect_bind_returned_congr
    intro v hv
    have hv_len : (Slice.len (alloc.vec.Vec.deref v)).val + 1 < UScalar.size .Usize := by
      have hmem := vec_index_mem levels iter.start v hv
      have hb := hlevels v hmem
      simpa [Slice.len, alloc.vec.Vec.deref] using hb
    rw [← binary_parent_level_source_program oracle (alloc.vec.Vec.deref v) hv_len]
    apply effect_bind_returned_congr
    intro next hnext_lv
    have hnext_len : next.val.length + 1 < UScalar.size .Usize := by
      have hlen := binary_parent_level_len oracleDigest oracle (alloc.vec.Vec.deref v) hv_len
        next hnext_lv
      omega
    simp only [result_program_eval, Std.bind_assoc]
    apply effect_bind_returned_congr
    intro levels1 hpush
    exact ih iter1 levels1 cont (by rw [hend1, hstart1]; omega)
      (vec_push_levels_bounded levels levels1 next hlevels hnext_len hpush)

/-- Complete Program for `multiproof.BinaryTree.new`. -/
def binaryTreeNewProgram {A : Type} (leaves : alloc.vec.Vec (Array U8 32#usize))
    (cont : Option multiproof.BinaryTree → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  let i := alloc.vec.Vec.len leaves
  let i1 := Usize.wrapping_shl 1#usize multiproof.LEAF_BITS
  if i != i1 then
    cont none
  else
    let i2 := UScalar.cast .Usize multiproof.LEAF_BITS
    let i3 := Usize.wrapping_add i2 1#usize
    let levels := alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array U8 32#usize)) i3
    resultProgram (alloc.vec.Vec.push levels leaves) fun levels1 =>
      binaryTreeNewLoopProgram i2.val { start := 0#usize, «end» := i2 } levels1 fun levels2 =>
        cont (some { levels := levels2 })

theorem binary_tree_new_source_program {A : Type} (_platform : I1.PlatformWord64)
    (oracle : Hash) (leaves : alloc.vec.Vec (Array U8 32#usize))
    (cont : Option multiproof.BinaryTree → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (multiproof.BinaryTree.new oracleDigest oracle leaves)
      (fun out => (eval oracle (cont out)).2) =
      (eval oracle (binaryTreeNewProgram leaves cont)).2 := by
  unfold multiproof.BinaryTree.new binaryTreeNewProgram
  simp only [lift, bind_tc_eq, bind_ok]
  by_cases hne : (alloc.vec.Vec.len leaves != Usize.wrapping_shl 1#usize multiproof.LEAF_BITS) = true
  · simp only [hne, ite_true, bind_ok]
  · have hne_f : (alloc.vec.Vec.len leaves != Usize.wrapping_shl 1#usize multiproof.LEAF_BITS) = false :=
      Bool.eq_false_iff.mpr hne
    have hlen_eq : alloc.vec.Vec.len leaves = Usize.wrapping_shl 1#usize multiproof.LEAF_BITS := by
      simpa [bne_iff_ne] using hne_f
    simp only [hne_f, Bool.false_eq_true, ite_false, result_program_eval, bind_tc_eq, Std.bind_assoc]
    apply effect_bind_returned_congr
    intro levels1 hpush
    have hleaves_bound : leaves.val.length + 1 < UScalar.size .Usize := by
      have hlen_val : leaves.val.length = (Usize.wrapping_shl 1#usize multiproof.LEAF_BITS).val := by
        simpa [alloc.vec.Vec.len] using congrArg UScalar.val hlen_eq
      have hshl : (Usize.wrapping_shl 1#usize multiproof.LEAF_BITS).val = 262144 := by
        have hb : multiproof.LEAF_BITS.val = 18 := by simp [multiproof.LEAF_BITS]
        rw [PlatformWord.usize_wrapping_shl_val 1#usize multiproof.LEAF_BITS
          (by rw [hb]; decide) (by rw [hb]; decide)]
        rw [hb]; decide
      exact PlatformWord.lt_uscalar_usize_size_of_lt_2_32 (by omega)
    have hlevels0 : LevelsBounded
        (alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array U8 32#usize))
          (Usize.wrapping_add (UScalar.cast .Usize multiproof.LEAF_BITS) 1#usize)) := by
      intro v hv
      simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at hv
    have hlevels1 : LevelsBounded levels1 :=
      vec_push_levels_bounded _ levels1 leaves hlevels0 hleaves_bound hpush
    rw [← binary_tree_new_loop_source_program oracle (UScalar.cast .Usize multiproof.LEAF_BITS).val
      { start := 0#usize, «end» := UScalar.cast .Usize multiproof.LEAF_BITS } levels1
      (fun levels2 => cont (some { levels := levels2 })) (by simp) hlevels1]
    apply effect_bind_congr
    intro levels2
    simp only [bind_tc_eq, bind_ok]

#print axioms binary_parent_level_loop_source_program
#print axioms binary_parent_level_source_program
#print axioms binary_tree_new_loop_source_program
#print axioms binary_tree_new_source_program

end PTOP.R2L.Gm
end
