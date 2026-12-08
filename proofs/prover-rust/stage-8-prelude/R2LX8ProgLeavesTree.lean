import PlatformWord
import R2LX8ProgTranscriptSalts
import R2LEffectsGmFoldedLeaves
import R2LEffectsGmBinaryTree

/-!
# Stage 8 `Program` Exits: Folded Leaves & Binary Tree (Exits #17, #18)

Proves totality and output-length invariants for:
- Exit #17 (`hleaves_ok`): `foldedLeavesProgram` (`leaves.val.length = 262144`)
- Exit #18 (`htree_ok`): `binaryTreeNewProgram` (`some tree`, `levels.len = 19`, `levels[18].len ≥ 1`)
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis Pin3Con
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L PTOP.R2L.Gm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## 1. Exit #17 (`hleaves_ok`): `foldedLeavesProgram` -/

private theorem folded_leaves_inner_loop_total (platform : I1.PlatformWord64)
    (htole : ∀ w, ∃ b : Array U8 32#usize, aspis_core.field.wide_exact.WideExact.to_le_bytes w = ok b)
    (word : Slice aspis_core.field.wide_exact.WideExact) (hword : word.val.length = 262144)
    (u : Usize) (hu : u.val < 65536) :
    ∀ (k : Nat) (values : Array U8 128#usize) (s : Usize),
      s.val + k = 4 →
      ∃ out, prover.folded_leaves_loop0_loop0 word u values s = ok out := by
  intro k
  induction k with
  | zero =>
    intro values s hs
    have h4v : (4#usize).val = 4 := rfl
    unfold prover.folded_leaves_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (s < 4#usize) := by intro h; change s.val < (4#usize).val at h; omega
    have hbody : prover.folded_leaves_loop0_loop0.body word u values s = ok (.done values) := by
      unfold prover.folded_leaves_loop0_loop0.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨values, rfl⟩
  | succ k ih =>
    intro values s hs
    have h4v : (4#usize).val = 4 := rfl
    have h32v : (32#usize).val = 32 := rfl
    have h128v : (128#usize).val = 128 := rfl
    unfold prover.folded_leaves_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hlt : s < 4#usize := by change s.val < (4#usize).val; omega
    have hs1v : (Usize.wrapping_add s 1#usize).val = s.val + 1 :=
      usize_wrapping_add_one_x8 platform s (by omega)
    let lo := Usize.wrapping_mul 32#usize s
    let hi := Usize.wrapping_mul 32#usize (Usize.wrapping_add s 1#usize)
    have hlo : lo.val = 32 * s.val := by
      simpa [lo, h32v] using PlatformWord.usize_wrapping_mul_val 32#usize s (by rw [h32v]; omega)
    have hhi : hi.val = 32 * (s.val + 1) := by
      simpa [hi, h32v, hs1v] using
        PlatformWord.usize_wrapping_mul_val 32#usize (Usize.wrapping_add s 1#usize)
          (by rw [h32v, hs1v]; omega)
    have hord : lo ≤ hi := by show lo.val ≤ hi.val; omega
    have hbd : hi ≤ 128#usize := by show hi.val ≤ (128#usize).val; omega
    obtain ⟨⟨s1, back⟩, him, _, hs1len, _⟩ := wp_ok_of_spec_x8
      (Array.index_mut_SliceIndexRangeUsizeSlice.step values { start := lo, «end» := hi } hord hbd)
    have hi3v : (Usize.wrapping_mul 4#usize u).val = 4 * u.val := by
      simpa [h4v] using PlatformWord.usize_wrapping_mul_val 4#usize u (by rw [h4v]; omega)
    have hi4v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize u) s).val = 4 * u.val + s.val := by
      simpa [hi3v] using
        PlatformWord.usize_wrapping_add_val (Usize.wrapping_mul 4#usize u) s (by rw [hi3v]; omega)
    obtain ⟨we, hwe⟩ := slice_index_ok_x8 word (Usize.wrapping_add (Usize.wrapping_mul 4#usize u) s)
      (by rw [hi4v, hword]; omega)
    obtain ⟨a, ha⟩ := htole we
    have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 (Array.to_slice a) =
        ok (Array.to_slice a) := by
      have hlen_eq : s1.len = (Array.to_slice a).len := by
        apply UScalar.eq_of_val_eq
        have h1 : s1.val.length = hi.val - lo.val := hs1len
        have h2 : (Array.to_slice a).val.length = 32 := by simp [Array.to_slice, a.property, h32v]
        change s1.val.length = (Array.to_slice a).val.length
        omega
      simp only [core.slice.Slice.copy_from_slice, hlen_eq, ↓reduceIte]
    have hbody : prover.folded_leaves_loop0_loop0.body word u values s =
        ok (.cont (back (Array.to_slice a), Usize.wrapping_add s 1#usize)) := by
      unfold prover.folded_leaves_loop0_loop0.body
      dsimp only [lo, hi] at him
      simp only [hlt, ↓reduceIte, him, lift, bind_ok]
      show (do
        let we ← Slice.index_usize word ((Usize.wrapping_mul 4#usize u).wrapping_add s)
        let a ← aspis_core.field.wide_exact.WideExact.to_le_bytes we
        let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 (Array.to_slice a)
        ok (ControlFlow.cont (back s3, s.wrapping_add 1#usize))) = _
      simp only [hwe, ha, hcopy, bind_tc_eq, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih (back (Array.to_slice a)) (Usize.wrapping_add s 1#usize) (by omega)

private theorem folded_leaves_loop_program_total (platform : I1.PlatformWord64)
    (htole : ∀ w, ∃ b : Array U8 32#usize, aspis_core.field.wide_exact.WideExact.to_le_bytes w = ok b)
    (H : Hash) (word : Slice aspis_core.field.wide_exact.WideExact) (hword : word.val.length = 262144)
    (salts : host_commitment.PrivateSalts) (hsalts : salts.val.length = 262144) :
    ∀ (n : Nat) (leaves : alloc.vec.Vec (Array U8 32#usize)) (u : Usize),
      u.val + n = 262144 → leaves.val.length = u.val →
      ∃ out,
        (eval H (foldedLeavesLoopProgram word salts n leaves u (fun l => .done (ok l)))).2 = ok out ∧
        out.val.length = 262144 := by
  intro n
  induction n with
  | zero =>
    intro leaves u hu hlen
    simp only [foldedLeavesLoopProgram, eval]
    exact ⟨leaves, rfl, by omega⟩
  | succ m ih =>
    intro leaves u hu hlen
    have h0v : (0#usize).val = 0 := rfl
    have h16 : (Usize.wrapping_shl 1#usize 16#u32).val = 65536 := by
      rw [PlatformWord.usize_wrapping_shl_val 1#usize 16#u32 (by decide) (by decide)]; decide
    obtain ⟨vals1, hvals1⟩ : ∃ vals1,
        (if u < Usize.wrapping_shl 1#usize 16#u32
          then prover.folded_leaves_loop0_loop0 word u (Array.repeat 128#usize 0#u8) 0#usize
          else ok (Array.repeat 128#usize 0#u8)) = ok vals1 := by
      by_cases h16lt : u < Usize.wrapping_shl 1#usize 16#u32
      · simp only [h16lt, ↓reduceIte]
        have hu65 : u.val < 65536 := by change u.val < (Usize.wrapping_shl 1#usize 16#u32).val at h16lt; omega
        exact folded_leaves_inner_loop_total platform htole word hword u hu65 4
          (Array.repeat 128#usize 0#u8) 0#usize (by omega)
      · simp only [h16lt, ↓reduceIte]; exact ⟨_, rfl⟩
    obtain ⟨salt, hsalt⟩ : ∃ salt, host_commitment.PrivateSalts.get salts u = ok salt := by
      unfold host_commitment.PrivateSalts.get
      exact vec_index_slice_ok_x8 salts u (by omega)
    unfold foldedLeavesLoopProgram privateLeafHashProgram
    rw [eval_resultProgram_ok_x8 H hvals1]
    rw [eval_resultProgram_ok_x8 H hsalt]
    simp only [eval]
    obtain ⟨leaves1, hpush, hlen1⟩ := vec_push_ok_x8 platform leaves _ (by omega)
    rw [eval_resultProgram_ok_x8 H hpush]
    have hu1v : (Usize.wrapping_add u 1#usize).val = u.val + 1 :=
      usize_wrapping_add_one_x8 platform u (by omega)
    exact ih leaves1 (Usize.wrapping_add u 1#usize) (by omega) (by omega)

/-- Exit #17 (`hleaves_ok`): `foldedLeavesProgram word salts` returns `ok leaves`
with `leaves.val.length = 262144`. -/
theorem folded_leaves_program_total (platform : I1.PlatformWord64)
    (htole : ∀ w, ∃ b : Array U8 32#usize, aspis_core.field.wide_exact.WideExact.to_le_bytes w = ok b)
    (H : Hash) (word : Slice aspis_core.field.wide_exact.WideExact) (hword : word.val.length = 262144)
    (salts : host_commitment.PrivateSalts) (hsalts : salts.val.length = 262144) :
    ∃ leaves,
      (eval H (foldedLeavesProgram word salts (fun l => .done (ok l)))).2 = ok leaves ∧
      leaves.val.length = 262144 := by
  have h0v : (0#usize).val = 0 := rfl
  have hshl : (Usize.wrapping_shl 1#usize 18#u32).val = 262144 := by
    rw [PlatformWord.usize_wrapping_shl_val 1#usize 18#u32 (by decide) (by decide)]; decide
  unfold foldedLeavesProgram
  dsimp only
  have hwc : (alloc.vec.Vec.with_capacity (Array U8 32#usize) (Usize.wrapping_shl 1#usize 18#u32)).val = [] := rfl
  exact folded_leaves_loop_program_total platform htole H word hword salts hsalts
    (Usize.wrapping_shl 1#usize 18#u32).val
    (alloc.vec.Vec.with_capacity (Array U8 32#usize) (Usize.wrapping_shl 1#usize 18#u32))
    0#usize (by rw [h0v, hshl]) (by rw [hwc, h0v]; rfl)

/-! ## 2. Exit #18 (`htree_ok`): `binaryTreeNewProgram` -/

private theorem binary_parent_level_loop_program_total (platform : I1.PlatformWord64)
    (H : Hash) (level : Slice (Array U8 32#usize)) (hlev : level.val.length ≤ 262144) :
    ∀ (n : Nat) (next : alloc.vec.Vec (Array U8 32#usize)) (i : Usize),
      i.val + 2 * n ≤ level.val.length →
      next.val.length + n ≤ 262144 →
      ∀ (cont : alloc.vec.Vec (Array U8 32#usize) → Program Bytes State (Result (Option multiproof.BinaryTree))),
      ∃ out, out.val.length = next.val.length + n ∧
        (eval H (binaryParentLevelLoopProgram level n next i cont)).2 = (eval H (cont out)).2 := by
  intro n
  induction n with
  | zero =>
    intro next i _ _ cont
    exact ⟨next, by omega, rfl⟩
  | succ m ih =>
    intro next i hi hnext cont
    have h2v : (2#usize).val = 2 := rfl
    have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_x8 platform i (by omega)
    have hi2v : (Usize.wrapping_add i 2#usize).val = i.val + 2 := by
      simpa [h2v] using PlatformWord.usize_wrapping_add_val i 2#usize (by rw [h2v]; omega)
    obtain ⟨a, ha⟩ := slice_index_ok_x8 level i (by omega)
    obtain ⟨a1, ha1⟩ := slice_index_ok_x8 level (Usize.wrapping_add i 1#usize) (by rw [hi1v]; omega)
    obtain ⟨next1, hpush, hlen1⟩ := vec_push_ok_x8 platform next
      (sourceState (H (digestAddress (binaryParentParts a a1)))) (by omega)
    unfold binaryParentLevelLoopProgram binaryParentProgram
    rw [eval_resultProgram_ok_x8 H ha, eval_resultProgram_ok_x8 H ha1]
    simp only [eval]
    rw [eval_resultProgram_ok_x8 H hpush]
    obtain ⟨out, hout_len, hout_eq⟩ := ih next1 (Usize.wrapping_add i 2#usize)
      (by omega) (by omega) cont
    exact ⟨out, by omega, hout_eq⟩

private theorem binary_tree_new_loop_program_total (platform : I1.PlatformWord64)
    (H : Hash) :
    ∀ (n : Nat) (s : Usize)
      (levels : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize))),
      s.val + n = 18 →
      levels.val.length = s.val + 1 →
      (∀ (d : Nat) (hd : d < levels.val.length), (levels.val[d]'hd).val.length = 2 ^ (18 - d)) →
      ∃ tree : multiproof.BinaryTree,
        (eval H (binaryTreeNewLoopProgram n { start := s, «end» := 18#usize } levels
          (fun lv => .done (ok (some { levels := lv }))))).2 = ok (some tree) ∧
        tree.levels.val.length = 19 ∧
        ∀ h18 : 18 < tree.levels.val.length, (tree.levels.val[18]'h18).val.length ≥ 1 := by
  intro n
  induction n with
  | zero =>
    intro s levels hs hlen hpow
    have h18_lt : 18 < levels.val.length := by omega
    have htop := hpow 18 h18_lt
    simp only [Nat.sub_self, Nat.pow_zero] at htop
    simp only [binaryTreeNewLoopProgram, eval]
    exact ⟨{ levels := levels }, rfl, by dsimp only; omega, fun _ => by dsimp only; omega⟩
  | succ m ih =>
    intro s levels hs hlen hpow
    have h0v : (0#usize).val = 0 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have h18v : (18#usize).val = 18 := rfl
    have hnext := range_next_usize_stage8 platform s 18#usize (by rw [h18v]; omega)
    have hslt : s.val < levels.slice.val.length := by change s.val < levels.val.length; omega
    have hv_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Array U8 32#usize))) levels s =
        ok (levels.slice.val[s.val]'hslt) := by
      simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hslt]
    let v := levels.slice.val[s.val]'hslt
    have hvlen : v.val.length = 2 ^ (18 - s.val) := hpow s.val hslt
    have hv_le : v.val.length ≤ 262144 := by
      rw [hvlen]
      have : 18 - s.val ≤ 18 := by omega
      calc 2 ^ (18 - s.val) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) this
        _ = 262144 := by decide
    have hv_deref_len : (alloc.vec.Vec.deref v).val.length = 2 ^ (18 - s.val) := by
      simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hvlen
    obtain ⟨i1, hdiv, hi1v⟩ := UScalar.div_spec (x := Slice.len (alloc.vec.Vec.deref v)) (y := 2#usize) (by omega)
    unfold binaryTreeNewLoopProgram binaryParentLevelProgram
    rw [eval_resultProgram_ok_x8 H hnext, eval_resultProgram_ok_x8 H hv_idx, eval_resultProgram_ok_x8 H hdiv]
    have hhalf : (Slice.len (alloc.vec.Vec.deref v)).val / 2 = 2 ^ (18 - (s.val + 1)) := by
      change (alloc.vec.Vec.deref v).val.length / 2 = 2 ^ (18 - (s.val + 1))
      rw [hv_deref_len]
      have h1 : 18 - s.val = (18 - (s.val + 1)) + 1 := by omega
      rw [h1, Nat.pow_succ]; omega
    have hhalf_le : 2 ^ (18 - (s.val + 1)) ≤ 262144 := by
      have : 18 - (s.val + 1) ≤ 18 := by omega
      calc 2 ^ (18 - (s.val + 1)) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) this
        _ = 262144 := by decide
    obtain ⟨nextVec, hnext_len, hnext_eq⟩ := binary_parent_level_loop_program_total platform H
      (alloc.vec.Vec.deref v) (by rw [hv_deref_len]; rw [← hvlen]; exact hv_le)
      ((Slice.len (alloc.vec.Vec.deref v)).val / 2)
      (alloc.vec.Vec.with_capacity _ i1) 0#usize
      (by change (0#usize).val + 2 * ((alloc.vec.Vec.deref v).val.length / 2) ≤ (alloc.vec.Vec.deref v).val.length; omega)
      (by
        have hwc0 : (alloc.vec.Vec.with_capacity (Array U8 32#usize) i1).val = [] := rfl
        rw [hwc0, List.length_nil, Nat.zero_add, hhalf]; exact hhalf_le)
      (fun next => resultProgram (alloc.vec.Vec.push levels next) fun levels1 =>
        binaryTreeNewLoopProgram m { start := Usize.wrapping_add s 1#usize, «end» := 18#usize } levels1
          (fun lv => .done (ok (some { levels := lv }))))
    rw [hnext_eq]
    obtain ⟨levels1, hpush, hlen1⟩ := vec_push_ok_x8 platform levels nextVec (by omega)
    have hpush_val : levels1.val = levels.val ++ [nextVec] :=
      vec_push_val_x8 platform levels nextVec (by omega) hpush
    rw [eval_resultProgram_ok_x8 H hpush]
    have hs1v : (Usize.wrapping_add s 1#usize).val = s.val + 1 :=
      usize_wrapping_add_one_x8 platform s (by omega)
    have hnext_len' : nextVec.val.length = 2 ^ (18 - (s.val + 1)) := by
      have hwc0 : (alloc.vec.Vec.with_capacity (Array U8 32#usize) i1).val = [] := rfl
      rw [hwc0, List.length_nil, Nat.zero_add] at hnext_len
      rw [hnext_len, hhalf]
    exact ih (Usize.wrapping_add s 1#usize) levels1 (by omega) (by omega)
      (fun d hd => by
        have hd' : d < (levels.val ++ [nextVec]).length := by rwa [← hpush_val]
        have hget : levels1.val[d]'hd = (levels.val ++ [nextVec])[d]'hd' := by
          simp only [hpush_val]
        rw [hget]
        by_cases hdlt : d < levels.val.length
        · rw [List.getElem_append_left hdlt]
          exact hpow d hdlt
        · have hdeq : d = levels.val.length := by simp at hd'; omega
          have hidx : d - levels.val.length = 0 := by omega
          rw [List.getElem_append_right (by omega)]
          simp only [hidx, List.getElem_cons_zero]
          have : d = s.val + 1 := by omega
          rw [this]; exact hnext_len')

/-- Exit #18 (`htree_ok`): `binaryTreeNewProgram leaves` returns `ok (some tree)` with
`tree.levels.val.length = 19` and `tree.levels.val[18].val.length ≥ 1` whenever
`leaves.val.length = 262144`. -/
theorem binary_tree_new_program_total (platform : I1.PlatformWord64)
    (H : Hash) (leaves : alloc.vec.Vec (Array U8 32#usize)) (hleaves : leaves.val.length = 262144) :
    ∃ tree : multiproof.BinaryTree,
      (eval H (binaryTreeNewProgram leaves (fun t => .done (ok t)))).2 = ok (some tree) ∧
      tree.levels.val.length = 19 ∧
      ∀ h18 : 18 < tree.levels.val.length, (tree.levels.val[18]'h18).val.length ≥ 1 := by
  have h0v : (0#usize).val = 0 := rfl
  have h18_cast : UScalar.cast .Usize multiproof.LEAF_BITS = 18#usize := by
    apply UScalar.eq_of_val_eq
    rw [PlatformWord.cast_u32_to_usize_val]
    unfold multiproof.LEAF_BITS
    decide
  have hshl : (Usize.wrapping_shl 1#usize multiproof.LEAF_BITS).val = 262144 := by
    rw [PlatformWord.usize_wrapping_shl_val 1#usize multiproof.LEAF_BITS
      (by unfold multiproof.LEAF_BITS; decide) (by unfold multiproof.LEAF_BITS; decide)]
    unfold multiproof.LEAF_BITS
    decide
  have heq : alloc.vec.Vec.len leaves = Usize.wrapping_shl 1#usize multiproof.LEAF_BITS := by
    apply UScalar.eq_of_val_eq
    change leaves.val.length = (Usize.wrapping_shl 1#usize multiproof.LEAF_BITS).val
    omega
  have hne : (alloc.vec.Vec.len leaves != Usize.wrapping_shl 1#usize multiproof.LEAF_BITS) = false := by
    simp [heq]
  unfold binaryTreeNewProgram
  simp only [hne, Bool.false_eq_true, ↓reduceIte, h18_cast]
  have h18v : (18#usize).val = 18 := rfl
  obtain ⟨levels1, hpush, hlen1⟩ := vec_push_ok_x8 platform
    (alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array U8 32#usize)) (Usize.wrapping_add 18#usize 1#usize))
    leaves (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  have hpush_val : levels1.val = [leaves] := by
    have h1 := vec_push_val_x8 platform
      (alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array U8 32#usize)) (Usize.wrapping_add 18#usize 1#usize))
      leaves (by
        have hwc0 : (alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array U8 32#usize)) (Usize.wrapping_add 18#usize 1#usize)).val = [] := rfl
        rw [hwc0]; decide) hpush
    have hwc0 : (alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array U8 32#usize)) (Usize.wrapping_add 18#usize 1#usize)).val = [] := rfl
    rw [hwc0, List.nil_append] at h1
    exact h1
  rw [eval_resultProgram_ok_x8 H hpush, h18v]
  exact binary_tree_new_loop_program_total platform H 18 0#usize levels1
    (by omega) (by rw [hpush_val, h0v]; simp)
    (fun d hd => by
      have hd' : d < [leaves].length := by rwa [← hpush_val]
      have hget : levels1.val[d]'hd = ([leaves])[d]'hd' := by simp only [hpush_val]
      rw [hget]
      have hd0 : d = 0 := by simp at hd'; omega
      subst hd0; simpa using hleaves)

#print axioms folded_leaves_program_total
#print axioms binary_tree_new_program_total

end PTOP.R2L.X8
end
