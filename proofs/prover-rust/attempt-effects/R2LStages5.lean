import R2LStages23
import PlatformWord

noncomputable section
namespace PTOP.R2L.Stages
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_private_merkle
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Exits
set_option autoImplicit false
set_option maxHeartbeats 800000

/-! ## Named arithmetic transport facts for Merkle leaf payloads & salts -/

/-- Named fact (not yet proved by packages 2, 4, 5a, or 5c): for every fibre index `u < 2^18`,
`host_commitment.leaf_bytes words lanes u` sliced to `0..len` equals the model `Encoder` payload
`d.payload u.val`. Used for Stage 5 (C1, tag `0x71`) and Stage 6 (C2, tag `0xf1`). -/
def FibrePayloadMatchesModel (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (d : PModel.Input) : Prop :=
  ∀ (u : Usize), u.val < 2 ^ 18 →
    ∃ p s,
      host_commitment.leaf_bytes words lanes u = ok p ∧
      core.array.Array.index
        (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        p.1 { «end» := p.2 } = ok s ∧
      s.val.map sourceByte = d.payload u.val

/-- Private salt lookup agreement: for every fibre `u < 2^18`, `PrivateSalts.get salts u` returns
`sourceState (d.salt u.val)`. (Discharged from Stage 4 `stage4_salts_loop_queries_eq`.) -/
def PrivateSaltsMatchesModel (salts : host_commitment.PrivateSalts)
    (d : PModel.Input) : Prop :=
  ∀ (u : Usize), u.val < 2 ^ 18 →
    host_commitment.PrivateSalts.get salts u = ok (sourceState (d.salt u.val))

/-! ## Generic helper lemmas for `Slice` and `Usize` -/

private theorem usize_add_val (_platform : I1.PlatformWord64) (i : Usize) (k : Usize)
    (h : i.val + k.val < 2 ^ 32) :
    (Usize.wrapping_add i k).val = i.val + k.val :=
  PlatformWord.usize_wrapping_add_val i k h

private theorem slice_index_usize_eq {α : Type} [Inhabited α] (s : Slice α) (i : Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val]! := by
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec s i (by simpa [Slice.length] using hi))
  rw [hx, hval, getElem!_pos s.val i.val hi]

private theorem vec_index_usize_eq {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val]! := by
  unfold alloc.vec.Vec.index
  dsimp only [core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref]
  unfold core.slice.index.Usize.index
  exact slice_index_usize_eq v.slice i hi

private theorem slice_update_ok {α : Type} (s : Slice α) (u : Usize) (x : α)
    (hu : u.val < s.val.length) :
    ∃ s1 : Slice α, Slice.update s u x = ok s1 ∧
      s1.val = s.val.set u.val x := by
  obtain ⟨s1, h1, hval⟩ := I2.spec_to_ok29 (Slice.update_spec s u x (by simpa [Slice.length] using hu))
  exact ⟨s1, h1, by simp [hval]⟩

/-! ## Generic salted leaf loop (covers C1 `0x71`, C2 `0xf1`, and folded `0x72`) -/

/-- Whole salted-leaf hashing loop for any tag `tag` (`0x71` for C1, `0xf1` for C2):
emits the exact `n` leaf queries in fibre order and writes the exact leaf hashes into `leaves`. -/
theorem salted_leaves_loop_whole_eq {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (x : Public) (tag : U8)
    (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (salts : host_commitment.PrivateSalts) (d : PModel.Input)
    (hpay : FibrePayloadMatchesModel lanes words d)
    (hsalt : PrivateSaltsMatchesModel salts d) :
    ∀ (n : Nat) (leaves : Slice (Array U8 32#usize)) (u : Usize)
      (cont : Slice (Array U8 32#usize) → Program Bytes State (Result A)),
      leaves.val.length = 2 ^ 18 →
      u.val + n ≤ 2 ^ 18 →
      ∃ leaves' : Slice (Array U8 32#usize),
        leaves'.val.length = 2 ^ 18 ∧
        (∀ i, i < 2 ^ 18 →
          leaves'.val[i]! =
            if u.val ≤ i ∧ i < u.val + n then
              sourceState (H (frameAddress x (.leaf (sourceByte tag) (d.payload i) (d.salt i))))
            else leaves.val[i]!) ∧
        (eval H (saltedLeavesLoopProgram tag lanes words salts n leaves u cont)).1 =
          (List.range' u.val n).map (fun i =>
            let addr := frameAddress x (.leaf (sourceByte tag) (d.payload i) (d.salt i))
            (addr, H addr)) ++ (eval H (cont leaves')).1 := by
  intro n
  induction n with
  | zero =>
    intro leaves u cont hlen _
    refine ⟨leaves, hlen, ?_, ?_⟩
    · intro i _; simp [show ¬(u.val ≤ i ∧ i < u.val + 0) by omega]
    · simp [saltedLeavesLoopProgram, List.range']
  | succ m ih =>
    intro leaves u cont hlen hbound
    have hu : u.val < 2 ^ 18 := by omega
    obtain ⟨p, s, hlb, hidx, hbytes⟩ := hpay u hu
    have hsg := hsalt u hu
    let leafHash := sourceState (H (frameAddress x (.leaf (sourceByte tag) (d.payload u.val) (d.salt u.val))))
    obtain ⟨s1, hupd, hs1val⟩ := slice_update_ok leaves u leafHash (by omega)
    have hstep : (Usize.wrapping_add u 1#usize).val = u.val + 1 :=
      PlatformWord.usize_wrapping_add_one u (by omega)
    have hs1len : s1.val.length = 2 ^ 18 := by rw [hs1val, List.length_set, hlen]
    obtain ⟨leaves', hlen', hget', heval'⟩ :=
      ih s1 (Usize.wrapping_add u 1#usize) cont hs1len (by omega)
    refine ⟨leaves', hlen', ?_, ?_⟩
    · intro i hi
      rw [hget' i hi, hstep]
      by_cases hiu : i = u.val
      · subst hiu
        have hnot : ¬(u.val + 1 ≤ u.val ∧ u.val < u.val + 1 + m) := by omega
        have hyes : u.val ≤ u.val ∧ u.val < u.val + (m + 1) := by omega
        rw [if_neg hnot, if_pos hyes, hs1val,
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
      · by_cases hlt : u.val + 1 ≤ i ∧ i < u.val + 1 + m
        · have hyes : u.val ≤ i ∧ i < u.val + (m + 1) := by omega
          rw [if_pos hlt, if_pos hyes]
        · have hno : ¬(u.val ≤ i ∧ i < u.val + (m + 1)) := by omega
          rw [if_neg hlt, if_neg hno, hs1val,
              getElem!_pos _ _ (by rw [List.length_set]; omega),
              getElem!_pos _ _ (by omega),
              List.getElem_set_ne (by omega)]
    · unfold saltedLeavesLoopProgram
      rw [hlb, result_program_ok, hidx, result_program_ok, hsg, result_program_ok]
      rw [stage5_leaf_hash_queries_eq H x tag s (d.salt u.val)]
      simp only [hbytes]
      rw [hupd, result_program_ok, heval', hstep]
      simp [List.range'_succ]

/-! ## Generic binary Merkle tree builder (`binaryTreeNewProgram` vs `levelsBodyCode3`) -/

/-- Recursive parent-row fold using `H` directly on internal `.node` frames. -/
def iterNodeRow (x : Public) (H : Hash) (row0 : PModel.Row) : Nat → PModel.Row
  | 0 => row0
  | l + 1 => PModel.parentRow x H (iterNodeRow x H row0 l)

/-- Whole parent-level loop: hashes `n` adjacent pairs from `level`, emitting the exact `n`
`.node` queries and appending the `n` parent digests to `next`. -/
private abbrev Digest32Arr := Array U8 32#usize

theorem binary_parent_level_loop_whole_eq {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (x : Public) (level : Slice Digest32Arr) (row : PModel.Row)
    (hlen : level.val.length ≤ 2 ^ 18)
    (hrow : ∀ j, j < level.val.length → level.val[j]! = sourceState (row j))
    (n k : Nat) (next : alloc.vec.Vec Digest32Arr) (i : Usize)
    (cont : alloc.vec.Vec Digest32Arr → Program Bytes State (Result A))
    (hi : i.val = 2 * k)
    (hbound : 2 * (k + n) ≤ level.val.length)
    (hnlen : next.val.length + n ≤ 2 ^ 18) :
    ∃ next' : alloc.vec.Vec Digest32Arr,
      next'.val = next.val ++ (List.range' k n).map (fun j => sourceState (PModel.parentRow x H row j)) ∧
      (eval H (binaryParentLevelLoopProgram level n next i cont)).1 =
        (List.range' k n).map (fun j =>
          (frameAddress x (.node (row (2 * j)) (row (2 * j + 1))), PModel.parentRow x H row j)) ++
        (eval H (cont next')).1 := by
  induction n generalizing k next i with
  | zero =>
    exact ⟨next, by simp [List.range'], by simp [binaryParentLevelLoopProgram, List.range']⟩
  | succ m ih =>
    have h1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      PlatformWord.usize_wrapping_add_one i (by omega)
    have h2 : (Usize.wrapping_add i 2#usize).val = i.val + 2 :=
      PlatformWord.usize_wrapping_add_val i 2#usize (by change i.val + 2 < 2 ^ 32; omega)
    have hidx0 : Slice.index_usize level i = ok (sourceState (row (2 * k))) := by
      rw [slice_index_usize_eq level i (by omega), hrow i.val (by omega), hi]
    have hidx1 : Slice.index_usize level (Usize.wrapping_add i 1#usize) =
        ok (sourceState (row (2 * k + 1))) := by
      rw [slice_index_usize_eq level _ (by omega), hrow _ (by omega), h1, hi]
    have hlt_push : next.val.length < Usize.max := by
      have := PlatformWord.usize_max_ge
      omega
    obtain ⟨next1, hpush, hnext1val⟩ :=
      I2.spec_to_ok29 (alloc.vec.Vec.push_spec next (sourceState (PModel.parentRow x H row k)) hlt_push)
    obtain ⟨next', hnext'val, heval'⟩ :=
      ih (k + 1) next1 (Usize.wrapping_add i 2#usize) (by omega) (by omega)
        (by rw [hnext1val]; simp; omega)
    refine ⟨next', ?_, ?_⟩
    · rw [hnext'val, hnext1val, List.range'_succ]
      simp [List.append_assoc]
    · unfold binaryParentLevelLoopProgram
      rw [hidx0, result_program_ok, hidx1, result_program_ok]
      rw [stage5_parent_hash_queries_eq H x (row (2 * k)) (row (2 * k + 1))]
      have hpar : H (frameAddress x (.node (row (2 * k)) (row (2 * k + 1)))) =
          PModel.parentRow x H row k := rfl
      rw [hpar, hpush, result_program_ok, heval', List.range'_succ]
      simp [List.cons_append]

/-- Whole parent-level program on a level of length `2 ^ (18 - l)` (`l < 18`). -/
theorem binary_parent_level_whole_eq {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (x : Public) (l : Nat) (hl : l < 18)
    (level : Slice (Array U8 32#usize)) (row : PModel.Row)
    (hlen : level.val.length = PModel.width 18 l)
    (hrow : ∀ j, j < PModel.width 18 l → level.val[j]! = sourceState (row j))
    (cont : alloc.vec.Vec (Array U8 32#usize) → Program Bytes State (Result A)) :
    ∃ next' : alloc.vec.Vec (Array U8 32#usize),
      next'.val = (List.range (PModel.width 18 (l + 1))).map
        (fun j => sourceState (PModel.parentRow x H row j)) ∧
      (eval H (binaryParentLevelProgram level cont)).1 =
        (List.range (PModel.width 18 (l + 1))).map (fun j =>
          (frameAddress x (.node (row (2 * j)) (row (2 * j + 1))), PModel.parentRow x H row j)) ++
        (eval H (cont next')).1 := by
  have hpow : PModel.width 18 l = 2 * PModel.width 18 (l + 1) := by
    have he : 18 - l = (18 - (l + 1)) + 1 := by omega
    simp only [PModel.width, he, pow_succ]
    omega
  have hwle : PModel.width 18 l ≤ 2 ^ 18 := by
    simp only [PModel.width]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hw1le : PModel.width 18 (l + 1) ≤ 2 ^ 18 := by omega
  have hdiv_ok : ∃ q : Usize, (Slice.len level / 2#usize) = ok q := by
    have hnz : (2#usize).val ≠ 0 := by decide
    obtain ⟨q, hq, _⟩ := UScalar.div_spec (x := Slice.len level) (y := 2#usize) hnz
    exact ⟨q, hq⟩
  obtain ⟨q, hdiv⟩ := hdiv_ok
  have hhalf : (Slice.len level).val / 2 = PModel.width 18 (l + 1) := by
    have hlen' : (Slice.len level).val = level.val.length := by simp [Slice.len]
    rw [hlen', hlen, hpow]
    omega
  obtain ⟨next', hnext'val, heval'⟩ :=
    binary_parent_level_loop_whole_eq platform H x level row (by omega) (by simpa [hlen] using hrow)
      (PModel.width 18 (l + 1)) 0 (alloc.vec.Vec.with_capacity (Array U8 32#usize) q) 0#usize cont
      (by rfl) (by omega) (by simp [alloc.vec.Vec.with_capacity]; omega)
  refine ⟨next', ?_, ?_⟩
  · simpa [alloc.vec.Vec.with_capacity, ← List.range_eq_range'] using hnext'val
  · unfold binaryParentLevelProgram
    rw [hdiv, result_program_ok, hhalf]
    simpa [← List.range_eq_range'] using heval'

/-- Whole `binaryTreeNewLoopProgram` across all remaining `n` levels (`l + n = 18`). -/
theorem binary_tree_new_loop_whole_eq {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (x : Public) (row0 : PModel.Row) :
    ∀ (n l : Nat) (iter : core.ops.range.Range Usize)
      (levels : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize)))
      (cont : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize)) → Program Bytes State (Result A)),
      l + n = 18 →
      iter.start.val = l →
      iter.«end».val = 18 →
      levels.val.length = l + 1 →
      (levels.val[l]!).val.length = PModel.width 18 l →
      (∀ j, j < PModel.width 18 l → (levels.val[l]!).val[j]! = sourceState (iterNodeRow x H row0 l j)) →
      ∃ levels' : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize)),
        levels'.val.length = 19 ∧
        (levels'.val[18]!).val = [sourceState (iterNodeRow x H row0 18 0)] ∧
        (eval H (binaryTreeNewLoopProgram n iter levels cont)).1 =
          ((List.range' l n).flatMap fun lv =>
            (List.range (PModel.width 18 (lv + 1))).map fun j =>
              (frameAddress x (.node (iterNodeRow x H row0 lv (2 * j))
                (iterNodeRow x H row0 lv (2 * j + 1))),
               iterNodeRow x H row0 (lv + 1) j)) ++
          (eval H (cont levels')).1 := by
  intro n
  induction n with
  | zero =>
    intro l iter levels cont hln _ _ hlen htop hrow
    have hl18 : l = 18 := by omega
    subst hl18
    have hw18 : PModel.width 18 18 = 1 := by simp [PModel.width]
    have hsingleton : (levels.val[18]!).val = [sourceState (iterNodeRow x H row0 18 0)] := by
      cases hlv : (levels.val[18]!).val with
      | nil => rw [hlv] at htop; simp [hw18] at htop
      | cons a tl =>
        cases tl with
        | nil =>
          have h0 := hrow 0 (by omega)
          rw [hlv] at h0
          simpa using congrArg (· :: []) h0
        | cons b tl' => rw [hlv] at htop; simp [hw18] at htop
    exact ⟨levels, hlen, hsingleton, by simp [binaryTreeNewLoopProgram, List.range']⟩
  | succ m ih =>
    intro l iter levels cont hln hstart hend hlen htop hrow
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
    have hvidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec (Array U8 32#usize)))
        levels iter.start = ok levels.val[l]! := by
      rw [vec_index_usize_eq levels iter.start (by omega), hstart]
    obtain ⟨nextLevel, hnextVal, hlevelEval⟩ :=
      binary_parent_level_whole_eq platform H x l (by omega)
        (alloc.vec.Vec.deref levels.val[l]!) (iterNodeRow x H row0 l)
        (by simpa [alloc.vec.Vec.deref] using htop)
        (by simpa [alloc.vec.Vec.deref] using hrow) (fun next =>
          resultProgram (alloc.vec.Vec.push levels next) fun levels1 =>
            binaryTreeNewLoopProgram m iter1 levels1 cont)
    have hlt_push : levels.val.length < Usize.max := by
      have := PlatformWord.usize_max_ge
      omega
    obtain ⟨levels1, hpush, hlevels1val⟩ :=
      I2.spec_to_ok29 (alloc.vec.Vec.push_spec levels nextLevel hlt_push)
    have hlevels1len : levels1.val.length = (l + 1) + 1 := by
      rw [hlevels1val]; simp [hlen]
    have hlevels1top : levels1.val[l + 1]! = nextLevel := by
      rw [hlevels1val, getElem!_pos _ _ (by simp [hlen])]
      simp [hlen]
    have htop1 : (levels1.val[l + 1]!).val.length = PModel.width 18 (l + 1) := by
      rw [hlevels1top, hnextVal, List.length_map, List.length_range]
    have hrow1 : ∀ j, j < PModel.width 18 (l + 1) →
        (levels1.val[l + 1]!).val[j]! = sourceState (iterNodeRow x H row0 (l + 1) j) := by
      intro j hj
      rw [hlevels1top, hnextVal, getElem!_pos _ _ (by simp [hj])]
      simp [iterNodeRow]
    obtain ⟨levels', hlen', hroot', heval'⟩ :=
      ih (l + 1) iter1 levels1 cont (by omega) (by omega) (by rw [hend1]; exact hend)
        hlevels1len htop1 hrow1
    refine ⟨levels', hlen', hroot', ?_⟩
    unfold binaryTreeNewLoopProgram
    rw [hnext_eq, result_program_ok]
    dsimp only
    rw [hvidx, result_program_ok, hlevelEval,
        hpush, result_program_ok, heval', List.range'_succ]
    simp [iterNodeRow, List.append_assoc]

/-- Whole `binaryTreeNewProgram`: given `leaves` of length `2^18` matching `row0`, emits the exact
18 levels of `.node` queries and returns `some tree` with root `iterNodeRow x H row0 18 0`. -/
theorem binary_tree_new_whole_eq {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (x : Public) (row0 : PModel.Row)
    (leaves : alloc.vec.Vec (Array U8 32#usize))
    (hlen : leaves.val.length = 2 ^ 18)
    (hrow : ∀ j, j < 2 ^ 18 → leaves.val[j]! = sourceState (row0 j))
    (cont : Option multiproof.BinaryTree → Program Bytes State (Result A)) :
    ∃ tree : multiproof.BinaryTree,
      tree.levels.val.length = 19 ∧
      (tree.levels.val[18]!).val = [sourceState (iterNodeRow x H row0 18 0)] ∧
      (eval H (binaryTreeNewProgram leaves cont)).1 =
        ((List.range 18).flatMap fun lv =>
          (List.range (PModel.width 18 (lv + 1))).map fun j =>
            (frameAddress x (.node (iterNodeRow x H row0 lv (2 * j))
              (iterNodeRow x H row0 lv (2 * j + 1))),
             iterNodeRow x H row0 (lv + 1) j)) ++
        (eval H (cont (some tree))).1 := by
  have hshl : (Usize.wrapping_shl 1#usize multiproof.LEAF_BITS).val = 2 ^ 18 := by
    have hb : multiproof.LEAF_BITS.val = 18 := by simp [multiproof.LEAF_BITS]
    rw [PlatformWord.usize_wrapping_shl_val 1#usize multiproof.LEAF_BITS
      (by rw [hb]; decide) (by rw [hb]; decide), hb]
    decide
  have hne : (alloc.vec.Vec.len leaves != Usize.wrapping_shl 1#usize multiproof.LEAF_BITS) = false := by
    rw [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    simpa [alloc.vec.Vec.len, hshl] using hlen
  have hi2 : (UScalar.cast .Usize multiproof.LEAF_BITS).val = 18 := by
    rw [PlatformWord.cast_u32_to_usize_val]; simp [multiproof.LEAF_BITS]
  let i2 := UScalar.cast .Usize multiproof.LEAF_BITS
  let i3 := Usize.wrapping_add i2 1#usize
  let levels0 := alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array U8 32#usize)) i3
  have hlt_push : levels0.val.length < Usize.max := by
    have := PlatformWord.usize_max_ge
    simp [levels0, alloc.vec.Vec.with_capacity]; omega
  obtain ⟨levels1, hpush, hlevels1val⟩ :=
    I2.spec_to_ok29 (alloc.vec.Vec.push_spec levels0 leaves hlt_push)
  have hlevels1len : levels1.val.length = 1 := by
    rw [hlevels1val]; simp [levels0, alloc.vec.Vec.with_capacity]
  have hlevels1_0 : levels1.val[0]! = leaves := by
    rw [hlevels1val, getElem!_pos _ _ (by simp [levels0, alloc.vec.Vec.with_capacity])]
    simp [levels0, alloc.vec.Vec.with_capacity]
  obtain ⟨levels', hlen', hroot', heval'⟩ :=
    binary_tree_new_loop_whole_eq platform H x row0 18 0
      { start := 0#usize, «end» := i2 } levels1 (fun ls => cont (some { levels := ls }))
      (by omega) (by rfl) hi2 hlevels1len
      (by rw [hlevels1_0]; simpa [PModel.width] using hlen)
      (by intro j hj; rw [hlevels1_0]; simpa [PModel.width, iterNodeRow] using hrow j (by simpa [PModel.width] using hj))
  refine ⟨{ levels := levels' }, hlen', hroot', ?_⟩
  unfold binaryTreeNewProgram
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [hpush, result_program_ok, hi2]
  have hr : List.range' 0 18 = List.range 18 := List.range_eq_range'.symm
  rw [← hr]
  exact heval'

/-! ## Bridging `iterNodeRow` to `PModel.foldRow` and `sreads` of `treeBodyCode3` / `treeCode` -/

theorem iterNodeRow_eq_foldRow (x : Public) (H : Hash) (d : PModel.Input) :
    ∀ l j, iterNodeRow x H (PModel.leafWord x H d) l j = PModel.foldRow x H d l j
  | 0, _ => rfl
  | l + 1, j => by
    simp only [iterNodeRow, PModel.foldRow]
    have ih : iterNodeRow x H (PModel.leafWord x H d) l = PModel.foldRow x H d l := by
      funext k; exact iterNodeRow_eq_foldRow x H d l k
    rw [ih]

theorem suffixEvents3_reads_eq (x : Public) (H : Hash) (d : PModel.Input) :
    ∀ (n l : Nat), l + n = 18 →
      sreads x (suffixEvents3 x H d 18 l n (PModel.foldRow x H d 18 0)) =
        (List.range' l n).flatMap fun lv =>
          (List.range (PModel.width 18 (lv + 1))).map fun j =>
            (frameAddress x (.node (PModel.foldRow x H d lv (2 * j))
              (PModel.foldRow x H d lv (2 * j + 1))),
             PModel.foldRow x H d (lv + 1) j)
  | 0, l, _ => by
    simp [suffixEvents3, sreads, SEvent.erase, List.range']
  | m + 1, l, hln => by
    rw [suffixEvents3, sreads_append, node_reads3, suffixEvents3_reads_eq x H d m (l + 1) (by omega),
        List.range'_succ, List.flatMap_cons]
    rfl

theorem suffixEvents_reads_eq (x : Public) (H : Hash) (d : PModel.Input) :
    ∀ (n l : Nat), l + n = 18 →
      sreads x (suffixEvents x H d 18 l n (PModel.foldRow x H d 18 0)) =
        ((List.range' l n).flatMap fun lv =>
          (List.range (PModel.width 18 (lv + 1))).map fun j =>
            (frameAddress x (.node (PModel.foldRow x H d lv (2 * j))
              (PModel.foldRow x H d lv (2 * j + 1))),
             PModel.foldRow x H d (lv + 1) j)) ++
        [(frameAddress x (.start (PModel.foldRow x H d 18 0)),
          H (frameAddress x (.start (PModel.foldRow x H d 18 0))))]
  | 0, l, _ => by
    simp [suffixEvents, sreads, SEvent.erase, PVSim.Round23.eventReads, List.range']
  | m + 1, l, hln => by
    rw [suffixEvents, sreads_append, node_reads, suffixEvents_reads_eq x H d m (l + 1) (by omega),
        List.range'_succ, List.flatMap_cons, List.append_assoc]
    rfl

/-! ## Stage 5 whole-stage equality: C1 salted leaves + binary tree + semantic start = `treeCode` -/

/-- Whole Stage 5 (C1 tree + semantic transcript start): for EVERY oracle `H`, given
`FibrePayloadMatchesModel` (the single named encoding-transport fact) and
`PrivateSaltsMatchesModel` (from Stage 4), the Rust C1 commitment (`saltedLeavesProgram 0x71` +
`binaryTreeNewProgram`) followed by `semanticTranscriptNewProgram` emits the EXACT same oracle
query list as `(eval H (treeCode x d 18)).1` AND produces the exact C1 root `foldRow x H d 18 0`
and exact initial semantic transcript state `lastState3 (PModel.run x H d 18)`. -/
theorem stage5_c1_tree_whole_eq (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (salts : host_commitment.PrivateSalts) (d : PModel.Input)
    (hpay : FibrePayloadMatchesModel lanes words d)
    (hsalt : PrivateSaltsMatchesModel salts d)
    (initLeaves : alloc.vec.Vec (Array U8 32#usize)) (hinitLen : initLeaves.val.length = 2 ^ 18)
    (pubBytes : Slice U8) (lenU32 : U32)
    (htry : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len pubBytes) =
      ok (.Ok lenU32))
    (hpub : pubBytes.val.map sourceByte = x.pubBytes)
    (hlen : lenU32.val = x.pubBytes.length) :
    let dm := alloc.vec.Vec.deref_mut initLeaves
    ∃ (root : State) (semStart : State),
      root = PModel.foldRow x H d 18 0 ∧
      semStart = lastState3 (PModel.run x H d 18) ∧
      (eval H (saltedLeavesProgram 113#u8 lanes words salts dm.1 fun leafSlice =>
        binaryTreeNewProgram (dm.2 leafSlice) fun treeOpt =>
          match treeOpt with
          | none => .done (ok ())
          | some tree =>
            semanticTranscriptNewProgram H pubBytes (tree.levels.val[18]!).val[0]! fun _ =>
              .done (ok ()))).1 =
        (eval H (treeCode x d 18)).1 := by
  dsimp only
  let dm := alloc.vec.Vec.deref_mut initLeaves
  have htag : sourceByte 113#u8 = 0x71 := rfl
  have hdm1 : dm.1.val = initLeaves.val := rfl
  have hdm2 : ∀ s : Slice (Array U8 32#usize), (dm.2 s).val = s.val := fun _ => rfl
  obtain ⟨leaves', hlen', hget', hleavesEval⟩ :=
    salted_leaves_loop_whole_eq platform H x 113#u8 lanes words salts d hpay hsalt
      (2 ^ 18) dm.1 0#usize
      (fun leafSlice =>
        binaryTreeNewProgram (dm.2 leafSlice) fun treeOpt =>
          match treeOpt with
          | none => .done (ok ())
          | some tree =>
            semanticTranscriptNewProgram H pubBytes (tree.levels.val[18]!).val[0]! fun _ =>
              .done (ok ()))
      (by rw [hdm1]; exact hinitLen) (by simp)
  have hrow0 : ∀ j, j < 2 ^ 18 → (dm.2 leaves').val[j]! = sourceState (PModel.leafWord x H d j) := by
    intro j hj
    have h0 := hget' j hj
    have h0u : (0#usize).val = 0 := rfl
    have hcond : (0#usize).val ≤ j ∧ j < (0#usize).val + 2 ^ 18 := by omega
    rw [if_pos hcond, htag] at h0
    rw [hdm2]
    exact h0
  obtain ⟨tree, _, hrootVec, htreeEval⟩ :=
    binary_tree_new_whole_eq platform H x (PModel.leafWord x H d)
      (dm.2 leaves') (by rw [hdm2]; exact hlen') hrow0
      (fun treeOpt =>
        match treeOpt with
        | none => .done (ok ())
        | some tree =>
          semanticTranscriptNewProgram H pubBytes (tree.levels.val[18]!).val[0]! fun _ =>
            .done (ok ()))
  refine ⟨PModel.foldRow x H d 18 0, lastState3 (PModel.run x H d 18), rfl, rfl, ?_⟩
  unfold saltedLeavesProgram
  have hsliceLen : (Slice.len dm.1).val = 2 ^ 18 := by
    have : (Slice.len dm.1).val = dm.1.val.length := by simp [Slice.len]
    rw [this, hdm1]; exact hinitLen
  rw [hsliceLen, hleavesEval, htreeEval]
  have h0u : (0#usize).val = 0 := rfl
  simp only [htag, h0u, ← List.range_eq_range']
  have hroot0 : (tree.levels.val[18]!).val[0]! = sourceState (PModel.foldRow x H d 18 0) := by
    rw [hrootVec, iterNodeRow_eq_foldRow]
    rfl
  rw [hroot0, stage6_semantic_new_queries_eq H x pubBytes (PModel.foldRow x H d 18 0) lenU32 htry hpub hlen]
  simp only [eval]
  rw [treeCode_eval, ← suffix_closed x H d 18 0 18 (by omega), sreads_append]
  have hclosed0 : sreads x (PModel.closed x H d 18 (PModel.foldRow x H d 18 0) 0) =
      (List.range (2 ^ 18)).map (fun i =>
        (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i)),
         H (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i))))) := by
    simp only [PModel.closed, List.range_zero, List.flatMap_nil, List.append_nil]
    simpa [PModel.width, PModel.leafWord] using leaf_reads x H d 18 (PModel.foldRow x H d 18 0)
  rw [hclosed0, suffixEvents_reads_eq x H d 18 0 (by omega), ← List.range_eq_range']
  have hiter : ∀ lv j, iterNodeRow x H (PModel.leafWord x H d) lv j = PModel.foldRow x H d lv j :=
    iterNodeRow_eq_foldRow x H d
  simp only [hiter, List.cons_append, List.nil_append]

#print axioms salted_leaves_loop_whole_eq
#print axioms binary_tree_new_whole_eq
#print axioms stage5_c1_tree_whole_eq
end PTOP.R2L.Stages
end
