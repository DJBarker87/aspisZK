import PlatformWord
import R2LS57Bridge

/-!
# Full-Level Merkle Tree & Commitment Value Equivalence (`R2LS57TreeValues`)

Strengthens `R2LStages5.binary_tree_new_loop_whole_eq` / `R2LGlueStages567.stage5_c1_tree_cps_eq` /
`R2LGlueStages567.stage6_c2_tree_cps_eq` from root-only to ALL 19 levels (`0..18`, width `2^(18-l)`)
so that every node `(tree.levels.val[l]!).val[i]!` equals `sourceState (iterNodeRow x H row0 l i)`
(and `sourceState (PModel.foldRow ... l i)`), directly populating every field of
`PTOP.R2L.S8.CommitmentValuesMatch` (`R2LS8Interface.lean`) for both C1 and C2.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.Facts

local instance : Inhabited host_commitment.Word :=
  ⟨host_commitment.Word.Base (alloc.vec.Vec.new aspis_core.field.M31)⟩

/-! ## 1. Canonical Lane Lists & `CommitmentValuesMatch` (Exact Match to `R2LS8Interface`) -/

/-- Canonical C1 commitment lane indices: `0..25` plus `28` (27 lanes). -/
def c1Lanes : List Usize :=
  [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize, 7#usize, 8#usize, 9#usize,
   10#usize, 11#usize, 12#usize, 13#usize, 14#usize, 15#usize, 16#usize, 17#usize, 18#usize,
   19#usize, 20#usize, 21#usize, 22#usize, 23#usize, 24#usize, 25#usize, 28#usize]

/-- Canonical C2 commitment lane indices: `[26, 27]` (2 lanes). -/
def c2Lanes : List Usize := [26#usize, 27#usize]

/-- Pure VALUE equality between an emitted `host_commitment.Commitment` (`cc1` or `cc2`)
and the model's structured event log `es` for tree `t` (`.C1` or `.C2`), matching
`PTOP.R2L.S8.CommitmentValuesMatch` verbatim. -/
structure CommitmentValuesMatch
    (cc : host_commitment.Commitment)
    (es : List SEvent) (t : PVSim.Round23.Provenance.Tree) (lanes : List Usize) : Prop where
  lanes_eq : cc.lanes.val = lanes
  words_len : cc.words.val.length = lanes.length
  fibre_payload_eq : ∀ u : Nat, u < 2 ^ 18 →
    fibreModelBytes (alloc.vec.Vec.deref cc.words) (alloc.vec.Vec.deref cc.lanes) u =
      ((leafData8 es t u).map OpenedLeaf8.payload).getD []
  salts_eq : ∃ salts : host_commitment.PrivateSalts,
    cc.private_salts = some salts ∧
    salts.val.length = 2 ^ 18 ∧
    ∀ u : Nat, u < 2 ^ 18 →
      salts.val[u]! = sourceState (((leafData8 es t u).map OpenedLeaf8.salt).getD zero)
  tree_levels_len : cc.tree.levels.val.length = 19
  tree_level_len : ∀ l : Nat, l < 19 → (cc.tree.levels.val[l]!).val.length = 2 ^ (18 - l)
  tree_node_eq : ∀ (l : Nat), l < 19 → ∀ (i : Nat), i < 2 ^ (18 - l) →
    (cc.tree.levels.val[l]!).val[i]! = sourceState ((nodeData8 es t l i).getD zero)

/-! ## 2. All-19-Levels Binary Tree Equality -/

private theorem vec_index_usize_eq' {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val]! := by
  unfold alloc.vec.Vec.index
  dsimp only [core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref]
  unfold core.slice.index.Usize.index
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec v.slice i hi)
  rw [hx, hval, getElem!_pos v.val i.val hi]
  rfl

/-- Strengthening of `R2LStages5.binary_tree_new_loop_whole_eq` preserving ALL levels `k < 19`
and every node `(levels'.val[k]!).val[j]! = sourceState (iterNodeRow x H row0 k j)`. -/
theorem binary_tree_new_loop_all_levels_eq {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (x : Public) (row0 : PModel.Row) :
    ∀ (n l : Nat) (iter : core.ops.range.Range Usize)
      (levels : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize)))
      (cont : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize)) → Program Bytes State (Result A)),
      l + n = 18 →
      iter.start.val = l →
      iter.«end».val = 18 →
      levels.val.length = l + 1 →
      (∀ k, k ≤ l → (levels.val[k]!).val.length = PModel.width 18 k) →
      (∀ k, k ≤ l → ∀ j, j < PModel.width 18 k →
        (levels.val[k]!).val[j]! = sourceState (iterNodeRow x H row0 k j)) →
      ∃ levels' : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize)),
        levels'.val.length = 19 ∧
        (∀ k, k < 19 → (levels'.val[k]!).val.length = 2 ^ (18 - k)) ∧
        (∀ k, k < 19 → ∀ j, j < 2 ^ (18 - k) →
          (levels'.val[k]!).val[j]! = sourceState (iterNodeRow x H row0 k j)) ∧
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
      have htop18 := htop 18 (le_refl 18)
      cases hlv : (levels.val[18]!).val with
      | nil => rw [hlv] at htop18; simp [hw18] at htop18
      | cons a tl =>
        cases tl with
        | nil =>
          have h0 := hrow 18 (le_refl 18) 0 (by simp [PModel.width])
          rw [hlv] at h0
          simpa using congrArg (· :: []) h0
        | cons b tl' => rw [hlv] at htop18; simp [hw18] at htop18
    refine ⟨levels, hlen, ?_, ?_, hsingleton, by simp [binaryTreeNewLoopProgram, List.range']⟩
    · intro k hk; exact htop k (by omega)
    · intro k hk j hj; exact hrow k (by omega) j hj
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
      rw [vec_index_usize_eq' levels iter.start (by omega), hstart]
    obtain ⟨nextLevel, hnextVal, hlevelEval⟩ :=
      binary_parent_level_whole_eq platform H x l (by omega)
        (alloc.vec.Vec.deref levels.val[l]!) (iterNodeRow x H row0 l)
        (by simpa [alloc.vec.Vec.deref] using htop l (le_refl l))
        (by simpa [alloc.vec.Vec.deref] using hrow l (le_refl l)) (fun next =>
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
    have hlevels1prev : ∀ k, k ≤ l → levels1.val[k]! = levels.val[k]! := by
      intro k hk
      have hklt : k < levels.val.length := by omega
      rw [hlevels1val, getElem!_pos _ _ (by simp; omega), List.getElem_append_left hklt,
        getElem!_pos levels.val k hklt]
    have htop1 : ∀ k, k ≤ l + 1 → (levels1.val[k]!).val.length = PModel.width 18 k := by
      intro k hk
      by_cases hkl : k ≤ l
      · rw [hlevels1prev k hkl]; exact htop k hkl
      · have hkeq : k = l + 1 := by omega
        subst hkeq
        rw [hlevels1top, hnextVal, List.length_map, List.length_range]
    have hrow1 : ∀ k, k ≤ l + 1 → ∀ j, j < PModel.width 18 k →
        (levels1.val[k]!).val[j]! = sourceState (iterNodeRow x H row0 k j) := by
      intro k hk j hj
      by_cases hkl : k ≤ l
      · rw [hlevels1prev k hkl]; exact hrow k hkl j hj
      · have hkeq : k = l + 1 := by omega
        subst hkeq
        rw [hlevels1top, hnextVal, getElem!_pos _ _ (by simp [hj])]
        simp [iterNodeRow]
    obtain ⟨levels', hlen', hallLen', hallRow', hroot', heval'⟩ :=
      ih (l + 1) iter1 levels1 cont (by omega) (by omega) (by rw [hend1]; exact hend)
        hlevels1len htop1 hrow1
    refine ⟨levels', hlen', hallLen', hallRow', hroot', ?_⟩
    unfold binaryTreeNewLoopProgram
    rw [hnext_eq, result_program_ok]
    dsimp only
    rw [hvidx, result_program_ok, hlevelEval,
        hpush, result_program_ok, heval']
    simp only [List.range'_succ, List.flatMap_cons, List.append_assoc]
    rfl

/-- All-19-levels version of `binary_tree_new_whole_eq`, lifted to BOTH `.1` and `.2`. -/
theorem binary_tree_new_all_levels_cps_eq (platform : I1.PlatformWord64)
    (H : Hash) (x : Public) (row0 : PModel.Row)
    (leaves : alloc.vec.Vec (Array U8 32#usize))
    (hlen : leaves.val.length = 2 ^ 18)
    (hrow : ∀ j, j < 2 ^ 18 → leaves.val[j]! = sourceState (row0 j)) :
    ∃ tree : multiproof.BinaryTree,
      tree.levels.val.length = 19 ∧
      (∀ lv, lv < 19 → (tree.levels.val[lv]!).val.length = 2 ^ (18 - lv)) ∧
      (∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
        (tree.levels.val[lv]!).val[j]! = sourceState (iterNodeRow x H row0 lv j)) ∧
      (tree.levels.val[18]!).val = [sourceState (iterNodeRow x H row0 18 0)] ∧
      ∀ {A : Type} (cont : Option multiproof.BinaryTree → Program Bytes State (Result A)),
        (eval H (binaryTreeNewProgram leaves cont)).1 =
          ((List.range 18).flatMap fun lv =>
            (List.range (PModel.width 18 (lv + 1))).map fun j =>
              (frameAddress x (.node (iterNodeRow x H row0 lv (2 * j))
                (iterNodeRow x H row0 lv (2 * j + 1))),
               iterNodeRow x H row0 (lv + 1) j)) ++
          (eval H (cont (some tree))).1 ∧
        (eval H (binaryTreeNewProgram leaves cont)).2 =
          (eval H (cont (some tree))).2 := by
  have hshl : (Usize.wrapping_shl 1#usize multiproof.LEAF_BITS).val = 2 ^ 18 := by
    rw [PlatformWord.usize_wrapping_shl_val 1#usize multiproof.LEAF_BITS
      (by unfold multiproof.LEAF_BITS; decide) (by unfold multiproof.LEAF_BITS; decide)]
    unfold multiproof.LEAF_BITS
    decide
  have hne : (alloc.vec.Vec.len leaves != Usize.wrapping_shl 1#usize multiproof.LEAF_BITS) = false := by
    rw [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    simpa [alloc.vec.Vec.len, hshl] using hlen
  have hi2 : (UScalar.cast .Usize multiproof.LEAF_BITS).val = 18 := by
    rw [PlatformWord.cast_u32_to_usize_val]
    unfold multiproof.LEAF_BITS
    decide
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
  have hreads : ∀ (cont : Option multiproof.BinaryTree → Program Bytes State (Result Unit)),
      ∃ out : Option multiproof.BinaryTree,
        (∃ tree : multiproof.BinaryTree, out = some tree ∧
          tree.levels.val.length = 19 ∧
          (∀ lv, lv < 19 → (tree.levels.val[lv]!).val.length = 2 ^ (18 - lv)) ∧
          (∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
            (tree.levels.val[lv]!).val[j]! = sourceState (iterNodeRow x H row0 lv j)) ∧
          (tree.levels.val[18]!).val = [sourceState (iterNodeRow x H row0 18 0)]) ∧
        (eval H (binaryTreeNewProgram leaves cont)).1 =
          ((List.range 18).flatMap fun lv =>
            (List.range (PModel.width 18 (lv + 1))).map fun j =>
              (frameAddress x (.node (iterNodeRow x H row0 lv (2 * j))
                (iterNodeRow x H row0 lv (2 * j + 1))),
               iterNodeRow x H row0 (lv + 1) j)) ++
          (eval H (cont out)).1 := by
    intro cont
    obtain ⟨levels', hlen', hallLen', hallRow', hroot', heval'⟩ :=
      binary_tree_new_loop_all_levels_eq platform H x row0 18 0
        { start := 0#usize, «end» := i2 } levels1 (fun ls => cont (some { levels := ls }))
        (by omega) (by rfl) hi2 hlevels1len
        (fun k hk => by
          have hk0 : k = 0 := by omega
          subst hk0; rw [hlevels1_0]; simpa [PModel.width] using hlen)
        (fun k hk j hj => by
          have hk0 : k = 0 := by omega
          subst hk0; rw [hlevels1_0]; simpa [PModel.width, iterNodeRow] using hrow j hj)
    refine ⟨some { levels := levels' }, ⟨{ levels := levels' }, rfl, hlen', hallLen', hallRow', hroot'⟩, ?_⟩
    unfold binaryTreeNewProgram
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [hpush, result_program_ok, hi2]
    have hr : List.range' 0 18 = List.range 18 := List.range_eq_range'.symm
    rw [← hr]
    exact heval'
  obtain ⟨out0, ⟨tree, rfl, hlen', hallLen', hallRow', hroot'⟩, hall⟩ :=
    cps_exists_reads_to_eval_eq H (fun {_} cont => binaryTreeNewProgram leaves cont)
      (binary_tree_new_bind_law H leaves) _ _ hreads
  exact ⟨tree, hlen', hallLen', hallRow', hroot', hall⟩

/-! ## 3. Stage 5 C1 & Stage 6 C2 Full-Tree All-Levels Equivalence -/

/-- Stage 5 C1 tree with ALL 19 levels matching `PModel.foldRow x H d1 lv j` (`iterNodeRow`),
lifted to BOTH `.1` and `.2`. -/
theorem stage5_c1_tree_all_levels_cps_eq (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (hlenLanes : lanes.val.length = 27) (hwlen : 27 ≤ words.val.length)
    (hbase_lane : ∀ j, j < 26 → lanes.val[j]!.val < 26)
    (hsec_lane : 26 ≤ lanes.val[26]!.val)
    (hbase_word : ∀ j, j < 26 → ∃ v : alloc.vec.Vec aspis_core.field.M31,
      words.val[j]! = .Base v ∧ 2 ^ 20 ≤ v.val.length)
    (hsec_word : ∃ v : alloc.vec.Vec aspis_core.field.QM31,
      words.val[26]! = .Secure v ∧ 2 ^ 20 ≤ v.val.length)
    (salts : host_commitment.PrivateSalts) (d1 : PModel.Input)
    (hmodel : ∀ u, u < 2 ^ 18 → fibreModelBytes words lanes u = d1.payload u)
    (hsalt : PrivateSaltsMatchesModel salts d1)
    (initLeaves : alloc.vec.Vec (Array U8 32#usize)) (hinitLen : initLeaves.val.length = 2 ^ 18) :
    let dm := alloc.vec.Vec.deref_mut initLeaves
    ∃ tree : multiproof.BinaryTree,
      tree.levels.val.length = 19 ∧
      (∀ lv, lv < 19 → (tree.levels.val[lv]!).val.length = 2 ^ (18 - lv)) ∧
      (∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
        (tree.levels.val[lv]!).val[j]! = sourceState (PModel.foldRow x H d1 lv j)) ∧
      (tree.levels.val[18]!).val = [sourceState (PModel.foldRow x H d1 18 0)] ∧
      ∀ {A : Type} (cont : Option multiproof.BinaryTree → Program Bytes State (Result A)),
        (eval H (saltedLeavesProgram 113#u8 lanes words salts dm.1 fun leafSlice =>
          binaryTreeNewProgram (dm.2 leafSlice) cont)).1 =
          ((List.range (2 ^ 18)).map (fun i =>
            (frameAddress x (.leaf 0x71 (d1.payload i) (d1.salt i)),
             PModel.leafWord x H d1 i)) ++
          ((List.range 18).flatMap fun lv =>
            (List.range (PModel.width 18 (lv + 1))).map fun j =>
              (frameAddress x (.node (PModel.foldRow x H d1 lv (2 * j))
                (PModel.foldRow x H d1 lv (2 * j + 1))),
               PModel.foldRow x H d1 (lv + 1) j))) ++
          (eval H (cont (some tree))).1 ∧
        (eval H (saltedLeavesProgram 113#u8 lanes words salts dm.1 fun leafSlice =>
          binaryTreeNewProgram (dm.2 leafSlice) cont)).2 =
          (eval H (cont (some tree))).2 := by
  dsimp only
  let dm := alloc.vec.Vec.deref_mut initLeaves
  have hdm1 : dm.1.val = initLeaves.val := rfl
  have hdm2 : ∀ s : Slice (Array U8 32#usize), (dm.2 s).val = s.val := fun _ => rfl
  have hpay := fibre_payload_matches_model_c1 platform lanes words hlenLanes hwlen
    hbase_lane hsec_lane hbase_word hsec_word d1 hmodel
  have hbind : CpsBindLaw H (fun {_} cont =>
      saltedLeavesProgram 113#u8 lanes words salts dm.1 fun leafSlice =>
        binaryTreeNewProgram (dm.2 leafSlice) cont) :=
    cps_bind_law_comp H
      (fun {_} k => saltedLeavesProgram 113#u8 lanes words salts dm.1 k)
      (fun leafSlice {_} k => binaryTreeNewProgram (dm.2 leafSlice) k)
      (salted_leaves_bind_law H 113#u8 lanes words salts dm.1)
      (fun leafSlice => binary_tree_new_bind_law H (dm.2 leafSlice))
  have htag : sourceByte 113#u8 = 0x71 := rfl
  let expectedReads :=
    (List.range (2 ^ 18)).map (fun i =>
      (frameAddress x (.leaf 0x71 (d1.payload i) (d1.salt i)),
       PModel.leafWord x H d1 i)) ++
    ((List.range 18).flatMap fun lv =>
      (List.range (PModel.width 18 (lv + 1))).map fun j =>
        (frameAddress x (.node (PModel.foldRow x H d1 lv (2 * j))
          (PModel.foldRow x H d1 lv (2 * j + 1))),
         PModel.foldRow x H d1 (lv + 1) j))
  have hreads : ∀ (cont : Option multiproof.BinaryTree → Program Bytes State (Result Unit)),
      ∃ out : Option multiproof.BinaryTree,
        (∃ tree : multiproof.BinaryTree, out = some tree ∧
          tree.levels.val.length = 19 ∧
          (∀ lv, lv < 19 → (tree.levels.val[lv]!).val.length = 2 ^ (18 - lv)) ∧
          (∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
            (tree.levels.val[lv]!).val[j]! = sourceState (PModel.foldRow x H d1 lv j)) ∧
          (tree.levels.val[18]!).val = [sourceState (PModel.foldRow x H d1 18 0)]) ∧
        (eval H (saltedLeavesProgram 113#u8 lanes words salts dm.1 fun leafSlice =>
          binaryTreeNewProgram (dm.2 leafSlice) cont)).1 =
          expectedReads ++ (eval H (cont out)).1 := by
    intro cont
    obtain ⟨leaves', hlen', hget', hleavesEval⟩ :=
      salted_leaves_loop_whole_eq platform H x 113#u8 lanes words salts d1 hpay hsalt
        (2 ^ 18) dm.1 0#usize
        (fun leafSlice => binaryTreeNewProgram (dm.2 leafSlice) cont)
        (by rw [hdm1]; exact hinitLen) (by simp)
    have hrow0 : ∀ j, j < 2 ^ 18 →
        (dm.2 leaves').val[j]! = sourceState (PModel.leafWord x H d1 j) := by
      intro j hj
      have h0 := hget' j hj
      have h0u : (0#usize).val = 0 := rfl
      have hcond : (0#usize).val ≤ j ∧ j < (0#usize).val + 2 ^ 18 := by omega
      rw [if_pos hcond, htag] at h0
      rw [hdm2]
      exact h0
    obtain ⟨tree, hlenTree, hallLen, hallRow, hrootVec, htreeCps⟩ :=
      binary_tree_new_all_levels_cps_eq platform H x (PModel.leafWord x H d1)
        (dm.2 leaves') (by rw [hdm2]; exact hlen') hrow0
    have hallFold : ∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
        (tree.levels.val[lv]!).val[j]! = sourceState (PModel.foldRow x H d1 lv j) := by
      intro lv hlv j hj
      rw [hallRow lv hlv j hj, iterNodeRow_eq_foldRow]
    have hrootFold : (tree.levels.val[18]!).val = [sourceState (PModel.foldRow x H d1 18 0)] := by
      rw [hrootVec, iterNodeRow_eq_foldRow]
    refine ⟨some tree, ⟨tree, rfl, hlenTree, hallLen, hallFold, hrootFold⟩, ?_⟩
    have htreeEval := (htreeCps cont).1
    have hleaf_eq :
        (List.range' (0#usize).val (2 ^ 18)).map (fun j =>
          (frameAddress x (.leaf (sourceByte 113#u8) (d1.payload j) (d1.salt j)),
           H (frameAddress x (.leaf (sourceByte 113#u8) (d1.payload j) (d1.salt j))))) =
        (List.range (2 ^ 18)).map (fun j =>
          (frameAddress x (.leaf 0x71 (d1.payload j) (d1.salt j)),
           PModel.leafWord x H d1 j)) := by
      rw [show (0#usize).val = 0 from rfl, ← List.range_eq_range', htag]
      rfl
    have hiter : ∀ lv j, iterNodeRow x H (PModel.leafWord x H d1) lv j = PModel.foldRow x H d1 lv j :=
      iterNodeRow_eq_foldRow x H d1
    have hlen_dm : dm.1.len.val = 2 ^ 18 := by
      simpa [Slice.len, hdm1] using hinitLen
    unfold saltedLeavesProgram
    rw [hlen_dm, hleavesEval, htreeEval, hleaf_eq]
    simp only [expectedReads, hiter, List.append_assoc]
  obtain ⟨out0, ⟨tree, rfl, hlen', hallLen', hallFold', hrootFold'⟩, hall⟩ :=
    cps_exists_reads_to_eval_eq H _ hbind _ expectedReads hreads
  exact ⟨tree, hlen', hallLen', hallFold', hrootFold', hall⟩

/-- Stage 6 C2 tree with ALL 19 levels matching
`PModel.foldRow x (Semantic.c2Hash H) d2 lv j` (`iterNodeRow`), lifted to BOTH `.1` and `.2`. -/
theorem stage6_c2_tree_all_levels_cps_eq (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (hlenLanes : lanes.val.length = 2) (hwlen : 2 ≤ words.val.length)
    (hsec_lane : ∀ j, j < 2 → 26 ≤ lanes.val[j]!.val)
    (hsec_word : ∀ j, j < 2 → ∃ v : alloc.vec.Vec aspis_core.field.QM31,
      words.val[j]! = .Secure v ∧ 2 ^ 20 ≤ v.val.length)
    (salts : host_commitment.PrivateSalts) (d2 : PModel.Input)
    (hmodel : ∀ u, u < 2 ^ 18 → fibreModelBytes words lanes u = d2.payload u)
    (hsalt : PrivateSaltsMatchesModel salts d2)
    (initLeaves : alloc.vec.Vec (Array U8 32#usize)) (hinitLen : initLeaves.val.length = 2 ^ 18) :
    let dm := alloc.vec.Vec.deref_mut initLeaves
    ∃ tree : multiproof.BinaryTree,
      tree.levels.val.length = 19 ∧
      (∀ lv, lv < 19 → (tree.levels.val[lv]!).val.length = 2 ^ (18 - lv)) ∧
      (∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
        (tree.levels.val[lv]!).val[j]! =
          sourceState (iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) lv j)) ∧
      (tree.levels.val[18]!).val = [sourceState (Semantic.root x H d2 18)] ∧
      ∀ {A : Type} (cont : Option multiproof.BinaryTree → Program Bytes State (Result A)),
        (eval H (saltedLeavesProgram 241#u8 lanes words salts dm.1 fun leafSlice =>
          binaryTreeNewProgram (dm.2 leafSlice) cont)).1 =
          (eval H (c2Code3 x d2 18)).1 ++ (eval H (cont (some tree))).1 ∧
        (eval H (saltedLeavesProgram 241#u8 lanes words salts dm.1 fun leafSlice =>
          binaryTreeNewProgram (dm.2 leafSlice) cont)).2 =
          (eval H (cont (some tree))).2 := by
  dsimp only
  let dm := alloc.vec.Vec.deref_mut initLeaves
  have hdm1 : dm.1.val = initLeaves.val := rfl
  have hdm2 : ∀ s : Slice (Array U8 32#usize), (dm.2 s).val = s.val := fun _ => rfl
  have hpay := fibre_payload_matches_model_c2 platform lanes words hlenLanes hwlen
    hsec_lane hsec_word d2 hmodel
  have hbind : CpsBindLaw H (fun {_} cont =>
      saltedLeavesProgram 241#u8 lanes words salts dm.1 fun leafSlice =>
        binaryTreeNewProgram (dm.2 leafSlice) cont) :=
    cps_bind_law_comp H
      (fun {_} k => saltedLeavesProgram 241#u8 lanes words salts dm.1 k)
      (fun leafSlice {_} k => binaryTreeNewProgram (dm.2 leafSlice) k)
      (salted_leaves_bind_law H 241#u8 lanes words salts dm.1)
      (fun leafSlice => binary_tree_new_bind_law H (dm.2 leafSlice))
  have htag : sourceByte 241#u8 = 0xf1 := rfl
  have hreads : ∀ (cont : Option multiproof.BinaryTree → Program Bytes State (Result Unit)),
      ∃ out : Option multiproof.BinaryTree,
        (∃ tree : multiproof.BinaryTree, out = some tree ∧
          tree.levels.val.length = 19 ∧
          (∀ lv, lv < 19 → (tree.levels.val[lv]!).val.length = 2 ^ (18 - lv)) ∧
          (∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
            (tree.levels.val[lv]!).val[j]! =
              sourceState (iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) lv j)) ∧
          (tree.levels.val[18]!).val = [sourceState (Semantic.root x H d2 18)]) ∧
        (eval H (saltedLeavesProgram 241#u8 lanes words salts dm.1 fun leafSlice =>
          binaryTreeNewProgram (dm.2 leafSlice) cont)).1 =
          (eval H (c2Code3 x d2 18)).1 ++ (eval H (cont out)).1 := by
    intro cont
    obtain ⟨leaves', hlen', hget', hleavesEval⟩ :=
      salted_leaves_loop_whole_eq platform H x 241#u8 lanes words salts d2 hpay hsalt
        (2 ^ 18) dm.1 0#usize
        (fun leafSlice => binaryTreeNewProgram (dm.2 leafSlice) cont)
        (by rw [hdm1]; exact hinitLen) (by simp)
    have hrow0 : ∀ j, j < 2 ^ 18 →
        (dm.2 leaves').val[j]! = sourceState (PModel.leafWord x (Semantic.c2Hash H) d2 j) := by
      intro j hj
      have h0 := hget' j hj
      have h0u : (0#usize).val = 0 := rfl
      have hcond : (0#usize).val ≤ j ∧ j < (0#usize).val + 2 ^ 18 := by omega
      rw [if_pos hcond, htag] at h0
      rw [hdm2]
      have hc2leaf : Semantic.c2Address (frameAddress x (.leaf 0x71 (d2.payload j) (d2.salt j))) =
          frameAddress x (.leaf 0xf1 (d2.payload j) (d2.salt j)) := rfl
      simpa [PModel.leafWord, Semantic.c2Hash, hc2leaf] using h0
    obtain ⟨tree, hlenTree, hallLen, hallRow, hrootVec, htreeCps⟩ :=
      binary_tree_new_all_levels_cps_eq platform H x (PModel.leafWord x (Semantic.c2Hash H) d2)
        (dm.2 leaves') (by rw [hdm2]; exact hlen') hrow0
    have hiter_c2 : ∀ l j,
        iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) l j =
          PModel.foldRow x (Semantic.c2Hash H) d2 l j := by
      intro l
      induction l with
      | zero => intro _; rfl
      | succ l ih =>
        intro j
        simp only [iterNodeRow, PModel.foldRow]
        have hfun : iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) l =
            PModel.foldRow x (Semantic.c2Hash H) d2 l := funext ih
        rw [hfun]
        rfl
    have hrootSem : (tree.levels.val[18]!).val = [sourceState (Semantic.root x H d2 18)] := by
      rw [hrootVec, hiter_c2]
      rfl
    refine ⟨some tree, ⟨tree, rfl, hlenTree, hallLen, hallRow, hrootSem⟩, ?_⟩
    -- Use stage6_c2_tree_whole_eq on the exact same program with cont = fun _ => .done (ok ())
    -- and match .1 directly via hleavesEval + htreeCps
    have htreeEval := (htreeCps cont).1
    have hwhole := stage6_c2_tree_whole_eq platform H x lanes words salts d2 hpay hsalt
      initLeaves hinitLen (fun _ => .done (ok ()))
    obtain ⟨_, _, _, hwholeReads⟩ := hwhole
    have htreeNil := (htreeCps (fun _ => .done (ok ()))).1
    have hleavesNil :=
      salted_leaves_loop_whole_eq platform H x 241#u8 lanes words salts d2 hpay hsalt
        (2 ^ 18) dm.1 0#usize
        (fun leafSlice => binaryTreeNewProgram (dm.2 leafSlice) (fun _ => .done (ok ())))
        (by rw [hdm1]; exact hinitLen) (by simp)
    obtain ⟨leaves0, hlen0, hget0, hleavesNilEval⟩ := hleavesNil
    have hrow0_nil : ∀ j, j < 2 ^ 18 →
        (dm.2 leaves0).val[j]! = sourceState (PModel.leafWord x (Semantic.c2Hash H) d2 j) := by
      intro j hj
      have h0 := hget0 j hj
      have h0u : (0#usize).val = 0 := rfl
      have hcond : (0#usize).val ≤ j ∧ j < (0#usize).val + 2 ^ 18 := by omega
      rw [if_pos hcond, htag] at h0
      rw [hdm2]
      have hc2leaf : Semantic.c2Address (frameAddress x (.leaf 0x71 (d2.payload j) (d2.salt j))) =
          frameAddress x (.leaf 0xf1 (d2.payload j) (d2.salt j)) := rfl
      simpa [PModel.leafWord, Semantic.c2Hash, hc2leaf] using h0
    obtain ⟨_, _, _, _, _, htreeCps0⟩ :=
      binary_tree_new_all_levels_cps_eq platform H x (PModel.leafWord x (Semantic.c2Hash H) d2)
        (dm.2 leaves0) (by rw [hdm2]; exact hlen0) hrow0_nil
    have hlen_dm : dm.1.len.val = 2 ^ 18 := by
      simpa [Slice.len, hdm1] using hinitLen
    have hc2prefix :
        ((List.range' (0#usize).val (2 ^ 18)).map fun j =>
          (frameAddress x (.leaf (sourceByte 241#u8) (d2.payload j) (d2.salt j)),
           H (frameAddress x (.leaf (sourceByte 241#u8) (d2.payload j) (d2.salt j))))) ++
        ((List.range 18).flatMap fun lv =>
          (List.range (PModel.width 18 (lv + 1))).map fun j =>
            (frameAddress x (.node
              (iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) lv (2 * j))
              (iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) lv (2 * j + 1))),
             iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) (lv + 1) j)) =
        (eval H (c2Code3 x d2 18)).1 := by
      have h1 : (eval H (saltedLeavesProgram 241#u8 lanes words salts dm.1 fun leafSlice =>
          binaryTreeNewProgram (dm.2 leafSlice) (fun _ => .done (ok ())))).1 =
          (eval H (c2Code3 x d2 18)).1 := by
        simpa [eval] using hwholeReads
      rw [← h1]
      unfold saltedLeavesProgram
      rw [hlen_dm, hleavesNilEval, (htreeCps0 (fun _ => .done (ok ()))).1]
      simp [eval]
    unfold saltedLeavesProgram
    rw [hlen_dm, hleavesEval, htreeEval, ← List.append_assoc, hc2prefix]
  obtain ⟨out0, ⟨tree, rfl, hlen', hallLen', hallRow', hrootSem'⟩, hall⟩ :=
    cps_exists_reads_to_eval_eq H _ hbind _ (eval H (c2Code3 x d2 18)).1 hreads
  exact ⟨tree, hlen', hallLen', hallRow', hrootSem', hall⟩

/-! ## 4. Constructing `CommitmentValuesMatch` from All-Levels Tree Equality -/

/-- Pure VALUE constructor for `CommitmentValuesMatch` (matching `PTOP.R2L.S8.CommitmentValuesMatch`)
from all-19-levels tree equality (`stage5_c1_tree_all_levels_cps_eq` / `stage6_c2_tree_all_levels_cps_eq`). -/
theorem commitment_values_match_of_all_levels
    (cc : host_commitment.Commitment)
    (es : List SEvent) (t : PVSim.Round23.Provenance.Tree) (lanes : List Usize)
    (salts : host_commitment.PrivateSalts)
    (rowFn : Nat → Nat → State)
    (hlanes : cc.lanes.val = lanes)
    (hwords : cc.words.val.length = lanes.length)
    (hpay : ∀ u : Nat, u < 2 ^ 18 →
      fibreModelBytes (alloc.vec.Vec.deref cc.words) (alloc.vec.Vec.deref cc.lanes) u =
        ((leafData8 es t u).map OpenedLeaf8.payload).getD [])
    (hsalts_some : cc.private_salts = some salts)
    (hsalts_len : salts.val.length = 2 ^ 18)
    (hsalts_eq : ∀ u : Nat, u < 2 ^ 18 →
      salts.val[u]! = sourceState (((leafData8 es t u).map OpenedLeaf8.salt).getD zero))
    (hlevels_len : cc.tree.levels.val.length = 19)
    (hlevel_len : ∀ l : Nat, l < 19 → (cc.tree.levels.val[l]!).val.length = 2 ^ (18 - l))
    (hnode_row : ∀ l : Nat, l < 19 → ∀ i : Nat, i < 2 ^ (18 - l) →
      (cc.tree.levels.val[l]!).val[i]! = sourceState (rowFn l i))
    (hnode_es : ∀ l : Nat, l < 19 → ∀ i : Nat, i < 2 ^ (18 - l) →
      (nodeData8 es t l i).getD zero = rowFn l i) :
    CommitmentValuesMatch cc es t lanes :=
  { lanes_eq := hlanes
    words_len := hwords
    fibre_payload_eq := hpay
    salts_eq := ⟨salts, hsalts_some, hsalts_len, hsalts_eq⟩
    tree_levels_len := hlevels_len
    tree_level_len := hlevel_len
    tree_node_eq := fun l hl i hi => by
      rw [hnode_es l hl i hi]
      exact hnode_row l hl i hi }

#print axioms binary_tree_new_loop_all_levels_eq
#print axioms binary_tree_new_all_levels_cps_eq
#print axioms stage5_c1_tree_all_levels_cps_eq
#print axioms stage6_c2_tree_all_levels_cps_eq
#print axioms commitment_values_match_of_all_levels

end PTOP.R2L.S57
end
