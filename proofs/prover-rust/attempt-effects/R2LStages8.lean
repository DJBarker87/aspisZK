import R2LStages6

noncomputable section
namespace PTOP.R2L.Stages
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_core.state_only_private_merkle
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Exits
set_option autoImplicit false
set_option maxHeartbeats 800000

/-! ## Named arithmetic transport facts for Stage 8 -/

/-- Named fact (not yet proved by packages 2, 4, 5a, or 5c): for every fibre `u < 2^18`,
the 128-byte folded leaf payload computed by `prover.folded_leaves_loop0_loop0` (for `u < 2^16`)
or zero-filled (for `u ≥ 2^16`) matches the model's folded leaf payload `d.payload u.val`. -/
def FoldedLeafBytesMatchModel (word : Slice aspis_core.field.wide_exact.WideExact)
    (d : PModel.Input) : Prop :=
  ∀ (u : Usize), u.val < 2 ^ 18 →
    ∃ values1 : Array U8 128#usize,
      (if u < Usize.wrapping_shl 1#usize 16#u32 then
          prover.folded_leaves_loop0_loop0 word u (Array.repeat 128#usize 0#u8) 0#usize
        else ok (Array.repeat 128#usize 0#u8)) = ok values1 ∧
      values1.val.map sourceByte = d.payload u.val

/-- Named fact (not yet proved by packages 2, 4, 5a, or 5c): the pure post-scan step
`queriesPostStep` in `transcript.Transcript.queries` selects the same transcript state and
accept/exhaust outcome as `QueryReceipt5.outcome` (`scanPairs5`) on the 8 received `(squeeze, advance)`
pairs. -/
def QueriesPostStepMatchesModel (H : Hash) (s : State) (payload : Bytes)
    (blocks15 blocks16 : Array (Array U8 32#usize) 8#usize) : Prop :=
  let q := queryAnswers5 H s payload
  ∃ (res : core.result.Result (Array U32 22#usize) verifier.Error)
    (trOut : transcript.Transcript Hash),
    queriesPostStep { state := sourceState q.absorbed, hash := H } blocks15 blocks16 =
      ok (res, trOut) ∧
    match q.outcome with
    | .exhausted _ => ∃ e, res = .Err e
    | .accepted _ sel => (∃ qs, res = .Ok qs) ∧ trOut = { state := sourceState sel, hash := H }

/-! ## Stage 8 folded Merkle tree (`foldedLeavesProgram` + `binaryTreeNewProgram` = `foldedTreeCode6`) -/

private theorem usize_add_one_val8 (_platform : I1.PlatformWord64) (u : Usize)
    (hu : u.val + 1 < 2 ^ 32) :
    (Usize.wrapping_add u 1#usize).val = u.val + 1 :=
  PlatformWord.usize_wrapping_add_one u hu

private theorem foldedAddress6_leaf71 (x : Public) (p : Bytes) (s : State) :
    foldedAddress6 (frameAddress x (.leaf 0x71 p s)) =
      frameAddress x (.leaf 0x72 p s) := rfl

private theorem foldedAddress6_node (x : Public) (l r : State) :
    foldedAddress6 (frameAddress x (.node l r)) =
      frameAddress x (.node l r) := rfl

private theorem iterNodeRow_folded_eq_foldRow (x : Public) (H : Hash) (d : PModel.Input) :
    ∀ l j, iterNodeRow x H (PModel.leafWord x (foldedHash6 H) d) l j =
      PModel.foldRow x (foldedHash6 H) d l j
  | 0, _ => rfl
  | l + 1, j => by
    simp only [iterNodeRow, PModel.foldRow]
    have ih : iterNodeRow x H (PModel.leafWord x (foldedHash6 H) d) l =
        PModel.foldRow x (foldedHash6 H) d l := by
      funext k; exact iterNodeRow_folded_eq_foldRow x H d l k
    rw [ih]
    simp only [PModel.parentRow, foldedHash6, foldedAddress6_node]

private abbrev Digest32Arr8 := Array U8 32#usize

/-- Whole folded-leaf loop (`foldedLeavesLoopProgram`): emits the exact `n` leaf queries with
tag `0x72` (`114#u8`) and appends the `n` leaf hashes to `leaves`. -/
theorem stage8_folded_leaves_loop_whole_eq {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (x : Public)
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts) (d : PModel.Input)
    (hpay : FoldedLeafBytesMatchModel word d)
    (hsalt : PrivateSaltsMatchesModel salts d)
    (n : Nat) (leaves : alloc.vec.Vec Digest32Arr8) (u : Usize)
    (cont : alloc.vec.Vec Digest32Arr8 → Program Bytes State (Result A))
    (hub : u.val + n ≤ 2 ^ 18)
    (hlen : leaves.val.length + n ≤ 2 ^ 18) :
    ∃ leaves' : alloc.vec.Vec Digest32Arr8,
      leaves'.val = leaves.val ++
        (List.range' u.val n).map (fun i =>
          sourceState (H (frameAddress x (.leaf 0x72 (d.payload i) (d.salt i))))) ∧
      (eval H (foldedLeavesLoopProgram word salts n leaves u cont)).1 =
        (List.range' u.val n).map (fun i =>
          let addr := frameAddress x (.leaf 0x72 (d.payload i) (d.salt i))
          (addr, H addr)) ++ (eval H (cont leaves')).1 := by
  induction n generalizing leaves u with
  | zero =>
    exact ⟨leaves, by simp [List.range'], by simp [foldedLeavesLoopProgram, List.range']⟩
  | succ m ih =>
    have hu : u.val < 2 ^ 18 := by omega
    obtain ⟨values1, hvals, hbytes⟩ := hpay u hu
    have hsg := hsalt u hu
    have htag : sourceByte 114#u8 = 0x72 := rfl
    have hlt_push : leaves.val.length < Usize.max := by
      have := PlatformWord.usize_max_ge
      omega
    let leafH := sourceState (H (frameAddress x (.leaf 0x72 (d.payload u.val) (d.salt u.val))))
    obtain ⟨leaves1, hpush, hleaves1val⟩ :=
      I2.spec_to_ok29 (alloc.vec.Vec.push_spec leaves leafH hlt_push)
    have hstep : (Usize.wrapping_add u 1#usize).val = u.val + 1 :=
      usize_add_one_val8 platform u (by omega)
    obtain ⟨leaves', hleaves'val, heval'⟩ :=
      ih leaves1 (Usize.wrapping_add u 1#usize) (by omega) (by rw [hleaves1val]; simp; omega)
    refine ⟨leaves', ?_, ?_⟩
    · rw [hleaves'val, hleaves1val, hstep, List.range'_succ]
      simp [leafH, List.append_assoc]
    · unfold foldedLeavesLoopProgram
      dsimp only
      rw [hvals, result_program_ok, hsg, result_program_ok]
      rw [stage5_leaf_hash_queries_eq H x 114#u8 (Array.to_slice values1) (d.salt u.val)]
      have hsl : (Array.to_slice values1).val.map sourceByte = d.payload u.val := by
        simpa [Array.to_slice, Slice.from_val] using hbytes
      simp only [htag, hsl]
      rw [hpush, result_program_ok, heval', hstep, List.range'_succ]
      simp [List.cons_append]

private theorem bodyEvents3_folded_reads_eq (x : Public) (H : Hash) (d : PModel.Input) :
    sreads x (bodyEvents3 x (foldedHash6 H) d 18) =
      (List.range (PModel.width 18 0)).map (fun i =>
        (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i)), PModel.leafWord x (foldedHash6 H) d i)) ++
      ((List.range 18).flatMap fun lv =>
        (List.range (PModel.width 18 (lv + 1))).map fun j =>
          (frameAddress x (.node (PModel.foldRow x (foldedHash6 H) d lv (2 * j))
            (PModel.foldRow x (foldedHash6 H) d lv (2 * j + 1))),
           PModel.foldRow x (foldedHash6 H) d (lv + 1) j)) := by
  have hclosed : ∀ k, k ≤ 18 →
      sreads x (PModel.closed x (foldedHash6 H) d 18 (PModel.foldRow x (foldedHash6 H) d 18 0) k) =
        (List.range (PModel.width 18 0)).map (fun i =>
          (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i)), PModel.leafWord x (foldedHash6 H) d i)) ++
        ((List.range k).flatMap fun lv =>
          (List.range (PModel.width 18 (lv + 1))).map fun j =>
            (frameAddress x (.node (PModel.foldRow x (foldedHash6 H) d lv (2 * j))
              (PModel.foldRow x (foldedHash6 H) d lv (2 * j + 1))),
             PModel.foldRow x (foldedHash6 H) d (lv + 1) j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [PModel.closed, List.range_zero, List.flatMap_nil, List.append_nil]
      exact leaf_reads x (foldedHash6 H) d 18 (PModel.foldRow x (foldedHash6 H) d 18 0)
    | succ m ih =>
      intro hm
      rw [PModel.closed_succ, sreads_append, ih (by omega), node_reads3, List.range_succ,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.append_assoc]
      rfl
  rw [bodyEvents3, sreads_append, hclosed 18 (by omega)]
  simp [sreads, SEvent.erase]

/-- Whole Stage 8 folded Merkle tree equality: `foldedLeavesProgram` + `binaryTreeNewProgram`
emits the EXACT same oracle query list as `(eval H (foldedTreeCode6 x d 18)).1` AND produces the
exact folded root `foldedRoot6 x H d 18`. -/
theorem stage8_folded_tree_whole_eq {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (x : Public)
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts) (d : PModel.Input)
    (hpay : FoldedLeafBytesMatchModel word d)
    (hsalt : PrivateSaltsMatchesModel salts d)
    (cont : Option multiproof.BinaryTree → Program Bytes State (Result A)) :
    ∃ tree : multiproof.BinaryTree,
      tree.levels.val.length = 19 ∧
      (tree.levels.val[18]!).val = [sourceState (foldedRoot6 x H d 18)] ∧
      (eval H (foldedLeavesProgram word salts fun leaves =>
        binaryTreeNewProgram leaves cont)).1 =
        (eval H (foldedTreeCode6 x d 18)).1 ++ (eval H (cont (some tree))).1 := by
  have hshl : (Usize.wrapping_shl 1#usize 18#u32).val = 2 ^ 18 := by
    rw [PlatformWord.usize_wrapping_shl_val 1#usize 18#u32 (by decide) (by decide)]
    decide
  have h0u : (0#usize).val = 0 := rfl
  let cap := alloc.vec.Vec.with_capacity (Array U8 32#usize) (Usize.wrapping_shl 1#usize 18#u32)
  have hcap : cap.val = [] := rfl
  obtain ⟨leaves', hleaves'val, hleavesEval⟩ :=
    stage8_folded_leaves_loop_whole_eq platform H x word salts d hpay hsalt
      (2 ^ 18) cap 0#usize (fun leaves => binaryTreeNewProgram leaves cont)
      (by omega) (by rw [hcap]; simp)
  have hleaves'list : leaves'.val = (List.range (2 ^ 18)).map (fun i =>
      sourceState (PModel.leafWord x (foldedHash6 H) d i)) := by
    rw [hleaves'val, hcap, List.nil_append, h0u, ← List.range_eq_range']
    apply List.map_congr_left
    intro i _
    simp only [PModel.leafWord, foldedHash6, foldedAddress6_leaf71]
  have hlen' : leaves'.val.length = 2 ^ 18 := by
    rw [hleaves'list, List.length_map, List.length_range]
  have hrow0 : ∀ j, j < 2 ^ 18 →
      leaves'.val[j]! = sourceState (PModel.leafWord x (foldedHash6 H) d j) := by
    intro j hj
    rw [hleaves'list, getElem!_pos _ _ (by rw [List.length_map, List.length_range]; exact hj),
        List.getElem_map, List.getElem_range]
  obtain ⟨tree, hlenTree, hrootVec, htreeEval⟩ :=
    binary_tree_new_whole_eq platform H x (PModel.leafWord x (foldedHash6 H) d)
      leaves' hlen' hrow0 cont
  refine ⟨tree, hlenTree, ?_, ?_⟩
  · rw [hrootVec, iterNodeRow_folded_eq_foldRow]
    rfl
  · unfold foldedLeavesProgram
    dsimp only
    rw [hshl, hleavesEval, htreeEval]
    simp only [h0u, ← List.range_eq_range', iterNodeRow_folded_eq_foldRow]
    rw [foldedTreeCode6_eval, ← folded_reads6, bodyEvents3_folded_reads_eq x H d,
        List.map_append, List.map_map, List.map_flatMap, List.append_assoc]
    have hw0 : PModel.width 18 0 = 2 ^ 18 := rfl
    rw [hw0]
    refine congrArg₂ List.append ?_ (congrArg₂ List.append ?_ rfl)
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_def, foldedAddress6_leaf71, PModel.leafWord, foldedHash6]
    · apply List.flatMap_congr
      intro lv _
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_def, foldedAddress6_node]

/-! ## Stage 8 row 31 (`transcriptQueriesProgram` = `queryCode5`'s exact 17 oracle reads) -/

private theorem array8_update_ok (a : Array (Array U8 32#usize) 8#usize) (i : Usize)
    (v : Array U8 32#usize) (hi : i.val < 8) :
    ∃ a1 : Array (Array U8 32#usize) 8#usize,
      Array.update a i v = ok a1 ∧ a1.val = a.val.set i.val v := by
  obtain ⟨a1, h1, hval⟩ := I2.spec_to_ok29 (Array.update_spec a i v (by simpa [Array.length] using hi))
  exact ⟨a1, h1, by simp [hval]⟩

private theorem array8_index_ok (a : Array (Array U8 32#usize) 8#usize) (i : Usize)
    (hi : i.val < 8) :
    Array.index_usize a i = ok a.val[i.val]! := by
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Array.index_usize_spec a i (by simpa [Array.length] using hi))
  rw [hx, hval, getElem!_pos a.val i.val (by rw [a.property]; exact hi)]

private theorem array8_index_mut_0_ok (a : Array (Array U8 32#usize) 8#usize) :
    ∃ im : Array U8 32#usize × (Array U8 32#usize → Array (Array U8 32#usize) 8#usize),
      Array.index_mut_usize a 0#usize = ok im ∧
      ∀ v, (im.2 v).val = a.val.set 0 v := by
  obtain ⟨im, h1, _, hback⟩ :=
    I2.spec_to_ok29 (Array.index_mut_usize_spec a 0#usize (by simp [Array.length]))
  refine ⟨im, h1, fun v => ?_⟩
  rw [hback]
  simp

/-- Whole Stage 8 row 31 query scanner: for EVERY oracle `H`, state `s`, and `payload` of length
`< 2^32`, `transcriptQueriesProgram` emits the EXACT 17 oracle reads of
`(eval H (queryCode5 s (payload.val.map sourceByte))).1` (1 absorb + 8 sequential
`(squeeze, advance)` pairs), with ZERO arithmetic transport needed for the 17 reads. -/
theorem stage8_row31_queries_17_reads_eq {A : Type} (_platform : I1.PlatformWord64)
    (H : Hash) (s : State) (payload : Slice U8) (hlen : payload.val.length < 2 ^ 32)
    (next : (core.result.Result (Array U32 22#usize) verifier.Error) × transcript.Transcript Hash →
      Program Bytes State (Result A)) :
    ∃ (blocks15 blocks16 : Array (Array U8 32#usize) 8#usize),
      (eval H (transcriptQueriesProgram { state := sourceState s, hash := H } 31#u8 payload next)).1 =
        (eval H (queryCode5 s (payload.val.map sourceByte))).1 ++
          (eval H (resultProgram
            (queriesPostStep { state := sourceState (queryAnswers5 H s (payload.val.map sourceByte)).absorbed, hash := H }
              blocks15 blocks16) next)).1 := by
  have hcast : (UScalar.cast .U32 (Slice.len payload)).val = payload.val.length := by
    simpa [Slice.len] using PlatformWord.cast_usize_to_u32_val (Slice.len payload) (by simpa [Slice.len] using hlen)
  have hrow : sourceByte (U8.wrapping_add 160#u8 31#u8) = ⟨(0xa0 + 31) % 256, by omega⟩ := rfl
  have habsorb : digestAddress (transcriptAbsorbParts (sourceState s) 31#u8 payload) =
      (OpeningFrame5.absorb s 31 (payload.val.map sourceByte)).address := by
    rw [transcript_absorb_model_address, u32_le_bytes, hcast, hrow]
    simp only [AspisV8R19.DuplexFrames.absorb, OpeningFrame5.address, List.length_map,
      List.append_assoc]
  have hsq : ∀ a : State, duplexSqueezeAddr (sourceState a) = (OpeningFrame5.squeeze a).address := by
    intro a; simp only [duplexSqueezeAddr, sourceState_bytes]; rfl
  have hadv : ∀ a : State, duplexAdvanceAddr (sourceState a) = (OpeningFrame5.advance a).address := by
    intro a; simp only [duplexAdvanceAddr, sourceState_bytes]; rfl
  let p := payload.val.map sourceByte
  let u0 := H (OpeningFrame5.absorb s 31 p).address
  let sq0 := H (OpeningFrame5.squeeze u0).address
  let u1 := H (OpeningFrame5.advance u0).address
  let sq1 := H (OpeningFrame5.squeeze u1).address
  let u2 := H (OpeningFrame5.advance u1).address
  let sq2 := H (OpeningFrame5.squeeze u2).address
  let u3 := H (OpeningFrame5.advance u2).address
  let sq3 := H (OpeningFrame5.squeeze u3).address
  let u4 := H (OpeningFrame5.advance u3).address
  let sq4 := H (OpeningFrame5.squeeze u4).address
  let u5 := H (OpeningFrame5.advance u4).address
  let sq5 := H (OpeningFrame5.squeeze u5).address
  let u6 := H (OpeningFrame5.advance u5).address
  let sq6 := H (OpeningFrame5.squeeze u6).address
  let u7 := H (OpeningFrame5.advance u6).address
  let sq7 := H (OpeningFrame5.squeeze u7).address
  let u8 := H (OpeningFrame5.advance u7).address
  let blocks0 := Array.repeat 8#usize (Array.repeat 32#usize 0#u8)
  obtain ⟨im, him, him_back⟩ := array8_index_mut_0_ok blocks0
  let blocks1 := im.2 (sourceState u1)
  have hb1_0 : blocks1.val[0]! = sourceState u1 := by
    rw [him_back, getElem!_pos _ _ (by simp [blocks0])]
    simp [blocks0]
  let blocks2 := im.2 (sourceState sq0)
  have h1 : (1#usize).val = 1 := rfl
  have h2 : (2#usize).val = 2 := rfl
  have h3 : (3#usize).val = 3 := rfl
  have h4 : (4#usize).val = 4 := rfl
  have h5 : (5#usize).val = 5 := rfl
  have h6 : (6#usize).val = 6 := rfl
  have h7 : (7#usize).val = 7 := rfl
  obtain ⟨blocks3, hu3, _⟩ := array8_update_ok blocks2 1#usize (sourceState sq1) (by omega)
  obtain ⟨blocks4, hu4, hb4v⟩ := array8_update_ok blocks1 1#usize (sourceState u2) (by omega)
  have hb4_1 : blocks4.val[1]! = sourceState u2 := by
    rw [hb4v, h1, getElem!_pos _ _ (by rw [List.length_set, blocks1.property]; decide)]
    exact List.getElem_set_self _
  obtain ⟨blocks5, hu5, _⟩ := array8_update_ok blocks3 2#usize (sourceState sq2) (by omega)
  obtain ⟨blocks6, hu6, hb6v⟩ := array8_update_ok blocks4 2#usize (sourceState u3) (by omega)
  have hb6_2 : blocks6.val[2]! = sourceState u3 := by
    rw [hb6v, h2, getElem!_pos _ _ (by rw [List.length_set, blocks4.property]; decide)]
    exact List.getElem_set_self _
  obtain ⟨blocks7, hu7, _⟩ := array8_update_ok blocks5 3#usize (sourceState sq3) (by omega)
  obtain ⟨blocks8, hu8, hb8v⟩ := array8_update_ok blocks6 3#usize (sourceState u4) (by omega)
  have hb8_3 : blocks8.val[3]! = sourceState u4 := by
    rw [hb8v, h3, getElem!_pos _ _ (by rw [List.length_set, blocks6.property]; decide)]
    exact List.getElem_set_self _
  obtain ⟨blocks9, hu9, _⟩ := array8_update_ok blocks7 4#usize (sourceState sq4) (by omega)
  obtain ⟨blocks10, hu10, hb10v⟩ := array8_update_ok blocks8 4#usize (sourceState u5) (by omega)
  have hb10_4 : blocks10.val[4]! = sourceState u5 := by
    rw [hb10v, h4, getElem!_pos _ _ (by rw [List.length_set, blocks8.property]; decide)]
    exact List.getElem_set_self _
  obtain ⟨blocks11, hu11, _⟩ := array8_update_ok blocks9 5#usize (sourceState sq5) (by omega)
  obtain ⟨blocks12, hu12, hb12v⟩ := array8_update_ok blocks10 5#usize (sourceState u6) (by omega)
  have hb12_5 : blocks12.val[5]! = sourceState u6 := by
    rw [hb12v, h5, getElem!_pos _ _ (by rw [List.length_set, blocks10.property]; decide)]
    exact List.getElem_set_self _
  obtain ⟨blocks13, hu13, _⟩ := array8_update_ok blocks11 6#usize (sourceState sq6) (by omega)
  obtain ⟨blocks14, hu14, hb14v⟩ := array8_update_ok blocks12 6#usize (sourceState u7) (by omega)
  have hb14_6 : blocks14.val[6]! = sourceState u7 := by
    rw [hb14v, h6, getElem!_pos _ _ (by rw [List.length_set, blocks12.property]; decide)]
    exact List.getElem_set_self _
  obtain ⟨blocks15, hu15, _⟩ := array8_update_ok blocks13 7#usize (sourceState sq7) (by omega)
  obtain ⟨blocks16, hu16, _⟩ := array8_update_ok blocks14 7#usize (sourceState u8) (by omega)
  refine ⟨blocks15, blocks16, ?_⟩
  have hi0 : Array.index_usize blocks1 0#usize = ok (sourceState u1) := by
    rw [array8_index_ok blocks1 0#usize (by simp), show (0#usize).val = 0 from rfl, hb1_0]
  have hi1 : Array.index_usize blocks4 1#usize = ok (sourceState u2) := by
    rw [array8_index_ok blocks4 1#usize (by omega), h1, hb4_1]
  have hi2 : Array.index_usize blocks6 2#usize = ok (sourceState u3) := by
    rw [array8_index_ok blocks6 2#usize (by omega), h2, hb6_2]
  have hi3 : Array.index_usize blocks8 3#usize = ok (sourceState u4) := by
    rw [array8_index_ok blocks8 3#usize (by omega), h3, hb8_3]
  have hi4 : Array.index_usize blocks10 4#usize = ok (sourceState u5) := by
    rw [array8_index_ok blocks10 4#usize (by omega), h4, hb10_4]
  have hi5 : Array.index_usize blocks12 5#usize = ok (sourceState u6) := by
    rw [array8_index_ok blocks12 5#usize (by omega), h5, hb12_5]
  have hi6 : Array.index_usize blocks14 6#usize = ok (sourceState u7) := by
    rw [array8_index_ok blocks14 6#usize (by omega), h6, hb14_6]
  unfold transcriptQueriesProgram queriesBodyProgram
  dsimp only [blocks0, blocks1, blocks2, u0, sq0, u1, sq1, u2, sq2, u3, sq3, u4, sq4, u5, sq5, u6, sq6, u7, sq7, u8, p] at *
  simp only [eval, habsorb, hsq, hadv]
  rw [him, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hi0, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hu3, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hu4, result_program_ok, hi1, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hu5, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hu6, result_program_ok, hi2, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hu7, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hu8, result_program_ok, hi3, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hu9, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hu10, result_program_ok, hi4, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hu11, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hu12, result_program_ok, hi5, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hu13, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hu14, result_program_ok, hi6, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hu15, result_program_ok]; simp only [eval, hsq, hadv]
  rw [hu16, result_program_ok]
  rw [queryCode5_eval]
  simp only [queryAnswers5, QueryReceipt5.reads, pairsAnswers5, Pair5.reads,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append]

private theorem salts_loop_const_cont_eq {A : Type} (platform : I1.PlatformWord64) (H : Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (ctx : Context)
    (tag : U8) (seed : State)
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hnonce : reserved.mask_nonce = sourceState ctx.nonce)
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hseed : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok (Array.to_slice (sourceState seed)))
    (tail : Program Bytes State (Result A)) :
    ∀ (n : Nat) (index : Usize) (salts : alloc.vec.Vec (Array U8 32#usize)),
      index.val + n ≤ 2 ^ 18 →
      salts.val.length + n ≤ 2 ^ 18 →
      (eval H (derivePrivateSaltsLoopProgram reserved
        (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
        tag n index (.Ok salts) (fun _ => tail))).1 =
        (eval H (saltsCode ctx seed (sourceByte tag) (List.range' index.val n))).1 ++
          (eval H tail).1 := by
  intro n
  induction n with
  | zero =>
    intro index salts _ _
    simp [derivePrivateSaltsLoopProgram, saltsCode, eval]
  | succ m ih =>
    intro index salts hidx hlen
    unfold derivePrivateSaltsLoopProgram derivePrivateSaltStepProgram
    rw [stage4_leaf_salt_queries_eq H reserved ctx tag (UScalar.cast .U32 index) seed hbind hnonce hval hseed]
    have hcast : (UScalar.cast .U32 index).val = index.val := by
      simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by change index.val < 2 ^ 32; omega)
    have hlt : salts.val.length < Usize.max := by
      have := PlatformWord.usize_max_ge
      omega
    obtain ⟨salts1, hpush, hval1⟩ :=
      I2.spec_to_ok29 (alloc.vec.Vec.push_spec salts
        (sourceState (answer H (saltFrame H ctx seed (sourceByte tag) (UScalar.cast .U32 index).val))) hlt)
    have hstep : (Std.Usize.wrapping_add index 1#usize).val = index.val + 1 :=
      usize_add_one_val8 platform index (by omega)
    simp only [core.result.Result.map_err, result_program_ok, hpush]
    rw [ih (Std.Usize.wrapping_add index 1#usize) salts1 (by omega) (by rw [hval1]; simp; omega)]
    rw [hstep, hcast, saltsCode_eval, saltsCode_eval]
    simp [List.range'_succ, reads, List.append_assoc]

/-! ## Whole Stage 8 (non-sumcheck parts) equality -/

/-- Whole Stage 8 equality (excluding the Stage 7 sumcheck-dependent payload computations for
rows 27..31, passed as explicit byte slices `p27, p28, p29, p30, p31`): for EVERY oracle `H`,
chaining `transcriptNewProgram` → row 27 → row 28 → row 29 → `0x72` folded salts →
`foldedLeavesProgram` + `binaryTreeNewProgram` (`foldedTreeCode6`) → row 30 → row 31
(`transcriptQueriesProgram`) → row 32 (`transcriptScalarKProgram` with empty payload) emits the
EXACT same oracle query list as Stage 8 of `PVSim.Causal.openingCode`! -/
theorem stage8_non_sumcheck_whole_eq (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (semState : State)
    (reserved : ReservedStateOnlyAttemptSecrets) (ctx : Context) (saltSeed : State)
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hnonce : reserved.mask_nonce = sourceState ctx.nonce)
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hseed : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok (Array.to_slice (sourceState saltSeed)))
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts) (d : PModel.Input)
    (hpay : FoldedLeafBytesMatchModel word d)
    (hsalt : PrivateSaltsMatchesModel salts d)
    (p27 p28 p29 p30 p31 : Slice U8)
    (hp27 : p27.val.length < 2 ^ 32) (hp28 : p28.val.length < 2 ^ 32)
    (hp29 : p29.val.length < 2 ^ 32) (hp30 : p30.val.length < 2 ^ 32)
    (hp31 : p31.val.length < 2 ^ 32)
    (hpost : ∀ blocks15 blocks16,
      let s0 := H (OpeningFrame5.start 2 semState).address
      let g := blockAnswers5 H s0 27 (p27.val.map sourceByte)
      let k := blockAnswers5 H g.advanced 28 (p28.val.map sourceByte)
      let b0 := blockAnswers5 H k.advanced 29 (p29.val.map sourceByte)
      let b1 := blockAnswers5 H b0.advanced 30 (p30.val.map sourceByte)
      QueriesPostStepMatchesModel H b1.advanced (p31.val.map sourceByte) blocks15 blocks16) :
    let startAddr := (OpeningFrame5.start 2 semState).address
    let s0 := H startAddr
    let g := blockAnswers5 H s0 27 (p27.val.map sourceByte)
    let k := blockAnswers5 H g.advanced 28 (p28.val.map sourceByte)
    let b0 := blockAnswers5 H k.advanced 29 (p29.val.map sourceByte)
    let b1 := blockAnswers5 H b0.advanced 30 (p30.val.map sourceByte)
    let q := queryAnswers5 H b1.advanced (p31.val.map sourceByte)
    let rhoReads := match q.outcome with
      | .exhausted _ => []
      | .accepted _ sel => (eval H (blockCode5 sel 32 [])).1
    (eval H (transcriptNewProgram H (sourceState semState) .S2 fun tr0 =>
      transcriptBlockProgram tr0 27#u8 p27 fun r27 =>
      transcriptBlockProgram r27.2 28#u8 p28 fun r28 =>
      transcriptBlockProgram r28.2 29#u8 p29 fun r29 =>
      derivePrivateSaltsLoopProgram reserved
        (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
        114#u8 (2 ^ 18) 0#usize (.Ok (alloc.vec.Vec.new (Array U8 32#usize))) fun _ =>
      foldedLeavesProgram word salts fun leaves =>
      binaryTreeNewProgram leaves fun treeOpt =>
        match treeOpt with
        | none => .done (ok ())
        | some _ =>
          transcriptBlockProgram r29.2 30#u8 p30 fun r30 =>
          transcriptQueriesProgram r30.2 31#u8 p31 fun r31 =>
            match r31.1 with
            | .Err _ => .done (ok ())
            | .Ok _ =>
              transcriptScalarKProgram r31.2 32#u8 (Array.to_slice (Std.Array.empty U8)) fun _ =>
                .done (ok ()))).1 =
      [(startAddr, s0)] ++
      (eval H (blockCode5 s0 27 (p27.val.map sourceByte))).1 ++
      (eval H (blockCode5 g.advanced 28 (p28.val.map sourceByte))).1 ++
      (eval H (blockCode5 k.advanced 29 (p29.val.map sourceByte))).1 ++
      (eval H (saltsCode ctx saltSeed 0x72 (List.range (2 ^ 18)))).1 ++
      (eval H (foldedTreeCode6 x d 18)).1 ++
      (eval H (blockCode5 b0.advanced 30 (p30.val.map sourceByte))).1 ++
      (eval H (queryCode5 b1.advanced (p31.val.map sourceByte))).1 ++
      rhoReads := by
  dsimp only
  have h27 : (27#u8).val = 27 := rfl
  have h28 : (28#u8).val = 28 := rfl
  have h29 : (29#u8).val = 29 := rfl
  have h30 : (30#u8).val = 30 := rfl
  have htag72 : sourceByte 114#u8 = 0x72 := rfl
  have h0u : (0#usize).val = 0 := rfl
  rw [stage8_transcript_new_queries_eq H semState]
  rw [stage8_transcript_block_queries_eq platform H _ 27#u8 p27 hp27]
  rw [stage8_transcript_block_queries_eq platform H _ 28#u8 p28 hp28]
  rw [stage8_transcript_block_queries_eq platform H _ 29#u8 p29 hp29]
  rw [salts_loop_const_cont_eq platform H reserved ctx 114#u8 saltSeed hbind hnonce hval hseed
    _ (2 ^ 18) 0#usize (alloc.vec.Vec.new (Array U8 32#usize)) (by simp) (by simp [alloc.vec.Vec.new])]
  obtain ⟨tree, _, _, hftree⟩ :=
    stage8_folded_tree_whole_eq platform H x word salts d hpay hsalt _
  rw [hftree]
  rw [stage8_transcript_block_queries_eq platform H _ 30#u8 p30 hp30]
  obtain ⟨blocks15, blocks16, hq31⟩ :=
    stage8_row31_queries_17_reads_eq platform H _ p31 hp31 _
  rw [hq31]
  simp only [h27, h28, h29, h30, htag72, h0u, ← List.range_eq_range']
  obtain ⟨res, trOut, hqpost, hout⟩ := hpost blocks15 blocks16
  rw [hqpost, result_program_ok]
  cases hq : (queryAnswers5 H
      (blockAnswers5 H
        (blockAnswers5 H
          (blockAnswers5 H
            (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27 (p27.val.map sourceByte)).advanced
            28 (p28.val.map sourceByte)).advanced
          29 (p29.val.map sourceByte)).advanced
        30 (p30.val.map sourceByte)).advanced
      (p31.val.map sourceByte)).outcome with
  | exhausted _ =>
    rw [hq] at hout
    obtain ⟨e, rfl⟩ := hout
    simp [eval, List.append_assoc]
  | accepted _ sel =>
    rw [hq] at hout
    obtain ⟨⟨qs, rfl⟩, rfl⟩ := hout
    rw [stage8_row32_queries_eq platform H sel]
    simp [List.append_assoc]

#print axioms stage8_folded_leaves_loop_whole_eq
#print axioms stage8_folded_tree_whole_eq
#print axioms stage8_row31_queries_17_reads_eq
#print axioms stage8_non_sumcheck_whole_eq
end PTOP.R2L.Stages
end
