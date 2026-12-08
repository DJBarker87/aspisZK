import R2LStages5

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

/-! ## Named arithmetic transport fact for Stage 6 semantic records -/

/-- Named fact (not yet proved by packages 2, 4, 5a, or 5c): for each semantic row `r`,
the framed byte slice produced by `r1_wire.record` (using the compiled C2 root at row 2 and
the WideExact mask sum at row 14, and empty payloads at rows 0..1, 3..13) matches
`framed4 (payload r).1 (payload r).2`. -/
def SemanticRecordsMatchModel (framed : Nat → Slice U8)
    (payload : Nat → Fin 256 × Bytes) (startRow count : Nat) : Prop :=
  ∀ j, j < count →
    (framed (startRow + j)).val.map sourceByte =
      framed4 (payload (startRow + j)).1 (payload (startRow + j)).2

/-! ## C2 Merkle tree whole-stage equality (`saltedLeavesProgram 0xf1` + `binaryTreeNewProgram` = `c2Code3`) -/

private theorem c2Address_leaf71 (x : Public) (p : Bytes) (s : State) :
    Semantic.c2Address (frameAddress x (.leaf 0x71 p s)) =
      frameAddress x (.leaf 0xf1 p s) := rfl

private theorem c2Address_node (x : Public) (l r : State) :
    Semantic.c2Address (frameAddress x (.node l r)) =
      frameAddress x (.node l r) := rfl

private theorem iterNodeRow_c2_eq_foldRow (x : Public) (H : Hash) (d : PModel.Input) :
    ∀ l j, iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d) l j =
      PModel.foldRow x (Semantic.c2Hash H) d l j
  | 0, _ => rfl
  | l + 1, j => by
    simp only [iterNodeRow, PModel.foldRow]
    have ih : iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d) l =
        PModel.foldRow x (Semantic.c2Hash H) d l := by
      funext k; exact iterNodeRow_c2_eq_foldRow x H d l k
    rw [ih]
    simp only [PModel.parentRow, Semantic.c2Hash, c2Address_node]

private theorem bodyEvents3_reads_eq (x : Public) (H' : Hash) (d : PModel.Input) :
    sreads x (bodyEvents3 x H' d 18) =
      (List.range (PModel.width 18 0)).map (fun i =>
        (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i)), PModel.leafWord x H' d i)) ++
      ((List.range 18).flatMap fun lv =>
        (List.range (PModel.width 18 (lv + 1))).map fun j =>
          (frameAddress x (.node (PModel.foldRow x H' d lv (2 * j))
            (PModel.foldRow x H' d lv (2 * j + 1))),
           PModel.foldRow x H' d (lv + 1) j)) := by
  have hclosed : ∀ k, k ≤ 18 →
      sreads x (PModel.closed x H' d 18 (PModel.foldRow x H' d 18 0) k) =
        (List.range (PModel.width 18 0)).map (fun i =>
          (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i)), PModel.leafWord x H' d i)) ++
        ((List.range k).flatMap fun lv =>
          (List.range (PModel.width 18 (lv + 1))).map fun j =>
            (frameAddress x (.node (PModel.foldRow x H' d lv (2 * j))
              (PModel.foldRow x H' d lv (2 * j + 1))),
             PModel.foldRow x H' d (lv + 1) j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [PModel.closed, List.range_zero, List.flatMap_nil, List.append_nil]
      exact leaf_reads x H' d 18 (PModel.foldRow x H' d 18 0)
    | succ m ih =>
      intro hm
      rw [PModel.closed_succ, sreads_append, ih (by omega), node_reads3, List.range_succ,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.append_assoc]
      rfl
  rw [bodyEvents3, sreads_append, hclosed 18 (by omega)]
  simp [sreads, SEvent.erase]

/-- Whole Stage 6 C2 tree equality: for EVERY oracle `H`, `saltedLeavesProgram 0xf1` +
`binaryTreeNewProgram` emits the EXACT same oracle query list as `(eval H (c2Code3 x d 18)).1`
AND produces the exact C2 root `Semantic.root x H d 18`. -/
theorem stage6_c2_tree_whole_eq {A : Type} (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (salts : host_commitment.PrivateSalts) (d : PModel.Input)
    (hpay : FibrePayloadMatchesModel lanes words d)
    (hsalt : PrivateSaltsMatchesModel salts d)
    (initLeaves : alloc.vec.Vec (Array U8 32#usize)) (hinitLen : initLeaves.val.length = 2 ^ 18)
    (cont : Option multiproof.BinaryTree → Program Bytes State (Result A)) :
    let dm := alloc.vec.Vec.deref_mut initLeaves
    ∃ tree : multiproof.BinaryTree,
      tree.levels.val.length = 19 ∧
      (tree.levels.val[18]!).val = [sourceState (Semantic.root x H d 18)] ∧
      (eval H (saltedLeavesProgram 241#u8 lanes words salts dm.1 fun leafSlice =>
        binaryTreeNewProgram (dm.2 leafSlice) cont)).1 =
        (eval H (c2Code3 x d 18)).1 ++ (eval H (cont (some tree))).1 := by
  dsimp only
  let dm := alloc.vec.Vec.deref_mut initLeaves
  have hdm1 : dm.1.val = initLeaves.val := rfl
  have hdm2 : ∀ s : Slice (Array U8 32#usize), (dm.2 s).val = s.val := fun _ => rfl
  have htag : sourceByte 241#u8 = 0xf1 := rfl
  obtain ⟨leaves', hlen', hget', hleavesEval⟩ :=
    salted_leaves_loop_whole_eq platform H x 241#u8 lanes words salts d hpay hsalt
      (2 ^ 18) dm.1 0#usize
      (fun leafSlice => binaryTreeNewProgram (dm.2 leafSlice) cont)
      (by rw [hdm1]; exact hinitLen) (by simp)
  have hrow0 : ∀ j, j < 2 ^ 18 →
      (dm.2 leaves').val[j]! = sourceState (PModel.leafWord x (Semantic.c2Hash H) d j) := by
    intro j hj
    have h0 := hget' j hj
    have h0u : (0#usize).val = 0 := rfl
    have hcond : (0#usize).val ≤ j ∧ j < (0#usize).val + 2 ^ 18 := by omega
    rw [if_pos hcond, htag] at h0
    rw [hdm2]
    simpa [PModel.leafWord, Semantic.c2Hash, c2Address_leaf71] using h0
  obtain ⟨tree, hlenTree, hrootVec, htreeEval⟩ :=
    binary_tree_new_whole_eq platform H x (PModel.leafWord x (Semantic.c2Hash H) d)
      (dm.2 leaves') (by rw [hdm2]; exact hlen') hrow0 cont
  refine ⟨tree, hlenTree, ?_, ?_⟩
  · rw [hrootVec, iterNodeRow_c2_eq_foldRow]
    rfl
  · unfold saltedLeavesProgram
    have hsliceLen : (Slice.len dm.1).val = 2 ^ 18 := by
      have : (Slice.len dm.1).val = dm.1.val.length := by simp [Slice.len]
      rw [this, hdm1]; exact hinitLen
    rw [hsliceLen, hleavesEval, htreeEval]
    have h0u : (0#usize).val = 0 := rfl
    simp only [htag, h0u, ← List.range_eq_range', iterNodeRow_c2_eq_foldRow]
    rw [c2Code3_eval, ← body_c2_events3, ← body_c2_reads3,
        bodyEvents3_reads_eq x (Semantic.c2Hash H) d,
        List.map_append, List.map_map, List.map_flatMap, List.append_assoc]
    have hw0 : PModel.width 18 0 = 2 ^ 18 := rfl
    rw [hw0]
    refine congrArg₂ List.append ?_ (congrArg₂ List.append ?_ rfl)
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_def, c2Address_leaf71, PModel.leafWord, Semantic.c2Hash]
    · apply List.flatMap_congr
      intro lv _
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_def, c2Address_node]

/-! ## Semantic transcript row chain (`rows 0..1` and `rows 2..14`) -/

/-- Chained `n` calls to `semanticSampleBlockValidatedProgram` starting at `row`. -/
def semanticRowsChainProgram {A : Type} (framed : Nat → Slice U8) :
    Nat → r1_wire.SemanticTranscript Hash → U8 →
    (r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) →
    Program Bytes State (Result A)
  | 0, tr, _, cont => cont tr
  | n + 1, tr, row, cont =>
    semanticSampleBlockValidatedProgram tr row (framed row.val) fun p =>
      match p.1 with
      | .Err _ => cont p.2
      | .Ok _ => semanticRowsChainProgram framed n p.2 (U8.wrapping_add row 1#u8) cont

private theorem rowCode4_eq_stepCode3_reads (x : Public) (H : Hash) (s : State)
    (row : Nat) (tag : Fin 256) (p : Bytes) :
    (eval H (rowCode4 x s row tag p)).1 = (eval H (stepCode3 x s row tag p)).1 := by
  rw [rowCode4_eval, stepCode3_eval]
  rfl

private theorem rowAnswers4_advanced_eq_step_state (x : Public) (H : Hash) (s : State)
    (row : Nat) (tag : Fin 256) (p : Bytes) :
    (rowAnswers4 x H s row tag p).advanced = (Semantic.step x H s row tag p).state := rfl

private def u8OfNat (n : Nat) : U8 := UScalar.mk (BitVec.ofNat 8 n)

private theorem u8_wrapping_add_val (a b : U8) (h : a.val + b.val < 256) :
    (U8.wrapping_add a b).val = a.val + b.val := by
  simp only [U8.wrapping_add, UScalar.wrapping_add, UScalar.val, UScalarTy.numBits, BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

private theorem u8OfNat_val (n : Nat) (h : n < 256) :
    (u8OfNat n).val = n := by
  simp only [u8OfNat, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- Whole semantic row chain: `n` consecutive calls to `semanticSampleBlockValidatedProgram`
starting from `row` (`row.val + n < 256`) emit the EXACT same `3 * n` duplex oracle queries as
`(eval H (rowsCode3 x payload row.val n s)).1` and advance the transcript to
`(Semantic.rows x H payload row.val n s).state`. -/
theorem stage6_semantic_rows_chain_whole_eq {A : Type} (H : Hash) (x : Public)
    (framed : Nat → Slice U8) (payload : Nat → Fin 256 × Bytes) :
    ∀ (n : Nat) (s : State) (row : U8)
      (cont : r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)),
      row.val + n < 256 →
      SemanticRecordsMatchModel framed payload row.val n →
      (eval H (semanticRowsChainProgram framed n
        { state := sourceState s, hash := H, next_row := row } row cont)).1 =
        (eval H (rowsCode3 x payload row.val n s)).1 ++
          (eval H (cont {
            state := sourceState (Semantic.rows x H payload row.val n s).state,
            hash := H,
            next_row := U8.wrapping_add row (u8OfNat n)
          })).1 := by
  intro n
  induction n with
  | zero =>
    intro s row cont hbound _
    have h0 : U8.wrapping_add row (u8OfNat 0) = row := by
      apply UScalar.eq_of_val_eq
      rw [u8_wrapping_add_val row (u8OfNat 0) (by rw [u8OfNat_val 0 (by omega)]; omega),
          u8OfNat_val 0 (by omega)]
      omega
    simp [semanticRowsChainProgram, rowsCode3, Semantic.rows, eval, h0]
  | succ m ih =>
    intro s row cont hbound hrec
    have hrec0 : (framed row.val).val.map sourceByte =
        framed4 (payload row.val).1 (payload row.val).2 := by
      simpa using hrec 0 (by omega)
    have h1v : (1#u8).val = 1 := rfl
    have hstepRow : (U8.wrapping_add row 1#u8).val = row.val + 1 :=
      u8_wrapping_add_val row 1#u8 (by omega)
    have hrecTail : SemanticRecordsMatchModel framed payload (U8.wrapping_add row 1#u8).val m := by
      intro j hj
      rw [hstepRow]
      have h := hrec (j + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    unfold semanticRowsChainProgram
    rw [stage6_7_semantic_row_queries_eq H x s row (payload row.val).1 (payload row.val).2
      (framed row.val) hrec0]
    rw [ih (rowAnswers4 x H s row.val (payload row.val).1 (payload row.val).2).advanced
      (U8.wrapping_add row 1#u8) cont (by omega) hrecTail]
    have hrowAdd : U8.wrapping_add (U8.wrapping_add row 1#u8) (u8OfNat m) =
        U8.wrapping_add row (u8OfNat (m + 1)) := by
      apply UScalar.eq_of_val_eq
      rw [u8_wrapping_add_val (U8.wrapping_add row 1#u8) (u8OfNat m)
            (by rw [hstepRow, u8OfNat_val m (by omega)]; omega),
          u8_wrapping_add_val row (u8OfNat (m + 1))
            (by rw [u8OfNat_val (m + 1) (by omega)]; omega),
          hstepRow, u8OfNat_val m (by omega), u8OfNat_val (m + 1) (by omega)]
      omega
    rw [hrowAdd, hstepRow, rowCode4_eq_stepCode3_reads, rowAnswers4_advanced_eq_step_state]
    simp only [rowsCode3, eval_bind, stepCode3_eval, Semantic.rows, eval, List.append_assoc,
      List.nil_append]

/-! ## Whole Stage 6 theorem: rows 0..1 + C2 tree + rows 2..14 -/

/-- Whole Stage 6 equality: for EVERY oracle `H`, combining rows 0..1 (`semanticRowsChainProgram`
with empty records), the C2 salted Merkle tree (`saltedLeavesProgram 0xf1` + `binaryTreeNewProgram`),
and rows 2..14 (`semanticRowsChainProgram` with `Semantic.payloads c2Root maskSum`) emits the EXACT
same oracle query list as the full Stage 6 model (`rows 0..1 ++ c2Code3 ++ rows 2..14`). -/
theorem stage6_whole_eq (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (semStart : State) (maskSum : Semantic.Q)
    (framed : Nat → Slice U8)
    (lanes2 : Slice Usize) (words2 : Slice host_commitment.Word)
    (salts2 : host_commitment.PrivateSalts) (d2 : PModel.Input)
    (hpay2 : FibrePayloadMatchesModel lanes2 words2 d2)
    (hsalt2 : PrivateSaltsMatchesModel salts2 d2)
    (initLeaves2 : alloc.vec.Vec (Array U8 32#usize)) (hinitLen2 : initLeaves2.val.length = 2 ^ 18)
    (hrec01 : SemanticRecordsMatchModel framed (fun _ => (0, [])) 0 2)
    (hrec214 : SemanticRecordsMatchModel framed
      (Semantic.payloads (Semantic.root x H d2 18) maskSum) 2 13) :
    let dm2 := alloc.vec.Vec.deref_mut initLeaves2
    let z0 := Semantic.step x H semStart 0 0 []
    let z1 := Semantic.step x H z0.state 1 0 []
    let c2Root := Semantic.root x H d2 18
    (eval H (semanticRowsChainProgram framed 2
      { state := sourceState semStart, hash := H, next_row := 0#u8 } 0#u8 fun tr2 =>
        saltedLeavesProgram 241#u8 lanes2 words2 salts2 dm2.1 fun leafSlice =>
          binaryTreeNewProgram (dm2.2 leafSlice) fun treeOpt =>
            match treeOpt with
            | none => .done (ok ())
            | some _ =>
              semanticRowsChainProgram framed 13 tr2 2#u8 fun _ => .done (ok ()))).1 =
      (eval H (stepCode3 x semStart 0 0 [])).1 ++
      (eval H (stepCode3 x z0.state 1 0 [])).1 ++
      (eval H (c2Code3 x d2 18)).1 ++
      (eval H (rowsCode3 x (Semantic.payloads c2Root maskSum) 2 13 z1.state)).1 := by
  dsimp only
  have h0u8 : (0#u8).val = 0 := rfl
  have h2u8 : (2#u8).val = 2 := rfl
  rw [stage6_semantic_rows_chain_whole_eq H x framed (fun _ => (0, [])) 2 semStart 0#u8 _
    (by decide) hrec01]
  have htr2 : U8.wrapping_add 0#u8 (u8OfNat 2) = 2#u8 := by decide
  rw [htr2, h0u8]
  have hstate2 : (Semantic.rows x H (fun _ => (0, [])) 0 2 semStart).state =
      (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).state := rfl
  rw [hstate2]
  obtain ⟨tree, _, _, hc2⟩ :=
    stage6_c2_tree_whole_eq platform H x lanes2 words2 salts2 d2 hpay2 hsalt2
      initLeaves2 hinitLen2
      (fun treeOpt =>
        match treeOpt with
        | none => .done (ok ())
        | some _ =>
          semanticRowsChainProgram framed 13
            { state := sourceState (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).state,
              hash := H, next_row := 2#u8 } 2#u8 fun _ => .done (ok ()))
  rw [hc2]
  rw [stage6_semantic_rows_chain_whole_eq H x framed
    (Semantic.payloads (Semantic.root x H d2 18) maskSum) 13
    (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).state 2#u8 _
    (by decide) hrec214]
  rw [h2u8]
  simp only [rowsCode3, eval_bind, stepCode3_eval, eval, List.append_nil, List.nil_append,
    List.append_assoc]

#print axioms stage6_c2_tree_whole_eq
#print axioms stage6_semantic_rows_chain_whole_eq
#print axioms stage6_whole_eq
end PTOP.R2L.Stages
end
