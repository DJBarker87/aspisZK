import E2EPortHM2Bound
import E2EPortH3Bound

/-!
# E2EPortHM2Z1: `f16CheckpointTableS`, `projectF16SeqS`, `pool_authentic_anchors_refinesS` for `F16SequenceHypsSZ` (from `E2EPortH3Bound`) without `zeroAssign`

Mechanical parallel copy of the declarations of the original module that depend (directly or through other copied declarations)
on `F16SequenceHypsS`, with the dependency renamed by the suffix `Z`; the originals are unchanged.  Statements and proofs are those
of the originals except where `F16SequenceHypsSZ` (E2EPortHM2Bound) differs from `F16SequenceHypsS`: the field `zeroAssign` is
absent, the Pool-root `poolExtra` predicate additionally carries the adopted row `ZRowS`, and the initialize root has `hInitZ32`.
No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PoolLedgerRefinement.PortS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert
open AspisSequenceInvariants.Multi
open AspisE2E.MerkleForest AspisE2E.UtxoConservation AspisE2E.PoolPoseidonBridge
open AspisE2E.PoolDecodeCanon
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
attribute [local instance] Classical.propDecidable
open AspisE2E.PortH AspisE2E.OracleRow
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS AspisE2E.F16BoundCorollary.PortS
variable {sp : TerminalSpec}

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:426-434 (AspisE2E.PoolLedgerRefinement.f16CheckpointTable)
/-- Canonical M-F1-6 checkpoint table extracted directly from `checkpoint_tree_sequence_invariant_bound`. -/
def f16CheckpointTableSZ (sp : TerminalSpec)
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hF16 : F16SequenceHypsSZ (sp := sp) pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    Nat → Nat → List (Fin 8 → List Digest12) :=
  Classical.choose ((checkpoint_tree_sequence_invariant_boundSZ (sp := sp)) hF16)

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:436-444 (AspisE2E.PoolLedgerRefinement.projectF16Seq)
/-- Canonical projected ledger event list for an M-F1-6 Pool sequence `initTx :: rest`. -/
def projectF16SeqSZ (sp : TerminalSpec)
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hF16 : F16SequenceHypsSZ (sp := sp) pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    List LedgerEvent :=
  projectTxSeq pool master masterBytes (f16CheckpointTableSZ (sp := sp) hF16) (initTx :: rest)

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:650-651 (AspisE2E.PoolLedgerRefinement.flatPos)
private def flatPos {α : Type} (f : Nat → List α) (idx offset : Nat) : Nat :=
  ((List.range idx).map (fun k => (f k).length)).sum + offset

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:653-659 (AspisE2E.PoolLedgerRefinement.flatMap_range_length)
private theorem flatMap_range_length {α : Type} (f : Nat → List α) (n : Nat) :
    ((List.range n).flatMap f).length = ((List.range n).map (fun k => (f k).length)).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, List.length_append]
    simp [ih]

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:661-673 (AspisE2E.PoolLedgerRefinement.flatPos_lt_length)
private theorem flatPos_lt_length {α : Type} (f : Nat → List α) {n idx offset : Nat}
    (hIdx : idx < n) (hOff : offset < (f idx).length) :
    flatPos f idx offset < ((List.range n).flatMap f).length := by
  rw [flatMap_range_length]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hEq : idx = n
    · subst hEq; unfold flatPos; omega
    · have hLt := ih (by omega)
      omega

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:675-700 (AspisE2E.PoolLedgerRefinement.flatMap_range_getElem)
private theorem flatMap_range_getElem {α : Type} (f : Nat → List α) {n idx offset : Nat}
    (hIdx : idx < n) (hOff : offset < (f idx).length) :
    ((List.range n).flatMap f)[flatPos f idx offset]'(flatPos_lt_length f hIdx hOff) =
      (f idx)[offset]'hOff := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hApp : (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
      rw [List.range_succ, List.flatMap_append]; simp
    by_cases hEq : idx = n
    · subst hEq
      have hLen : ((List.range idx).flatMap f).length = ((List.range idx).map (fun k => (f k).length)).sum :=
        flatMap_range_length f idx
      have hGe : ((List.range idx).flatMap f).length ≤ flatPos f idx offset := by
        unfold flatPos; omega
      simp only [hApp]
      rw [List.getElem_append_right hGe]
      have hSub : flatPos f idx offset - ((List.range idx).flatMap f).length = offset := by
        unfold flatPos; omega
      simp only [hSub]
    · have hLt : idx < n := by omega
      have hPosLt : flatPos f idx offset < ((List.range n).flatMap f).length :=
        flatPos_lt_length f hLt hOff
      simp only [hApp]
      rw [List.getElem_append_left hPosLt]
      exact ih hLt

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:702-716 (AspisE2E.PoolLedgerRefinement.flatPos_lt_of_idx_lt)
private theorem flatPos_lt_of_idx_lt {α : Type} (f : Nat → List α)
    {i1 i2 off1 off2 : Nat} (hLt : i1 < i2) (hOff1 : off1 < (f i1).length) :
    flatPos f i1 off1 < flatPos f i2 off2 := by
  unfold flatPos
  have hSplit : List.range i2 = List.range (i1 + 1) ++ (List.range (i2 - (i1 + 1))).map (· + (i1 + 1)) := by
    have hLen : i1 + 1 ≤ i2 := by omega
    apply List.ext_getElem
    · simp; omega
    · intro k h1 h2
      by_cases hk : k < i1 + 1
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hSplit, List.map_append, List.sum_append, List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:718-742 (AspisE2E.PoolLedgerRefinement.flatMap_range_elem_origin)
private theorem flatMap_range_elem_origin {α : Type} (f : Nat → List α) (n pos : Nat)
    (hPos : pos < ((List.range n).flatMap f).length) :
    ∃ (idx : Nat) (_hIdx : idx < n) (off : Nat) (hOff : off < (f idx).length),
      pos = flatPos f idx off ∧
      ((List.range n).flatMap f)[pos]'hPos = (f idx)[off]'hOff := by
  induction n generalizing pos with
  | zero => simp at hPos
  | succ n ih =>
    have hApp : (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
      rw [List.range_succ, List.flatMap_append]; simp
    by_cases hLeft : pos < ((List.range n).flatMap f).length
    · obtain ⟨idx, hIdx, off, hOff, hEq, hGet⟩ := ih pos hLeft
      refine ⟨idx, Nat.lt_succ_of_lt hIdx, off, hOff, hEq, ?_⟩
      simp only [hApp]
      rw [List.getElem_append_left hLeft]
      exact hGet
    · have hGe : ((List.range n).flatMap f).length ≤ pos := Nat.le_of_not_lt hLeft
      have hOff : pos - ((List.range n).flatMap f).length < (f n).length := by
        rw [hApp, List.length_append] at hPos; omega
      refine ⟨n, Nat.lt_succ_self n, pos - ((List.range n).flatMap f).length, hOff, ?_, ?_⟩
      · unfold flatPos
        rw [← flatMap_range_length f n]
        omega
      · simp only [hApp]
        rw [List.getElem_append_right hGe]

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:746-751 (AspisE2E.PoolLedgerRefinement.txFn)
private def txFn (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) (i : Nat) : List LedgerEvent :=
  match ts[i]? with
  | some t => txEvents pool master masterBytes ckAt i t
  | none => []

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:753-758 (AspisE2E.PoolLedgerRefinement.rootFn)
private def rootFn (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (t : ObservedTransaction13) (i j : Nat) : List LedgerEvent :=
  match t.1.instructions[j]? with
  | some r => rootEvents pool master masterBytes ckAt i j r
  | none => []

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:760-770 (AspisE2E.PoolLedgerRefinement.txFn_of_committed)
private theorem txFn_of_committed (pool master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) {i : Nat} (hi : i < ts.length)
    (hComm : (ts[i]'hi).1.committed = true) :
    txFn pool master masterBytes ckAt ts i =
      (List.range (ts[i]'hi).1.instructions.length).flatMap
        (rootFn pool master masterBytes ckAt (ts[i]'hi) i) := by
  unfold txFn txEvents rootFn
  rw [List.getElem?_eq_getElem hi]
  simp only [hComm, ↓reduceIte]
  rfl

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:772-779 (AspisE2E.PoolLedgerRefinement.rootFn_at)
private theorem rootFn_at (pool master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (t : ObservedTransaction13) (i : Nat) {j : Nat} (hj : j < t.1.instructions.length) :
    rootFn pool master masterBytes ckAt t i j =
      rootEvents pool master masterBytes ckAt i j (t.1.instructions[j]'hj) := by
  unfold rootFn
  rw [List.getElem?_eq_getElem hj]

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:781-787 (AspisE2E.PoolLedgerRefinement.seqFlatPos)
private def seqFlatPos (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) (i j off : Nat) : Nat :=
  match ts[i]? with
  | some t => flatPos (txFn pool master masterBytes ckAt ts) i
      (flatPos (rootFn pool master masterBytes ckAt t i) j off)
  | none => 0

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:789-832 (AspisE2E.PoolLedgerRefinement.seqFlatPos_lt_and_getElem)
private theorem seqFlatPos_lt_and_getElem
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) {i j off : Nat}
    (hi : i < ts.length) (hComm : (ts[i]'hi).1.committed = true)
    (hj : j < (ts[i]'hi).1.instructions.length)
    (hOff : off < (rootEvents pool master masterBytes ckAt i j ((ts[i]'hi).1.instructions[j]'hj)).length) :
    ∃ (hPos : seqFlatPos pool master masterBytes ckAt ts i j off <
        (projectTxSeq pool master masterBytes ckAt ts).length),
      (projectTxSeq pool master masterBytes ckAt ts)[seqFlatPos pool master masterBytes ckAt ts i j off]'hPos =
        (rootEvents pool master masterBytes ckAt i j ((ts[i]'hi).1.instructions[j]'hj))[off]'hOff := by
  have hTxEq := txFn_of_committed pool master masterBytes ckAt ts hi hComm
  have hRootEq := rootFn_at pool master masterBytes ckAt (ts[i]'hi) i hj
  have hOffR : off < (rootFn pool master masterBytes ckAt (ts[i]'hi) i j).length := by
    rwa [hRootEq]
  have hInnerLt : flatPos (rootFn pool master masterBytes ckAt (ts[i]'hi) i) j off <
      (txFn pool master masterBytes ckAt ts i).length := by
    rw [hTxEq]
    exact flatPos_lt_length _ hj hOffR
  have hOuterLt : flatPos (txFn pool master masterBytes ckAt ts) i
      (flatPos (rootFn pool master masterBytes ckAt (ts[i]'hi) i) j off) <
      (projectTxSeq pool master masterBytes ckAt ts).length :=
    flatPos_lt_length _ hi hInnerLt
  have hPosEq : seqFlatPos pool master masterBytes ckAt ts i j off =
      flatPos (txFn pool master masterBytes ckAt ts) i
        (flatPos (rootFn pool master masterBytes ckAt (ts[i]'hi) i) j off) := by
    unfold seqFlatPos
    rw [List.getElem?_eq_getElem hi]
  refine ⟨hPosEq ▸ hOuterLt, ?_⟩
  have h1 := flatMap_range_getElem (txFn pool master masterBytes ckAt ts) hi hInnerLt
  have h2 := flatMap_range_getElem (rootFn pool master masterBytes ckAt (ts[i]'hi) i) hj hOffR
  have hGet1 : (projectTxSeq pool master masterBytes ckAt ts)[
      flatPos (txFn pool master masterBytes ckAt ts) i
        (flatPos (rootFn pool master masterBytes ckAt (ts[i]'hi) i) j off)]'hOuterLt =
      (txFn pool master masterBytes ckAt ts i)[
        flatPos (rootFn pool master masterBytes ckAt (ts[i]'hi) i) j off]'hInnerLt := h1
  have hGet2 : (txFn pool master masterBytes ckAt ts i)[
        flatPos (rootFn pool master masterBytes ckAt (ts[i]'hi) i) j off]'hInnerLt =
      (rootFn pool master masterBytes ckAt (ts[i]'hi) i j)[off]'hOffR := by
    simpa only [hTxEq] using h2
  have hGet3 : (rootFn pool master masterBytes ckAt (ts[i]'hi) i j)[off]'hOffR =
      (rootEvents pool master masterBytes ckAt i j ((ts[i]'hi).1.instructions[j]'hj))[off]'hOff := by
    simp only [hRootEq]
  simpa only [hPosEq] using hGet1.trans (hGet2.trans hGet3)

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:834-867 (AspisE2E.PoolLedgerRefinement.seqFlatPos_lt_of_lex)
private theorem seqFlatPos_lt_of_lex
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13)
    {i1 j1 off1 i2 j2 off2 : Nat}
    (hi1 : i1 < ts.length) (hComm1 : (ts[i1]'hi1).1.committed = true)
    (hj1 : j1 < (ts[i1]'hi1).1.instructions.length)
    (hOff1 : off1 < (rootEvents pool master masterBytes ckAt i1 j1 ((ts[i1]'hi1).1.instructions[j1]'hj1)).length)
    (hi2 : i2 < ts.length)
    (hLex : i1 < i2 ∨ (i1 = i2 ∧ j1 < j2)) :
    seqFlatPos pool master masterBytes ckAt ts i1 j1 off1 <
      seqFlatPos pool master masterBytes ckAt ts i2 j2 off2 := by
  have hP1 : seqFlatPos pool master masterBytes ckAt ts i1 j1 off1 =
      flatPos (txFn pool master masterBytes ckAt ts) i1
        (flatPos (rootFn pool master masterBytes ckAt (ts[i1]'hi1) i1) j1 off1) := by
    unfold seqFlatPos; rw [List.getElem?_eq_getElem hi1]
  have hP2 : seqFlatPos pool master masterBytes ckAt ts i2 j2 off2 =
      flatPos (txFn pool master masterBytes ckAt ts) i2
        (flatPos (rootFn pool master masterBytes ckAt (ts[i2]'hi2) i2) j2 off2) := by
    unfold seqFlatPos; rw [List.getElem?_eq_getElem hi2]
  rw [hP1, hP2]
  have hRootEq1 := rootFn_at pool master masterBytes ckAt (ts[i1]'hi1) i1 hj1
  have hOffR1 : off1 < (rootFn pool master masterBytes ckAt (ts[i1]'hi1) i1 j1).length := by
    rwa [hRootEq1]
  rcases hLex with hLtI | ⟨rfl, hLtJ⟩
  · have hInnerLt1 : flatPos (rootFn pool master masterBytes ckAt (ts[i1]'hi1) i1) j1 off1 <
        (txFn pool master masterBytes ckAt ts i1).length := by
      rw [txFn_of_committed pool master masterBytes ckAt ts hi1 hComm1]
      exact flatPos_lt_length _ hj1 hOffR1
    exact flatPos_lt_of_idx_lt _ hLtI hInnerLt1
  · unfold flatPos
    have hInner := flatPos_lt_of_idx_lt (rootFn pool master masterBytes ckAt (ts[i1]'hi1) i1) (off2 := off2) hLtJ hOffR1
    unfold flatPos at hInner
    omega

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:869-871 (AspisE2E.PoolLedgerRefinement.fin8_u8_val)
private theorem fin8_u8_val (l : Fin 8) (h : l.val < 2 ^ UScalarTy.U8.numBits) :
    (UScalar.ofNatCore l.val h : U8).val < 8 := by
  simp [UScalar.ofNatCore_val_eq]

-- source proofs/end-to-end/E2EPoolLedgerRefinement.lean:873-1094 (AspisE2E.PoolLedgerRefinement.pool_authentic_anchors_refines)
/-- **HEADLINE REFINEMENT 2 (`pool_authentic_anchors_refines`) — Phase C Closure (Items (a) & (b) CLOSED)**:
Proves `E2EUtxoConservation.LedgerHypotheses.hAuthenticAnchors` for `projectF16Seq hF16` directly
from:
- M-F1-6's exact premises `F16SequenceHyps` (via `E2EF16BoundCorollary.checkpoint_tree_sequence_invariant_bound`,
  eliminating the Phase B `LeafEventFromRootBound`, `M_F1_6_BoundConclusion`, and `TerminalRootExecutes` bridges),
- ADOPTED `AspisContracts.CoreSliceIteratorModel.poolChunksM31_12` (18 Nov 2026, `OWNER-DECISIONS-20261118.md` §11). -/
theorem pool_authentic_anchors_refinesSZ_table
    {pool master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (hF16Spec :
      ∀ (i : Nat) (hi : i < (initTx :: rest).length),
        ((initTx :: rest)[i]'hi).1.committed = true →
        ∀ (j : Nat) (hj : j < ((initTx :: rest)[i]'hi).1.instructions.length)
          (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
          (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
          (inputs : pair_forest.TerminalInputsV1),
          ((initTx :: rest)[i]'hi).1.instructions[j]'hj = .call ix infos sg b a ok body →
          ix.program_id = pool →
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
          terminalPoolBytes inputs.request = masterBytes →
          ∃ (snap : LeafProvenanceSnapshotBoundS (sp := sp) pool master masterBytes (initTx :: rest)),
            (snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)) ∧
            snap.snap.laneLeaves ∈ ckAt snap.txIdx snap.rootIdx ∧
            snap.snap.globalRoot = terminalAnchorRoot inputs.request ∧
            snap.snap.checkpointSeq = terminalAnchorSeq inputs.request) :
    ∀ (pos : Nat) (hPos : pos < (projectTxSeq pool master masterBytes ckAt (initTx :: rest)).length)
      (laneId : Fin 8) (pub : R0P.Public M31),
      (projectTxSeq pool master masterBytes ckAt (initTx :: rest))[pos]'hPos = .terminal laneId pub →
      ∃ (cIdx : Nat) (hc : cIdx < pos) (laneLeaves : Fin 8 → List DigestM31),
        (projectTxSeq pool master masterBytes ckAt (initTx :: rest))[cIdx]'(Nat.lt_trans hc hPos) = .checkpoint laneLeaves ∧
        pub.anchor = forestGlobalRoot nodeCompress emptyLeaf laneLeaves ∧
        ∀ (lane : Fin 8) (leaf : DigestM31), leaf ∈ laneLeaves lane →
          ∃ (eIdx : Nat) (he : eIdx < cIdx),
            ((projectTxSeq pool master masterBytes ckAt (initTx :: rest))[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hPos))).pairLeaf = some leaf := by
  obtain ⟨view, proj⟩ := poolChunksM31_12_implies_fieldProjection2 hChunks
  set ts : List ObservedTransaction13 := initTx :: rest
  intro pos hPos laneId pub hEvAt
  -- Step 1: Locate exact `(i, j)` of the terminal event at `pos`
  obtain ⟨i, hi, offTx, hOffTx, hPosEq, hGetTx⟩ :=
    flatMap_range_elem_origin (txFn pool master masterBytes ckAt ts) ts.length pos hPos
  have hTxComm : (ts[i]'hi).1.committed = true := by
    by_contra hNc
    have hEmpty : txFn pool master masterBytes ckAt ts i = [] := by
      unfold txFn txEvents; rw [List.getElem?_eq_getElem hi]; simp [hNc]
    rw [hEmpty] at hOffTx; simp at hOffTx
  have hTxEq := txFn_of_committed pool master masterBytes ckAt ts hi hTxComm
  have hOffTx' : offTx < ((List.range (ts[i]'hi).1.instructions.length).flatMap
      (rootFn pool master masterBytes ckAt (ts[i]'hi) i)).length := by
    rwa [← hTxEq]
  obtain ⟨j, hj, offRoot, hOffRoot, hOffTxEq, hGetRoot⟩ :=
    flatMap_range_elem_origin (rootFn pool master masterBytes ckAt (ts[i]'hi) i)
      (ts[i]'hi).1.instructions.length offTx hOffTx'
  have hRootEq := rootFn_at pool master masterBytes ckAt (ts[i]'hi) i hj
  have hPosSeq : pos = seqFlatPos pool master masterBytes ckAt ts i j offRoot := by
    unfold seqFlatPos; rw [List.getElem?_eq_getElem hi]; dsimp only; rw [← hOffTxEq, hPosEq]
  have hRootEv : (rootEvents pool master masterBytes ckAt i j ((ts[i]'hi).1.instructions[j]'hj))[offRoot]'(by rwa [← hRootEq]) =
      .terminal laneId pub := by
    have h1 : (txFn pool master masterBytes ckAt ts i)[offTx]'hOffTx = .terminal laneId pub :=
      hGetTx.symm.trans hEvAt
    have h2 : (rootFn pool master masterBytes ckAt (ts[i]'hi) i j)[offRoot]'hOffRoot = .terminal laneId pub := by
      have hSame : ((List.range (ts[i]'hi).1.instructions.length).flatMap
          (rootFn pool master masterBytes ckAt (ts[i]'hi) i))[offTx]'hOffTx' =
          (txFn pool master masterBytes ckAt ts i)[offTx]'hOffTx := by
        simp only [hTxEq]
      exact hGetRoot.symm.trans (hSame.trans h1)
    simpa only [hRootEq] using h2
  -- Step 2: Recover `rootToEvent = some (.terminal laneId pub)`
  have hRootToEv : rootToEvent pool master masterBytes ((ts[i]'hi).1.instructions[j]'hj) =
      some (.terminal laneId pub) := by
    unfold rootEvents at hRootEv
    cases hOpt : rootToEvent pool master masterBytes ((ts[i]'hi).1.instructions[j]'hj) with
    | none =>
      simp only [hOpt, Option.toList_none, List.nil_append, List.getElem_map] at hRootEv
      cases hRootEv
    | some ev =>
      cases offRoot with
      | zero =>
        simp only [hOpt, Option.toList_some, List.cons_append, List.getElem_cons_zero] at hRootEv
        exact congrArg some hRootEv
      | succ k =>
        simp only [hOpt, Option.toList_some, List.cons_append, List.nil_append,
          List.getElem_cons_succ, List.getElem_map] at hRootEv
        cases hRootEv
  -- Step 3: Unpack `rootToEvent = some (.terminal laneId pub)` to recover `(ix, infos, inputs)`
  cases hRCall : (ts[i]'hi).1.instructions[j]'hj with
  | atom _ _ => simp [hRCall, rootToEvent] at hRootToEv
  | seq _ _ => simp [hRCall, rootToEvent] at hRootToEv
  | call ix infos sg b a ok body =>
    rw [hRCall] at hRootToEv
    unfold rootToEvent at hRootToEv
    by_cases hProg : ix.program_id = pool
    · simp only [hProg, ↓reduceIte] at hRootToEv
      by_cases hDep : RootDepositWitness pool master infos ix.data.slice
      · simp only [hDep, ↓reduceDIte, Option.some.injEq] at hRootToEv
        cases hRootToEv
      · simp only [hDep, ↓reduceDIte] at hRootToEv
        by_cases hTerm : RootTerminalWitness pool masterBytes infos ix.data.slice
        · simp only [hTerm, ↓reduceDIte, Option.some.injEq, LedgerEvent.terminal.injEq] at hRootToEv
          rcases hRootToEv with ⟨_, hPubEq⟩
          set tInputs := Classical.choose hTerm
          set h1 := Classical.choose_spec hTerm
          have hSpec := Classical.choose_spec h1
          -- Step 4: Invoke strengthened M-F1-6 corollary directly!
          obtain ⟨snap, hSnapOrd, hSnapInCk, hSnapRoot, _⟩ :=
            hF16Spec i hi hTxComm j hj ix infos sg b a ok body tInputs hRCall hProg hSpec.1 hSpec.2.2
          change snap.snap.laneLeaves ∈ ckAt snap.txIdx snap.rootIdx at hSnapInCk
          -- Step 5: Locate the checkpoint event in `projectF16Seq hF16` at `(snap.txIdx, snap.rootIdx)`
          obtain ⟨ckOff, hCkOffLt, hCkAt⟩ := List.getElem_of_mem hSnapInCk
          set rCk := (ts[snap.txIdx]'snap.txLt).1.instructions[snap.rootIdx]'snap.rootLt
          set offCk := (rootToEvent pool master masterBytes rCk).toList.length + ckOff
          have hOffCkLt : offCk < (rootEvents pool master masterBytes ckAt snap.txIdx snap.rootIdx rCk).length := by
            unfold rootEvents; simp only [List.length_append, List.length_map, offCk]; omega
          obtain ⟨hCkPosLt, hCkPosGet⟩ := seqFlatPos_lt_and_getElem pool master masterBytes ckAt ts
            snap.txLt snap.txCommitted snap.rootLt hOffCkLt
          have hCkPosLtPos : seqFlatPos pool master masterBytes ckAt ts snap.txIdx snap.rootIdx offCk < pos := by
            rw [hPosSeq]
            exact seqFlatPos_lt_of_lex pool master masterBytes ckAt ts
              snap.txLt snap.txCommitted snap.rootLt hOffCkLt hi hSnapOrd
          have hCkEvEq : (projectTxSeq pool master masterBytes ckAt ts)[
              seqFlatPos pool master masterBytes ckAt ts snap.txIdx snap.rootIdx offCk]'hCkPosLt =
              .checkpoint (fun l => (snap.snap.laneLeaves l).map digest12ToM31) := by
            rw [hCkPosGet]
            unfold rootEvents
            have hGe : (rootToEvent pool master masterBytes rCk).toList.length ≤ offCk := by
              dsimp only [offCk]; omega
            rw [List.getElem_append_right hGe]
            have hSub : offCk - (rootToEvent pool master masterBytes rCk).toList.length = ckOff := by
              dsimp only [offCk]; omega
            simp only [List.getElem_map, hSub, hCkAt]
          -- Step 6: Prove `pub.anchor = forestGlobalRoot nodeCompress emptyLeaf ...`
          have hAnchorEq : pub.anchor =
              forestGlobalRoot nodeCompress emptyLeaf (fun l => (snap.snap.laneLeaves l).map digest12ToM31) := by
            rw [← hPubEq, terminalInputsToPublic_anchor, ← hSnapRoot, snap.snap.hGlobal]
            exact forestGlobalRoot_pool_toM31 snap.snap.laneLeaves snap.hLeavesCanon
          -- Step 7: Prove every leaf in `snap.snap.laneLeaves` comes from a strictly earlier event `eIdx < cIdx`
          refine ⟨seqFlatPos pool master masterBytes ckAt ts snap.txIdx snap.rootIdx offCk,
            hCkPosLtPos, (fun l => (snap.snap.laneLeaves l).map digest12ToM31), hCkEvEq, hAnchorEq, ?_⟩
          intro lane leafM hMemM
          rw [List.mem_map] at hMemM
          obtain ⟨leaf, hLeafMem, rfl⟩ := hMemM
          obtain ⟨evProv, hEvOrd, _, hEvPair⟩ := snap.hLeavesProvenance lane leaf hLeafMem
          let rEv := (ts[evProv.txIdx]'evProv.txLt).1.instructions[evProv.rootIdx]'evProv.rootLt
          have hEvMatch : ∃ evL : LedgerEvent,
              rootToEvent pool master masterBytes rEv = some evL ∧
              evL.pairLeaf = some (digest12ToM31 leaf) := by
            rcases evProv.hFromRoot with ⟨_, ixE, infosE, sgE, bE, aE, okE, bodyE, hREq, hP_E, hBody⟩
            cases hEvKind : evProv.ev with
            | deposit lD ownerKey amount assetId salt commitment pLeaf hComm0 hLane0 hPair0 =>
              rw [hEvKind] at hBody hEvPair
              dsimp only [InsertedLeafEvent.pairLeaf] at hEvPair
              subst hEvPair
              rcases hBody with ⟨rentE, r0E, r1E, logE, dInE, drvE, a0E, _, hLoadD, hDrvD,
                hA0D, hMD, hOw, hAmt, hAs, hSa, hCommD, hLaneD, ⟨wD, hSwD, hLwD⟩⟩
              have hL256 : lD.val < 2 ^ UScalarTy.U8.numBits := by
                have := lD.isLt; change lD.val < 2 ^ 8; omega
              have hLaneLt := fin8_u8_val lD hL256
              have hR2E : rootToEvent pool master masterBytes rEv =
                  some (.deposit ⟨(UScalar.ofNatCore lD.val hL256 : U8).val, hLaneLt⟩
                    (digest12ToM31 drvE.owner_key)
                    ⟨drvE.amount.val, (decode_deposit_canon_and_lt hDrvD).2.2.1⟩
                    (m31ToExact dInE.master.identity.asset_id)
                    (digest12ToM31 drvE.salt)) := by
                dsimp only [rEv]; rw [hREq]
                exact rootToEvent_of_deposit hLaneLt hP_E hLoadD hDrvD hA0D hMD hCommD hLaneD
              refine ⟨_, hR2E, ?_⟩
              have ⟨hOwCan, hSaCan, hAmtLt, _⟩ := decode_deposit_canon_and_lt hDrvD
              have hAmtCan : Canon drvE.amount := by unfold Canon; omega
              have hAsCan' : Canon dInE.master.identity.asset_id := load_deposit_inputs_asset_id_canon hLoadD
              have ⟨hCommCan, hCommM31⟩ :=
                pool_v1_note_commitment_toM31 view proj drvE.owner_key drvE.salt commitment
                  drvE.amount dInE.master.identity.asset_id hOwCan hSaCan hAmtCan hAsCan' hCommD
              have ⟨_, hLeafM31⟩ :=
                single_output_leaf_digest_toM31 commitment pLeaf wD hCommCan hSwD hLwD
              unfold LedgerEvent.pairLeaf
              rw [hLeafM31, hCommM31]
              rfl
            | terminalTransfer lT pubT pLeaf hPairT =>
              rw [hEvKind] at hBody hEvPair
              dsimp only [InsertedLeafEvent.pairLeaf] at hEvPair
              subst hEvPair
              rcases hBody with ⟨slotE, rentE, r0E, r1E, logE, tInE, _, hLoadT, hMT, hPubT, _⟩
              have ⟨hRecCan, hChgCan⟩ := (load_terminal_inputs_commitments_canon hLoadT).1 pubT hPubT
              have hNullT : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
                  tInE.request.public = .ok pubT.nullifier := by
                rw [hPubT]; rfl
              have hR2E : rootToEvent pool master masterBytes rEv =
                  some (.terminal ⟨tInE.output_lane.val, (load_terminal_inputs_nullifier_canon hLoadT hNullT).2⟩
                    (terminalInputsToPublic tInE)) := by
                dsimp only [rEv]; rw [hREq]
                exact rootToEvent_of_terminal hP_E hLoadT hNullT hMT
              refine ⟨_, hR2E, ?_⟩
              unfold LedgerEvent.pairLeaf
              rw [hPairT]
              exact terminalInputsToPublic_pairLeaf_transfer hPubT hRecCan hChgCan
            | terminalWithdrawal lW pubW pLeaf hPairW =>
              rw [hEvKind] at hBody hEvPair
              dsimp only [InsertedLeafEvent.pairLeaf] at hEvPair
              subst hEvPair
              rcases hBody with ⟨slotE, rentE, r0E, r1E, logE, tInE, _, hLoadT, hMT, hPubW, _⟩
              have hChgCan := (load_terminal_inputs_commitments_canon hLoadT).2 pubW hPubW
              have hNullW : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
                  tInE.request.public = .ok pubW.nullifier := by
                rw [hPubW]; rfl
              have hR2E : rootToEvent pool master masterBytes rEv =
                  some (.terminal ⟨tInE.output_lane.val, (load_terminal_inputs_nullifier_canon hLoadT hNullW).2⟩
                    (terminalInputsToPublic tInE)) := by
                dsimp only [rEv]; rw [hREq]
                exact rootToEvent_of_terminal hP_E hLoadT hNullW hMT
              refine ⟨_, hR2E, ?_⟩
              unfold LedgerEvent.pairLeaf
              rw [hPairW]
              exact terminalInputsToPublic_pairLeaf_withdrawal hPubW hChgCan
          obtain ⟨evL, hR2E, hPairEq⟩ := hEvMatch
          have hZeroLt : 0 < (rootEvents pool master masterBytes ckAt evProv.txIdx evProv.rootIdx rEv).length := by
            unfold rootEvents; rw [hR2E]; simp
          obtain ⟨hEvPosLt, hEvPosGet⟩ := seqFlatPos_lt_and_getElem pool master masterBytes ckAt ts
            evProv.txLt evProv.txCommitted evProv.rootLt hZeroLt
          have hEvPosLtCk : seqFlatPos pool master masterBytes ckAt ts evProv.txIdx evProv.rootIdx 0 <
              seqFlatPos pool master masterBytes ckAt ts snap.txIdx snap.rootIdx offCk :=
            seqFlatPos_lt_of_lex pool master masterBytes ckAt ts
              evProv.txLt evProv.txCommitted evProv.rootLt hZeroLt snap.txLt hEvOrd
          refine ⟨seqFlatPos pool master masterBytes ckAt ts evProv.txIdx evProv.rootIdx 0, hEvPosLtCk, ?_⟩
          have hAt0 : (projectTxSeq pool master masterBytes ckAt ts)[
              seqFlatPos pool master masterBytes ckAt ts evProv.txIdx evProv.rootIdx 0]'hEvPosLt = evL := by
            rw [hEvPosGet]
            dsimp only [rEv] at hR2E hZeroLt
            unfold rootEvents
            simp only [hR2E, Option.toList_some, List.cons_append, List.getElem_cons_zero]
          rw [hAt0, hPairEq]
        · simp only [hTerm, ↓reduceDIte] at hRootToEv; cases hRootToEv
    · simp only [hProg, ↓reduceIte] at hRootToEv; cases hRootToEv

theorem pool_authentic_anchors_refinesSZ
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (hF16 : F16SequenceHypsSZ (sp := sp) pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    ∀ (pos : Nat) (hPos : pos < (projectF16SeqSZ (sp := sp) hF16).length)
      (laneId : Fin 8) (pub : R0P.Public M31),
      (projectF16SeqSZ (sp := sp) hF16)[pos]'hPos = .terminal laneId pub →
      ∃ (cIdx : Nat) (hc : cIdx < pos) (laneLeaves : Fin 8 → List DigestM31),
        (projectF16SeqSZ (sp := sp) hF16)[cIdx]'(Nat.lt_trans hc hPos) = .checkpoint laneLeaves ∧
        pub.anchor = forestGlobalRoot nodeCompress emptyLeaf laneLeaves ∧
        ∀ (lane : Fin 8) (leaf : DigestM31), leaf ∈ laneLeaves lane →
          ∃ (eIdx : Nat) (he : eIdx < cIdx),
            ((projectF16SeqSZ (sp := sp) hF16)[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hPos))).pairLeaf = some leaf := by

  exact pool_authentic_anchors_refinesSZ_table (sp := sp) hChunks (f16CheckpointTableSZ sp hF16)
    (Classical.choose_spec (checkpoint_tree_sequence_invariant_boundSZ hF16))

def replayTable (sp : TerminalSpec)
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hF16 : F16SequenceHypsSZ (sp := sp) pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    Nat → Nat → List (Fin 8 → List Digest12) :=
  Classical.choose ((checkpoint_tree_sequence_invariant_boundSZ_replay (sp := sp)) hF16)

def replayLedger (sp : TerminalSpec)
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hF16 : F16SequenceHypsSZ (sp := sp) pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    List LedgerEvent :=
  projectTxSeq pool master masterBytes (replayTable (sp := sp) hF16) (initTx :: rest)

theorem replayTable_ordered
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hF16 : F16SequenceHypsSZ (sp := sp) pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    ∃ evs : List (LeafEventProvenanceBoundS (sp := sp) pool master masterBytes (initTx :: rest)),
      InOrder sp pool master masterBytes (HarvestCache.committedRoots (initTx :: rest))
        (evs.map LeafEventProvenanceBoundS.ev) ∧
      HarvestCache.TableCovered ((hF16.initTail.filter (HarvestCache.owned pool master)).length + HarvestCache.billed pool master rest)
        (evs.map LeafEventProvenanceBoundS.ev) (replayTable sp hF16) :=
  (Classical.choose_spec (checkpoint_tree_sequence_invariant_boundSZ_replay hF16)).1

#print axioms replayTable_ordered

theorem replayTable_cost
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hF16 : F16SequenceHypsSZ (sp := sp) pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    ∃ evs : List (LeafEventProvenanceBoundS (sp := sp) pool master masterBytes (initTx :: rest)),
      HarvestCache.TableCovered ((hF16.initTail.filter (HarvestCache.owned pool master)).length + HarvestCache.billed pool master rest)
        (evs.map LeafEventProvenanceBoundS.ev) (replayTable sp hF16) :=
  by
    obtain ⟨evs, _, covered⟩ := replayTable_ordered hF16
    exact ⟨evs, covered⟩

theorem replayLedger_anchors
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (hF16 : F16SequenceHypsSZ (sp := sp) pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    ∀ (pos : Nat) (hPos : pos < (replayLedger (sp := sp) hF16).length)
      (laneId : Fin 8) (pub : R0P.Public M31),
      (replayLedger (sp := sp) hF16)[pos]'hPos = .terminal laneId pub →
      ∃ (cIdx : Nat) (hc : cIdx < pos) (laneLeaves : Fin 8 → List DigestM31),
        (replayLedger (sp := sp) hF16)[cIdx]'(Nat.lt_trans hc hPos) = .checkpoint laneLeaves ∧
        pub.anchor = forestGlobalRoot nodeCompress emptyLeaf laneLeaves ∧
        ∀ (lane : Fin 8) (leaf : DigestM31), leaf ∈ laneLeaves lane →
          ∃ (eIdx : Nat) (he : eIdx < cIdx),
            ((replayLedger (sp := sp) hF16)[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hPos))).pairLeaf = some leaf := by

  exact pool_authentic_anchors_refinesSZ_table (sp := sp) hChunks (replayTable sp hF16)
    (Classical.choose_spec (checkpoint_tree_sequence_invariant_boundSZ_replay hF16)).2

#print axioms replayLedger_anchors
#print axioms replayTable_cost
#print axioms pool_authentic_anchors_refinesSZ

end AspisE2E.PoolLedgerRefinement.PortS

