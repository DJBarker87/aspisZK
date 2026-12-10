import E2EMerkleForestModel
import R0P.Core
import R0P.Poseidon
import AspisV8R15.ExactTowerBase
import AspisFormal.Pool.V7PairLeafOccupancy
import PublicOptionShape
import Mathlib.Data.Multiset.Sum

/-!
# E2EUtxoConservation — M-F1-7 (`utxo_conservation_from_poseidon2_cr`): Combinatorial Core & Exact Statement

Implements Phase A Deliverables 1 and 2 of `docs/end-to-end/E2E-SCOPE.md` row **M-F1-7** on the
HVZK target pin (`codex/hvzk-pin-20261209`, commit `e2463e06235`).

## Import Hygiene (HVZK Pin Discipline)
- Imports ONLY modules whose entire transitive closure is byte-identical between `main`
  (`f8885630f3c`, sealed objects in `OFFLOADS/pnland-ed79a5b0bb9/stage/objects`) and the HVZK pin
  (`e2463e06235`): `R0P.Core`, `R0P.Poseidon`, `AspisV8R15.ExactTowerBase`,
  `AspisFormal.Pool.V7PairLeafOccupancy`, `PublicOptionShape`, and the ported pure-Mathlib
  `E2EMerkleForestModel` (from `codex/e2e-f16-20261209`, `349d6fe1524`).
- `SpendRelation.lean` and `R0P/Semantics.lean` themselves are unchanged on the HVZK pin, but
  transitively reach `R0P/Copy.lean` (changed for muted `copy_residual` on the HVZK pin) via
  `R1InputPairSelection → R1SpendSemantics → R0P/PositivityChain`. Per the quiet-NUC no-cone-rebuild
  rule, we do NOT import `SpendRelation` or `R0P/Semantics`; instead we reproduce the exact
  `R0P/Semantics.lean:24-71` hash/Merkle definitions verbatim over `R0P.poseidonPermutation` and
  state `SpendRelationCore` verbatim from `SpendRelation.lean:16-47` and
  `R1InputWitnessCore.lean:13-22`. Once the HVZK cone is replayed, `Rspend pub w → SpendRelationCore pub w`
  is a definitional projection.

## Contents
1. **Verbatim `R0P.Semantics` Poseidon2 primitives** (`ownerKey`, `nullifierHash`, `noteCommitment`,
   `nodeCompress`, `merkleRoot`) over `R0P.poseidonPermutation` and `M31Exact = ZMod (2^31 - 1)`,
   plus `merkleRoot_eq_merklePathFold` bridging directly to `E2EMerkleForestModel.merklePathFold`.
2. **Exact per-spend hypotheses matching the proved upstream theorems**:
   - M-F1-3 (`codex/e2e-f13-20261209` `7f8864b4bc1`): extracted `SpendWitness` satisfying
     `SpendRelationCore pub w` (`GSByteJointSpendExtractor.returned_valid`).
   - M-F1-5 (`codex/ds-inv-20261208` `7f7ddd1594d`): `(ledgerNullifiers events).Nodup`
     (`PoolSeq4.pool_sequence_no_double_spend`, single-master sequences).
   - M-F1-6 (`codex/e2e-f16-20261209` `349d6fe1524`): every accepted spend's `pub.anchor` equals
     `forestGlobalRoot nodeCompress emptyLeaf snap.laneLeaves` for a strictly earlier checkpoint
     snapshot whose leaves all came from strictly earlier deposits or terminal outputs
     (`LeafProvenance.checkpoint_tree_sequence_invariant`).
   - Sequence-local Poseidon2 collision-freeness (`nodeCompress`, `noteCommitment`, `ownerKey`)
     AND **zero-preimage resistance of `noteCommitment`** (explicitly surfaced because
     `V7PairLeafOccupancy.PairLeaf.SelectedSlotIsSpendable false` allows slot 0 of an unallocated
     empty leaf `emptyLeaf = nodeCompress zeroDigest zeroDigest` unless `noteCommitment ≠ zeroDigest`).
     Sequence-local predicates avoid the pigeonhole-false global injectivity assumption while
     trivially implying the global break events for the computational P2CR reduction.
3. **Pure Combinatorial Core (`utxo_conservation_dichotomy`, `utxo_conservation_core`)**:
   No probability. Proves exact multiset conservation
   `totalWithdrawn + totalFees + unspentValue = totalDeposited`, hence both
   `totalWithdrawn + totalFees + unspentValue ≤ totalDeposited` and
   `totalWithdrawn + totalFees + unspentDistinctValue ≤ totalDeposited` (and
   `totalWithdrawn + totalFees ≤ totalDeposited`).
4. **Exact Probabilistic M-F1-7 Statement (`utxo_conservation_from_poseidon2_cr`) & D4 Bound Lemmas**:
   Formalizes `Poseidon2FullCRBound` (adopted 9 Dec 2026, generalizing M-F1-6's `Poseidon2CRBound`
   with explicit query count `Q_P_tot`), proves the union bound
   `prob ConservationViolation ≤ ε_sound + ε_marker + ε_P2CR`, and proves exact `2^-100`
   multiples for every term (`ε_sound`, `ε_marker = 0` for soundness / `ε_marker_224`, `ε_P2CR`).

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.UtxoConservation

open R0P AspisV8R15.ExactTowerBase AspisPool.V7PairLeafOccupancy
open AspisR1.PublicOptionShape AspisE2E.MerkleForest

abbrev M31 := M31Exact
abbrev DigestM31 := R0P.Digest M31

/-- Canonical all-zero 8-limb M31 digest (`zeroDigest`). -/
def zeroDigest : DigestM31 := fun _ => 0

/-! ## 1. Verbatim `R0P.Semantics` Hash & Merkle Primitives (`proofs/foundations/core/R0P/Semantics.lean:24-71`) -/

/-- `R0P/Semantics.lean:24` (`poseidon2.rs:515-517`). -/
def spongeInit (domain len : M31) : Fin 16 → M31 :=
  fun l => if l = 8 then domain else if l = 9 then len else 0

/-- `R0P/Semantics.lean:28` (`poseidon2.rs:522-524`). -/
def absorb (s : Fin 16 → M31) (chunk : DigestM31) : Fin 16 → M31 :=
  fun l => if h : l.val < 8 then s l + chunk ⟨l.val, h⟩ else s l

/-- `R0P/Semantics.lean:31`. -/
def spongeStep (s : Fin 16 → M31) (chunk : DigestM31) : Fin 16 → M31 :=
  R0P.poseidonPermutation (absorb s chunk)

/-- `R0P/Semantics.lean:35` (`poseidon2.rs:528`). -/
def digestOf (s : Fin 16 → M31) : DigestM31 := fun i => s ⟨i.val, by omega⟩

/-- `R0P/Semantics.lean:38` (`spend.rs:14`, `hash_owner_key`). -/
def ownerKey (sk : DigestM31) : DigestM31 :=
  digestOf (spongeStep (spongeInit 0x4153_0001 8) sk)

/-- `R0P/Semantics.lean:42` (`spend.rs:15`, `hash_nullifier`). -/
def nullifierHash (sk salt : DigestM31) : DigestM31 :=
  digestOf (spongeStep (spongeStep (spongeInit 0x4153_0002 16) sk) salt)

/-- `R0P/Semantics.lean:47` (`spend.rs:150-167`, `hash_fields DOMAIN_NOTE`). -/
def noteCommitment (pk : DigestM31) (value asset : M31) (salt : DigestM31) : DigestM31 :=
  let chunk2 : DigestM31 := fun i =>
    if i.val = 0 then value else if i.val = 1 then asset else salt ⟨i.val - 2, by omega⟩
  let chunk3 : DigestM31 := fun i => if h : i.val < 2 then salt ⟨i.val + 6, by omega⟩ else 0
  digestOf (spongeStep (spongeStep (spongeStep (spongeInit 0x4153_0003 18) pk) chunk2) chunk3)

/-- `R0P/Semantics.lean:54` (`pair_forest_trace.rs:168-175`, `merkle_node_compress_v3`). -/
def nodeCompress (left right : DigestM31) : DigestM31 :=
  digestOf (R0P.poseidonPermutation (fun l =>
    if h : l.val < 8 then left ⟨l.val, h⟩
    else if l.val = 15 then right 7 - (1051521018 : M31)
    else right ⟨l.val - 8, by omega⟩))

/-- `R0P/Semantics.lean:62`. -/
def r0pMerkleStep (cur : DigestM31) (bit : Bool) (sibling : DigestM31) : DigestM31 :=
  if bit then nodeCompress sibling cur else nodeCompress cur sibling

/-- `R0P/Semantics.lean:65`. -/
def merkleRootAux (cur : DigestM31) (path : Fin 24 → Bool × DigestM31) : Nat → DigestM31
  | 0 => cur
  | n + 1 =>
    if h : n < 24 then
      r0pMerkleStep (merkleRootAux cur path n) (path ⟨n, h⟩).1 (path ⟨n, h⟩).2
    else merkleRootAux cur path n

/-- `R0P/Semantics.lean:70`. -/
def merkleRoot (leaf : DigestM31) (path : Fin 24 → Bool × DigestM31) : DigestM31 :=
  merkleRootAux leaf path 24

/-- Canonical empty pair leaf in the depth-20 lane trees (`E2ELeafTreeCore.lean`:
`poolEmptyLeaf = poolCompress zeroDigest zeroDigest`). -/
def emptyLeaf : DigestM31 := nodeCompress zeroDigest zeroDigest

attribute [local irreducible] R0P.poseidonPermutation nodeCompress noteCommitment ownerKey nullifierHash

theorem merkleRootAux_eq_merklePathFold (leaf : DigestM31) (path : Fin 24 → Bool × DigestM31)
    (n : Nat) (hn : n ≤ 24) :
    merkleRootAux leaf path n =
      merklePathFold nodeCompress leaf n (fun i : Fin n => path ⟨i.val, by omega⟩) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < 24 := by omega
    unfold merkleRootAux merklePathFold
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    have hprev : (fun i : Fin n => path ⟨i.castSucc.val, by omega⟩) =
        (fun i : Fin n => path ⟨i.val, by omega⟩) := rfl
    rw [ih (by omega)]
    rfl

/-- Exact equality between `R0P.merkleRoot` (`R0P/Semantics.lean:70`) and
`E2EMerkleForestModel.merklePathFold` at depth 24. -/
theorem merkleRoot_eq_merklePathFold (leaf : DigestM31) (path : Fin 24 → Bool × DigestM31) :
    merkleRoot leaf path = merklePathFold nodeCompress leaf 24 path := by
  simpa [merkleRoot] using merkleRootAux_eq_merklePathFold leaf path 24 (le_refl 24)

/-! ### Elementary `M31Exact` Injectivity on `< 2^30` -/

theorem two_pow_30_lt_P : 2 ^ 30 < P := by norm_num [P]

theorem m31_val_natCast_lt {n : Nat} (hn : n < 2 ^ 30) : ((n : M31)).val = n := by
  have hlt : n < P := lt_trans hn two_pow_30_lt_P
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem m31_natCast_inj_lt_2pow30 {a b : Nat} (ha : a < 2 ^ 30) (hb : b < 2 ^ 30)
    (heq : (a : M31) = (b : M31)) : a = b := by
  have h1 := congrArg ZMod.val heq
  rw [m31_val_natCast_lt ha, m31_val_natCast_lt hb] at h1
  exact h1

/-! ## 2. Exact Spend Witness & Spend Relation (`SpendRelation.lean:16-47`, `R1InputWitnessCore.lean:13-22`) -/

/-- Exact fields of `AspisR1.SpendRelation.Witness M31Exact` (`SpendRelation.lean:16-27`). -/
structure SpendWitness where
  inputValue : Fin (2 ^ 30)
  outputValue : Fin (2 ^ 30)
  changeValue : Fin (2 ^ 30)
  sk : DigestM31
  salt : DigestM31
  path : Fin 24 → Bool × DigestM31
  pair : PairLeaf M31
  recipientOwner : DigestM31
  recipientSalt : DigestM31
  changeOwner : DigestM31
  changeSalt : DigestM31

def recipientCommitment (pub : R0P.Public M31) (w : SpendWitness) : DigestM31 :=
  noteCommitment w.recipientOwner (w.outputValue.val : M31) pub.assetId w.recipientSalt

def changeCommitment (pub : R0P.Public M31) (w : SpendWitness) : DigestM31 :=
  noteCommitment w.changeOwner (w.changeValue.val : M31) pub.assetId w.changeSalt

def inputCommitment (pub : R0P.Public M31) (w : SpendWitness) : DigestM31 :=
  noteCommitment (ownerKey w.sk) (w.inputValue.val : M31) pub.assetId w.salt

def variantOutput (pub : R0P.Public M31) (w : SpendWitness) : Prop :=
  match pub.variant with
  | .privateTransfer => pub.recipient = some (recipientCommitment pub w)
  | .withdrawal => pub.withdrawalAmount = some (w.outputValue.val : M31)

/-- Exact 6 clauses of `AspisR1.InputWitnessCore.Relation` (`R1InputWitnessCore.lean:13-22`). -/
structure InputWitnessRel (pub : R0P.Public M31) (value : M31) (sk salt : DigestM31)
    (path : Fin 24 → Bool × DigestM31) (pair : PairLeaf M31) : Prop where
  valid : pair.Valid
  spendable : pair.SelectedSlotIsSpendable (path 0).1
  commitment : pair.selectedCommitment (path 0).1 =
    noteCommitment (ownerKey sk) value pub.assetId salt
  sibling : (path 0).2 = if (path 0).1 then pair.firstCommitment else pair.secondCommitment
  nullifier : pub.nullifier = nullifierHash sk salt
  membership : pub.anchor =
    merkleRoot (noteCommitment (ownerKey sk) value pub.assetId salt) path

/-- Exact spend-relation clauses of `AspisR1.SpendRelation.Rspend` (`SpendRelation.lean:42-47`)
consumed by UTXO conservation. (`AppendBinding` is already consumed by M-F1-6 to authenticate the
output pair-leaf append.) -/
def SpendRelationCore (pub : R0P.Public M31) (w : SpendWitness) : Prop :=
  AspisR1.PublicOptionShape.canonical pub ∧
    InputWitnessRel pub (w.inputValue.val : M31) w.sk w.salt w.path w.pair ∧
    w.inputValue.val = w.outputValue.val + w.changeValue.val + pub.fee_amount.val ∧
    pub.change = changeCommitment pub w ∧
    variantOutput pub w

/-- Exact analogue of `AspisR1.InputWitnessCore.pair_head` (`R1InputWitnessCore.lean:52-59`). -/
theorem pair_head {pub : R0P.Public M31} {value : M31} {sk salt : DigestM31}
    {path : Fin 24 → Bool × DigestM31} {pair : PairLeaf M31}
    (h : InputWitnessRel pub value sk salt path pair) :
    r0pMerkleStep (noteCommitment (ownerKey sk) value pub.assetId salt) (path 0).1 (path 0).2 =
      nodeCompress pair.firstCommitment pair.secondCommitment := by
  rw [← h.commitment, h.sibling]
  cases hb : (path 0).1 <;>
    simp only [PairLeaf.selectedCommitment, r0pMerkleStep, Bool.false_eq_true, ite_false, ite_true]

/-- Public withdrawn note units read directly from `pub : R0P.Public M31` (no witness needed). -/
def pubWithdrawnAmount (pub : R0P.Public M31) : Nat :=
  match pub.variant, pub.withdrawalAmount with
  | .withdrawal, some v => v.val
  | _, _ => 0

/-- Public fee note units read directly from `pub : R0P.Public M31`. -/
def pubFeeAmount (pub : R0P.Public M31) : Nat := pub.fee_amount.val

/-- Output pair-leaf digest of a canonical terminal public statement, matching
`E2ELeafTreeCore.terminalOutputPairDigest` (M-F1-6) and `SpendRelation.outputPair`. -/
def terminalPairLeaf (pub : R0P.Public M31) : Option DigestM31 :=
  match pub.variant with
  | .privateTransfer => pub.recipient.map (fun r => nodeCompress r pub.change)
  | .withdrawal => some (nodeCompress pub.change zeroDigest)

theorem pubWithdrawnAmount_eq_of_rspend {pub : R0P.Public M31} {w : SpendWitness}
    (h : SpendRelationCore pub w) :
    pubWithdrawnAmount pub = match pub.variant with
      | .privateTransfer => 0
      | .withdrawal => w.outputValue.val := by
  have hv := h.2.2.2.2
  cases hvar : pub.variant with
  | privateTransfer => simp [pubWithdrawnAmount, hvar]
  | withdrawal =>
    simp only [variantOutput, hvar] at hv
    simp only [pubWithdrawnAmount, hvar, hv]
    exact m31_val_natCast_lt w.outputValue.isLt

/-! ## 3. Committed Single-Master Ledger Events & Exact Upstream Hypothesis Shape -/

/-- One committed single-master Pool operation in chronological order, matching the exact
Pool-event taxonomy of M-F1-5 (`PoolDoubleSpendSeq4`), M-F1-6 (`E2ELeafTreeCore.InsertedLeafEvent`
and `RecordedForestSnapshot`), and M-F1-3 (`E2ENativeDebitsJoin`). -/
inductive LedgerEvent where
  /-- `AS8D` deposit (`deposit_transport.rs:156` enforces `amount < 2^30`). -/
  | deposit (laneId : Fin 8) (owner : DigestM31) (amount : Fin (2 ^ 30)) (assetId : M31) (salt : DigestM31)
  /-- `AS8C` checkpoint recording the 8-lane forest snapshot (`RecordedForestSnapshot`). -/
  | checkpoint (laneLeaves : Fin 8 → List DigestM31)
  /-- `ASQ8` terminal spend (`PrivateTransfer` or `Withdrawal`, with or without fee). -/
  | terminal (laneId : Fin 8) (pub : R0P.Public M31)

/-- Pair leaf inserted into the Pool's 8-lane forest by a committed event (`none` for checkpoints). -/
def LedgerEvent.pairLeaf : LedgerEvent → Option DigestM31
  | .deposit _ owner amount assetId salt =>
      some (nodeCompress (noteCommitment owner (amount.val : M31) assetId salt) zeroDigest)
  | .checkpoint _ => none
  | .terminal _ pub => terminalPairLeaf pub

/-- Nullifier emitted by a committed event (`some pub.nullifier` for terminals, matching
`PoolDoubleSpendSeq4.rootNullifier`). -/
def LedgerEvent.nullifier? : LedgerEvent → Option DigestM31
  | .terminal _ pub => some pub.nullifier
  | _ => none

/-- Public ledger nullifier list (exact analogue of `PoolDoubleSpendSeq4.committedNullifiers`). -/
def ledgerNullifiers (events : List LedgerEvent) : List DigestM31 :=
  events.filterMap LedgerEvent.nullifier?

/-- Total publicly deposited note units across `events`. -/
def totalDeposited (events : List LedgerEvent) : Nat :=
  (events.map fun
    | .deposit _ _ amount _ _ => amount.val
    | _ => 0).sum

/-- Total publicly withdrawn note units across `events`. -/
def totalWithdrawn (events : List LedgerEvent) : Nat :=
  (events.map fun
    | .terminal _ pub => pubWithdrawnAmount pub
    | _ => 0).sum

/-- Total publicly charged relayer fee note units across `events`. -/
def totalFees (events : List LedgerEvent) : Nat :=
  (events.map fun
    | .terminal _ pub => pubFeeAmount pub
    | _ => 0).sum

/-- A note preimage `(owner, value, assetId, salt)` whose commitment is `noteCommitment`. -/
structure NotePreimage where
  owner : DigestM31
  value : Fin (2 ^ 30)
  assetId : M31
  salt : DigestM31

def NotePreimage.commit (p : NotePreimage) : DigestM31 :=
  noteCommitment p.owner (p.value.val : M31) p.assetId p.salt

/-- Deposit-created `(commitment, value)` notes across `events`. -/
def depositNotes (events : List LedgerEvent) : Multiset (DigestM31 × Nat) :=
  Multiset.ofList (events.flatMap fun
    | .deposit _ owner amount assetId salt =>
        [(noteCommitment owner (amount.val : M31) assetId salt, amount.val)]
    | _ => [])

/-- Spend-created output `(commitment, value)` notes across `events` (given extracted witnesses
`extW : Nat → Option SpendWitness`).
- `PrivateTransfer`: recipient note `(r, w.outputValue.val)` and change note `(pub.change, w.changeValue.val)`.
- `Withdrawal`: change note `(pub.change, w.changeValue.val)`. -/
def spendOutputNotes (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    Multiset (DigestM31 × Nat) :=
  Multiset.ofList ((List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent) with
    | some (LedgerEvent.terminal _ pub) =>
        match extW i with
        | some w =>
            match pub.variant, pub.recipient with
            | .privateTransfer, some r =>
                [(r, w.outputValue.val), (pub.change, w.changeValue.val)]
            | .withdrawal, _ =>
                [(pub.change, w.changeValue.val)]
            | _, _ => []
        | none => []
    | _ => [])

/-- All notes created by deposits or spend outputs across `events`. -/
def createdNotes (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    Multiset (DigestM31 × Nat) :=
  depositNotes events + spendOutputNotes events extW

/-- Input `(commitment, value)` notes spent by terminal events across `events` (in index order). -/
def spentNotesList (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    List (DigestM31 × Nat) :=
  (List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent) with
    | some (LedgerEvent.terminal _ pub) =>
        match extW i with
        | some w => [(inputCommitment pub w, w.inputValue.val)]
        | none => []
    | _ => []

def spentNotes (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    Multiset (DigestM31 × Nat) :=
  Multiset.ofList (spentNotesList events extW)

/-- Multiset of unspent notes (`createdNotes - spentNotes`). -/
def unspentNotes (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    Multiset (DigestM31 × Nat) :=
  createdNotes events extW - spentNotes events extW

/-- Sub-multiset of created notes whose commitment was never spent. -/
def unspentDistinctNotes (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    Multiset (DigestM31 × Nat) :=
  let spentC := (spentNotesList events extW).map Prod.fst
  (createdNotes events extW).filter (fun nv => decide (nv.1 ∉ spentC))

/-- Value sum of a multiset of `(commitment, value)` notes. -/
def notesValue (m : Multiset (DigestM31 × Nat)) : Nat :=
  (m.map Prod.snd).sum

def unspentValue (events : List LedgerEvent) (extW : Nat → Option SpendWitness) : Nat :=
  notesValue (unspentNotes events extW)

def unspentDistinctValue (events : List LedgerEvent) (extW : Nat → Option SpendWitness) : Nat :=
  notesValue (unspentDistinctNotes events extW)

/-! ### Exact Per-Spend Hypotheses (Citing M-F1-3, M-F1-5, M-F1-6) -/

/-- **Upstream Hypotheses Package (`LedgerHypotheses`)** — takes ONLY the exact conclusions of
M-F1-3, M-F1-5, and M-F1-6 (no invented stronger premises, no hidden conclusion):
1. `hSpendValid` (**M-F1-3**, `E2ENativeDebitsJoin.native_debits_backed_unaided` +
   `GSByteJointSpendExtractor.returned_valid`): every committed terminal spend at index `i` has an
   extracted witness `w` with `SpendRelationCore pub w`.
2. `hNullifiersNodup` (**M-F1-5**, `PoolSeq4.pool_sequence_no_double_spend`, single master):
   `(ledgerNullifiers events).Nodup`.
3. `hAuthenticAnchors` (**M-F1-6**, `LeafProvenance.checkpoint_tree_sequence_invariant`): every
   committed terminal spend at index `i` has `pub.anchor = forestGlobalRoot nodeCompress emptyLeaf laneLeaves`
   for a strictly earlier checkpoint `cIdx < i`, and every leaf `leaf ∈ laneLeaves lane` was inserted
   by a strictly earlier deposit or terminal event `eIdx < cIdx` (`events[eIdx].pairLeaf = some leaf`). -/
structure LedgerHypotheses (events : List LedgerEvent) (extW : Nat → Option SpendWitness) : Prop where
  hSpendValid : ∀ (i : Nat) (hi : i < events.length) (laneId : Fin 8) (pub : R0P.Public M31),
    events[i]'hi = .terminal laneId pub →
    ∃ w, extW i = some w ∧ SpendRelationCore pub w
  hNullifiersNodup : (ledgerNullifiers events).Nodup
  hAuthenticAnchors : ∀ (i : Nat) (hi : i < events.length) (laneId : Fin 8) (pub : R0P.Public M31),
    events[i]'hi = .terminal laneId pub →
    ∃ (cIdx : Nat) (hc : cIdx < i) (laneLeaves : Fin 8 → List DigestM31),
      events[cIdx]'(Nat.lt_trans hc hi) = .checkpoint laneLeaves ∧
      pub.anchor = forestGlobalRoot nodeCompress emptyLeaf laneLeaves ∧
      ∀ (lane : Fin 8) (leaf : DigestM31), leaf ∈ laneLeaves lane →
        ∃ (eIdx : Nat) (he : eIdx < cIdx),
          (events[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hi))).pairLeaf = some leaf

/-! ## 4. Sequence-Local & Global Poseidon2 Collision / Zero-Preimage Predicates -/

/-- Exact `(left, right)` pairs compressed along a depth-`d` Merkle path fold. -/
def pathCompressPairs (leaf : DigestM31) : (d : Nat) → (Fin d → Bool × DigestM31) → List (DigestM31 × DigestM31)
  | 0, _ => []
  | d + 1, path =>
      let prev := merklePathFold nodeCompress leaf d (fun i => path i.castSucc)
      let step := path ⟨d, Nat.lt_succ_self d⟩
      let pair := if step.1 then (step.2, prev) else (prev, step.2)
      pair :: pathCompressPairs leaf d (fun i => path i.castSucc)

/-- Exact `(left, right)` pairs compressed inside a depth-`d` subtree `subtreeAt`. -/
def subtreeCompressPairs : Nat → Nat → List DigestM31 → List (DigestM31 × DigestM31)
  | 0, _, _ => []
  | d + 1, start, leaves =>
      if leaves.length ≤ start then
        -- Entire subtree is empty: only the empty-chain compressions `0..d` appear.
        (emptyNode nodeCompress emptyLeaf d, emptyNode nodeCompress emptyLeaf d) ::
          subtreeCompressPairs d start []
      else
        let l := subtreeAt nodeCompress emptyLeaf d start leaves
        let r := subtreeAt nodeCompress emptyLeaf d (start + 2 ^ d) leaves
        (l, r) :: (subtreeCompressPairs d start leaves ++
          subtreeCompressPairs d (start + 2 ^ d) leaves)

/-- Exact `(left, right)` pairs compressed inside the 7-hash super-tree + 8 depth-20 lane trees
of a checkpoint snapshot `laneLeaves`, plus `(zeroDigest, zeroDigest)` for `emptyLeaf`. -/
def forestCompressPairs (laneLeaves : Fin 8 → List DigestM31) : List (DigestM31 × DigestM31) :=
  let r : Fin 8 → DigestM31 := fun i => subtreeAt nodeCompress emptyLeaf 20 0 (laneLeaves i)
  let l0 := nodeCompress (r ⟨0, by decide⟩) (r ⟨1, by decide⟩)
  let l1 := nodeCompress (r ⟨2, by decide⟩) (r ⟨3, by decide⟩)
  let l2 := nodeCompress (r ⟨4, by decide⟩) (r ⟨5, by decide⟩)
  let l3 := nodeCompress (r ⟨6, by decide⟩) (r ⟨7, by decide⟩)
  let m0 := nodeCompress l0 l1
  let m1 := nodeCompress l2 l3
  let superPairs :=
    [(zeroDigest, zeroDigest),
     (m0, m1), (l0, l1), (l2, l3),
     (r ⟨0, by decide⟩, r ⟨1, by decide⟩),
     (r ⟨2, by decide⟩, r ⟨3, by decide⟩),
     (r ⟨4, by decide⟩, r ⟨5, by decide⟩),
     (r ⟨6, by decide⟩, r ⟨7, by decide⟩)]
  superPairs ++ (List.finRange 8).flatMap fun lane => subtreeCompressPairs 20 0 (laneLeaves lane)

/-- Exact `(left, right)` pair-leaf compression inputs from all events in `events`. -/
def eventLeafPairs (events : List LedgerEvent) : List (DigestM31 × DigestM31) :=
  events.flatMap fun
    | .deposit _ owner amount assetId salt =>
        [(noteCommitment owner (amount.val : M31) assetId salt, zeroDigest)]
    | .checkpoint laneLeaves => forestCompressPairs laneLeaves
    | .terminal _ pub =>
        match pub.variant, pub.recipient with
        | .privateTransfer, some r => [(r, pub.change)]
        | .withdrawal, _ => [(pub.change, zeroDigest)]
        | _, _ => []

/-- Exact `(left, right)` compression pairs evaluated across the entire sequence's trees, pair leaves,
and extracted witness Merkle paths. -/
def seqCompressInputs (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    List (DigestM31 × DigestM31) :=
  eventLeafPairs events ++
  (List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent) with
    | some (LedgerEvent.terminal _ pub) =>
        match extW i with
        | some w =>
            (w.pair.firstCommitment, w.pair.secondCommitment) ::
              pathCompressPairs (inputCommitment pub w) 24 w.path
        | none => []
    | _ => []

/-- All note preimages `(owner, value, assetId, salt)` appearing in `events` and `extW`
(deposits, spend inputs, spend recipient outputs, spend change outputs). -/
def seqNotePreimages (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    List NotePreimage :=
  (List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent) with
    | some (LedgerEvent.deposit _ owner amount assetId salt) =>
        [⟨owner, amount, assetId, salt⟩]
    | some (LedgerEvent.terminal _ pub) =>
        match extW i with
        | some w =>
            let inp : NotePreimage := ⟨ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩
            let chg : NotePreimage := ⟨w.changeOwner, w.changeValue, pub.assetId, w.changeSalt⟩
            match pub.variant with
            | .privateTransfer =>
                [inp, ⟨w.recipientOwner, w.outputValue, pub.assetId, w.recipientSalt⟩, chg]
            | .withdrawal => [inp, chg]
        | none => []
    | _ => []

/-- All spend secret keys appearing in extracted witnesses of `events`. -/
def seqSpendSks (events : List LedgerEvent) (extW : Nat → Option SpendWitness) : List DigestM31 :=
  (List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent) with
    | some (LedgerEvent.terminal _ _) =>
        match extW i with
        | some w => [w.sk]
        | none => []
    | _ => []

/-! ### Global & Sequence-Local Collision Predicates -/

def HasNoteCommitmentCollision : Prop :=
  ∃ p1 p2 : NotePreimage,
    (p1.owner ≠ p2.owner ∨ p1.value ≠ p2.value ∨ p1.assetId ≠ p2.assetId ∨ p1.salt ≠ p2.salt) ∧
    p1.commit = p2.commit

def HasOwnerKeyCollision : Prop :=
  ∃ sk1 sk2 : DigestM31, sk1 ≠ sk2 ∧ ownerKey sk1 = ownerKey sk2

def HasNoteCommitmentZeroPreimage : Prop :=
  ∃ p : NotePreimage, p.commit = zeroDigest

/-- Sequence-local `nodeCompress` collision (satisfiable on concrete ledgers, unlike global
injectivity which is false by pigeonhole). -/
def SeqNodeCompressCollision (events : List LedgerEvent) (extW : Nat → Option SpendWitness) : Prop :=
  ∃ p1 ∈ seqCompressInputs events extW, ∃ p2 ∈ seqCompressInputs events extW,
    (p1.1 ≠ p2.1 ∨ p1.2 ≠ p2.2) ∧ nodeCompress p1.1 p1.2 = nodeCompress p2.1 p2.2

/-- Sequence-local `noteCommitment` collision. -/
def SeqNoteCommitmentCollision (events : List LedgerEvent) (extW : Nat → Option SpendWitness) : Prop :=
  ∃ p1 ∈ seqNotePreimages events extW, ∃ p2 ∈ seqNotePreimages events extW,
    (p1.owner ≠ p2.owner ∨ p1.value ≠ p2.value ∨ p1.assetId ≠ p2.assetId ∨ p1.salt ≠ p2.salt) ∧
    p1.commit = p2.commit

/-- Sequence-local `ownerKey` collision. -/
def SeqOwnerKeyCollision (events : List LedgerEvent) (extW : Nat → Option SpendWitness) : Prop :=
  ∃ sk1 ∈ seqSpendSks events extW, ∃ sk2 ∈ seqSpendSks events extW,
    sk1 ≠ sk2 ∧ ownerKey sk1 = ownerKey sk2

/-- Sequence-local zero-preimage of `noteCommitment` (SEPARATE NAMED HYPOTHESIS — NOT ADOPTED;
surfaces the exact requirement needed to prevent spending slot 0 of an unallocated empty leaf
`emptyLeaf = nodeCompress zeroDigest zeroDigest`). -/
def SeqNoteCommitmentZeroPreimage (events : List LedgerEvent) (extW : Nat → Option SpendWitness) : Prop :=
  ∃ p ∈ seqNotePreimages events extW, p.commit = zeroDigest

/-- Sequence-local collision event across the 3 adopted Poseidon2 CR primitives
(`nodeCompress`, `noteCommitment`, `ownerKey`). Does NOT include zero-preimage. -/
def SeqPoseidon2Collision (events : List LedgerEvent) (extW : Nat → Option SpendWitness) : Prop :=
  SeqNodeCompressCollision events extW ∨
  SeqNoteCommitmentCollision events extW ∨
  SeqOwnerKeyCollision events extW

/-- Global collision event across the 3 adopted Poseidon2 CR primitives
(`nodeCompress`, `noteCommitment`, `ownerKey`). Does NOT include zero-preimage. -/
def GlobalPoseidon2Collision : Prop :=
  HasCompressionCollision nodeCompress ∨
  HasNoteCommitmentCollision ∨
  HasOwnerKeyCollision

theorem seqPoseidon2Collision_implies_global {events : List LedgerEvent}
    {extW : Nat → Option SpendWitness}
    (h : SeqPoseidon2Collision events extW) : GlobalPoseidon2Collision := by
  rcases h with ⟨p1, _, p2, _, hne, heq⟩ | ⟨p1, _, p2, _, hne, heq⟩ | ⟨s1, _, s2, _, hne, heq⟩
  · exact Or.inl ⟨p1.1, p1.2, p2.1, p2.2, hne, heq⟩
  · exact Or.inr (Or.inl ⟨p1, p2, hne, heq⟩)
  · exact Or.inr (Or.inr ⟨s1, s2, hne, heq⟩)

theorem seqZeroPreimage_implies_global {events : List LedgerEvent}
    {extW : Nat → Option SpendWitness}
    (h : SeqNoteCommitmentZeroPreimage events extW) : HasNoteCommitmentZeroPreimage := by
  rcases h with ⟨p, _, heq⟩
  exact ⟨p, heq⟩

/-- Combined sequence-local Poseidon2 break event (adopted 3-primitive collision OR separate
unadopted `noteCommitment` zero-preimage). -/
def SeqPoseidon2Break (events : List LedgerEvent) (extW : Nat → Option SpendWitness) : Prop :=
  SeqNodeCompressCollision events extW ∨
  SeqNoteCommitmentCollision events extW ∨
  SeqOwnerKeyCollision events extW ∨
  SeqNoteCommitmentZeroPreimage events extW

theorem seqPoseidon2Break_iff_split (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    SeqPoseidon2Break events extW ↔
      SeqPoseidon2Collision events extW ∨ SeqNoteCommitmentZeroPreimage events extW := by
  unfold SeqPoseidon2Break SeqPoseidon2Collision
  tauto

/-- Combined global Poseidon2 break event (adopted 3-primitive collision OR separate
unadopted `noteCommitment` zero-preimage). -/
def GlobalPoseidon2Break : Prop :=
  HasCompressionCollision nodeCompress ∨
  HasNoteCommitmentCollision ∨
  HasOwnerKeyCollision ∨
  HasNoteCommitmentZeroPreimage

theorem seqPoseidon2Break_implies_global {events : List LedgerEvent} {extW : Nat → Option SpendWitness}
    (h : SeqPoseidon2Break events extW) : GlobalPoseidon2Break := by
  rcases h with ⟨p1, _, p2, _, hne, heq⟩ | ⟨p1, _, p2, _, hne, heq⟩ | ⟨s1, _, s2, _, hne, heq⟩ | ⟨p, _, heq⟩
  · exact Or.inl ⟨p1.1, p1.2, p2.1, p2.2, hne, heq⟩
  · exact Or.inr (Or.inl ⟨p1, p2, hne, heq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s1, s2, hne, heq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨p, heq⟩))

/-! ## 5. Sequence-Local Merkle Path Peeling Lemma -/

private theorem mem_pathCompressPairs_step (leaf : DigestM31) (d : Nat)
    (path : Fin (d + 1) → Bool × DigestM31) :
    let prev := merklePathFold nodeCompress leaf d (fun i => path i.castSucc)
    let step := path ⟨d, Nat.lt_succ_self d⟩
    (if step.1 then (step.2, prev) else (prev, step.2)) ∈ pathCompressPairs leaf (d + 1) path := by
  simp [pathCompressPairs]

private theorem mem_pathCompressPairs_prefix (leaf : DigestM31) (d : Nat)
    (path : Fin (d + 1) → Bool × DigestM31) (p : DigestM31 × DigestM31)
    (hp : p ∈ pathCompressPairs leaf d (fun i => path i.castSucc)) :
    p ∈ pathCompressPairs leaf (d + 1) path :=
  List.mem_cons_of_mem _ hp

private theorem merkleStep_peel_local {S : List (DigestM31 × DigestM31)}
    (cur sib left right : DigestM31) (bit : Bool)
    (hStepMem : (if bit then (sib, cur) else (cur, sib)) ∈ S)
    (hNodeMem : (left, right) ∈ S)
    (hEq : AspisE2E.MerkleForest.merkleStep nodeCompress cur bit sib = nodeCompress left right) :
    ((bit = false ∧ cur = left) ∨ (bit = true ∧ cur = right)) ∨
    (∃ p1 ∈ S, ∃ p2 ∈ S, (p1.1 ≠ p2.1 ∨ p1.2 ≠ p2.2) ∧ nodeCompress p1.1 p1.2 = nodeCompress p2.1 p2.2) := by
  cases bit with
  | false =>
    simp only [AspisE2E.MerkleForest.merkleStep, Bool.false_eq_true, ↓reduceIte] at hEq hStepMem
    by_cases hC : cur = left ∧ sib = right
    · exact Or.inl (Or.inl ⟨rfl, hC.1⟩)
    · right
      refine ⟨(cur, sib), hStepMem, (left, right), hNodeMem, ?_, hEq⟩
      by_cases h1 : cur = left
      · exact Or.inr (fun h2 => hC ⟨h1, h2⟩)
      · exact Or.inl h1
  | true =>
    simp only [AspisE2E.MerkleForest.merkleStep, ↓reduceIte] at hEq hStepMem
    by_cases hC : sib = left ∧ cur = right
    · exact Or.inl (Or.inr ⟨rfl, hC.2⟩)
    · right
      refine ⟨(sib, cur), hStepMem, (left, right), hNodeMem, ?_, hEq⟩
      by_cases h1 : sib = left
      · exact Or.inr (fun h2 => hC ⟨h1, h2⟩)
      · exact Or.inl h1

private theorem subtreeAt_root_pair_mem (d start : Nat) (leaves : List DigestM31) :
    (subtreeAt nodeCompress emptyLeaf d start leaves,
     subtreeAt nodeCompress emptyLeaf d (start + 2 ^ d) leaves) ∈
      subtreeCompressPairs (d + 1) start leaves := by
  unfold subtreeCompressPairs
  split_ifs with hle
  · rw [subtreeAt_ge_len nodeCompress emptyLeaf d start leaves hle,
        subtreeAt_ge_len nodeCompress emptyLeaf d (start + 2 ^ d) leaves
          (Nat.le_trans hle (Nat.le_add_right _ _))]
    exact List.mem_cons_self
  · exact List.mem_cons_self

private theorem subtreeCompressPairs_left_subset (d start : Nat) (leaves : List DigestM31)
    {p : DigestM31 × DigestM31}
    (hp : p ∈ subtreeCompressPairs d start leaves) :
    p ∈ subtreeCompressPairs (d + 1) start leaves := by
  unfold subtreeCompressPairs
  split_ifs with hle
  · have heq : subtreeCompressPairs d start leaves = subtreeCompressPairs d start [] := by
      cases d with
      | zero => rfl
      | succ d' =>
        unfold subtreeCompressPairs
        simp [hle]
    rw [heq] at hp
    exact List.mem_cons_of_mem _ hp
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hp)

private theorem subtreeCompressPairs_nil_start (d s1 s2 : Nat) :
    subtreeCompressPairs d s1 [] = subtreeCompressPairs d s2 [] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold subtreeCompressPairs
    simp only [List.length_nil, Nat.zero_le, ↓reduceIte, ih]

private theorem subtreeCompressPairs_right_subset (d start : Nat) (leaves : List DigestM31)
    {p : DigestM31 × DigestM31}
    (hp : p ∈ subtreeCompressPairs d (start + 2 ^ d) leaves) :
    p ∈ subtreeCompressPairs (d + 1) start leaves := by
  unfold subtreeCompressPairs
  split_ifs with hle
  · have hle2 : leaves.length ≤ start + 2 ^ d := Nat.le_trans hle (Nat.le_add_right _ _)
    have heq : subtreeCompressPairs d (start + 2 ^ d) leaves = subtreeCompressPairs d start [] := by
      cases d with
      | zero => rfl
      | succ d' =>
        unfold subtreeCompressPairs
        simp only [hle2, List.length_nil, Nat.zero_le, ↓reduceIte]
        rw [subtreeCompressPairs_nil_start d' (start + 2 ^ (d' + 1)) start]
    rw [heq] at hp
    exact List.mem_cons_of_mem _ hp
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ hp)

private theorem merklePath_in_subtree_or_local_collision
    {S : List (DigestM31 × DigestM31)}
    (d start : Nat) (leaves : List DigestM31)
    (leaf : DigestM31) (path : Fin d → Bool × DigestM31)
    (hTreeSub : ∀ p ∈ subtreeCompressPairs d start leaves, p ∈ S)
    (hPathSub : ∀ p ∈ pathCompressPairs leaf d path, p ∈ S)
    (hRoot : merklePathFold nodeCompress leaf d path =
      subtreeAt nodeCompress emptyLeaf d start leaves) :
    (∃ idx : Nat, start ≤ idx ∧ idx < start + 2 ^ d ∧ leaf = leaves.getD idx emptyLeaf) ∨
    (∃ p1 ∈ S, ∃ p2 ∈ S, (p1.1 ≠ p2.1 ∨ p1.2 ≠ p2.2) ∧ nodeCompress p1.1 p1.2 = nodeCompress p2.1 p2.2) := by
  induction d generalizing start with
  | zero =>
    left
    refine ⟨start, le_refl _, by simp, ?_⟩
    simpa [merklePathFold, subtreeAt] using hRoot
  | succ d ih =>
    unfold merklePathFold subtreeAt at hRoot
    have hStepMem :
        (if (path ⟨d, Nat.lt_succ_self d⟩).1
         then ((path ⟨d, Nat.lt_succ_self d⟩).2, merklePathFold nodeCompress leaf d (fun i => path i.castSucc))
         else (merklePathFold nodeCompress leaf d (fun i => path i.castSucc), (path ⟨d, Nat.lt_succ_self d⟩).2)) ∈ S :=
      hPathSub _ (mem_pathCompressPairs_step leaf d path)
    have hNodeMem :
        (subtreeAt nodeCompress emptyLeaf d start leaves,
         subtreeAt nodeCompress emptyLeaf d (start + 2 ^ d) leaves) ∈ S :=
      hTreeSub _ (subtreeAt_root_pair_mem d start leaves)
    rcases merkleStep_peel_local _ _ _ _ _ hStepMem hNodeMem hRoot with (⟨_, hL⟩ | ⟨_, hR⟩) | hColl
    · have hPathSub' : ∀ p ∈ pathCompressPairs leaf d (fun i => path i.castSucc), p ∈ S :=
        fun p hp => hPathSub p (mem_pathCompressPairs_prefix leaf d path p hp)
      have hTreeSub' : ∀ p ∈ subtreeCompressPairs d start leaves, p ∈ S :=
        fun p hp => hTreeSub p (subtreeCompressPairs_left_subset d start leaves hp)
      rcases ih start (fun i => path i.castSucc) hTreeSub' hPathSub' hL with ⟨idx, h1, h2, h3⟩ | hC
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        exact Or.inl ⟨idx, h1, by omega, h3⟩
      · exact Or.inr hC
    · have hPathSub' : ∀ p ∈ pathCompressPairs leaf d (fun i => path i.castSucc), p ∈ S :=
        fun p hp => hPathSub p (mem_pathCompressPairs_prefix leaf d path p hp)
      have hTreeSub' : ∀ p ∈ subtreeCompressPairs d (start + 2 ^ d) leaves, p ∈ S :=
        fun p hp => hTreeSub p (subtreeCompressPairs_right_subset d start leaves hp)
      rcases ih (start + 2 ^ d) (fun i => path i.castSucc) hTreeSub' hPathSub' hR with ⟨idx, h1, h2, h3⟩ | hC
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        exact Or.inl ⟨idx, by omega, by omega, h3⟩
      · exact Or.inr hC
    · exact Or.inr hColl

private theorem merklePathFold_shift (note : DigestM31) (path : Fin 24 → Bool × DigestM31)
    (m : Nat) (hm : m ≤ 20) :
    let pairLeaf := merklePathFold nodeCompress note 1 (fun i => path ⟨i.val, by omega⟩)
    merklePathFold nodeCompress note (m + 1) (fun i => path ⟨i.val, by omega⟩) =
    merklePathFold nodeCompress pairLeaf m (fun i => path ⟨i.val + 1, by omega⟩) := by
  intro pairLeaf
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold merklePathFold
    have h1 : (fun i : Fin (m + 1) => path ⟨i.castSucc.val, by omega⟩) =
        (fun i : Fin (m + 1) => path ⟨i.val, by omega⟩) := rfl
    have h2 : (fun i : Fin m => path ⟨i.castSucc.val + 1, by omega⟩) =
        (fun i : Fin m => path ⟨i.val + 1, by omega⟩) := rfl
    rw [h1, h2, ih (by omega)]

private theorem pathCompressPairs_shift_subset (note : DigestM31) (path : Fin 24 → Bool × DigestM31)
    (k : Nat) (hk : k ≤ 20) :
    let pairLeaf := merklePathFold nodeCompress note 1 (fun i => path ⟨i.val, by omega⟩)
    ∀ p ∈ pathCompressPairs pairLeaf k (fun i => path ⟨i.val + 1, by omega⟩),
      p ∈ pathCompressPairs note (k + 1) (fun i => path ⟨i.val, by omega⟩) := by
  intro pairLeaf
  induction k with
  | zero => intro p hp; simp [pathCompressPairs] at hp
  | succ k ih =>
    intro p hp
    unfold pathCompressPairs at hp ⊢
    rcases List.mem_cons.mp hp with rfl | htail
    · refine List.mem_cons.mpr (Or.inl ?_)
      have hf := merklePathFold_shift note path k (by omega)
      have hCast1 : (fun i : Fin (k + 1) => path ⟨i.castSucc.val, by omega⟩) =
          (fun i : Fin (k + 1) => path ⟨i.val, by omega⟩) := rfl
      have hCast2 : (fun i : Fin k => path ⟨i.castSucc.val + 1, by omega⟩) =
          (fun i : Fin k => path ⟨i.val + 1, by omega⟩) := rfl
      rw [hCast1, hCast2, hf]
    · exact List.mem_cons.mpr (Or.inr (ih (by omega) p htail))

private theorem pathCompressPairs_prefix_le (note : DigestM31) (path : Fin 24 → Bool × DigestM31)
    (k : Nat) (hk : k ≤ 24) :
    ∀ p ∈ pathCompressPairs note k (fun i => path ⟨i.val, by omega⟩),
      p ∈ pathCompressPairs note 24 path := by
  have hgen : ∀ n (hn : n ≤ 24), k ≤ n →
      ∀ p ∈ pathCompressPairs note k (fun i => path ⟨i.val, by omega⟩),
        p ∈ pathCompressPairs note n (fun i => path ⟨i.val, by omega⟩) := by
    intro n
    induction n with
    | zero =>
      intro _ hle p hp
      have hk0 : k = 0 := by omega
      subst hk0
      exact hp
    | succ n ih =>
      intro hn hle p hp
      by_cases hkn : k = n + 1
      · subst hkn; exact hp
      · exact List.mem_cons_of_mem _ (ih (by omega) (by omega) p hp)
  exact hgen 24 (le_refl 24) hk

/-- Sequence-local version of M-F1-6's `merkle_path_24_in_forest_or_collision`:
any depth-24 `R0P.merkleRoot` path matching `forestGlobalRoot nodeCompress emptyLeaf laneLeaves`
either hits a concrete leaf slot `(lane, idx)` (`idx < 2^20`) with
`r0pMerkleStep note (path 0).1 (path 0).2 = (laneLeaves lane).getD idx emptyLeaf`,
OR produces a concrete `nodeCompress` collision inside `S`! -/
theorem merkle_path_24_in_forest_or_local_collision
    {S : List (DigestM31 × DigestM31)}
    (laneLeaves : Fin 8 → List DigestM31)
    (note : DigestM31) (path : Fin 24 → Bool × DigestM31)
    (hForestSub : ∀ p ∈ forestCompressPairs laneLeaves, p ∈ S)
    (hPathSub : ∀ p ∈ pathCompressPairs note 24 path, p ∈ S)
    (hRoot : merkleRoot note path = forestGlobalRoot nodeCompress emptyLeaf laneLeaves) :
    (∃ (lane : Fin 8) (idx : Nat), idx < 2 ^ 20 ∧
      r0pMerkleStep note (path 0).1 (path 0).2 = (laneLeaves lane).getD idx emptyLeaf) ∨
    (∃ p1 ∈ S, ∃ p2 ∈ S, (p1.1 ≠ p2.1 ∨ p1.2 ≠ p2.2) ∧ nodeCompress p1.1 p1.2 = nodeCompress p2.1 p2.2) := by
  rw [merkleRoot_eq_merklePathFold] at hRoot
  let p23 : Fin 23 → Bool × DigestM31 := fun i => path ⟨i.val, by omega⟩
  let p22 : Fin 22 → Bool × DigestM31 := fun i => path ⟨i.val, by omega⟩
  let p21 : Fin 21 → Bool × DigestM31 := fun i => path ⟨i.val, by omega⟩
  let p1 : Fin 1 → Bool × DigestM31 := fun i => path ⟨i.val, by omega⟩
  let pairLeaf := merklePathFold nodeCompress note 1 p1
  let laneRoot := merklePathFold nodeCompress note 21 p21
  have hStep23 : (if (path ⟨23, by decide⟩).1
      then ((path ⟨23, by decide⟩).2, merklePathFold nodeCompress note 23 p23)
      else (merklePathFold nodeCompress note 23 p23, (path ⟨23, by decide⟩).2)) ∈ S :=
    hPathSub _ (mem_pathCompressPairs_step note 23 path)
  have hStep22 : (if (path ⟨22, by decide⟩).1
      then ((path ⟨22, by decide⟩).2, merklePathFold nodeCompress note 22 p22)
      else (merklePathFold nodeCompress note 22 p22, (path ⟨22, by decide⟩).2)) ∈ S :=
    hPathSub _ (pathCompressPairs_prefix_le note path 23 (by omega) _ (mem_pathCompressPairs_step note 22 p23))
  have hStep21 : (if (path ⟨21, by decide⟩).1
      then ((path ⟨21, by decide⟩).2, laneRoot)
      else (laneRoot, (path ⟨21, by decide⟩).2)) ∈ S :=
    hPathSub _ (pathCompressPairs_prefix_le note path 22 (by omega) _ (mem_pathCompressPairs_step note 21 p22))
  let r : Fin 8 → DigestM31 := fun k => subtreeAt nodeCompress emptyLeaf 20 0 (laneLeaves k)
  let l0 := nodeCompress (r ⟨0, by decide⟩) (r ⟨1, by decide⟩)
  let l1 := nodeCompress (r ⟨2, by decide⟩) (r ⟨3, by decide⟩)
  let l2 := nodeCompress (r ⟨4, by decide⟩) (r ⟨5, by decide⟩)
  let l3 := nodeCompress (r ⟨6, by decide⟩) (r ⟨7, by decide⟩)
  let m0 := nodeCompress l0 l1
  let m1 := nodeCompress l2 l3
  have hS0 : (m0, m1) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [m0, m1, l0, l1, l2, l3, r])
  have hS1 : (l0, l1) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [l0, l1, r])
  have hS2 : (l2, l3) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [l2, l3, r])
  have hS3 : (r ⟨0, by decide⟩, r ⟨1, by decide⟩) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [r])
  have hS4 : (r ⟨2, by decide⟩, r ⟨3, by decide⟩) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [r])
  have hS5 : (r ⟨4, by decide⟩, r ⟨5, by decide⟩) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [r])
  have hS6 : (r ⟨6, by decide⟩, r ⟨7, by decide⟩) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [r])
  have hSuper : (∃ lane : Fin 8,
      laneRoot = subtreeAt nodeCompress emptyLeaf 20 0 (laneLeaves lane)) ∨
      (∃ p1 ∈ S, ∃ p2 ∈ S, (p1.1 ≠ p2.1 ∨ p1.2 ≠ p2.2) ∧ nodeCompress p1.1 p1.2 = nodeCompress p2.1 p2.2) := by
    have hRoot24 : AspisE2E.MerkleForest.merkleStep nodeCompress
        (merklePathFold nodeCompress note 23 p23) (path ⟨23, by decide⟩).1 (path ⟨23, by decide⟩).2 =
        nodeCompress m0 m1 := hRoot
    rcases merkleStep_peel_local _ _ _ _ _ hStep23 hS0 hRoot24 with
      (⟨_, hL2⟩ | ⟨_, hR2⟩) | hC
    · rcases merkleStep_peel_local _ _ _ _ _ hStep22 hS1 hL2 with
        (⟨_, hL1⟩ | ⟨_, hR1⟩) | hC
      · rcases merkleStep_peel_local _ _ _ _ _ hStep21 hS3 hL1 with
          (⟨_, h0⟩ | ⟨_, h1⟩) | hC
        · exact Or.inl ⟨⟨0, by decide⟩, h0⟩
        · exact Or.inl ⟨⟨1, by decide⟩, h1⟩
        · exact Or.inr hC
      · rcases merkleStep_peel_local _ _ _ _ _ hStep21 hS4 hR1 with
          (⟨_, h2⟩ | ⟨_, h3⟩) | hC
        · exact Or.inl ⟨⟨2, by decide⟩, h2⟩
        · exact Or.inl ⟨⟨3, by decide⟩, h3⟩
        · exact Or.inr hC
      · exact Or.inr hC
    · rcases merkleStep_peel_local _ _ _ _ _ hStep22 hS2 hR2 with
        (⟨_, hL1⟩ | ⟨_, hR1⟩) | hC
      · rcases merkleStep_peel_local _ _ _ _ _ hStep21 hS5 hL1 with
          (⟨_, h4⟩ | ⟨_, h5⟩) | hC
        · exact Or.inl ⟨⟨4, by decide⟩, h4⟩
        · exact Or.inl ⟨⟨5, by decide⟩, h5⟩
        · exact Or.inr hC
      · rcases merkleStep_peel_local _ _ _ _ _ hStep21 hS6 hR1 with
          (⟨_, h6⟩ | ⟨_, h7⟩) | hC
        · exact Or.inl ⟨⟨6, by decide⟩, h6⟩
        · exact Or.inl ⟨⟨7, by decide⟩, h7⟩
        · exact Or.inr hC
      · exact Or.inr hC
    · exact Or.inr hC
  rcases hSuper with ⟨lane, hLane⟩ | hColl
  · have h21_eq : laneRoot =
        merklePathFold nodeCompress pairLeaf 20 (fun i => path ⟨i.val + 1, by omega⟩) := by
      have hshift : ∀ k (hk : k ≤ 20),
          merklePathFold nodeCompress note (k + 1) (fun i => path ⟨i.val, by omega⟩) =
          merklePathFold nodeCompress pairLeaf k (fun i => path ⟨i.val + 1, by omega⟩) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          unfold merklePathFold
          have h1 : (fun i : Fin (k + 1) => path ⟨i.castSucc.val, by omega⟩) =
              (fun i : Fin (k + 1) => path ⟨i.val, by omega⟩) := rfl
          have h2 : (fun i : Fin k => path ⟨i.castSucc.val + 1, by omega⟩) =
              (fun i : Fin k => path ⟨i.val + 1, by omega⟩) := rfl
          rw [h1, h2, ih (by omega)]
      exact hshift 20 (le_refl 20)
    rw [h21_eq] at hLane
    have hTreeSub : ∀ p ∈ subtreeCompressPairs 20 0 (laneLeaves lane), p ∈ S := by
      intro p hp
      apply hForestSub
      unfold forestCompressPairs
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨lane, List.mem_finRange lane, hp⟩
    have hPathSub20 : ∀ p ∈ pathCompressPairs pairLeaf 20 (fun i => path ⟨i.val + 1, by omega⟩), p ∈ S := by
      intro p hp
      exact hPathSub p (pathCompressPairs_prefix_le note path 21 (by omega) p
        (pathCompressPairs_shift_subset note path 20 (le_refl 20) p hp))
    rcases merklePath_in_subtree_or_local_collision 20 0 (laneLeaves lane) pairLeaf
        (fun i => path ⟨i.val + 1, by omega⟩) hTreeSub hPathSub20 hLane with ⟨idx, _, hlt, hPairEq⟩ | hColl
    · left
      refine ⟨lane, idx, by simpa using hlt, ?_⟩
      simpa [pairLeaf, p1, merklePathFold, r0pMerkleStep, AspisE2E.MerkleForest.merkleStep] using hPairEq
    · exact Or.inr hColl
  · exact Or.inr hColl

/-! ## 6. Core Combinatorial Conservation Proof (No Probability) -/

private theorem mem_eventLeafPairs_of_checkpoint {events : List LedgerEvent}
    {cIdx : Nat} {hc : cIdx < events.length} {laneLeaves : Fin 8 → List DigestM31}
    (hEq : events[cIdx]'hc = .checkpoint laneLeaves) :
    ∀ p ∈ forestCompressPairs laneLeaves, p ∈ eventLeafPairs events := by
  intro p hp
  unfold eventLeafPairs
  refine List.mem_flatMap.mpr ⟨events[cIdx]'hc, List.getElem_mem hc, ?_⟩
  rw [hEq]
  exact hp

private theorem mem_seqCompressInputs_of_eventLeafPairs {events : List LedgerEvent}
    {extW : Nat → Option SpendWitness} {p : DigestM31 × DigestM31}
    (hp : p ∈ eventLeafPairs events) : p ∈ seqCompressInputs events extW :=
  List.mem_append_left _ hp

private theorem mem_seqCompressInputs_of_terminal_pair {events : List LedgerEvent}
    {extW : Nat → Option SpendWitness} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {pub : R0P.Public M31} {w : SpendWitness}
    (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    (w.pair.firstCommitment, w.pair.secondCommitment) ∈ seqCompressInputs events extW := by
  unfold seqCompressInputs
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  exact List.mem_cons_self

private theorem mem_seqCompressInputs_of_terminal_path {events : List LedgerEvent}
    {extW : Nat → Option SpendWitness} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {pub : R0P.Public M31} {w : SpendWitness}
    (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    ∀ p ∈ pathCompressPairs (inputCommitment pub w) 24 w.path,
      p ∈ seqCompressInputs events extW := by
  intro p hp
  unfold seqCompressInputs
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  exact List.mem_cons_of_mem _ hp

private theorem mem_seqNotePreimages_deposit {events : List LedgerEvent}
    {extW : Nat → Option SpendWitness} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {owner : DigestM31} {amt : Fin (2 ^ 30)} {asset : M31} {salt : DigestM31}
    (hEv : events[i]'hi = .deposit laneId owner amt asset salt) :
    ⟨owner, amt, asset, salt⟩ ∈ seqNotePreimages events extW := by
  unfold seqNotePreimages
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv]
  exact List.mem_cons_self

private theorem mem_seqNotePreimages_input {events : List LedgerEvent}
    {extW : Nat → Option SpendWitness} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {pub : R0P.Public M31} {w : SpendWitness}
    (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    ⟨ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩ ∈ seqNotePreimages events extW := by
  unfold seqNotePreimages
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  cases hVar : pub.variant <;> simp [hVar]

private theorem mem_seqNotePreimages_recipient {events : List LedgerEvent}
    {extW : Nat → Option SpendWitness} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {pub : R0P.Public M31} {w : SpendWitness}
    (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w)
    (hVar : pub.variant = .privateTransfer) :
    ⟨w.recipientOwner, w.outputValue, pub.assetId, w.recipientSalt⟩ ∈ seqNotePreimages events extW := by
  unfold seqNotePreimages
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  simp [hVar]

private theorem mem_seqNotePreimages_change {events : List LedgerEvent}
    {extW : Nat → Option SpendWitness} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {pub : R0P.Public M31} {w : SpendWitness}
    (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    ⟨w.changeOwner, w.changeValue, pub.assetId, w.changeSalt⟩ ∈ seqNotePreimages events extW := by
  unfold seqNotePreimages
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  cases hVar : pub.variant <;> simp [hVar]

private theorem mem_seqSpendSks_terminal {events : List LedgerEvent}
    {extW : Nat → Option SpendWitness} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {pub : R0P.Public M31} {w : SpendWitness}
    (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    w.sk ∈ seqSpendSks events extW := by
  unfold seqSpendSks
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  exact List.mem_cons_self

private theorem not_spendable_of_zero_second {pair : PairLeaf M31}
    (hValid : pair.Valid) (hSec : pair.secondCommitment = zeroDigest)
    (hSpend : pair.SelectedSlotIsSpendable true) : False := by
  have hOcc : pair.secondOccupied = 1 := (second_slot_spendable_iff pair).mp hSpend
  have hSentNe : pair.secondSentinel ≠ 0 := valid_occupied_second_sentinel_ne_zero pair hValid hOcc
  have hSentZero : pair.secondSentinel = 0 := by
    unfold PairLeaf.secondSentinel
    rw [hSec]; rfl
  exact hSentNe hSentZero

/-- Key Step 1: Under `LedgerHypotheses` and `¬ SeqPoseidon2Break`, every spent note
`(inputCommitment pub w, w.inputValue.val)` of a terminal spend belongs to `createdNotes events extW`! -/
theorem spent_note_mem_createdNotes
    {events : List LedgerEvent} {extW : Nat → Option SpendWitness}
    (hHyp : LedgerHypotheses events extW)
    (hNoBreak : ¬ SeqPoseidon2Break events extW)
    {i : Nat} (hi : i < events.length) {laneId : Fin 8} {pub : R0P.Public M31} {w : SpendWitness}
    (hEv : events[i]'hi = .terminal laneId pub)
    (hW : extW i = some w) :
    (inputCommitment pub w, w.inputValue.val) ∈ createdNotes events extW := by
  have hNoComp : ¬ SeqNodeCompressCollision events extW := fun h => hNoBreak (Or.inl h)
  have hNoNote : ¬ SeqNoteCommitmentCollision events extW := fun h => hNoBreak (Or.inr (Or.inl h))
  have hNoZero : ¬ SeqNoteCommitmentZeroPreimage events extW := fun h => hNoBreak (Or.inr (Or.inr (Or.inr h)))
  obtain ⟨w', hW', hR⟩ := hHyp.hSpendValid i hi laneId pub hEv
  rcases Option.some.inj (hW.symm.trans hW') with rfl
  obtain ⟨cIdx, hc, laneLeaves, hCkpt, hAnchor, hProv⟩ := hHyp.hAuthenticAnchors i hi laneId pub hEv
  have hInpRel := hR.2.1
  have hRootEq : merkleRoot (inputCommitment pub w) w.path =
      forestGlobalRoot nodeCompress emptyLeaf laneLeaves := by
    rw [← hAnchor]
    exact hInpRel.membership.symm
  have hForestSub : ∀ p ∈ forestCompressPairs laneLeaves, p ∈ seqCompressInputs events extW :=
    fun p hp => mem_seqCompressInputs_of_eventLeafPairs (mem_eventLeafPairs_of_checkpoint hCkpt p hp)
  have hPathSub := mem_seqCompressInputs_of_terminal_path hEv hW
  rcases merkle_path_24_in_forest_or_local_collision laneLeaves (inputCommitment pub w) w.path
      hForestSub hPathSub hRootEq with ⟨lane, idx, _, hStepEq⟩ | hColl
  · have hHead : r0pMerkleStep (inputCommitment pub w) (w.path 0).1 (w.path 0).2 =
        nodeCompress w.pair.firstCommitment w.pair.secondCommitment := pair_head hInpRel
    rw [hHead] at hStepEq
    have hPairMem := mem_seqCompressInputs_of_terminal_pair hEv hW
    have hInpPreMem := mem_seqNotePreimages_input hEv hW
    by_cases hIdx : idx < (laneLeaves lane).length
    · -- Real inserted leaf in the checkpoint snapshot.
      have hLeafEq : (laneLeaves lane).getD idx emptyLeaf = (laneLeaves lane)[idx]'hIdx := by
        simp [List.getD, List.getElem?_eq_getElem hIdx]
      rw [hLeafEq] at hStepEq
      have hLeafMem : (laneLeaves lane)[idx]'hIdx ∈ laneLeaves lane := List.getElem_mem hIdx
      obtain ⟨eIdx, he, hEvLeaf⟩ := hProv lane _ hLeafMem
      have heLen : eIdx < events.length := Nat.lt_trans he (Nat.lt_trans hc hi)
      cases hE : events[eIdx]'heLen with
      | checkpoint _ =>
        rw [hE] at hEvLeaf; simp [LedgerEvent.pairLeaf] at hEvLeaf
      | deposit dLane dOwner dAmt dAsset dSalt =>
        rw [hE] at hEvLeaf
        simp only [LedgerEvent.pairLeaf, Option.some.injEq] at hEvLeaf
        rw [← hEvLeaf] at hStepEq
        -- Pair leaf is `nodeCompress depComm zeroDigest`.
        let depComm := noteCommitment dOwner (dAmt.val : M31) dAsset dSalt
        have hDepPairMem : (depComm, zeroDigest) ∈ seqCompressInputs events extW := by
          apply mem_seqCompressInputs_of_eventLeafPairs
          unfold eventLeafPairs
          refine List.mem_flatMap.mpr ⟨events[eIdx]'heLen, List.getElem_mem heLen, ?_⟩
          rw [hE]; simp [depComm]
        have hPairEq : w.pair.firstCommitment = depComm ∧ w.pair.secondCommitment = zeroDigest := by
          by_contra hNe
          apply hNoComp
          refine ⟨(w.pair.firstCommitment, w.pair.secondCommitment), hPairMem,
                  (depComm, zeroDigest), hDepPairMem, ?_, hStepEq⟩
          by_cases h1 : w.pair.firstCommitment = depComm
          · exact Or.inr (fun h2 => hNe ⟨h1, h2⟩)
          · exact Or.inl h1
        cases hBit : (w.path 0).1 with
        | true =>
          have hSp : w.pair.SelectedSlotIsSpendable true := hBit ▸ hInpRel.spendable
          exact (not_spendable_of_zero_second hInpRel.valid hPairEq.2 hSp).elim
        | false =>
          have hCommEq : inputCommitment pub w = depComm := by
            have hc0 := hInpRel.commitment
            rw [hBit] at hc0
            simpa [PairLeaf.selectedCommitment, inputCommitment, hPairEq.1] using hc0.symm
          have hDepPreMem := mem_seqNotePreimages_deposit (extW := extW) hE
          have hValEqM31 : (w.inputValue.val : M31) = (dAmt.val : M31) := by
            by_contra hNe
            apply hNoNote
            refine ⟨⟨ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩, hInpPreMem,
                    ⟨dOwner, dAmt, dAsset, dSalt⟩, hDepPreMem, ?_, hCommEq⟩
            exact Or.inr (Or.inl fun hv => hNe (by dsimp only at hv; rw [hv]))
          have hValEq : w.inputValue.val = dAmt.val :=
            m31_natCast_inj_lt_2pow30 w.inputValue.isLt dAmt.isLt hValEqM31
          rw [hCommEq, hValEq]
          apply Multiset.mem_add.mpr
          left
          unfold depositNotes
          rw [Multiset.mem_coe]
          refine List.mem_flatMap.mpr ⟨events[eIdx]'heLen, List.getElem_mem heLen, ?_⟩
          rw [hE]; simp [depComm]
      | terminal tLane tPub =>
        obtain ⟨tw, htW, htR⟩ := hHyp.hSpendValid eIdx heLen tLane tPub hE
        rw [hE] at hEvLeaf
        simp only [LedgerEvent.pairLeaf, terminalPairLeaf] at hEvLeaf
        cases htVar : tPub.variant with
        | privateTransfer =>
          obtain ⟨r, hr, _⟩ := AspisR1.PublicOptionShape.private_transfer_shape tPub htVar htR.1
          rw [htVar, hr] at hEvLeaf
          simp only [Option.map_some, Option.some.injEq] at hEvLeaf
          rw [← hEvLeaf] at hStepEq
          have hTermPairMem : (r, tPub.change) ∈ seqCompressInputs events extW := by
            apply mem_seqCompressInputs_of_eventLeafPairs
            unfold eventLeafPairs
            refine List.mem_flatMap.mpr ⟨events[eIdx]'heLen, List.getElem_mem heLen, ?_⟩
            rw [hE]; simp [htVar, hr]
          have hPairEq : w.pair.firstCommitment = r ∧ w.pair.secondCommitment = tPub.change := by
            by_contra hNe
            apply hNoComp
            refine ⟨(w.pair.firstCommitment, w.pair.secondCommitment), hPairMem,
                    (r, tPub.change), hTermPairMem, ?_, hStepEq⟩
            by_cases h1 : w.pair.firstCommitment = r
            · exact Or.inr (fun h2 => hNe ⟨h1, h2⟩)
            · exact Or.inl h1
          cases hBit : (w.path 0).1 with
          | false =>
            -- Spending recipient slot `r`.
            have hCommEq : inputCommitment pub w = r := by
              have hc0 := hInpRel.commitment
              rw [hBit] at hc0
              simpa [PairLeaf.selectedCommitment, inputCommitment, hPairEq.1] using hc0.symm
            have hrRec : r = recipientCommitment tPub tw := by
              have hvo := htR.2.2.2.2
              simp only [variantOutput, htVar, hr, Option.some.injEq] at hvo
              exact hvo
            have hRecPreMem := mem_seqNotePreimages_recipient hE htW htVar
            have hValEqM31 : (w.inputValue.val : M31) = (tw.outputValue.val : M31) := by
              by_contra hNe
              apply hNoNote
              refine ⟨⟨ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩, hInpPreMem,
                      ⟨tw.recipientOwner, tw.outputValue, tPub.assetId, tw.recipientSalt⟩, hRecPreMem,
                      Or.inr (Or.inl fun hv => hNe (by dsimp only at hv; rw [hv])), ?_⟩
              exact hCommEq.trans hrRec
            have hValEq : w.inputValue.val = tw.outputValue.val :=
              m31_natCast_inj_lt_2pow30 w.inputValue.isLt tw.outputValue.isLt hValEqM31
            rw [hCommEq, hValEq]
            apply Multiset.mem_add.mpr
            right
            unfold spendOutputNotes
            rw [Multiset.mem_coe]
            refine List.mem_flatMap.mpr ⟨eIdx, List.mem_range.mpr heLen, ?_⟩
            rw [List.getElem?_eq_getElem heLen, hE, htW]
            simp [htVar, hr]
          | true =>
            -- Spending change slot `tPub.change`.
            have hCommEq : inputCommitment pub w = tPub.change := by
              have hc0 := hInpRel.commitment
              rw [hBit] at hc0
              simpa [PairLeaf.selectedCommitment, inputCommitment, hPairEq.2] using hc0.symm
            have hChgEq : tPub.change = changeCommitment tPub tw := htR.2.2.2.1
            have hChgPreMem := mem_seqNotePreimages_change hE htW
            have hValEqM31 : (w.inputValue.val : M31) = (tw.changeValue.val : M31) := by
              by_contra hNe
              apply hNoNote
              refine ⟨⟨ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩, hInpPreMem,
                      ⟨tw.changeOwner, tw.changeValue, tPub.assetId, tw.changeSalt⟩, hChgPreMem,
                      Or.inr (Or.inl fun hv => hNe (by dsimp only at hv; rw [hv])), ?_⟩
              exact hCommEq.trans hChgEq
            have hValEq : w.inputValue.val = tw.changeValue.val :=
              m31_natCast_inj_lt_2pow30 w.inputValue.isLt tw.changeValue.isLt hValEqM31
            rw [hCommEq, hValEq]
            apply Multiset.mem_add.mpr
            right
            unfold spendOutputNotes
            rw [Multiset.mem_coe]
            refine List.mem_flatMap.mpr ⟨eIdx, List.mem_range.mpr heLen, ?_⟩
            rw [List.getElem?_eq_getElem heLen, hE, htW]
            simp [htVar, hr]
        | withdrawal =>
          rw [htVar] at hEvLeaf
          simp only [Option.some.injEq] at hEvLeaf
          rw [← hEvLeaf] at hStepEq
          have hTermPairMem : (tPub.change, zeroDigest) ∈ seqCompressInputs events extW := by
            apply mem_seqCompressInputs_of_eventLeafPairs
            unfold eventLeafPairs
            refine List.mem_flatMap.mpr ⟨events[eIdx]'heLen, List.getElem_mem heLen, ?_⟩
            rw [hE]; simp [htVar]
          have hPairEq : w.pair.firstCommitment = tPub.change ∧ w.pair.secondCommitment = zeroDigest := by
            by_contra hNe
            apply hNoComp
            refine ⟨(w.pair.firstCommitment, w.pair.secondCommitment), hPairMem,
                    (tPub.change, zeroDigest), hTermPairMem, ?_, hStepEq⟩
            by_cases h1 : w.pair.firstCommitment = tPub.change
            · exact Or.inr (fun h2 => hNe ⟨h1, h2⟩)
            · exact Or.inl h1
          cases hBit : (w.path 0).1 with
          | true =>
            have hSp : w.pair.SelectedSlotIsSpendable true := hBit ▸ hInpRel.spendable
            exact (not_spendable_of_zero_second hInpRel.valid hPairEq.2 hSp).elim
          | false =>
            have hCommEq : inputCommitment pub w = tPub.change := by
              have hc0 := hInpRel.commitment
              rw [hBit] at hc0
              simpa [PairLeaf.selectedCommitment, inputCommitment, hPairEq.1] using hc0.symm
            have hChgEq : tPub.change = changeCommitment tPub tw := htR.2.2.2.1
            have hChgPreMem := mem_seqNotePreimages_change hE htW
            have hValEqM31 : (w.inputValue.val : M31) = (tw.changeValue.val : M31) := by
              by_contra hNe
              apply hNoNote
              refine ⟨⟨ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩, hInpPreMem,
                      ⟨tw.changeOwner, tw.changeValue, tPub.assetId, tw.changeSalt⟩, hChgPreMem,
                      Or.inr (Or.inl fun hv => hNe (by dsimp only at hv; rw [hv])), ?_⟩
              exact hCommEq.trans hChgEq
            have hValEq : w.inputValue.val = tw.changeValue.val :=
              m31_natCast_inj_lt_2pow30 w.inputValue.isLt tw.changeValue.isLt hValEqM31
            rw [hCommEq, hValEq]
            apply Multiset.mem_add.mpr
            right
            unfold spendOutputNotes
            rw [Multiset.mem_coe]
            refine List.mem_flatMap.mpr ⟨eIdx, List.mem_range.mpr heLen, ?_⟩
            rw [List.getElem?_eq_getElem heLen, hE, htW]
            simp [htVar]
    · -- Unallocated empty slot `emptyLeaf = nodeCompress zeroDigest zeroDigest`.
      have hGe : (laneLeaves lane).length ≤ idx := Nat.le_of_not_lt hIdx
      have hLeafEq : (laneLeaves lane).getD idx emptyLeaf = emptyLeaf := by
        simp [List.getD, List.getElem?_eq_none hGe]
      rw [hLeafEq, emptyLeaf] at hStepEq
      have hZeroPairMem : (zeroDigest, zeroDigest) ∈ seqCompressInputs events extW := by
        apply hForestSub
        unfold forestCompressPairs
        simp
      have hPairEq : w.pair.firstCommitment = zeroDigest ∧ w.pair.secondCommitment = zeroDigest := by
        by_contra hNe
        apply hNoComp
        refine ⟨(w.pair.firstCommitment, w.pair.secondCommitment), hPairMem,
                (zeroDigest, zeroDigest), hZeroPairMem, ?_, hStepEq⟩
        by_cases h1 : w.pair.firstCommitment = zeroDigest
        · exact Or.inr (fun h2 => hNe ⟨h1, h2⟩)
        · exact Or.inl h1
      cases hBit : (w.path 0).1 with
      | true =>
        have hSp : w.pair.SelectedSlotIsSpendable true := hBit ▸ hInpRel.spendable
        exact (not_spendable_of_zero_second hInpRel.valid hPairEq.2 hSp).elim
      | false =>
        have hCommZero : inputCommitment pub w = zeroDigest := by
          have hc0 := hInpRel.commitment
          rw [hBit] at hc0
          simpa [PairLeaf.selectedCommitment, inputCommitment, hPairEq.1] using hc0.symm
        exact (hNoZero ⟨⟨ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩, hInpPreMem, hCommZero⟩).elim
  · exact (hNoComp hColl).elim

/-! ### Key Step 2: Spent Input Commitments Are Pairwise Distinct (`Nodup`) -/

private theorem ledgerNullifiers_eq_range_flatMap (events : List LedgerEvent) :
    ledgerNullifiers events =
      (List.range events.length).flatMap (fun i =>
        match (events[i]? : Option LedgerEvent) with
        | some (LedgerEvent.terminal _ pub) => [pub.nullifier]
        | _ => []) := by
  have hgen : ∀ (l : List LedgerEvent),
      ledgerNullifiers l =
        (List.range l.length).flatMap (fun i =>
          match (l[i]? : Option LedgerEvent) with
          | some (LedgerEvent.terminal _ pub) => [pub.nullifier]
          | _ => []) := by
    intro l
    induction l with
    | nil => rfl
    | cons e es ih =>
      simp only [ledgerNullifiers, List.filterMap_cons, List.length_cons,
        List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      cases e <;> simp [LedgerEvent.nullifier?, ← ih, ledgerNullifiers]
  exact hgen events

private theorem flatMap_nodup_of_injective_indices {α : Type}
    (n : Nat) (f : Nat → Option α)
    (hInj : ∀ i j, i < n → j < n → ∀ a b : α,
      f i = some a → f j = some b → a = b → i = j) :
    ((List.range n).flatMap fun i => (f i).toList).Nodup := by
  have haux : ∀ (l : List Nat), l.Nodup → (∀ i ∈ l, i < n) →
      (l.flatMap fun i => (f i).toList).Nodup := by
    intro l hNd hLt
    induction l with
    | nil => simp
    | cons i is ih =>
      rcases List.nodup_cons.mp hNd with ⟨hNotMem, hNdTail⟩
      have hTail := ih hNdTail (fun j hj => hLt j (List.mem_cons_of_mem _ hj))
      simp only [List.flatMap_cons]
      cases hfi : f i with
      | none => simpa using hTail
      | some a =>
        simp only [Option.toList_some, List.singleton_append, List.nodup_cons]
        refine ⟨?_, hTail⟩
        intro hMem
        obtain ⟨j, hjMem, haMem⟩ := List.mem_flatMap.mp hMem
        cases hfj : f j with
        | none => rw [hfj] at haMem; cases haMem
        | some b =>
          rw [hfj, Option.toList_some] at haMem
          have hab : a = b := List.mem_singleton.mp haMem
          have hij : i = j := hInj i j (hLt i List.mem_cons_self)
            (hLt j (List.mem_cons_of_mem _ hjMem)) a b hfi hfj hab
          exact hNotMem (hij ▸ hjMem)
  exact haux (List.range n) List.nodup_range (fun _ hi => List.mem_range.mp hi)

private theorem nullifiers_distinct_indices {events : List LedgerEvent}
    (hNd : (ledgerNullifiers events).Nodup)
    {i j : Nat} (hi : i < events.length) (hj : j < events.length)
    {l1 l2 : Fin 8} {pub1 pub2 : R0P.Public M31}
    (h1 : events[i]'hi = .terminal l1 pub1) (h2 : events[j]'hj = .terminal l2 pub2)
    (hNe : i ≠ j) : pub1.nullifier ≠ pub2.nullifier := by
  rw [ledgerNullifiers_eq_range_flatMap] at hNd
  have haux : ∀ (l : List Nat), l.Nodup →
      (l.flatMap fun k => match (events[k]? : Option LedgerEvent) with
        | some (LedgerEvent.terminal _ pub) => [pub.nullifier] | _ => []).Nodup →
      ∀ i ∈ l, ∀ j ∈ l, i ≠ j →
        ∀ (hi : i < events.length) (hj : j < events.length) l1 l2 pub1 pub2,
          events[i]'hi = .terminal l1 pub1 → events[j]'hj = .terminal l2 pub2 →
          pub1.nullifier ≠ pub2.nullifier := by
    intro l hNdL hNdMap
    induction l with
    | nil => intro _ hi; cases hi
    | cons k ks ih =>
      rcases List.nodup_cons.mp hNdL with ⟨hkNotMem, hNdKs⟩
      simp only [List.flatMap_cons] at hNdMap
      have hNdTail : (ks.flatMap fun m => match (events[m]? : Option LedgerEvent) with
          | some (LedgerEvent.terminal _ pub) => [pub.nullifier] | _ => []).Nodup := by
        cases hEk : events[k]? with
        | none => simpa [hEk] using hNdMap
        | some ev =>
          cases ev <;> simp [hEk] at hNdMap
          · exact hNdMap
          · exact hNdMap
          · exact hNdMap.2
      intro i hiMem j hjMem hNeIJ hi hj l1 l2 pub1 pub2 hEv1 hEv2
      rcases List.mem_cons.mp hiMem with rfl | hiKs <;> rcases List.mem_cons.mp hjMem with rfl | hjKs
      · exact (hNeIJ rfl).elim
      · rw [List.getElem?_eq_getElem hi, hEv1] at hNdMap
        simp only [List.singleton_append, List.nodup_cons] at hNdMap
        intro hEq
        apply hNdMap.1
        refine List.mem_flatMap.mpr ⟨j, hjKs, ?_⟩
        rw [List.getElem?_eq_getElem hj, hEv2, hEq]; simp
      · rw [List.getElem?_eq_getElem hj, hEv2] at hNdMap
        simp only [List.singleton_append, List.nodup_cons] at hNdMap
        intro hEq
        apply hNdMap.1
        refine List.mem_flatMap.mpr ⟨i, hiKs, ?_⟩
        rw [List.getElem?_eq_getElem hi, hEv1, ← hEq]; simp
      · exact ih hNdKs hNdTail i hiKs j hjKs hNeIJ hi hj l1 l2 pub1 pub2 hEv1 hEv2
  exact haux (List.range events.length) List.nodup_range hNd i (List.mem_range.mpr hi)
    j (List.mem_range.mpr hj) hNe hi hj l1 l2 pub1 pub2 h1 h2

/-- Under `LedgerHypotheses` and `¬ SeqPoseidon2Break`, the spent `(commitment, value)` pairs
are pairwise distinct (`Nodup`), because equal input commitments force equal `(ownerKey sk, salt)`
(by `¬ SeqNoteCommitmentCollision`), hence equal `sk` (by `¬ SeqOwnerKeyCollision`), hence equal
nullifiers (`nullifierHash sk salt`), contradicting M-F1-5 (`(ledgerNullifiers events).Nodup`)! -/
theorem spentNotes_nodup
    {events : List LedgerEvent} {extW : Nat → Option SpendWitness}
    (hHyp : LedgerHypotheses events extW)
    (hNoBreak : ¬ SeqPoseidon2Break events extW) :
    (spentNotesList events extW).Nodup := by
  have hNoNote : ¬ SeqNoteCommitmentCollision events extW := fun h => hNoBreak (Or.inr (Or.inl h))
  have hNoOwner : ¬ SeqOwnerKeyCollision events extW := fun h => hNoBreak (Or.inr (Or.inr (Or.inl h)))
  let f : Nat → Option (DigestM31 × Nat) := fun i =>
    match (events[i]? : Option LedgerEvent) with
    | some (LedgerEvent.terminal _ pub) =>
        match extW i with
        | some w => some (inputCommitment pub w, w.inputValue.val)
        | none => none
    | _ => none
  have hListEq : spentNotesList events extW =
      (List.range events.length).flatMap (fun i => (f i).toList) := by
    unfold spentNotesList
    apply congrArg (fun g => (List.range events.length).flatMap g)
    funext i
    simp only [f]
    cases (events[i]? : Option LedgerEvent) with
    | none => rfl
    | some ev =>
      cases ev <;> try rfl
      cases extW i <;> rfl
  rw [hListEq]
  have hInj : ∀ i j, i < events.length → j < events.length → ∀ a b : DigestM31 × Nat,
      f i = some a → f j = some b → a = b → i = j := by
    intro i j hi hj a b hfi hfj hab
    by_contra hNe
    simp only [f, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hfi hfj
    cases hEi : events[i]'hi with
    | deposit _ _ _ _ _ => rw [hEi] at hfi; cases hfi
    | checkpoint _ => rw [hEi] at hfi; cases hfi
    | terminal l1 pub1 =>
      rw [hEi] at hfi
      cases hWi : extW i with
      | none => rw [hWi] at hfi; cases hfi
      | some w1 =>
        rw [hWi] at hfi
        have ha : a = (inputCommitment pub1 w1, w1.inputValue.val) := (Option.some.inj hfi).symm
        cases hEj : events[j]'hj with
        | deposit _ _ _ _ _ => rw [hEj] at hfj; cases hfj
        | checkpoint _ => rw [hEj] at hfj; cases hfj
        | terminal l2 pub2 =>
          rw [hEj] at hfj
          cases hWj : extW j with
          | none => rw [hWj] at hfj; cases hfj
          | some w2 =>
            rw [hWj] at hfj
            have hb : b = (inputCommitment pub2 w2, w2.inputValue.val) := (Option.some.inj hfj).symm
            have hCommEq : inputCommitment pub1 w1 = inputCommitment pub2 w2 := by
              rw [ha, hb] at hab; exact congrArg Prod.fst hab
            obtain ⟨w1', hW1', hR1⟩ := hHyp.hSpendValid i hi l1 pub1 hEi
            obtain ⟨w2', hW2', hR2⟩ := hHyp.hSpendValid j hj l2 pub2 hEj
            rcases Option.some.inj (hWi.symm.trans hW1') with rfl
            rcases Option.some.inj (hWj.symm.trans hW2') with rfl
            have hPre1 := mem_seqNotePreimages_input hEi hWi
            have hPre2 := mem_seqNotePreimages_input hEj hWj
            have hOwnerAndSalt : ownerKey w1.sk = ownerKey w2.sk ∧ w1.salt = w2.salt := by
              by_contra hNeg
              apply hNoNote
              refine ⟨⟨ownerKey w1.sk, w1.inputValue, pub1.assetId, w1.salt⟩, hPre1,
                      ⟨ownerKey w2.sk, w2.inputValue, pub2.assetId, w2.salt⟩, hPre2, ?_, hCommEq⟩
              by_cases ho : ownerKey w1.sk = ownerKey w2.sk
              · exact Or.inr (Or.inr (Or.inr fun hs => hNeg ⟨ho, hs⟩))
              · exact Or.inl ho
            have hSkEq : w1.sk = w2.sk := by
              by_contra hSkNe
              exact hNoOwner ⟨w1.sk, mem_seqSpendSks_terminal hEi hWi,
                              w2.sk, mem_seqSpendSks_terminal hEj hWj, hSkNe, hOwnerAndSalt.1⟩
            have hNfEq : pub1.nullifier = pub2.nullifier := by
              rw [hR1.2.1.nullifier, hR2.2.1.nullifier, hSkEq, hOwnerAndSalt.2]
            exact nullifiers_distinct_indices hHyp.hNullifiersNodup hi hj hEi hEj hNe hNfEq
  exact flatMap_nodup_of_injective_indices events.length f hInj

/-- **Sub-multiset Inclusion (`spentNotes ≤ createdNotes`)**: every spent note is in `createdNotes`
and spent notes are pairwise distinct (`Nodup`), so `spentNotes ≤ createdNotes` as multisets! -/
theorem spentNotes_le_createdNotes
    {events : List LedgerEvent} {extW : Nat → Option SpendWitness}
    (hHyp : LedgerHypotheses events extW)
    (hNoBreak : ¬ SeqPoseidon2Break events extW) :
    spentNotes events extW ≤ createdNotes events extW := by
  have hNd : (spentNotes events extW).Nodup :=
    Multiset.coe_nodup.mpr (spentNotes_nodup hHyp hNoBreak)
  refine (Multiset.le_iff_subset hNd).mpr ?_
  intro nv hMem
  unfold spentNotes spentNotesList at hMem
  rw [Multiset.mem_coe] at hMem
  obtain ⟨i, hiRange, hIn⟩ := List.mem_flatMap.mp hMem
  have hi : i < events.length := List.mem_range.mp hiRange
  rw [List.getElem?_eq_getElem hi] at hIn
  cases hEv : events[i]'hi with
  | deposit _ _ _ _ _ => rw [hEv] at hIn; cases hIn
  | checkpoint _ => rw [hEv] at hIn; cases hIn
  | terminal laneId pub =>
    rw [hEv] at hIn
    cases hW : extW i with
    | none => rw [hW] at hIn; cases hIn
    | some w =>
      rw [hW] at hIn
      have hEq : nv = (inputCommitment pub w, w.inputValue.val) := List.mem_singleton.mp hIn
      rw [hEq]
      exact spent_note_mem_createdNotes hHyp hNoBreak hi hEv hW

/-! ### Key Step 3: Exact Value Accounting Identities -/

theorem notesValue_depositNotes (events : List LedgerEvent) :
    notesValue (depositNotes events) = totalDeposited events := by
  unfold notesValue depositNotes totalDeposited
  rw [Multiset.map_coe, Multiset.sum_coe]
  induction events with
  | nil => simp
  | cons e es ih =>
    cases e <;> simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ih, Nat.add_zero, Nat.zero_add]

theorem notesValue_spentNotes_eq_withdrawn_add_fees_add_outputs
    {events : List LedgerEvent} {extW : Nat → Option SpendWitness}
    (hHyp : LedgerHypotheses events extW) :
    notesValue (spentNotes events extW) =
      totalWithdrawn events + totalFees events + notesValue (spendOutputNotes events extW) := by
  have hStep : ∀ (l : List Nat), (∀ i ∈ l, i < events.length) →
      ((l.flatMap fun i =>
        match (events[i]? : Option LedgerEvent) with
        | some (LedgerEvent.terminal _ pub) =>
            match extW i with | some w => [(inputCommitment pub w, w.inputValue.val)] | none => []
        | _ => []).map Prod.snd).sum =
      (l.map fun i =>
        match (events[i]? : Option LedgerEvent) with | some (LedgerEvent.terminal _ pub) => pubWithdrawnAmount pub | _ => 0).sum +
      (l.map fun i =>
        match (events[i]? : Option LedgerEvent) with | some (LedgerEvent.terminal _ pub) => pubFeeAmount pub | _ => 0).sum +
      ((l.flatMap fun i =>
        match (events[i]? : Option LedgerEvent) with
        | some (LedgerEvent.terminal _ pub) =>
            match extW i with
            | some w =>
                match pub.variant, pub.recipient with
                | .privateTransfer, some r => [(r, w.outputValue.val), (pub.change, w.changeValue.val)]
                | .withdrawal, _ => [(pub.change, w.changeValue.val)]
                | _, _ => []
            | none => []
        | _ => []).map Prod.snd).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons i is ih =>
      have hi : i < events.length := hl i List.mem_cons_self
      have hTail := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.getElem?_eq_getElem hi]
      cases hEv : events[i]'hi with
      | deposit _ _ _ _ _ => simp [hTail]
      | checkpoint _ => simp [hTail]
      | terminal laneId pub =>
        obtain ⟨w, hW, hR⟩ := hHyp.hSpendValid i hi laneId pub hEv
        have hWdr := pubWithdrawnAmount_eq_of_rspend hR
        have hBal : w.inputValue.val = w.outputValue.val + w.changeValue.val + pubFeeAmount pub := hR.2.2.1
        rw [hW]
        cases hVar : pub.variant with
        | privateTransfer =>
          obtain ⟨r, hr, _⟩ := AspisR1.PublicOptionShape.private_transfer_shape pub hVar hR.1
          rw [hVar] at hWdr
          simp only [hVar, hr, hWdr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          omega
        | withdrawal =>
          rw [hVar] at hWdr
          simp only [hVar, hWdr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          omega
  have hMain := hStep (List.range events.length) (fun _ h => List.mem_range.mp h)
  have hWdrEq : totalWithdrawn events =
      ((List.range events.length).map fun i =>
        match (events[i]? : Option LedgerEvent) with | some (LedgerEvent.terminal _ pub) => pubWithdrawnAmount pub | _ => 0).sum := by
    unfold totalWithdrawn
    have hgen : ∀ (es : List LedgerEvent),
        (es.map fun | .terminal _ pub => pubWithdrawnAmount pub | _ => 0).sum =
        ((List.range es.length).map fun i =>
          match (es[i]? : Option LedgerEvent) with | some (LedgerEvent.terminal _ pub) => pubWithdrawnAmount pub | _ => 0).sum := by
      intro es
      induction es with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.range_succ_eq_map,
          List.map_map, Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ]
        cases e <;> simp [ih]
    exact hgen events
  have hFeeEq : totalFees events =
      ((List.range events.length).map fun i =>
        match (events[i]? : Option LedgerEvent) with | some (LedgerEvent.terminal _ pub) => pubFeeAmount pub | _ => 0).sum := by
    unfold totalFees
    have hgen : ∀ (es : List LedgerEvent),
        (es.map fun | .terminal _ pub => pubFeeAmount pub | _ => 0).sum =
        ((List.range es.length).map fun i =>
          match (es[i]? : Option LedgerEvent) with | some (LedgerEvent.terminal _ pub) => pubFeeAmount pub | _ => 0).sum := by
      intro es
      induction es with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.range_succ_eq_map,
          List.map_map, Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ]
        cases e <;> simp [ih]
    exact hgen events
  unfold notesValue spentNotes spentNotesList spendOutputNotes
  rw [Multiset.map_coe, Multiset.sum_coe, Multiset.map_coe, Multiset.sum_coe, hWdrEq, hFeeEq]
  exact hMain

theorem unspentDistinctNotes_le_unspentNotes
    {events : List LedgerEvent} {extW : Nat → Option SpendWitness}
    (_hLe : spentNotes events extW ≤ createdNotes events extW) :
    unspentDistinctNotes events extW ≤ unspentNotes events extW := by
  rw [Multiset.le_iff_count]
  intro nv
  unfold unspentDistinctNotes unspentNotes
  rw [Multiset.count_sub, Multiset.count_filter]
  split_ifs with hNotMem
  · have hZero : Multiset.count nv (spentNotes events extW) = 0 := by
      rw [Multiset.count_eq_zero]
      intro hMem
      apply of_decide_eq_true hNotMem
      unfold spentNotes at hMem
      rw [Multiset.mem_coe] at hMem
      exact List.mem_map.mpr ⟨nv, hMem, rfl⟩
    omega
  · omega

theorem notesValue_mono {m1 m2 : Multiset (DigestM31 × Nat)} (h : m1 ≤ m2) :
    notesValue m1 ≤ notesValue m2 := by
  obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.mp h
  unfold notesValue
  rw [Multiset.map_add, Multiset.sum_add]
  exact Nat.le_add_right _ _

/-! ## 7. HEADLINE COMBINATORIAL CORE THEOREMS (Pure Lean, No Probability) -/

/-- **COMBINATORIAL CORE — HYPOTHESIS FORM (`utxo_conservation_core`)**:
Over any committed single-master Pool sequence `events` satisfying the exact upstream per-spend
conclusions of M-F1-3 (`SpendRelationCore`), M-F1-5 (`(ledgerNullifiers events).Nodup`), and
M-F1-6 (`hAuthenticAnchors`: earlier checkpoint snapshot whose leaves all came from earlier
deposits/terminals), together with sequence-local collision-freeness in `nodeCompress`,
`noteCommitment`, `ownerKey` and no zero-preimage of `noteCommitment` (`¬ SeqPoseidon2Break`):
1. `spentNotes events extW ≤ createdNotes events extW` (every spent note was created and spent once)
2. **Exact multiset conservation**: `totalWithdrawn + totalFees + unspentValue = totalDeposited`
3. **Multiset conservation inequality**: `totalWithdrawn + totalFees + unspentValue ≤ totalDeposited`
4. **Distinct-commitment unspent inequality**: `totalWithdrawn + totalFees + unspentDistinctValue ≤ totalDeposited`
5. **Vault outflow inequality**: `totalWithdrawn + totalFees ≤ totalDeposited`! -/
theorem utxo_conservation_core
    (events : List LedgerEvent) (extW : Nat → Option SpendWitness)
    (hHyp : LedgerHypotheses events extW)
    (hNoBreak : ¬ SeqPoseidon2Break events extW) :
    spentNotes events extW ≤ createdNotes events extW ∧
    totalWithdrawn events + totalFees events + unspentValue events extW = totalDeposited events ∧
    totalWithdrawn events + totalFees events + unspentValue events extW ≤ totalDeposited events ∧
    totalWithdrawn events + totalFees events + unspentDistinctValue events extW ≤ totalDeposited events ∧
    totalWithdrawn events + totalFees events ≤ totalDeposited events := by
  have hSub := spentNotes_le_createdNotes hHyp hNoBreak
  have hSplit : createdNotes events extW = spentNotes events extW + unspentNotes events extW := by
    unfold unspentNotes
    rw [add_comm]
    exact (Multiset.sub_add_cancel hSub).symm
  have hSumCreated : notesValue (createdNotes events extW) =
      totalDeposited events + notesValue (spendOutputNotes events extW) := by
    unfold createdNotes notesValue
    rw [Multiset.map_add, Multiset.sum_add]
    exact congrArg (· + _) (notesValue_depositNotes events)
  have hSumSplit : notesValue (createdNotes events extW) =
      notesValue (spentNotes events extW) + unspentValue events extW := by
    unfold unspentValue notesValue
    rw [hSplit, Multiset.map_add, Multiset.sum_add]
  have hSumSpent := notesValue_spentNotes_eq_withdrawn_add_fees_add_outputs hHyp
  have hExact : totalWithdrawn events + totalFees events + unspentValue events extW =
      totalDeposited events := by
    omega
  have hDistLe : unspentDistinctValue events extW ≤ unspentValue events extW :=
    notesValue_mono (unspentDistinctNotes_le_unspentNotes hSub)
  exact ⟨hSub, hExact, le_of_eq hExact, by omega, by omega⟩

/-- **COMBINATORIAL CORE — 3-WAY SPLIT DICHOTOMY (`utxo_conservation_dichotomy_split`)**:
Explicitly separates the adopted 3-primitive collision-resistance break (`SeqPoseidon2Collision`)
from the **separate, UNADOPTED** zero-preimage break (`SeqNoteCommitmentZeroPreimage`,
needed solely to rule out spending slot 0 of an unallocated `emptyLeaf = nodeCompress zeroDigest zeroDigest`). -/
theorem utxo_conservation_dichotomy_split
    (events : List LedgerEvent) (extW : Nat → Option SpendWitness)
    (hHyp : LedgerHypotheses events extW) :
    (totalWithdrawn events + totalFees events + unspentValue events extW = totalDeposited events ∧
     totalWithdrawn events + totalFees events + unspentValue events extW ≤ totalDeposited events ∧
     totalWithdrawn events + totalFees events + unspentDistinctValue events extW ≤ totalDeposited events ∧
     totalWithdrawn events + totalFees events ≤ totalDeposited events) ∨
    SeqPoseidon2Collision events extW ∨
    SeqNoteCommitmentZeroPreimage events extW := by
  by_cases hBreak : SeqPoseidon2Break events extW
  · rcases (seqPoseidon2Break_iff_split events extW).mp hBreak with hColl | hZero
    · exact Or.inr (Or.inl hColl)
    · exact Or.inr (Or.inr hZero)
  · left
    have h := utxo_conservation_core events extW hHyp hBreak
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **COMBINATORIAL CORE — UNCONDITIONAL DICHOTOMY FORM (`utxo_conservation_dichotomy`)**:
No collision-freeness hypothesis at all! Given ONLY the M-F1-3, M-F1-5, and M-F1-6 hypotheses
(`LedgerHypotheses`), EITHER full UTXO conservation holds (exact equality + all inequalities),
OR the sequence itself exhibits an explicit Poseidon2 collision (`nodeCompress`, `noteCommitment`,
`ownerKey`) or `noteCommitment` zero-preimage (`SeqPoseidon2Break`, hence `GlobalPoseidon2Break`). -/
theorem utxo_conservation_dichotomy
    (events : List LedgerEvent) (extW : Nat → Option SpendWitness)
    (hHyp : LedgerHypotheses events extW) :
    (totalWithdrawn events + totalFees events + unspentValue events extW = totalDeposited events ∧
     totalWithdrawn events + totalFees events + unspentValue events extW ≤ totalDeposited events ∧
     totalWithdrawn events + totalFees events + unspentDistinctValue events extW ≤ totalDeposited events ∧
     totalWithdrawn events + totalFees events ≤ totalDeposited events) ∨
    SeqPoseidon2Break events extW := by
  rcases utxo_conservation_dichotomy_split events extW hHyp with hCons | hColl | hZero
  · exact Or.inl hCons
  · exact Or.inr ((seqPoseidon2Break_iff_split events extW).mpr (Or.inl hColl))
  · exact Or.inr ((seqPoseidon2Break_iff_split events extW).mpr (Or.inr hZero))

/-! ## 8. Exact Probabilistic M-F1-7 Statement & `2^-100` Bound Lemmas -/

/-- Preimage bound over the 8-limb M31 digest space `(2^31 - 1)^8`. -/
def poseidon2PreimageBound (Q_P : Nat) : ℚ :=
  (Q_P : ℚ) / (poseidon2DigestCard : ℚ)

/-- Adopted 3-primitive Poseidon2 collision-resistance numeric bound across `Q_P_tot` total
Poseidon2 permutation evaluations (adversary + extractor + Pool):
3 birthday collision terms (`nodeCompress`, `noteCommitment`, `ownerKey`). -/
def epsP2Coll (Q_P_tot : Nat) : ℚ :=
  3 * poseidon2BirthdayBound Q_P_tot

/-- Separate (UNADOPTED) zero-preimage numeric bound for `noteCommitment ... = zeroDigest`
across `Q_P_tot` total Poseidon2 permutation evaluations: `Q_P_tot / (2^31 - 1)^8`. -/
def epsZeroPreimage (Q_P_tot : Nat) : ℚ :=
  poseidon2PreimageBound Q_P_tot

/-- Sum of the adopted 3-primitive collision bound and the separate zero-preimage bound:
`epsP2CR Q_P_tot = epsP2Coll Q_P_tot + epsZeroPreimage Q_P_tot`. -/
def epsP2CR (Q_P_tot : Nat) : ℚ :=
  epsP2Coll Q_P_tot + epsZeroPreimage Q_P_tot

/-- Conservative 224-bit truncated SHA-256 marker-seed birthday bound
(`pack_pool_v1_pair_forest_marker_seed_v1`, `nullifier.rs:53-128`).
NOTE: For M-F1-7 conservation soundness, `ε_marker = 0` because M-F1-5
(`PoolSeq4.pool_sequence_no_double_spend`) proves `(committedNullifiers pool ts).Nodup`
deterministically (marker-seed collisions cause false rejection / liveness loss, not double spend).
We also prove the exact `2^-100` multiple of `epsMarker224` below for transparency. -/
def epsMarker224 (Q k : Nat) : ℚ :=
  (((Q + k : Nat) : ℚ) ^ 2) / (2 : ℚ) ^ 225

/-- **ADOPTED COMPUTATIONAL ASSUMPTION (`Poseidon2CR3Bound`, 9 Dec 2026)**:
Query-bounded computational Poseidon2 collision resistance across the three Poseidon2 primitives
(`nodeCompress`, `noteCommitment`, `ownerKey`) over an experiment `(Ω, prob)` with total composed
Poseidon2 query budget `Q_P_tot` (adversary `Q_P` plus extractor/Pool queries `Q_ext(k)`).
Does NOT include zero-preimage resistance, which is kept as a separate unadopted hypothesis below. -/
def Poseidon2CR3Bound {Ω : Type}
    (prob : (Ω → Prop) → ℚ)
    (Q_P_tot : Nat)
    (ε_coll : Nat → ℚ)
    (collFound : Ω → Prop) : Prop :=
  (∀ (E1 E2 : Ω → Prop), (∀ ω, E1 ω → E2 ω) → prob E1 ≤ prob E2) ∧
  (∀ ω, collFound ω → GlobalPoseidon2Collision) ∧
  prob collFound ≤ ε_coll Q_P_tot

/-- **SEPARATE NAMED HYPOTHESIS — ADOPTED (`NoteCommitmentZeroPreimageBound`)**.
Owner decision, 9 December 2026 about 20:35 GMT: "Adopt now, remove later" — adopted for the
current pin and to be retired in the Faerie Gold pin.  (Phase E: status changed from
"UNADOPTED, owner decides"; the statement itself is unchanged.)
Query-bounded zero-preimage resistance of `noteCommitment`: no query-bounded adversary + extractor
making at most `Q_P_tot` Poseidon2 permutation evaluations finds a note preimage
`p = (owner, value, assetId, salt)` with `noteCommitment p.owner p.value p.assetId p.salt = zeroDigest`
(the slot-0 child of `emptyLeaf = nodeCompress zeroDigest zeroDigest`).
Kept strictly separate from `Poseidon2CR3Bound` because zero-preimage resistance does NOT follow
from collision resistance (`cr_does_not_imply_zero_preimage` below; see `docs/end-to-end/ZERO-PREIMAGE.md`). -/
def NoteCommitmentZeroPreimageBound {Ω : Type}
    (prob : (Ω → Prop) → ℚ)
    (Q_P_tot : Nat)
    (ε_zero : Nat → ℚ)
    (zeroPreFound : Ω → Prop) : Prop :=
  (∀ (E1 E2 : Ω → Prop), (∀ ω, E1 ω → E2 ω) → prob E1 ≤ prob E2) ∧
  (∀ ω, zeroPreFound ω → HasNoteCommitmentZeroPreimage) ∧
  prob zeroPreFound ≤ ε_zero Q_P_tot

/-- Finite union-bound additivity on the experiment probability measure `prob`. -/
def ProbSubadditive {Ω : Type} (prob : (Ω → Prop) → ℚ) : Prop :=
  (∀ (E1 E2 : Ω → Prop), (∀ ω, E1 ω → E2 ω) → prob E1 ≤ prob E2) ∧
  (∀ (E1 E2 : Ω → Prop), prob (fun ω => E1 ω ∨ E2 ω) ≤ prob E1 + prob E2)

/-- **EXACT PROBABILISTIC M-F1-7 STATEMENT (`utxo_conservation_from_poseidon2_cr`)**:
Over any experiment `(Ω, prob)` running a query-bounded **unaided** adversary (D4 work metric:
`Q` adversary own SHA-256 queries excluding verifier reads, `k ≥ 1` submitted transactions/proofs,
`Q_P` adversary Poseidon2 evaluations; `Q_P_tot = Q_P + Q_ext(k)` composed Poseidon2 queries of
adversary + extractor + Pool; NO honest-prover oracle and NO honest users' proofs):
given:
- `hSound`: the M-F1-3 soundness failure event `BadSound` (failure of `hSpendValid` on some
  accepted spend in `events ω`) has `prob BadSound ≤ ε_sound`,
- `hMarker`: the M-F1-5 marker/double-spend failure event `BadMarker` (failure of
  `(ledgerNullifiers (events ω)).Nodup`) has `prob BadMarker ≤ ε_marker`
  (where `ε_marker = 0` under proved M-F1-5 `pool_sequence_no_double_spend` on single-master
  sequences, or `ε_marker = epsMarker224 Q k` if distinct-nullifier marker injectivity is also tracked),
- `hAnchors`: M-F1-6 anchor/leaf authenticity (`hAuthenticAnchors`) holds on every run (proved
  deterministically by `checkpoint_tree_sequence_invariant` under M-F1-6's hypotheses),
- `hP2Coll`: the **adopted** (9 Dec 2026) query-bounded Poseidon2 collision-resistance assumption
  `Poseidon2CR3Bound prob Q_P_tot epsP2Coll collFound` (`nodeCompress`, `noteCommitment`, `ownerKey`)
  with reduction `hReduceColl : ∀ ω, SeqPoseidon2Collision (events ω) (extW ω) → collFound ω`,
- `hZeroPre`: the **separate, ADOPTED** (owner, 9 Dec 2026 ~20:35 GMT, "Adopt now, remove later";
  retired in the Faerie Gold pin) query-bounded zero-preimage hypothesis
  `NoteCommitmentZeroPreimageBound prob Q_P_tot epsZeroPreimage zeroPreFound`
  (`noteCommitment ... = zeroDigest`, ruling out the slot-0 / empty-leaf attack)
  with reduction `hReduceZero : ∀ ω, SeqNoteCommitmentZeroPreimage (events ω) (extW ω) → zeroPreFound ω`,
the probability that UTXO value conservation fails
(`totalWithdrawn + totalFees + unspentValue > totalDeposited` OR
`totalWithdrawn + totalFees + unspentDistinctValue > totalDeposited`) is at most
`ε_sound + ε_marker + epsP2Coll Q_P_tot + epsZeroPreimage Q_P_tot`! -/
theorem utxo_conservation_from_poseidon2_cr
    {Ω : Type}
    (prob : (Ω → Prop) → ℚ)
    (hProb : ProbSubadditive prob)
    (events : Ω → List LedgerEvent)
    (extW : Ω → Nat → Option SpendWitness)
    (ε_sound ε_marker : ℚ) (Q_P_tot : Nat)
    (BadSound BadMarker collFound zeroPreFound : Ω → Prop)
    (hSoundProb : prob BadSound ≤ ε_sound)
    (hMarkerProb : prob BadMarker ≤ ε_marker)
    (hP2Coll : Poseidon2CR3Bound prob Q_P_tot epsP2Coll collFound)
    (hZeroPre : NoteCommitmentZeroPreimageBound prob Q_P_tot epsZeroPreimage zeroPreFound)
    (hSoundCovers : ∀ ω, ¬ BadSound ω →
      ∀ (i : Nat) (hi : i < (events ω).length) (laneId : Fin 8) (pub : R0P.Public M31),
        (events ω)[i]'hi = .terminal laneId pub →
        ∃ w, extW ω i = some w ∧ SpendRelationCore pub w)
    (hMarkerCovers : ∀ ω, ¬ BadMarker ω → (ledgerNullifiers (events ω)).Nodup)
    (hAnchors : ∀ ω,
      ∀ (i : Nat) (hi : i < (events ω).length) (laneId : Fin 8) (pub : R0P.Public M31),
        (events ω)[i]'hi = .terminal laneId pub →
        ∃ (cIdx : Nat) (hc : cIdx < i) (laneLeaves : Fin 8 → List DigestM31),
          (events ω)[cIdx]'(Nat.lt_trans hc hi) = .checkpoint laneLeaves ∧
          pub.anchor = forestGlobalRoot nodeCompress emptyLeaf laneLeaves ∧
          ∀ (lane : Fin 8) (leaf : DigestM31), leaf ∈ laneLeaves lane →
            ∃ (eIdx : Nat) (he : eIdx < cIdx),
              ((events ω)[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hi))).pairLeaf = some leaf)
    (hReduceColl : ∀ ω, SeqPoseidon2Collision (events ω) (extW ω) → collFound ω)
    (hReduceZero : ∀ ω, SeqNoteCommitmentZeroPreimage (events ω) (extW ω) → zeroPreFound ω) :
    prob (fun ω =>
      totalWithdrawn (events ω) + totalFees (events ω) + unspentValue (events ω) (extW ω) >
        totalDeposited (events ω) ∨
      totalWithdrawn (events ω) + totalFees (events ω) + unspentDistinctValue (events ω) (extW ω) >
        totalDeposited (events ω)) ≤
      ε_sound + ε_marker + epsP2Coll Q_P_tot + epsZeroPreimage Q_P_tot := by
  have hSub : ∀ ω,
      (totalWithdrawn (events ω) + totalFees (events ω) + unspentValue (events ω) (extW ω) >
          totalDeposited (events ω) ∨
       totalWithdrawn (events ω) + totalFees (events ω) + unspentDistinctValue (events ω) (extW ω) >
          totalDeposited (events ω)) →
      ((BadSound ω ∨ BadMarker ω) ∨ collFound ω) ∨ zeroPreFound ω := by
    intro ω hBad
    by_cases hS : BadSound ω
    · exact Or.inl (Or.inl (Or.inl hS))
    · by_cases hM : BadMarker ω
      · exact Or.inl (Or.inl (Or.inr hM))
      · have hHyp : LedgerHypotheses (events ω) (extW ω) :=
          ⟨hSoundCovers ω hS, hMarkerCovers ω hM, hAnchors ω⟩
        rcases utxo_conservation_dichotomy_split (events ω) (extW ω) hHyp with
          ⟨_, hLe1, hLe2, _⟩ | hColl | hZero
        · exfalso
          rcases hBad with hGt1 | hGt2 <;> omega
        · exact Or.inl (Or.inr (hReduceColl ω hColl))
        · exact Or.inr (hReduceZero ω hZero)
  have h1 := hProb.1 _ _ hSub
  have h2 := hProb.2 (fun ω => (BadSound ω ∨ BadMarker ω) ∨ collFound ω) zeroPreFound
  have h3 := hProb.2 (fun ω => BadSound ω ∨ BadMarker ω) collFound
  have h4 := hProb.2 BadSound BadMarker
  linarith [h1, h2, h3, h4, hSoundProb, hMarkerProb, hP2Coll.2.2, hZeroPre.2.2]

/-! ## 9. Exact `2^-100` Multiple Lemmas & Cryptographic Separation (`ZEROPRE=EXTRA`) -/

/-- Exact involution on `DigestM31` swapping `target` and `zeroDigest` (fixing all other digests). -/
def swapWithZero (target : DigestM31) (y : DigestM31) : DigestM31 :=
  if y = target then zeroDigest else if y = zeroDigest then target else y

theorem swapWithZero_involutive (target : DigestM31) (y : DigestM31) :
    swapWithZero target (swapWithZero target y) = y := by
  unfold swapWithZero
  by_cases h1 : y = target
  · subst h1
    by_cases h2 : zeroDigest = y
    · simp [h2]
    · simp [h2]
  · by_cases h2 : y = zeroDigest
    · subst h2
      simp [h1]
    · simp [h1, h2]

theorem swapWithZero_injective (target : DigestM31) :
    Function.Injective (swapWithZero target) :=
  Function.Involutive.injective (swapWithZero_involutive target)

/-- **Exact black-box cryptographic separation (`ZEROPRE=EXTRA`)**:
For ANY hash function `H : α → DigestM31` and ANY chosen input `x₀ : α`, post-composing with
the bijection `swapWithZero (H x₀)` yields `H' : α → DigestM31` whose collision relation is
**identically equal** to `H`'s (`∀ x y, H' x = H' y ↔ H x = H y`, hence identical collision-resistance
advantage under ANY query or time bound), yet `H' x₀ = zeroDigest` (0-query, probability-1 zero-preimage
break). Thus zero-preimage resistance does NOT follow from collision resistance of the adopted kind. -/
theorem cr_does_not_imply_zero_preimage {α : Type} (H : α → DigestM31) (x₀ : α) :
    ∃ H' : α → DigestM31,
      (∀ x y : α, H' x = H' y ↔ H x = H y) ∧
      H' x₀ = zeroDigest := by
  refine ⟨fun x => swapWithZero (H x₀) (H x), ?_, ?_⟩
  · intro x y
    exact (swapWithZero_injective (H x₀)).eq_iff
  · simp [swapWithZero]

/-- Instantiation on `NotePreimage.commit`: `noteCommitment` collision resistance alone cannot
entail `∀ p : NotePreimage, p.commit ≠ zeroDigest`. -/
theorem cr_does_not_imply_zero_preimage_noteCommitment (p₀ : NotePreimage) :
    ∃ H' : NotePreimage → DigestM31,
      (∀ p1 p2 : NotePreimage, H' p1 = H' p2 ↔ p1.commit = p2.commit) ∧
      H' p₀ = zeroDigest :=
  cr_does_not_imply_zero_preimage NotePreimage.commit p₀

theorem poseidon2DigestCard_ge_2pow247 : (2 : Nat) ^ 247 ≤ poseidon2DigestCard := by
  have h := poseidon2DigestCard_mul_two_ge
  have h2 : (2 : Nat) ^ 248 = 2 * 2 ^ 247 := by norm_num
  omega

theorem poseidon2PreimageBound_le_pow247 (Q_P : Nat) :
    poseidon2PreimageBound Q_P ≤ (Q_P : ℚ) / (2 : ℚ) ^ 247 := by
  unfold poseidon2PreimageBound
  have h1 : (2 : ℚ) ^ 247 ≤ (poseidon2DigestCard : ℚ) := by
    exact_mod_cast poseidon2DigestCard_ge_2pow247
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h1

/-- Exact `2^-100` multiple for `epsZeroPreimage Q_P_tot` (unconditional in `Q_P_tot`):
`epsZeroPreimage Q_P_tot ≤ 2^-147 · (Q_P_tot / 2^100)`. -/
theorem epsZeroPreimage_le_2pow100 (Q_P_tot : Nat) :
    epsZeroPreimage Q_P_tot ≤ (1 / (2 : ℚ) ^ 147) * ((Q_P_tot : ℚ) / (2 : ℚ) ^ 100) := by
  unfold epsZeroPreimage
  have h := poseidon2PreimageBound_le_pow247 Q_P_tot
  have hEq : (Q_P_tot : ℚ) / (2 : ℚ) ^ 247 =
      (1 / (2 : ℚ) ^ 147) * ((Q_P_tot : ℚ) / (2 : ℚ) ^ 100) := by ring
  linarith

/-- Exact `2^-100` multiple for `epsZeroPreimage Q_P_tot` at the extreme budget `Q_P_tot ≤ 2^100`:
`epsZeroPreimage Q_P_tot ≤ 2^-47 · 2^-100` (`= 2^-147`). -/
theorem epsZeroPreimage_le_2pow100_at_budget (Q_P_tot : Nat) (hQ : Q_P_tot ≤ 2 ^ 100) :
    epsZeroPreimage Q_P_tot ≤ (1 / (2 : ℚ) ^ 47) * (1 / (2 : ℚ) ^ 100) := by
  have h1 := epsZeroPreimage_le_2pow100 Q_P_tot
  have hle : (Q_P_tot : ℚ) ≤ (2 : ℚ) ^ 100 := by exact_mod_cast hQ
  have h2 : (Q_P_tot : ℚ) / (2 : ℚ) ^ 100 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hle
  have h3 : (1 / (2 : ℚ) ^ 147) * ((Q_P_tot : ℚ) / (2 : ℚ) ^ 100) ≤ 1 / (2 : ℚ) ^ 147 := by
    nlinarith
  have h4 : (1 / (2 : ℚ) ^ 147) = (1 / (2 : ℚ) ^ 47) * (1 / (2 : ℚ) ^ 100) := by ring
  linarith

/-- Exact `2^-100` multiple for `epsZeroPreimage (Q_P + 8081 * k)` (with literal `8,000·k` extractor +
`81·k` Pool overhead, unconditional in `Q_P, k`):
`epsZeroPreimage (Q_P + 8081 * k) ≤ 2^-134 · ((Q_P + k) / 2^100)`. -/
theorem epsZeroPreimage_with_extractor_overhead_le_2pow100 (Q_P k : Nat) :
    epsZeroPreimage (Q_P + 8081 * k) ≤
      (1 / (2 : ℚ) ^ 134) * (((Q_P : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100) := by
  have h1 := epsZeroPreimage_le_2pow100 (Q_P + 8081 * k)
  have hCast : ((Q_P + 8081 * k : Nat) : ℚ) = (Q_P : ℚ) + 8081 * (k : ℚ) := by push_cast; ring
  have hQnn : (0 : ℚ) ≤ (Q_P : ℚ) := Nat.cast_nonneg _
  have hKnn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg _
  have hLin : ((Q_P + 8081 * k : Nat) : ℚ) ≤ 8081 * ((Q_P : ℚ) + (k : ℚ)) := by linarith
  have hConst : (8081 : ℚ) / (2 : ℚ) ^ 147 ≤ 1 / (2 : ℚ) ^ 134 := by norm_num
  have hDiv : ((Q_P + 8081 * k : Nat) : ℚ) / (2 : ℚ) ^ 100 ≤
      8081 * (((Q_P : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hLin (by positivity)
  have hStep : (1 / (2 : ℚ) ^ 147) * (((Q_P + 8081 * k : Nat) : ℚ) / (2 : ℚ) ^ 100) ≤
      ((8081 : ℚ) / (2 : ℚ) ^ 147) * (((Q_P : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100) := by
    have hpos : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ 147 := by positivity
    calc
      (1 / (2 : ℚ) ^ 147) * (((Q_P + 8081 * k : Nat) : ℚ) / (2 : ℚ) ^ 100)
        ≤ (1 / (2 : ℚ) ^ 147) * (8081 * (((Q_P : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100)) :=
          mul_le_mul_of_nonneg_left hDiv hpos
      _ = ((8081 : ℚ) / (2 : ℚ) ^ 147) * (((Q_P : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100) := by ring
  have hStep2 : ((8081 : ℚ) / (2 : ℚ) ^ 147) * (((Q_P : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100) ≤
      (1 / (2 : ℚ) ^ 134) * (((Q_P : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100) :=
    mul_le_mul_of_nonneg_right hConst (by positivity)
  linarith

/-- Exact `2^-100` multiple for `epsP2Coll Q_P_tot` (adopted 3-primitive CR term alone)
when `Q_P_tot ≤ 2^100`: `epsP2Coll Q_P_tot ≤ (3 / 2^48) · (Q_P_tot / 2^100)`. -/
theorem epsP2Coll_le_2pow100 (Q_P_tot : Nat) (hQ : Q_P_tot ≤ 2 ^ 100) :
    epsP2Coll Q_P_tot ≤ (3 / (2 : ℚ) ^ 48) * ((Q_P_tot : ℚ) / (2 : ℚ) ^ 100) := by
  unfold epsP2Coll
  have hB := poseidon2BirthdayBound_le_linear_148 Q_P_tot hQ
  have hEq : 3 * ((Q_P_tot : ℚ) / (2 : ℚ) ^ 148) =
      (3 / (2 : ℚ) ^ 48) * ((Q_P_tot : ℚ) / (2 : ℚ) ^ 100) := by ring
  linarith

/-- Exact `2^-100` multiple for `epsMarker224 Q k` when `Q + k ≤ 2^100`:
`epsMarker224 Q k ≤ 2^-25 · (Q + k) / 2^100`. -/
theorem epsMarker224_le_2pow100 (Q k : Nat) (hQk : Q + k ≤ 2 ^ 100) :
    epsMarker224 Q k ≤ (1 / (2 : ℚ) ^ 25) * (((Q + k : Nat) : ℚ) / (2 : ℚ) ^ 100) := by
  unfold epsMarker224
  have hle : ((Q + k : Nat) : ℚ) ≤ (2 : ℚ) ^ 100 := by exact_mod_cast hQk
  have hnn : (0 : ℚ) ≤ ((Q + k : Nat) : ℚ) := Nat.cast_nonneg _
  have hsq : ((Q + k : Nat) : ℚ) ^ 2 ≤ (2 : ℚ) ^ 100 * ((Q + k : Nat) : ℚ) := by nlinarith
  have hpow : (2 : ℚ) ^ 225 = (2 : ℚ) ^ 100 * ((2 : ℚ) ^ 25 * (2 : ℚ) ^ 100) := by ring
  rw [hpow]
  have hpos100 : (0 : ℚ) < (2 : ℚ) ^ 100 := by positivity
  have hpos25 : (0 : ℚ) < (2 : ℚ) ^ 25 := by positivity
  calc
    ((Q + k : Nat) : ℚ) ^ 2 / ((2 : ℚ) ^ 100 * ((2 : ℚ) ^ 25 * (2 : ℚ) ^ 100))
      ≤ ((2 : ℚ) ^ 100 * ((Q + k : Nat) : ℚ)) / ((2 : ℚ) ^ 100 * ((2 : ℚ) ^ 25 * (2 : ℚ) ^ 100)) :=
        div_le_div_of_nonneg_right hsq (by positivity)
    _ = (1 / (2 : ℚ) ^ 25) * (((Q + k : Nat) : ℚ) / (2 : ℚ) ^ 100) := by
        field_simp [hpos100.ne', hpos25.ne']

/-- Exact `2^-100` multiple for `epsP2CR Q_P_tot = epsP2Coll Q_P_tot + epsZeroPreimage Q_P_tot`
when `Q_P_tot ≤ 2^100`: `epsP2CR Q_P_tot ≤ 2^-46 · (Q_P_tot / 2^100)`. -/
theorem epsP2CR_le_2pow100 (Q_P_tot : Nat) (hQ : Q_P_tot ≤ 2 ^ 100) :
    epsP2CR Q_P_tot ≤ (1 / (2 : ℚ) ^ 46) * ((Q_P_tot : ℚ) / (2 : ℚ) ^ 100) := by
  unfold epsP2CR epsP2Coll epsZeroPreimage
  have hB := poseidon2BirthdayBound_le_linear_148 Q_P_tot hQ
  have hP := poseidon2PreimageBound_le_pow247 Q_P_tot
  have hP2 : (Q_P_tot : ℚ) / (2 : ℚ) ^ 247 ≤ (Q_P_tot : ℚ) / (2 : ℚ) ^ 148 := by
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by norm_num)
  have hSum : 3 * poseidon2BirthdayBound Q_P_tot + poseidon2PreimageBound Q_P_tot ≤
      4 * ((Q_P_tot : ℚ) / (2 : ℚ) ^ 148) := by linarith
  have hEq : 4 * ((Q_P_tot : ℚ) / (2 : ℚ) ^ 148) =
      (1 / (2 : ℚ) ^ 46) * ((Q_P_tot : ℚ) / (2 : ℚ) ^ 100) := by ring
  linarith

/-- Exact `2^-100` multiple for `epsP2CR (Q_P + 8081 * k)` (including the literal
`8000 · k` extractor + `81 · k` Pool Poseidon2 overhead) when `Q_P ≤ 2^100` and `k ≤ 2^100`:
`epsP2CR (Q_P + 8081 * k) ≤ 2^-20 · ((Q_P + k) / 2^100)` (20 bits of headroom below `2^-100`). -/
theorem epsP2CR_with_extractor_overhead_le_2pow100 (Q_P k : Nat)
    (hQ : Q_P ≤ 2 ^ 100) (hk : k ≤ 2 ^ 100) :
    epsP2CR (Q_P + 8081 * k) ≤
      (1 / (2 : ℚ) ^ 20) * (((Q_P : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100) := by
  unfold epsP2CR epsP2Coll epsZeroPreimage
  let N := Q_P + 8081 * k
  have hB : poseidon2BirthdayBound N ≤ ((N : ℚ) ^ 2) / (2 : ℚ) ^ 248 :=
    poseidon2BirthdayBound_le_pow248 N
  have hP : poseidon2PreimageBound N ≤ (N : ℚ) / (2 : ℚ) ^ 247 :=
    poseidon2PreimageBound_le_pow247 N
  have hN_le : (N : ℚ) ≤ 8082 * (2 : ℚ) ^ 100 := by
    have h1 : (Q_P : ℚ) ≤ (2 : ℚ) ^ 100 := by exact_mod_cast hQ
    have h2 : (k : ℚ) ≤ (2 : ℚ) ^ 100 := by exact_mod_cast hk
    have hNcast : (N : ℚ) = (Q_P : ℚ) + 8081 * (k : ℚ) := by push_cast [N]; ring
    linarith
  have hN_nn : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg _
  have hN_sq : (N : ℚ) ^ 2 ≤ (8082 * (2 : ℚ) ^ 100) * (N : ℚ) := by nlinarith
  have hN_lin : (N : ℚ) ≤ 8081 * ((Q_P : ℚ) + (k : ℚ)) := by
    have hNcast : (N : ℚ) = (Q_P : ℚ) + 8081 * (k : ℚ) := by push_cast [N]; ring
    have hQnn : (0 : ℚ) ≤ (Q_P : ℚ) := Nat.cast_nonneg _
    linarith
  have hB2 : poseidon2BirthdayBound N ≤ 8082 * (N : ℚ) / (2 : ℚ) ^ 148 := by
    calc
      poseidon2BirthdayBound N ≤ ((N : ℚ) ^ 2) / (2 : ℚ) ^ 248 := hB
      _ ≤ ((8082 * (2 : ℚ) ^ 100) * (N : ℚ)) / (2 : ℚ) ^ 248 :=
        div_le_div_of_nonneg_right hN_sq (by positivity)
      _ = 8082 * (N : ℚ) / (2 : ℚ) ^ 148 := by ring
  have hP2 : poseidon2PreimageBound N ≤ (N : ℚ) / (2 : ℚ) ^ 148 :=
    le_trans hP (div_le_div_of_nonneg_left hN_nn (by positivity) (by norm_num))
  have hSum : 3 * poseidon2BirthdayBound N + poseidon2PreimageBound N ≤
      24247 * (N : ℚ) / (2 : ℚ) ^ 148 := by linarith
  have hConst : (24247 : ℚ) * 8081 ≤ (2 : ℚ) ^ 28 := by norm_num
  have hQk_nn : (0 : ℚ) ≤ (Q_P : ℚ) + (k : ℚ) := by positivity
  calc
    3 * poseidon2BirthdayBound N + poseidon2PreimageBound N
      ≤ 24247 * (N : ℚ) / (2 : ℚ) ^ 148 := hSum
    _ ≤ 24247 * (8081 * ((Q_P : ℚ) + (k : ℚ))) / (2 : ℚ) ^ 148 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith
    _ = ((24247 * 8081 : ℚ) * ((Q_P : ℚ) + (k : ℚ))) / (2 : ℚ) ^ 148 := by ring
    _ ≤ ((2 : ℚ) ^ 28 * ((Q_P : ℚ) + (k : ℚ))) / (2 : ℚ) ^ 148 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hConst hQk_nn
    _ = (1 / (2 : ℚ) ^ 20) * (((Q_P : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100) := by ring

#print axioms merkleRoot_eq_merklePathFold
#print axioms merkle_path_24_in_forest_or_local_collision
#print axioms spent_note_mem_createdNotes
#print axioms spentNotes_nodup
#print axioms spentNotes_le_createdNotes
#print axioms utxo_conservation_core
#print axioms utxo_conservation_dichotomy_split
#print axioms utxo_conservation_dichotomy
#print axioms utxo_conservation_from_poseidon2_cr
#print axioms cr_does_not_imply_zero_preimage
#print axioms cr_does_not_imply_zero_preimage_noteCommitment
#print axioms epsZeroPreimage_le_2pow100
#print axioms epsZeroPreimage_le_2pow100_at_budget
#print axioms epsZeroPreimage_with_extractor_overhead_le_2pow100
#print axioms epsP2Coll_le_2pow100
#print axioms epsMarker224_le_2pow100
#print axioms epsP2CR_le_2pow100
#print axioms epsP2CR_with_extractor_overhead_le_2pow100

end AspisE2E.UtxoConservation
end
