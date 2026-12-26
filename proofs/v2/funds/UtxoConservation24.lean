import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Dedup
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import funds.BoundedCollision
import funds.MerkleForest24

/-!
# V2 Width-24 UTXO Conservation, No Unearned Payout, and No Double Spend (Option B3 / V2-PIN-5)

Ported from V1 `proofs/end-to-end/E2EUtxoConservation.lean` (branch `e2e-sound`, commit
`0cc6729ce69`) and updated to Aspis V2-PIN-5 (Option B3, `Digest24 = Fin 10 → ZMod p`,
`p = 2^31 - 1`):
- Level-0 pair leaves use domain-separated `pairLeafCompress` (tweak `0x41531006`,
  explicit `secondOccupied` bit in lane `22`); internal Merkle nodes (levels `1..23`)
  retain `nodeCompress` (tweak `0x41531005`, lane `22` zero).
- `PairLeaf24.occupancyValid` is `True := trivial`: Option B3 hashes the explicit boolean
  `secondOccupied` into lane `22` under tweak `0x41531006`, with no limb-9 sentinel or zero
  restriction on `secondCommitment`.
- Empty-slot and unoccupied-second resistance use witnessed-child `PairLeafCR24` and
  `PairLeafZeroPreimage24` instead of `NoEmptyCommitment`.

Proves:
1. `spent_note_mem_createdNotes_24`: every spent input note was created by a strictly earlier
   deposit or spend output (unless `SeqPoseidon2Break24`).
2. `spentNotes_nodup_24`: no note can be spent twice (unless `SeqPoseidon2Break24`).
3. `spentNotes_le_createdNotes_24`: sub-multiset inclusion `spentNotes ≤ createdNotes`.
4. `utxo_conservation_exact_24`: `totalDeposited = totalWithdrawn + totalFees + unspentValue`.
5. `no_unearned_payout_24`: `totalWithdrawn + totalFees ≤ totalDeposited`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace V2.Funds.UtxoConservation24

open V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24

/-- All-zero 10-limb width-24 digest (`PAIR_EMPTY_ROOTS_24[0]`). -/
def zeroDigest24 : Digest24 := fun _ => 0

/-- Internal Merkle node domain tweak (`MERKLE_NODE_COMPRESSION_V3_TWEAK`). -/
def merkleNodeTweak24 : M24 := 0x41531005

/-- Option B3 level-0 pair-leaf domain tweak (`PAIR_LEAF_COMPRESSION_TWEAK`). -/
def pairLeafTweak24 : M24 := 0x41531006

theorem two_pow_30_lt_P24 : 2 ^ 30 < P24 := by
  unfold P24
  omega

/-- V2 width-24 Poseidon2 hash primitives matching `crates/aspis-statement/src/poseidon24.rs`
under Option B3 (`V2-PIN-5`): internal nodes use `nodeCompress` (`0x41531005`, lane `22` zero),
and level-0 pair leaves use `pairLeafCompress` (`0x41531006`, lane `22 = secondOccupied`). -/
structure HashOps24 where
  ownerKey : Digest24 → Digest24
  nullifierHash : Digest24 → Digest24 → Digest24
  noteCommitment : Digest24 → M24 → M24 → Digest24 → Digest24
  nodeCompress : Digest24 → Digest24 → Digest24
  pairLeafCompress : Digest24 → Digest24 → Bool → Digest24

/-- Named alias matching `V2-PIN-5` / `fgred.Ledger.pairLeafCompress24`. -/
def pairLeafCompress24 (ops : HashOps24) (first second : Digest24) (secondOccupied : Bool) : Digest24 :=
  ops.pairLeafCompress first second secondOccupied

/-- Option B3 24-level Merkle fold: level `0` uses `ops.pairLeafCompress _ _ secondOccupied`
(tweak `0x41531006`, lane `22 = secondOccupied`), and levels `1..d-1` use `ops.nodeCompress`
(tweak `0x41531005`, lane `22 = 0`). Matches `V2Model.B3.fold` in `b3model/Spend.lean`. -/
def pairLeafFold24 (ops : HashOps24) (secondOccupied : Bool) (leaf : Digest24) :
    (d : Nat) → (Fin d → Bool × Digest24) → Digest24
  | 0, _ => leaf
  | d + 1, path =>
      let prev := pairLeafFold24 ops secondOccupied leaf d (fun i => path i.castSucc)
      let step := path ⟨d, Nat.lt_succ_self d⟩
      merkleStep
        (if d = 0 then (fun a b => pairLeafCompress24 ops a b secondOccupied) else ops.nodeCompress)
        prev step.1 step.2

theorem pairLeafFold24_succ_eq_merklePathFold (ops : HashOps24) (secondOccupied : Bool)
    (leaf : Digest24) (d : Nat) (path : Fin (d + 1) → Bool × Digest24) :
    pairLeafFold24 ops secondOccupied leaf (d + 1) path =
      merklePathFold ops.nodeCompress
        (merkleStep (fun a b => pairLeafCompress24 ops a b secondOccupied)
          leaf (path 0).1 (path 0).2)
        d (fun i => path ⟨i.val + 1, by omega⟩) := by
  induction d with
  | zero =>
    rfl
  | succ d ih =>
    unfold pairLeafFold24 merklePathFold
    have hPre := ih (fun i => path i.castSucc)
    change merkleStep ops.nodeCompress
        (pairLeafFold24 ops secondOccupied leaf (d + 1) (fun i => path i.castSucc))
        (path ⟨d + 1, Nat.lt_succ_self (d + 1)⟩).1
        (path ⟨d + 1, Nat.lt_succ_self (d + 1)⟩).2 =
      merkleStep ops.nodeCompress
        (merklePathFold ops.nodeCompress
          (merkleStep (fun a b => pairLeafCompress24 ops a b secondOccupied)
            leaf (path 0).1 (path 0).2)
          d (fun i => path ⟨i.val + 1, by omega⟩))
        (path ⟨d + 1, Nat.lt_succ_self (d + 1)⟩).1
        (path ⟨d + 1, Nat.lt_succ_self (d + 1)⟩).2
    rw [hPre]
    rfl

/-- V2 payment variant (`PrivateTransfer` or `Withdrawal`). -/
inductive PaymentKind24 where
  | privateTransfer
  | withdrawal
  deriving DecidableEq

/-- Public payment fields bound by an `ASQ2` / `ASR24V01` V2 terminal spend. -/
structure PublicPayment24 where
  kind : PaymentKind24
  assetId : M24
  anchorRoot : Digest24
  nullifier : Digest24
  recipientCommitment : Option Digest24
  changeCommitment : Digest24
  withdrawnAmount : Fin (2 ^ 30)
  feeAmount : Fin (2 ^ 30)
  /-- `PrivateTransfer` carries `some recipientCommitment` and `withdrawnAmount = 0`;
  `Withdrawal` carries `none` and `0 < withdrawnAmount`. -/
  kindShape : match kind with
    | .privateTransfer => recipientCommitment.isSome ∧ withdrawnAmount.val = 0
    | .withdrawal => recipientCommitment = none ∧ 0 < withdrawnAmount.val

/-- Pair leaf `(first, second)` with Option B3 explicit occupancy bit (`V2-PIN-5`,
`f5w24_copy.rs`, `f5w24_terminal.rs`, and row `1017`). -/
structure PairLeaf24 where
  firstCommitment : Digest24
  secondCommitment : Digest24
  secondOccupied : Bool
  /-- Option B3 occupancy constraint (`V2-PIN-5`, `f5w24_terminal.rs`, and `b3model/Spend.lean`):
  the explicit boolean `secondOccupied` is hashed into lane `22` under tweak `0x41531006`;
  row `1017` enforces `secondOccupied ∈ {0, 1}` and `selectedSecond = 1 → secondOccupied = 1`
  with no limb-9 sentinel or zero restriction on `secondCommitment`. -/
  occupancyValid : True := trivial

def PairLeaf24.selectedCommitment (pair : PairLeaf24) (bit : Bool) : Digest24 :=
  if bit then pair.secondCommitment else pair.firstCommitment

/-- Extracted spend witness for a V2 terminal payment (matching `PROOF128.md` §"From a trace to
a spend" and `P7/Spend.lean`). -/
structure SpendWitness24 where
  sk : Digest24
  salt : Digest24
  inputValue : Fin (2 ^ 30)
  outputValue : Fin (2 ^ 30)
  changeValue : Fin (2 ^ 30)
  recipientOwner : Digest24
  recipientSalt : Digest24
  changeOwner : Digest24
  changeSalt : Digest24
  pair : PairLeaf24
  path : Fin 24 → Bool × Digest24

def inputCommitment24 (ops : HashOps24) (pub : PublicPayment24) (w : SpendWitness24) : Digest24 :=
  ops.noteCommitment (ops.ownerKey w.sk) (w.inputValue.val : M24) pub.assetId w.salt

def recipientCommitment24 (ops : HashOps24) (pub : PublicPayment24) (w : SpendWitness24) : Digest24 :=
  ops.noteCommitment w.recipientOwner (w.outputValue.val : M24) pub.assetId w.recipientSalt

def changeCommitment24 (ops : HashOps24) (pub : PublicPayment24) (w : SpendWitness24) : Digest24 :=
  ops.noteCommitment w.changeOwner (w.changeValue.val : M24) pub.assetId w.changeSalt

/-- Core V2 spend relation extracted from a valid `f5w24` trace (`P7/Spend.lean` +
`PROOF128.md` §"From a trace to a spend"). -/
structure SpendRelation24 (ops : HashOps24) (pub : PublicPayment24) (w : SpendWitness24) : Prop where
  /-- Nullifier matches `nullifierHash(sk, salt)`. -/
  nullifierEq : pub.nullifier = ops.nullifierHash w.sk w.salt
  /-- Integer balance without wrap modulo `p`: `input = output + change + fee`. -/
  balanceEq : w.inputValue.val = w.outputValue.val + w.changeValue.val + pub.feeAmount.val
  /-- Change note commitment matches `changeCommitment24`. -/
  changeEq : pub.changeCommitment = changeCommitment24 ops pub w
  /-- Variant output binding: transfer binds `recipientCommitment`, withdrawal binds `withdrawnAmount = outputValue`. -/
  variantEq : match pub.kind with
    | .privateTransfer =>
        pub.recipientCommitment = some (recipientCommitment24 ops pub w)
    | .withdrawal =>
        pub.withdrawnAmount.val = w.outputValue.val
  /-- Selected pair slot matches the input note commitment. -/
  pairSelectedEq : w.pair.selectedCommitment (w.path 0).1 = inputCommitment24 ops pub w
  /-- Level-0 Merkle sibling is the opposite slot of `w.pair`. -/
  pairSiblingEq : (w.path 0).2 =
    if (w.path 0).1 then w.pair.firstCommitment else w.pair.secondCommitment
  /-- Occupancy check: selecting slot 1 requires `w.pair.secondOccupied = true`. -/
  slotSpendable : (w.path 0).1 = true → w.pair.secondOccupied = true
  /-- 24-level Merkle path from input commitment reaches `pub.anchorRoot`:
  level `0` folds with `pairLeafCompress24` (tweak `0x41531006`, lane `22 = w.pair.secondOccupied`),
  and levels `1..23` fold with `ops.nodeCompress` (tweak `0x41531005`, lane `22 = 0`). -/
  anchorEq : pairLeafFold24 ops w.pair.secondOccupied (inputCommitment24 ops pub w) 24 w.path = pub.anchorRoot

theorem pair_step_eq (ops : HashOps24) {pub : PublicPayment24} {w : SpendWitness24}
    (hR : SpendRelation24 ops pub w) :
    merkleStep (fun a b => pairLeafCompress24 ops a b w.pair.secondOccupied)
      (inputCommitment24 ops pub w) (w.path 0).1 (w.path 0).2 =
      pairLeafCompress24 ops w.pair.firstCommitment w.pair.secondCommitment w.pair.secondOccupied := by
  have hSel := hR.pairSelectedEq
  have hSib := hR.pairSiblingEq
  cases hBit : (w.path 0).1 with
  | false =>
    simp only [PairLeaf24.selectedCommitment, hBit, Bool.false_eq_true, ↓reduceIte] at hSel hSib
    simp only [merkleStep, Bool.false_eq_true, ↓reduceIte, hSel.symm, hSib]
  | true =>
    simp only [PairLeaf24.selectedCommitment, hBit, ↓reduceIte] at hSel hSib
    simp only [merkleStep, ↓reduceIte, hSel.symm, hSib]

def pubWithdrawnAmount24 (pub : PublicPayment24) : Nat :=
  match pub.kind with
  | .privateTransfer => 0
  | .withdrawal => pub.withdrawnAmount.val

def pubFeeAmount24 (pub : PublicPayment24) : Nat := pub.feeAmount.val

def terminalPairLeaf24 (ops : HashOps24) (pub : PublicPayment24) : Option Digest24 :=
  match pub.kind, pub.recipientCommitment with
  | .privateTransfer, some r => some (pairLeafCompress24 ops r pub.changeCommitment true)
  | .withdrawal, _ => some (pairLeafCompress24 ops pub.changeCommitment zeroDigest24 false)
  | _, _ => none

/-! ## Committed Single-Master V2 Ledger Events -/

/-- One committed single-master V2 Pool operation in chronological order. -/
inductive LedgerEvent24 where
  /-- Width-24 deposit (`amount < 2^30`). -/
  | deposit (laneId : Fin 8) (owner : Digest24) (amount : Fin (2 ^ 30)) (assetId : M24) (salt : Digest24)
  /-- Width-24 checkpoint recording the 8-lane forest snapshot. -/
  | checkpoint (laneLeaves : Fin 8 → List Digest24)
  /-- Width-24 `ASQ2` terminal spend (`PrivateTransfer` or `Withdrawal`, with or without fee). -/
  | terminal (laneId : Fin 8) (pub : PublicPayment24)

def LedgerEvent24.pairLeaf (ops : HashOps24) : LedgerEvent24 → Option Digest24
  | .deposit _ owner amount assetId salt =>
      some (pairLeafCompress24 ops (ops.noteCommitment owner (amount.val : M24) assetId salt) zeroDigest24 false)
  | .checkpoint _ => none
  | .terminal _ pub => terminalPairLeaf24 ops pub

def LedgerEvent24.nullifier? : LedgerEvent24 → Option Digest24
  | .terminal _ pub => some pub.nullifier
  | _ => none

def ledgerNullifiers24 (events : List LedgerEvent24) : List Digest24 :=
  events.filterMap LedgerEvent24.nullifier?

def totalDeposited24 (events : List LedgerEvent24) : Nat :=
  (events.map fun
    | .deposit _ _ amount _ _ => amount.val
    | _ => 0).sum

def totalWithdrawn24 (events : List LedgerEvent24) : Nat :=
  (events.map fun
    | .terminal _ pub => pubWithdrawnAmount24 pub
    | _ => 0).sum

def totalFees24 (events : List LedgerEvent24) : Nat :=
  (events.map fun
    | .terminal _ pub => pubFeeAmount24 pub
    | _ => 0).sum

/-- A note preimage `(owner, value, assetId, salt)` whose commitment is `ops.noteCommitment`. -/
structure NotePreimage24 where
  owner : Digest24
  value : Fin (2 ^ 30)
  assetId : M24
  salt : Digest24
  deriving DecidableEq

def NotePreimage24.commit (ops : HashOps24) (p : NotePreimage24) : Digest24 :=
  ops.noteCommitment p.owner (p.value.val : M24) p.assetId p.salt

def depositNotes24 (ops : HashOps24) (events : List LedgerEvent24) : Multiset (Digest24 × Nat) :=
  Multiset.ofList (events.flatMap fun
    | .deposit _ owner amount assetId salt =>
        [(ops.noteCommitment owner (amount.val : M24) assetId salt, amount.val)]
    | _ => [])

def spendOutputNotes24 (events : List LedgerEvent24) (extW : Nat → Option SpendWitness24) :
    Multiset (Digest24 × Nat) :=
  Multiset.ofList ((List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.terminal _ pub) =>
        match extW i with
        | some w =>
            match pub.kind, pub.recipientCommitment with
            | .privateTransfer, some r =>
                [(r, w.outputValue.val), (pub.changeCommitment, w.changeValue.val)]
            | .withdrawal, _ =>
                [(pub.changeCommitment, w.changeValue.val)]
            | _, _ => []
        | none => []
    | _ => [])

def createdNotes24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Multiset (Digest24 × Nat) :=
  depositNotes24 ops events + spendOutputNotes24 events extW

def spentNotesList24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : List (Digest24 × Nat) :=
  (List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.terminal _ pub) =>
        match extW i with
        | some w => [(inputCommitment24 ops pub w, w.inputValue.val)]
        | none => []
    | _ => []

def spentNotes24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Multiset (Digest24 × Nat) :=
  Multiset.ofList (spentNotesList24 ops events extW)

def unspentNotes24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Multiset (Digest24 × Nat) :=
  createdNotes24 ops events extW - spentNotes24 ops events extW

def notesValue24 (m : Multiset (Digest24 × Nat)) : Nat :=
  (m.map Prod.snd).sum

def unspentValue24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Nat :=
  notesValue24 (unspentNotes24 ops events extW)

/-! ## Upstream Ledger Hypotheses and Sequence-Local Poseidon2-24 Break Events -/

/-- Exact upstream hypotheses needed for deterministic V2 UTXO conservation:
1. `hSpendValid`: every committed terminal event has an extracted witness satisfying `SpendRelation24`.
2. `hNullifiersNodup`: committed nullifiers are pairwise distinct (from `DoubleSpend.no_double_spend_multi`).
3. `hAuthenticAnchors`: every terminal anchor equals the 8-lane forest global root of a strictly
   earlier checkpoint whose leaves come from strictly earlier deposits or spends. -/
structure LedgerHypotheses24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Prop where
  hSpendValid : ∀ (i : Nat) (hi : i < events.length) (laneId : Fin 8) (pub : PublicPayment24),
    events[i]'hi = .terminal laneId pub →
    ∃ w, extW i = some w ∧ SpendRelation24 ops pub w
  hNullifiersNodup : (ledgerNullifiers24 events).Nodup
  hAuthenticAnchors : ∀ (i : Nat) (hi : i < events.length) (laneId : Fin 8) (pub : PublicPayment24),
    events[i]'hi = .terminal laneId pub →
    ∃ (cIdx : Nat) (hc : cIdx < i) (laneLeaves : Fin 8 → List Digest24),
      events[cIdx]'(Nat.lt_trans hc hi) = .checkpoint laneLeaves ∧
      pub.anchorRoot = forestGlobalRoot ops.nodeCompress zeroDigest24 laneLeaves ∧
      ∀ (lane : Fin 8) (leaf : Digest24), leaf ∈ laneLeaves lane →
        ∃ (eIdx : Nat) (he : eIdx < cIdx),
          (events[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hi))).pairLeaf ops = some leaf

def eventLeafPairs24 (ops : HashOps24) (events : List LedgerEvent24) : List (Digest24 × Digest24) :=
  events.flatMap fun
    | .checkpoint laneLeaves => forestCompressPairs ops.nodeCompress zeroDigest24 laneLeaves
    | _ => []

/-- Witnessed pair-leaf preimage `(first, second, secondOccupied)` for level-0
`pairLeafCompress24` (tweak `0x41531006`, lane `22 = secondOccupied`). -/
structure PairLeafPreimage24 where
  first : Digest24
  second : Digest24
  secondOccupied : Bool
  deriving DecidableEq

/-- A digest is a note commitment under `ops` when it admits a note opening `(owner, value, asset, salt)`. -/
def IsNoteCommitment24 (ops : HashOps24) (cm : Digest24) : Prop :=
  ∃ owner value asset salt, ops.noteCommitment owner value asset salt = cm

/-- Witnessed-child pair-leaf collision predicate (`V2-PIN-5`, matching `V2Model.FG.PairLeafCR`). -/
def PairLeafCR24 (ops : HashOps24) (S : List PairLeafPreimage24) : Prop :=
  ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
    pairLeafCompress24 ops p₁.first p₁.second p₁.secondOccupied =
      pairLeafCompress24 ops p₂.first p₂.second p₂.secondOccupied →
    ¬ ((IsNoteCommitment24 ops p₁.first ∨ IsNoteCommitment24 ops p₁.second) ∧
       (IsNoteCommitment24 ops p₂.first ∨ IsNoteCommitment24 ops p₂.second))

/-- Witnessed-child pair-leaf zero-preimage predicate (`V2-PIN-5`, matching `V2Model.FG.PairLeafZeroPreimage`). -/
def PairLeafZeroPreimage24 (ops : HashOps24) (S : List (PairLeafPreimage24 × Bool)) : Prop :=
  ∀ p ∈ S,
    ¬ (pairLeafCompress24 ops p.1.first p.1.second p.1.secondOccupied = zeroDigest24 ∧
       IsNoteCommitment24 ops (if p.2 then p.1.second else p.1.first))

def seqPairLeafInputs24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : List PairLeafPreimage24 :=
  (events.flatMap fun
    | .deposit _ owner amount assetId salt =>
        [⟨ops.noteCommitment owner (amount.val : M24) assetId salt, zeroDigest24, false⟩]
    | .terminal _ pub =>
        match pub.kind, pub.recipientCommitment with
        | .privateTransfer, some r => [⟨r, pub.changeCommitment, true⟩]
        | .withdrawal, _ => [⟨pub.changeCommitment, zeroDigest24, false⟩]
        | _, _ => []
    | _ => []) ++
  ((List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.terminal _ _) =>
        match extW i with
        | some w => [⟨w.pair.firstCommitment, w.pair.secondCommitment, w.pair.secondOccupied⟩]
        | none => []
    | _ => [])

def seqSpentPairLeaves24 (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : List (PairLeafPreimage24 × Bool) :=
  (List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.terminal _ _) =>
        match extW i with
        | some w => [(⟨w.pair.firstCommitment, w.pair.secondCommitment, w.pair.secondOccupied⟩, (w.path 0).1)]
        | none => []
    | _ => []

def seqCompressInputs24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : List (Digest24 × Digest24) :=
  eventLeafPairs24 ops events ++
  (List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.terminal _ pub) =>
        match extW i with
        | some w =>
            let leaf := pairLeafCompress24 ops w.pair.firstCommitment w.pair.secondCommitment w.pair.secondOccupied
            pathCompressPairs ops.nodeCompress leaf 23 (fun j => w.path ⟨j.val + 1, by omega⟩)
        | none => []
    | _ => []

def seqNotePreimages24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : List NotePreimage24 :=
  (List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.deposit _ owner amount assetId salt) => [⟨owner, amount, assetId, salt⟩]
    | some (.terminal _ pub) =>
        match extW i with
        | some w =>
            let inp : NotePreimage24 := ⟨ops.ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩
            let chg : NotePreimage24 := ⟨w.changeOwner, w.changeValue, pub.assetId, w.changeSalt⟩
            match pub.kind with
            | .privateTransfer => [inp, ⟨w.recipientOwner, w.outputValue, pub.assetId, w.recipientSalt⟩, chg]
            | .withdrawal => [inp, chg]
        | none => []
    | _ => []

def seqSpendSks24 (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : List Digest24 :=
  (List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.terminal _ _) =>
        match extW i with
        | some w => [w.sk]
        | none => []
    | _ => []

/-- Sequence-local internal Merkle-node (`0x41531005`) collision event (levels `1..23`). -/
def SeqNodeCompressCollision24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Prop :=
  HasLocalCollision ops.nodeCompress (seqCompressInputs24 ops events extW)

def SeqNoteCommitmentCollision24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Prop :=
  ∃ p1 ∈ seqNotePreimages24 ops events extW, ∃ p2 ∈ seqNotePreimages24 ops events extW,
    p1 ≠ p2 ∧ p1.commit ops = p2.commit ops

def SeqOwnerKeyCollision24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Prop :=
  ∃ s1 ∈ seqSpendSks24 events extW, ∃ s2 ∈ seqSpendSks24 events extW,
    s1 ≠ s2 ∧ ops.ownerKey s1 = ops.ownerKey s2

/-- Sequence-local witnessed-child pair-leaf (`0x41531006`) collision event (`¬ PairLeafCR24`). -/
def SeqPairLeafCollision24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Prop :=
  ¬ PairLeafCR24 ops (seqPairLeafInputs24 ops events extW)

/-- Sequence-local witnessed-child pair-leaf (`0x41531006`) zero-preimage event
(`¬ PairLeafZeroPreimage24`), replacing `NoEmptyCommitment` under Option B3. -/
def SeqPairLeafZeroPreimage24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Prop :=
  ¬ PairLeafZeroPreimage24 ops (seqSpentPairLeaves24 events extW)

/-- Option B3 (`V2-PIN-5`) Poseidon2-24 break event: internal node CR (`0x41531005`),
note-commitment CR, owner-key CR, witnessed-child pair-leaf CR (`0x41531006`), or
witnessed-child pair-leaf zero-preimage (`0x41531006`). -/
def SeqPoseidon2Break24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Prop :=
  SeqNodeCompressCollision24 ops events extW ∨
  SeqNoteCommitmentCollision24 ops events extW ∨
  SeqOwnerKeyCollision24 ops events extW ∨
  SeqPairLeafCollision24 ops events extW ∨
  SeqPairLeafZeroPreimage24 ops events extW

/-- Option B3 transcript bundle for `BoundedCollision.found24` (internal nodes `0x41531005`,
notes, owners, and level-0 pair leaves `0x41531006`). -/
def ledgerQueries24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Queries24 NotePreimage24 :=
  { owners := seqSpendSks24 events extW
    notes := seqNotePreimages24 ops events extW
    nodes := seqCompressInputs24 ops events extW
    pairLeaves := (seqPairLeafInputs24 ops events extW).map
      fun p => (p.first, p.second, p.secondOccupied) }

/-- Option B3 search event combining `BoundedCollision.found24` domains with witnessed-child
`pairLeafCompress24` CR and zero-preimage over `seqSpentPairLeaves24`. -/
def found24B3 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Prop :=
  (search ops.ownerKey (seqSpendSks24 events extW)).isSome ∨
  (search (NotePreimage24.commit ops) (seqNotePreimages24 ops events extW)).isSome ∨
  (search (fun p => ops.nodeCompress p.1 p.2) (seqCompressInputs24 ops events extW)).isSome ∨
  (search (fun p => pairLeafCompress24 ops p.first p.second p.secondOccupied)
    (seqPairLeafInputs24 ops events extW)).isSome ∨
  (searchZero (fun p => pairLeafCompress24 ops p.1.first p.1.second p.1.secondOccupied)
    (seqSpentPairLeaves24 events extW)).isSome

private theorem mem_seqPairLeafInputs24_of_mem_seqSpentPairLeaves24 (ops : HashOps24)
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    {p : PairLeafPreimage24 × Bool} (hp : p ∈ seqSpentPairLeaves24 events extW) :
    p.1 ∈ seqPairLeafInputs24 ops events extW := by
  unfold seqSpentPairLeaves24 at hp
  obtain ⟨i, hiRange, hiMem⟩ := List.mem_flatMap.mp hp
  unfold seqPairLeafInputs24
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, hiRange, ?_⟩
  cases hEv : (events[i]? : Option LedgerEvent24) with
  | none => rw [hEv] at hiMem; cases hiMem
  | some e =>
    cases e with
    | deposit _ _ _ _ _ => rw [hEv] at hiMem; cases hiMem
    | checkpoint _ => rw [hEv] at hiMem; cases hiMem
    | terminal _ _ =>
      rw [hEv] at hiMem
      cases hW : extW i with
      | none => rw [hW] at hiMem; cases hiMem
      | some w =>
        rw [hW] at hiMem
        have hpEq : p = (⟨w.pair.firstCommitment, w.pair.secondCommitment, w.pair.secondOccupied⟩,
            (w.path 0).1) := List.mem_singleton.mp hiMem
        rw [hpEq]
        exact List.mem_cons_self

theorem seqPoseidon2Break24_imp_found24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24)
    (h : SeqPoseidon2Break24 ops events extW) :
    found24 ops.ownerKey (NotePreimage24.commit ops)
      (fun p => ops.nodeCompress p.1 p.2)
      (fun p => pairLeafCompress24 ops p.1 p.2.1 p.2.2)
      (ledgerQueries24 ops events extW) := by
  rcases h with ⟨p1, hp1, p2, hp2, hne, heq⟩ | ⟨p1, hp1, p2, hp2, hne, heq⟩ |
    ⟨s1, hs1, s2, hs2, hne, heq⟩ | hPL | hPZ
  · right; right; left
    have hNePair : p1 ≠ p2 := by
      intro hEq
      cases hEq
      exact hne.elim (fun h => h rfl) (fun h => h rfl)
    exact BoundedCollision.complete hp1 hp2 hNePair heq
  · right; left
    exact BoundedCollision.complete hp1 hp2 hne heq
  · left
    exact BoundedCollision.complete hs1 hs2 hne heq
  · right; right; right; left
    unfold SeqPairLeafCollision24 PairLeafCR24 at hPL
    push Not at hPL
    obtain ⟨p1, hp1, p2, hp2, hne, heq, _⟩ := hPL
    have hm1 : (p1.first, p1.second, p1.secondOccupied) ∈ (ledgerQueries24 ops events extW).pairLeaves :=
      List.mem_map.mpr ⟨p1, hp1, rfl⟩
    have hm2 : (p2.first, p2.second, p2.secondOccupied) ∈ (ledgerQueries24 ops events extW).pairLeaves :=
      List.mem_map.mpr ⟨p2, hp2, rfl⟩
    have hne' : (p1.first, p1.second, p1.secondOccupied) ≠ (p2.first, p2.second, p2.secondOccupied) := by
      intro hEq
      apply hne
      cases p1; cases p2
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      rfl
    exact BoundedCollision.complete hm1 hm2 hne' heq
  · right; right; right; right
    unfold SeqPairLeafZeroPreimage24 PairLeafZeroPreimage24 at hPZ
    push Not at hPZ
    obtain ⟨p, hp, hz, _⟩ := hPZ
    have hpIn := mem_seqPairLeafInputs24_of_mem_seqSpentPairLeaves24 ops hp
    have hm : (p.1.first, p.1.second, p.1.secondOccupied) ∈ (ledgerQueries24 ops events extW).pairLeaves :=
      List.mem_map.mpr ⟨p.1, hpIn, rfl⟩
    exact BoundedCollision.searchZero_complete hm hz

theorem seqPoseidon2Break24_imp_found24B3 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24)
    (h : SeqPoseidon2Break24 ops events extW) :
    found24B3 ops events extW := by
  rcases h with ⟨p1, hp1, p2, hp2, hne, heq⟩ | ⟨p1, hp1, p2, hp2, hne, heq⟩ |
    ⟨s1, hs1, s2, hs2, hne, heq⟩ | hPL | hPZ
  · right; right; left
    have hNePair : p1 ≠ p2 := by
      intro hEq
      cases hEq
      exact hne.elim (fun h => h rfl) (fun h => h rfl)
    exact BoundedCollision.complete hp1 hp2 hNePair heq
  · right; left
    exact BoundedCollision.complete hp1 hp2 hne heq
  · left
    exact BoundedCollision.complete hs1 hs2 hne heq
  · right; right; right; left
    unfold SeqPairLeafCollision24 PairLeafCR24 at hPL
    push Not at hPL
    obtain ⟨p1, hp1, p2, hp2, hne, heq, _⟩ := hPL
    exact BoundedCollision.complete hp1 hp2 hne heq
  · right; right; right; right
    unfold SeqPairLeafZeroPreimage24 PairLeafZeroPreimage24 at hPZ
    push Not at hPZ
    obtain ⟨p, hp, hz, _⟩ := hPZ
    exact BoundedCollision.searchZero_complete hp hz

/-! ## Core Combinatorial Conservation Proof -/

private theorem mem_eventLeafPairs24_of_checkpoint (ops : HashOps24) {events : List LedgerEvent24}
    {cIdx : Nat} {hc : cIdx < events.length} {laneLeaves : Fin 8 → List Digest24}
    (hEq : events[cIdx]'hc = .checkpoint laneLeaves) :
    ∀ p ∈ forestCompressPairs ops.nodeCompress zeroDigest24 laneLeaves,
      p ∈ eventLeafPairs24 ops events := by
  intro p hp
  unfold eventLeafPairs24
  refine List.mem_flatMap.mpr ⟨events[cIdx]'hc, List.getElem_mem hc, ?_⟩
  rw [hEq]
  exact hp

private theorem mem_seqPairLeafInputs24_of_terminal (ops : HashOps24)
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    {i : Nat} {hi : i < events.length} {laneId : Fin 8} {pub : PublicPayment24}
    {w : SpendWitness24} (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    ⟨w.pair.firstCommitment, w.pair.secondCommitment, w.pair.secondOccupied⟩ ∈
      seqPairLeafInputs24 ops events extW := by
  unfold seqPairLeafInputs24
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  exact List.mem_cons_self

private theorem mem_seqSpentPairLeaves24_of_terminal
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    {i : Nat} {hi : i < events.length} {laneId : Fin 8} {pub : PublicPayment24}
    {w : SpendWitness24} (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    (⟨w.pair.firstCommitment, w.pair.secondCommitment, w.pair.secondOccupied⟩, (w.path 0).1) ∈
      seqSpentPairLeaves24 events extW := by
  unfold seqSpentPairLeaves24
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  exact List.mem_cons_self

private theorem mem_seqCompressInputs24_of_terminal_path (ops : HashOps24)
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    {i : Nat} {hi : i < events.length} {laneId : Fin 8} {pub : PublicPayment24}
    {w : SpendWitness24} (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    let leaf := pairLeafCompress24 ops w.pair.firstCommitment w.pair.secondCommitment w.pair.secondOccupied
    ∀ p ∈ pathCompressPairs ops.nodeCompress leaf 23 (fun j => w.path ⟨j.val + 1, by omega⟩),
      p ∈ seqCompressInputs24 ops events extW := by
  intro leaf p hp
  unfold seqCompressInputs24
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  exact hp

private theorem pathCompressPairs23_prefix_le {D : Type} {compress : D → D → D}
    (leaf : D) (path : Fin 23 → Bool × D) :
    ∀ k (hk : k ≤ 23),
      ∀ p ∈ pathCompressPairs compress leaf k (fun i => path ⟨i.val, by omega⟩),
        p ∈ pathCompressPairs compress leaf 23 path := by
  have hStep : ∀ k (hk : k < 23) (p : D × D),
      p ∈ pathCompressPairs compress leaf k (fun i => path ⟨i.val, by omega⟩) →
      p ∈ pathCompressPairs compress leaf (k + 1) (fun i => path ⟨i.val, by omega⟩) := by
    intro k _ p hp
    exact List.mem_cons_of_mem _ hp
  intro k hk
  induction k with
  | zero => intro _ hp; cases hp
  | succ k ih =>
    intro p hp
    have hLift : ∀ m (hm : m ≤ 23) (hkm : k + 1 ≤ m),
        p ∈ pathCompressPairs compress leaf m (fun i => path ⟨i.val, by omega⟩) := by
      intro m hm hkm
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases hEq : k + 1 = m + 1
        · cases hEq; exact hp
        · exact hStep m (by omega) p (ihm (by omega) (by omega))
    simpa using hLift 23 (Nat.le_refl 23) hk

/-- Peel levels `23..1` (internal nodes using `ops.nodeCompress`) from a pair leaf up to the
8-lane forest root, yielding either a historical leaf match `(lane, idx)` or a local
`ops.nodeCompress` collision in `S`. -/
theorem pairLeaf_in_forest_or_local_collision {D : Type} {compress : D → D → D}
    {emptyLeaf : D} {S : List (D × D)}
    (laneLeaves : Fin 8 → List D) (pairLeaf : D) (path : Fin 23 → Bool × D)
    (hForestSub : ∀ p ∈ forestCompressPairs compress emptyLeaf laneLeaves, p ∈ S)
    (hPathSub : ∀ p ∈ pathCompressPairs compress pairLeaf 23 path, p ∈ S)
    (hRoot : merklePathFold compress pairLeaf 23 path = forestGlobalRoot compress emptyLeaf laneLeaves) :
    (∃ (lane : Fin 8) (idx : Nat), idx < 2 ^ 20 ∧
      pairLeaf = (laneLeaves lane).getD idx emptyLeaf) ∨
    HasLocalCollision compress S := by
  let r : Fin 8 → D := fun l => subtreeAt compress emptyLeaf 20 0 (laneLeaves l)
  let n0 := compress (r 0) (r 1)
  let n1 := compress (r 2) (r 3)
  let n2 := compress (r 4) (r 5)
  let n3 := compress (r 6) (r 7)
  let m0 := compress n0 n1
  let m1 := compress n2 n3
  let p22 : Fin 22 → Bool × D := fun i => path ⟨i.val, by omega⟩
  let p21 : Fin 21 → Bool × D := fun i => path ⟨i.val, by omega⟩
  let p20 : Fin 20 → Bool × D := fun i => path ⟨i.val, by omega⟩
  let laneRoot := merklePathFold compress pairLeaf 20 p20
  have hStep22 : (if (path ⟨22, by decide⟩).1 then ((path ⟨22, by decide⟩).2, merklePathFold compress pairLeaf 22 p22)
      else (merklePathFold compress pairLeaf 22 p22, (path ⟨22, by decide⟩).2)) ∈ S :=
    hPathSub _ List.mem_cons_self
  have hStep21 : (if (path ⟨21, by decide⟩).1 then ((path ⟨21, by decide⟩).2, merklePathFold compress pairLeaf 21 p21)
      else (merklePathFold compress pairLeaf 21 p21, (path ⟨21, by decide⟩).2)) ∈ S :=
    hPathSub _ (pathCompressPairs23_prefix_le pairLeaf path 22 (by decide) _ List.mem_cons_self)
  have hStep20 : (if (path ⟨20, by decide⟩).1 then ((path ⟨20, by decide⟩).2, laneRoot)
      else (laneRoot, (path ⟨20, by decide⟩).2)) ∈ S :=
    hPathSub _ (pathCompressPairs23_prefix_le pairLeaf path 21 (by decide) _ List.mem_cons_self)
  have hS0 : (m0, m1) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [m0, m1, n0, n1, n2, n3, r])
  have hS1 : (n0, n1) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [n0, n1, r])
  have hS2 : (n2, n3) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [n2, n3, r])
  have hS3 : (r 0, r 1) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [r])
  have hS4 : (r 2, r 3) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [r])
  have hS5 : (r 4, r 5) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [r])
  have hS6 : (r 6, r 7) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [r])
  have hSuper : (∃ lane : Fin 8, laneRoot = r lane) ∨ HasLocalCollision compress S := by
    have hRoot23 : merkleStep compress (merklePathFold compress pairLeaf 22 p22)
        (path ⟨22, by decide⟩).1 (path ⟨22, by decide⟩).2 = compress m0 m1 := hRoot
    rcases merkleStep_peel_local _ _ _ _ _ hStep22 hS0 hRoot23 with
      (⟨_, hL2⟩ | ⟨_, hR2⟩) | hC
    · rcases merkleStep_peel_local _ _ _ _ _ hStep21 hS1 hL2 with
        (⟨_, hL1⟩ | ⟨_, hR1⟩) | hC
      · rcases merkleStep_peel_local _ _ _ _ _ hStep20 hS3 hL1 with
          (⟨_, h0⟩ | ⟨_, h1⟩) | hC
        · exact Or.inl ⟨0, h0⟩
        · exact Or.inl ⟨1, h1⟩
        · exact Or.inr hC
      · rcases merkleStep_peel_local _ _ _ _ _ hStep20 hS4 hR1 with
          (⟨_, h2⟩ | ⟨_, h3⟩) | hC
        · exact Or.inl ⟨2, h2⟩
        · exact Or.inl ⟨3, h3⟩
        · exact Or.inr hC
      · exact Or.inr hC
    · rcases merkleStep_peel_local _ _ _ _ _ hStep21 hS2 hR2 with
        (⟨_, hL1⟩ | ⟨_, hR1⟩) | hC
      · rcases merkleStep_peel_local _ _ _ _ _ hStep20 hS5 hL1 with
          (⟨_, h4⟩ | ⟨_, h5⟩) | hC
        · exact Or.inl ⟨4, h4⟩
        · exact Or.inl ⟨5, h5⟩
        · exact Or.inr hC
      · rcases merkleStep_peel_local _ _ _ _ _ hStep20 hS6 hR1 with
          (⟨_, h6⟩ | ⟨_, h7⟩) | hC
        · exact Or.inl ⟨6, h6⟩
        · exact Or.inl ⟨7, h7⟩
        · exact Or.inr hC
      · exact Or.inr hC
    · exact Or.inr hC
  rcases hSuper with ⟨lane, hLane⟩ | hColl
  · have hTreeSub : ∀ p ∈ subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves lane), p ∈ S := by
      intro p hp
      apply hForestSub
      unfold forestCompressPairs
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨lane, List.mem_finRange lane, hp⟩
    have hPathSub20 : ∀ p ∈ pathCompressPairs compress pairLeaf 20 p20, p ∈ S :=
      fun p hp => hPathSub p (pathCompressPairs23_prefix_le pairLeaf path 20 (by decide) p hp)
    rcases merklePath_in_subtree_or_local_collision 20 0 (laneLeaves lane) pairLeaf p20
        hTreeSub hPathSub20 hLane with ⟨idx, _, hlt, hPairEq⟩ | hColl
    · exact Or.inl ⟨lane, idx, by simpa using hlt, hPairEq⟩
    · exact Or.inr hColl
  · exact Or.inr hColl

private theorem mem_seqNotePreimages24_deposit (ops : HashOps24)
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    {i : Nat} {hi : i < events.length} {laneId : Fin 8}
    {owner : Digest24} {amt : Fin (2 ^ 30)} {asset : M24} {salt : Digest24}
    (hEv : events[i]'hi = .deposit laneId owner amt asset salt) :
    ⟨owner, amt, asset, salt⟩ ∈ seqNotePreimages24 ops events extW := by
  unfold seqNotePreimages24
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv]
  exact List.mem_cons_self

private theorem mem_seqNotePreimages24_input (ops : HashOps24)
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    {i : Nat} {hi : i < events.length} {laneId : Fin 8} {pub : PublicPayment24}
    {w : SpendWitness24} (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    ⟨ops.ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩ ∈ seqNotePreimages24 ops events extW := by
  unfold seqNotePreimages24
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  cases hK : pub.kind <;> simp [hK]

private theorem mem_seqNotePreimages24_recipient (ops : HashOps24)
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    {i : Nat} {hi : i < events.length} {laneId : Fin 8} {pub : PublicPayment24}
    {w : SpendWitness24} (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w)
    (hK : pub.kind = .privateTransfer) :
    ⟨w.recipientOwner, w.outputValue, pub.assetId, w.recipientSalt⟩ ∈ seqNotePreimages24 ops events extW := by
  unfold seqNotePreimages24
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  simp [hK]

private theorem mem_seqNotePreimages24_change (ops : HashOps24)
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    {i : Nat} {hi : i < events.length} {laneId : Fin 8} {pub : PublicPayment24}
    {w : SpendWitness24} (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    ⟨w.changeOwner, w.changeValue, pub.assetId, w.changeSalt⟩ ∈ seqNotePreimages24 ops events extW := by
  unfold seqNotePreimages24
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  cases hK : pub.kind <;> simp [hK]

private theorem mem_seqSpendSks24_terminal
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    {i : Nat} {hi : i < events.length} {laneId : Fin 8} {pub : PublicPayment24}
    {w : SpendWitness24} (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    w.sk ∈ seqSpendSks24 events extW := by
  unfold seqSpendSks24
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  exact List.mem_cons_self

/-- **Key Step 1**: Under `LedgerHypotheses24` and `¬ SeqPoseidon2Break24`, every spent note
`(inputCommitment24 ops pub w, w.inputValue.val)` belongs to `createdNotes24 ops events extW`.
Option B3 replaces the limb-9 sentinel exclusion with witnessed-child `PairLeafCR24` and
`PairLeafZeroPreimage24`. -/
theorem spent_note_mem_createdNotes_24 (ops : HashOps24)
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    (hHyp : LedgerHypotheses24 ops events extW)
    (hNoBreak : ¬ SeqPoseidon2Break24 ops events extW)
    {i : Nat} (hi : i < events.length) {laneId : Fin 8} {pub : PublicPayment24}
    {w : SpendWitness24} (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    (inputCommitment24 ops pub w, w.inputValue.val) ∈ createdNotes24 ops events extW := by
  have hNoComp : ¬ SeqNodeCompressCollision24 ops events extW := fun h => hNoBreak (Or.inl h)
  have hNoNote : ¬ SeqNoteCommitmentCollision24 ops events extW := fun h => hNoBreak (Or.inr (Or.inl h))
  have hPairCR : PairLeafCR24 ops (seqPairLeafInputs24 ops events extW) :=
    Classical.not_not.mp fun h => hNoBreak (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hPairZP : PairLeafZeroPreimage24 ops (seqSpentPairLeaves24 events extW) :=
    Classical.not_not.mp fun h => hNoBreak (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨w', hW', hR'⟩ := hHyp.hSpendValid i hi laneId pub hEv
  have hwEq : w = w' := Option.some.inj (hW.symm.trans hW')
  subst hwEq
  obtain ⟨cIdx, hc, laneLeaves, hCk, hAnchor, hLeaves⟩ := hHyp.hAuthenticAnchors i hi laneId pub hEv
  have hForestSub : ∀ p ∈ forestCompressPairs ops.nodeCompress zeroDigest24 laneLeaves,
      p ∈ seqCompressInputs24 ops events extW :=
    fun p hp => List.mem_append_left _ (mem_eventLeafPairs24_of_checkpoint ops hCk p hp)
  have hPathSub := mem_seqCompressInputs24_of_terminal_path ops hEv hW
  have hPairMem := mem_seqPairLeafInputs24_of_terminal ops hEv hW
  have hSpentPairMem := mem_seqSpentPairLeaves24_of_terminal hEv hW
  have hInpPreMem := mem_seqNotePreimages24_input ops hEv hW
  let pairPre : PairLeafPreimage24 := ⟨w.pair.firstCommitment, w.pair.secondCommitment, w.pair.secondOccupied⟩
  let leafHash : Digest24 := pairLeafCompress24 ops pairPre.first pairPre.second pairPre.secondOccupied
  have hInpIsCm : IsNoteCommitment24 ops (inputCommitment24 ops pub w) :=
    ⟨ops.ownerKey w.sk, (w.inputValue.val : M24), pub.assetId, w.salt, rfl⟩
  have hSelIsCm : IsNoteCommitment24 ops (if (w.path 0).1 then pairPre.second else pairPre.first) := by
    have hSel := hR'.pairSelectedEq
    cases hBit : (w.path 0).1 <;> simp only [PairLeaf24.selectedCommitment, hBit, Bool.false_eq_true, ↓reduceIte] at hSel ⊢
    · change IsNoteCommitment24 ops w.pair.firstCommitment; exact hSel ▸ hInpIsCm
    · change IsNoteCommitment24 ops w.pair.secondCommitment; exact hSel ▸ hInpIsCm
  have hPairHasCm : IsNoteCommitment24 ops pairPre.first ∨ IsNoteCommitment24 ops pairPre.second := by
    cases hBit : (w.path 0).1 with
    | false => exact Or.inl (by simpa [hBit] using hSelIsCm)
    | true => exact Or.inr (by simpa [hBit] using hSelIsCm)
  have hRoot : merklePathFold ops.nodeCompress leafHash 23 (fun j => w.path ⟨j.val + 1, by omega⟩) =
      forestGlobalRoot ops.nodeCompress zeroDigest24 laneLeaves := by
    have hFold := hR'.anchorEq.trans hAnchor
    rw [pairLeafFold24_succ_eq_merklePathFold, pair_step_eq ops hR'] at hFold
    exact hFold
  rcases pairLeaf_in_forest_or_local_collision laneLeaves leafHash (fun j => w.path ⟨j.val + 1, by omega⟩)
      hForestSub hPathSub hRoot with ⟨lane, idx, _, hStepEq⟩ | hColl
  · by_cases hIdx : idx < (laneLeaves lane).length
    · have hLeafEq : (laneLeaves lane).getD idx zeroDigest24 = (laneLeaves lane)[idx]'hIdx := by
        simp [List.getD, List.getElem?_eq_getElem hIdx]
      rw [hLeafEq] at hStepEq
      obtain ⟨eIdx, he, hEvLeaf⟩ := hLeaves lane ((laneLeaves lane)[idx]'hIdx) (List.getElem_mem hIdx)
      have heLen : eIdx < events.length := Nat.lt_trans he (Nat.lt_trans hc hi)
      cases hE : events[eIdx]'heLen with
      | checkpoint _ =>
        rw [hE] at hEvLeaf; simp [LedgerEvent24.pairLeaf] at hEvLeaf
      | deposit dLane dOwner dAmt dAsset dSalt =>
        rw [hE] at hEvLeaf
        simp only [LedgerEvent24.pairLeaf, Option.some.injEq] at hEvLeaf
        rw [← hEvLeaf] at hStepEq
        let depPre : PairLeafPreimage24 :=
          ⟨ops.noteCommitment dOwner (dAmt.val : M24) dAsset dSalt, zeroDigest24, false⟩
        have hDepPairMem : depPre ∈ seqPairLeafInputs24 ops events extW := by
          unfold seqPairLeafInputs24
          apply List.mem_append_left
          refine List.mem_flatMap.mpr ⟨events[eIdx]'heLen, List.getElem_mem heLen, ?_⟩
          rw [hE]; exact List.mem_cons_self
        have hDepHasCm : IsNoteCommitment24 ops depPre.first ∨ IsNoteCommitment24 ops depPre.second :=
          Or.inl ⟨dOwner, (dAmt.val : M24), dAsset, dSalt, rfl⟩
        have hPairEq : pairPre = depPre := by
          by_contra hNe
          exact hPairCR pairPre hPairMem depPre hDepPairMem hNe hStepEq ⟨hPairHasCm, hDepHasCm⟩
        have hOccF : w.pair.secondOccupied = false := congrArg PairLeafPreimage24.secondOccupied hPairEq
        have hFirstEq : w.pair.firstCommitment = ops.noteCommitment dOwner (dAmt.val : M24) dAsset dSalt :=
          congrArg PairLeafPreimage24.first hPairEq
        cases hBit : (w.path 0).1 with
        | true =>
          have hT : w.pair.secondOccupied = true := hR'.slotSpendable hBit
          rw [hOccF] at hT; cases hT
        | false =>
          have hCommEq : inputCommitment24 ops pub w =
              ops.noteCommitment dOwner (dAmt.val : M24) dAsset dSalt := by
            have hc0 := hR'.pairSelectedEq
            rw [hBit] at hc0
            simpa [PairLeaf24.selectedCommitment, hFirstEq] using hc0.symm
          have hDepPreMem := mem_seqNotePreimages24_deposit ops (extW := extW) hE
          have hValEq : w.inputValue.val = dAmt.val := by
            by_contra hNe
            apply hNoNote
            refine ⟨⟨ops.ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩, hInpPreMem,
                    ⟨dOwner, dAmt, dAsset, dSalt⟩, hDepPreMem, ?_, hCommEq⟩
            intro hEq
            exact hNe (by cases hEq; rfl)
          rw [hCommEq, hValEq]
          apply Multiset.mem_add.mpr
          left
          unfold depositNotes24
          rw [Multiset.mem_coe]
          refine List.mem_flatMap.mpr ⟨events[eIdx]'heLen, List.getElem_mem heLen, ?_⟩
          rw [hE]; exact List.mem_cons_self
      | terminal tLane tPub =>
        rw [hE] at hEvLeaf
        simp only [LedgerEvent24.pairLeaf, terminalPairLeaf24] at hEvLeaf
        obtain ⟨tw, htW, htR⟩ := hHyp.hSpendValid eIdx heLen tLane tPub hE
        cases htKind : tPub.kind with
        | privateTransfer =>
          have hShape := tPub.kindShape
          rw [htKind] at hShape
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hShape.1
          rw [htKind, hr] at hEvLeaf
          simp only [Option.some.injEq] at hEvLeaf
          rw [← hEvLeaf] at hStepEq
          let termPre : PairLeafPreimage24 := ⟨r, tPub.changeCommitment, true⟩
          have hTermPairMem : termPre ∈ seqPairLeafInputs24 ops events extW := by
            unfold seqPairLeafInputs24
            apply List.mem_append_left
            refine List.mem_flatMap.mpr ⟨events[eIdx]'heLen, List.getElem_mem heLen, ?_⟩
            rw [hE]; simp [htKind, hr, termPre]
          have hChgEq : tPub.changeCommitment = changeCommitment24 ops tPub tw := htR.changeEq
          have hTermHasCm : IsNoteCommitment24 ops termPre.first ∨ IsNoteCommitment24 ops termPre.second :=
            Or.inr ⟨tw.changeOwner, (tw.changeValue.val : M24), tPub.assetId, tw.changeSalt, hChgEq.symm⟩
          have hPairEq : pairPre = termPre := by
            by_contra hNe
            exact hPairCR pairPre hPairMem termPre hTermPairMem hNe hStepEq ⟨hPairHasCm, hTermHasCm⟩
          have hFirstEq : w.pair.firstCommitment = r := congrArg PairLeafPreimage24.first hPairEq
          have hSecondEq : w.pair.secondCommitment = tPub.changeCommitment :=
            congrArg PairLeafPreimage24.second hPairEq
          cases hBit : (w.path 0).1 with
          | false =>
            have hCommEq : inputCommitment24 ops pub w = r := by
              have hc0 := hR'.pairSelectedEq
              rw [hBit] at hc0
              simpa [PairLeaf24.selectedCommitment, hFirstEq] using hc0.symm
            have hRecEq : r = recipientCommitment24 ops tPub tw := by
              have hv := htR.variantEq
              rw [htKind, hr] at hv
              exact Option.some.inj hv
            have hRecPreMem := mem_seqNotePreimages24_recipient ops hE htW htKind
            have hValEq : w.inputValue.val = tw.outputValue.val := by
              by_contra hNe
              apply hNoNote
              refine ⟨⟨ops.ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩, hInpPreMem,
                      ⟨tw.recipientOwner, tw.outputValue, tPub.assetId, tw.recipientSalt⟩, hRecPreMem,
                      ?_, hCommEq.trans hRecEq⟩
              intro hEq
              exact hNe (congrArg (fun p => p.value.val) hEq)
            rw [hCommEq, hValEq]
            apply Multiset.mem_add.mpr
            right
            unfold spendOutputNotes24
            rw [Multiset.mem_coe]
            refine List.mem_flatMap.mpr ⟨eIdx, List.mem_range.mpr heLen, ?_⟩
            rw [List.getElem?_eq_getElem heLen, hE, htW]
            simp [htKind, hr]
          | true =>
            have hCommEq : inputCommitment24 ops pub w = tPub.changeCommitment := by
              have hc0 := hR'.pairSelectedEq
              rw [hBit] at hc0
              simpa [PairLeaf24.selectedCommitment, hSecondEq] using hc0.symm
            have hChgPreMem := mem_seqNotePreimages24_change ops hE htW
            have hValEq : w.inputValue.val = tw.changeValue.val := by
              by_contra hNe
              apply hNoNote
              refine ⟨⟨ops.ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩, hInpPreMem,
                      ⟨tw.changeOwner, tw.changeValue, tPub.assetId, tw.changeSalt⟩, hChgPreMem,
                      ?_, hCommEq.trans hChgEq⟩
              intro hEq
              exact hNe (congrArg (fun p => p.value.val) hEq)
            rw [hCommEq, hValEq]
            apply Multiset.mem_add.mpr
            right
            unfold spendOutputNotes24
            rw [Multiset.mem_coe]
            refine List.mem_flatMap.mpr ⟨eIdx, List.mem_range.mpr heLen, ?_⟩
            rw [List.getElem?_eq_getElem heLen, hE, htW]
            simp [htKind, hr]
        | withdrawal =>
          rw [htKind] at hEvLeaf
          simp only [Option.some.injEq] at hEvLeaf
          rw [← hEvLeaf] at hStepEq
          let termPre : PairLeafPreimage24 := ⟨tPub.changeCommitment, zeroDigest24, false⟩
          have hTermPairMem : termPre ∈ seqPairLeafInputs24 ops events extW := by
            unfold seqPairLeafInputs24
            apply List.mem_append_left
            refine List.mem_flatMap.mpr ⟨events[eIdx]'heLen, List.getElem_mem heLen, ?_⟩
            rw [hE]; simp [htKind, termPre]
          have hChgEq : tPub.changeCommitment = changeCommitment24 ops tPub tw := htR.changeEq
          have hTermHasCm : IsNoteCommitment24 ops termPre.first ∨ IsNoteCommitment24 ops termPre.second :=
            Or.inl ⟨tw.changeOwner, (tw.changeValue.val : M24), tPub.assetId, tw.changeSalt, hChgEq.symm⟩
          have hPairEq : pairPre = termPre := by
            by_contra hNe
            exact hPairCR pairPre hPairMem termPre hTermPairMem hNe hStepEq ⟨hPairHasCm, hTermHasCm⟩
          have hOccF : w.pair.secondOccupied = false := congrArg PairLeafPreimage24.secondOccupied hPairEq
          have hFirstEq : w.pair.firstCommitment = tPub.changeCommitment :=
            congrArg PairLeafPreimage24.first hPairEq
          cases hBit : (w.path 0).1 with
          | true =>
            have hT : w.pair.secondOccupied = true := hR'.slotSpendable hBit
            rw [hOccF] at hT; cases hT
          | false =>
            have hCommEq : inputCommitment24 ops pub w = tPub.changeCommitment := by
              have hc0 := hR'.pairSelectedEq
              rw [hBit] at hc0
              simpa [PairLeaf24.selectedCommitment, hFirstEq] using hc0.symm
            have hChgPreMem := mem_seqNotePreimages24_change ops hE htW
            have hValEq : w.inputValue.val = tw.changeValue.val := by
              by_contra hNe
              apply hNoNote
              refine ⟨⟨ops.ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩, hInpPreMem,
                      ⟨tw.changeOwner, tw.changeValue, tPub.assetId, tw.changeSalt⟩, hChgPreMem,
                      ?_, hCommEq.trans hChgEq⟩
              intro hEq
              exact hNe (congrArg (fun p => p.value.val) hEq)
            rw [hCommEq, hValEq]
            apply Multiset.mem_add.mpr
            right
            unfold spendOutputNotes24
            rw [Multiset.mem_coe]
            refine List.mem_flatMap.mpr ⟨eIdx, List.mem_range.mpr heLen, ?_⟩
            rw [List.getElem?_eq_getElem heLen, hE, htW]
            simp [htKind]
    · -- Unallocated empty slot under Option B3: witnessed-child `pairLeafCompress24`
      -- zero-preimage (`PairLeafZeroPreimage24`).
      have hGe : (laneLeaves lane).length ≤ idx := Nat.le_of_not_lt hIdx
      have hLeafEq : (laneLeaves lane).getD idx zeroDigest24 = zeroDigest24 := by
        simp [List.getD, List.getElem?_eq_none hGe]
      rw [hLeafEq] at hStepEq
      exact (hPairZP (pairPre, (w.path 0).1) hSpentPairMem ⟨hStepEq, hSelIsCm⟩).elim
  · exact (hNoComp hColl).elim

/-! ## Key Step 2: Spent Notes Are Pairwise Distinct (`Nodup`) -/

private theorem ledgerNullifiers24_eq_range_flatMap (events : List LedgerEvent24) :
    ledgerNullifiers24 events =
      (List.range events.length).flatMap (fun i =>
        match (events[i]? : Option LedgerEvent24) with
        | some (.terminal _ pub) => [pub.nullifier]
        | _ => []) := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    simp only [ledgerNullifiers24, List.filterMap_cons, List.length_cons,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    cases e <;> simp [LedgerEvent24.nullifier?, ← ih, ledgerNullifiers24]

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

private theorem nullifiers24_distinct_indices {events : List LedgerEvent24}
    (hNd : (ledgerNullifiers24 events).Nodup)
    {i j : Nat} (hi : i < events.length) (hj : j < events.length)
    {l1 l2 : Fin 8} {pub1 pub2 : PublicPayment24}
    (h1 : events[i]'hi = .terminal l1 pub1) (h2 : events[j]'hj = .terminal l2 pub2)
    (hNe : i ≠ j) : pub1.nullifier ≠ pub2.nullifier := by
  rw [ledgerNullifiers24_eq_range_flatMap] at hNd
  have haux : ∀ (l : List Nat), l.Nodup →
      (l.flatMap fun k => match (events[k]? : Option LedgerEvent24) with
        | some (.terminal _ pub) => [pub.nullifier] | _ => []).Nodup →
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
      have hNdTail : (ks.flatMap fun m => match (events[m]? : Option LedgerEvent24) with
          | some (.terminal _ pub) => [pub.nullifier] | _ => []).Nodup := by
        cases hEk : events[k]? with
        | none => rw [hEk] at hNdMap; simpa using hNdMap
        | some e =>
          rw [hEk] at hNdMap
          cases e <;> simp at hNdMap
          · exact hNdMap
          · exact hNdMap
          · exact hNdMap.2
      intro a ha b hb hab haLen hbLen la lb pa pb hEa hEb
      rcases List.mem_cons.mp ha with rfl | haKs <;> rcases List.mem_cons.mp hb with rfl | hbKs
      · exact (hab rfl).elim
      · rw [List.getElem?_eq_getElem haLen, hEa] at hNdMap
        simp only [List.singleton_append, List.nodup_cons] at hNdMap
        intro hEq
        apply hNdMap.1
        refine List.mem_flatMap.mpr ⟨b, hbKs, ?_⟩
        rw [List.getElem?_eq_getElem hbLen, hEb, hEq]
        exact List.mem_cons_self
      · rw [List.getElem?_eq_getElem hbLen, hEb] at hNdMap
        simp only [List.singleton_append, List.nodup_cons] at hNdMap
        intro hEq
        apply hNdMap.1
        refine List.mem_flatMap.mpr ⟨a, haKs, ?_⟩
        rw [List.getElem?_eq_getElem haLen, hEa, ← hEq]
        exact List.mem_cons_self
      · exact ih hNdKs hNdTail a haKs b hbKs hab haLen hbLen la lb pa pb hEa hEb
  exact haux (List.range events.length) List.nodup_range hNd
    i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) hNe hi hj l1 l2 pub1 pub2 h1 h2

/-- **Key Step 2 (No Double Spend)**: under `LedgerHypotheses24` and `¬ SeqPoseidon2Break24`,
no note `(commitment, value)` is spent twice. -/
theorem spentNotes_nodup_24 (ops : HashOps24)
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    (hHyp : LedgerHypotheses24 ops events extW)
    (hNoBreak : ¬ SeqPoseidon2Break24 ops events extW) :
    (spentNotesList24 ops events extW).Nodup := by
  have hNoNote : ¬ SeqNoteCommitmentCollision24 ops events extW := fun h => hNoBreak (Or.inr (Or.inl h))
  have hNoOwner : ¬ SeqOwnerKeyCollision24 ops events extW := fun h => hNoBreak (Or.inr (Or.inr (Or.inl h)))
  let f : Nat → Option (Digest24 × Nat) := fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.terminal _ pub) =>
        match extW i with
        | some w => some (inputCommitment24 ops pub w, w.inputValue.val)
        | none => none
    | _ => none
  have hEqList : spentNotesList24 ops events extW =
      (List.range events.length).flatMap (fun i => (f i).toList) := by
    unfold spentNotesList24
    congr 1; funext i
    simp only [f]
    cases events[i]? with
    | none => rfl
    | some e =>
      cases e with
      | deposit _ _ _ _ _ => rfl
      | checkpoint _ => rfl
      | terminal _ _ =>
        cases extW i <;> rfl
  rw [hEqList]
  apply flatMap_nodup_of_injective_indices events.length f
  intro i j hi hj a b hfi hfj hab
  by_contra hNe
  simp only [f, List.getElem?_eq_getElem hi] at hfi
  simp only [f, List.getElem?_eq_getElem hj] at hfj
  cases hEi : events[i]'hi with
  | deposit _ _ _ _ _ => rw [hEi] at hfi; cases hfi
  | checkpoint _ => rw [hEi] at hfi; cases hfi
  | terminal li pubi =>
    rw [hEi] at hfi
    cases hWi : extW i with
    | none => rw [hWi] at hfi; cases hfi
    | some wi =>
      rw [hWi] at hfi
      have ha : a = (inputCommitment24 ops pubi wi, wi.inputValue.val) := Option.some.inj hfi.symm
      cases hEj : events[j]'hj with
      | deposit _ _ _ _ _ => rw [hEj] at hfj; cases hfj
      | checkpoint _ => rw [hEj] at hfj; cases hfj
      | terminal lj pubj =>
        rw [hEj] at hfj
        cases hWj : extW j with
        | none => rw [hWj] at hfj; cases hfj
        | some wj =>
          rw [hWj] at hfj
          have hb : b = (inputCommitment24 ops pubj wj, wj.inputValue.val) := Option.some.inj hfj.symm
          have hCommEq : inputCommitment24 ops pubi wi = inputCommitment24 ops pubj wj := by
            have := ha.symm.trans (hab.trans hb)
            exact (Prod.mk.inj this).1
          obtain ⟨wi', hWi', hRi⟩ := hHyp.hSpendValid i hi li pubi hEi
          obtain ⟨wj', hWj', hRj⟩ := hHyp.hSpendValid j hj lj pubj hEj
          have hwiEq : wi = wi' := Option.some.inj (hWi.symm.trans hWi')
          have hwjEq : wj = wj' := Option.some.inj (hWj.symm.trans hWj')
          subst hwiEq; subst hwjEq
          have hPrei := mem_seqNotePreimages24_input ops hEi hWi
          have hPrej := mem_seqNotePreimages24_input ops hEj hWj
          have hPreEq : (⟨ops.ownerKey wi.sk, wi.inputValue, pubi.assetId, wi.salt⟩ : NotePreimage24) =
              ⟨ops.ownerKey wj.sk, wj.inputValue, pubj.assetId, wj.salt⟩ := by
            by_contra hPreNe
            exact hNoNote ⟨_, hPrei, _, hPrej, hPreNe, hCommEq⟩
          have hOwnerEq : ops.ownerKey wi.sk = ops.ownerKey wj.sk := congrArg NotePreimage24.owner hPreEq
          have hSaltEq : wi.salt = wj.salt := congrArg NotePreimage24.salt hPreEq
          have hSkEq : wi.sk = wj.sk := by
            by_contra hSkNe
            exact hNoOwner ⟨wi.sk, mem_seqSpendSks24_terminal hEi hWi,
              wj.sk, mem_seqSpendSks24_terminal hEj hWj, hSkNe, hOwnerEq⟩
          have hNullEq : pubi.nullifier = pubj.nullifier := by
            rw [hRi.nullifierEq, hRj.nullifierEq, hSkEq, hSaltEq]
          exact nullifiers24_distinct_indices hHyp.hNullifiersNodup hi hj hEi hEj hNe hNullEq

/-- **Sub-multiset inclusion**: `spentNotes24 ≤ createdNotes24`. -/
theorem spentNotes_le_createdNotes_24 (ops : HashOps24)
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    (hHyp : LedgerHypotheses24 ops events extW)
    (hNoBreak : ¬ SeqPoseidon2Break24 ops events extW) :
    spentNotes24 ops events extW ≤ createdNotes24 ops events extW := by
  have hNd : (spentNotes24 ops events extW).Nodup :=
    Multiset.coe_nodup.mpr (spentNotes_nodup_24 ops hHyp hNoBreak)
  refine (Multiset.le_iff_subset hNd).mpr ?_
  intro nv hMem
  unfold spentNotes24 spentNotesList24 at hMem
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
      have hEq : nv = (inputCommitment24 ops pub w, w.inputValue.val) := List.mem_singleton.mp hIn
      rw [hEq]
      exact spent_note_mem_createdNotes_24 ops hHyp hNoBreak hi hEv hW

/-! ## Key Step 3: Exact Value Conservation and No Unearned Payout -/

theorem notesValue24_depositNotes (ops : HashOps24) (events : List LedgerEvent24) :
    notesValue24 (depositNotes24 ops events) = totalDeposited24 events := by
  unfold notesValue24 depositNotes24 totalDeposited24
  rw [Multiset.map_coe, Multiset.sum_coe]
  induction events with
  | nil => simp
  | cons e es ih =>
    cases e <;> simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ih, Nat.add_zero, Nat.zero_add]

theorem notesValue24_spentNotes_eq (ops : HashOps24)
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    (hHyp : LedgerHypotheses24 ops events extW) :
    notesValue24 (spentNotes24 ops events extW) =
      totalWithdrawn24 events + totalFees24 events + notesValue24 (spendOutputNotes24 events extW) := by
  have hStep : ∀ (l : List Nat), (∀ i ∈ l, i < events.length) →
      ((l.flatMap fun i =>
        match (events[i]? : Option LedgerEvent24) with
        | some (.terminal _ pub) =>
            match extW i with | some w => [(inputCommitment24 ops pub w, w.inputValue.val)] | none => []
        | _ => []).map Prod.snd).sum =
      (l.map fun i =>
        match (events[i]? : Option LedgerEvent24) with | some (.terminal _ pub) => pubWithdrawnAmount24 pub | _ => 0).sum +
      (l.map fun i =>
        match (events[i]? : Option LedgerEvent24) with | some (.terminal _ pub) => pubFeeAmount24 pub | _ => 0).sum +
      ((l.flatMap fun i =>
        match (events[i]? : Option LedgerEvent24) with
        | some (.terminal _ pub) =>
            match extW i with
            | some w =>
                match pub.kind, pub.recipientCommitment with
                | .privateTransfer, some r => [(r, w.outputValue.val), (pub.changeCommitment, w.changeValue.val)]
                | .withdrawal, _ => [(pub.changeCommitment, w.changeValue.val)]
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
        have hBal := hR.balanceEq
        have hVar := hR.variantEq
        have hShape := pub.kindShape
        rw [hW]
        cases hK : pub.kind with
        | privateTransfer =>
          rw [hK] at hShape
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hShape.1
          simp only [hK, hr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have hW0 : pubWithdrawnAmount24 pub = 0 := by simp [pubWithdrawnAmount24, hK]
          have hF0 : pubFeeAmount24 pub = pub.feeAmount.val := rfl
          omega
        | withdrawal =>
          rw [hK] at hVar
          simp only [hK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have hW0 : pubWithdrawnAmount24 pub = pub.withdrawnAmount.val := by simp [pubWithdrawnAmount24, hK]
          have hF0 : pubFeeAmount24 pub = pub.feeAmount.val := rfl
          omega
  have hMapRange : ∀ (es : List LedgerEvent24) (g : LedgerEvent24 → Nat),
      (es.map g).sum =
      ((List.range es.length).map fun i =>
        match (es[i]? : Option LedgerEvent24) with | some e => g e | none => 0).sum := by
    intro es g
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.range_succ_eq_map,
        List.map_map, Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [ih]
  have hMain := hStep (List.range events.length) (fun _ h => List.mem_range.mp h)
  have hWdr : totalWithdrawn24 events =
      ((List.range events.length).map fun i =>
        match (events[i]? : Option LedgerEvent24) with
        | some (.terminal _ pub) => pubWithdrawnAmount24 pub | _ => 0).sum := by
    unfold totalWithdrawn24
    rw [hMapRange]
    congr 1; apply List.map_congr_left; intro i _
    cases events[i]? with
    | none => rfl
    | some e => cases e <;> rfl
  have hFee : totalFees24 events =
      ((List.range events.length).map fun i =>
        match (events[i]? : Option LedgerEvent24) with
        | some (.terminal _ pub) => pubFeeAmount24 pub | _ => 0).sum := by
    unfold totalFees24
    rw [hMapRange]
    congr 1; apply List.map_congr_left; intro i _
    cases events[i]? with
    | none => rfl
    | some e => cases e <;> rfl
  unfold notesValue24 spentNotes24 spentNotesList24 spendOutputNotes24
  rw [Multiset.map_coe, Multiset.sum_coe, Multiset.map_coe, Multiset.sum_coe, hWdr, hFee]
  exact hMain

private theorem notesValue24_add (a b : Multiset (Digest24 × Nat)) :
    notesValue24 (a + b) = notesValue24 a + notesValue24 b := by
  unfold notesValue24
  rw [Multiset.map_add, Multiset.sum_add]

/-- **Exact V2 UTXO Conservation**:
`totalDeposited24 events = totalWithdrawn24 events + totalFees24 events + unspentValue24 ops events extW`. -/
theorem utxo_conservation_exact_24 (ops : HashOps24)
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    (hHyp : LedgerHypotheses24 ops events extW)
    (hNoBreak : ¬ SeqPoseidon2Break24 ops events extW) :
    totalDeposited24 events =
      totalWithdrawn24 events + totalFees24 events + unspentValue24 ops events extW := by
  have hLe := spentNotes_le_createdNotes_24 ops hHyp hNoBreak
  have hSplit : createdNotes24 ops events extW =
      spentNotes24 ops events extW + unspentNotes24 ops events extW := by
    unfold unspentNotes24
    rw [add_comm]
    exact (tsub_add_cancel_of_le hLe).symm
  have hValSplit := congrArg notesValue24 hSplit
  rw [notesValue24_add] at hValSplit
  unfold createdNotes24 at hValSplit
  rw [notesValue24_add, notesValue24_depositNotes, notesValue24_spentNotes_eq ops hHyp] at hValSplit
  unfold unspentValue24
  omega

/-- **No Unearned Payout (V2)**:
`totalWithdrawn24 events + totalFees24 events ≤ totalDeposited24 events`. -/
theorem no_unearned_payout_24 (ops : HashOps24)
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    (hHyp : LedgerHypotheses24 ops events extW)
    (hNoBreak : ¬ SeqPoseidon2Break24 ops events extW) :
    totalWithdrawn24 events + totalFees24 events ≤ totalDeposited24 events := by
  have hEq := utxo_conservation_exact_24 ops hHyp hNoBreak
  omega

#print axioms pairLeafFold24_succ_eq_merklePathFold
#print axioms pair_step_eq
#print axioms pairLeaf_in_forest_or_local_collision
#print axioms seqPoseidon2Break24_imp_found24
#print axioms seqPoseidon2Break24_imp_found24B3
#print axioms spent_note_mem_createdNotes_24
#print axioms spentNotes_nodup_24
#print axioms spentNotes_le_createdNotes_24
#print axioms utxo_conservation_exact_24
#print axioms no_unearned_payout_24

end V2.Funds.UtxoConservation24
