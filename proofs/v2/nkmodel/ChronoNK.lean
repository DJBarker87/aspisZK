import nkmodel.GameNK
import SettlementExpiry6

/-!
# V2-PIN-8 Pool Execution, Chronological UTXO Conservation, and Clock Enforcement

Derives chronological UTXO conservation, physical vault custody, nullifier marker
uniqueness, and on-chain clock enforcement for the V2-PIN-8 split-key experiment
(`GameNK`) from the unchanged PIN-7 Pool execution model (`As2iGenesis24`,
`PhysicalHistoryW24`, `physical_custody_w24`, `Expiry6.process_instruction_asq2_not_expired`)
and the extracted split-key spend witnesses (`SpendRelationNK`, `derivedExtWNK`):

1. **Exact Merkle-fold equivalence**: `pairHash_eq_pairLeafCompress24` and
   `fold_eq_pairLeafFold24` equate the circuit's `B3.fold` with `UtxoConservation24.pairLeafFold24`
   under `modelPoseidon24Ops`.
2. **Deterministic split-key UTXO conservation**: `spent_note_mem_createdNotes_nk`,
   `spentNotes_nodup_nk`, `spentNotes_le_createdNotes_nk`, `utxo_conservation_exact_nk`,
   and `no_unearned_payout_nk` prove exact value conservation over `LedgerEvent24` under
   `LedgerHypothesesNK` and `¬ SeqPoseidon2BreakNK` (where owner-key uniqueness uses
   `WitnessedOwnerCompCollision` on `splitOwner (authDigest sk) nk`, with no `AuthDigestCR`).
3. **Pool custody, markers, and clock check**: `markers_nk`, `physicalCustody_nk`,
   `pool_clock_enforced_nk`, and `pool_processAtW24_clock_enforced_nk` reuse the
   unchanged Pool ELF proofs (`as2i_genesis_derives_all`, `physical_custody_w24`,
   `Expiry6.process_instruction_asq2_not_expired`).
4. **Staged soundness + chronological conservation (`by_stage_nk`, `by_stage_single_nk`)**:
   proves simultaneously on `G.experiment.law` that:
   - `mass G.experiment.law G.experiment.starkFailure ≤ errorNK Q k L`
   - `mass G.experiment.law (chronoFailureNK G.experiment spec events offers) ≤ errorNK Q k L + epsP2Coll24Real (external + reserveWork)`
   and `< 1 / 2^133` / `< 1 / 2^133 + epsP2Coll24Real ...` for a fresh single submission.
-/

noncomputable section
namespace V2Model.NK.Chrono

open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.VaultCustody24
open V2.Funds3.WholeDispatch24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds11 V2.Funds12
open V2.Compose V2.Campaign V2.SimSound V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Expiry6
open V2.NKModel.Cost V2Model.B3 V2Model.NK V2Model.NK.Book V2Model.NK.Stages V2Model.NK.Game
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

abbrev opsNK : HashOps24 := modelPoseidon24Ops

/-! ## 1. Equivalence of `B3.pairHash` / `B3.fold` with `pairLeafCompress24` / `pairLeafFold24` -/

theorem pairHash_eq_pairLeafCompress24 (o : Bool) (a b : Digest24) :
    V2Model.B3.pairHash o a b = pairLeafCompress24 opsNK a b o := by
  funext k
  unfold V2Model.B3.pairHash V2Model.B3.compress pairLeafCompress24 opsNK modelPoseidon24Ops
  dsimp only
  apply congrArg (fun z : V2.ZK.P15.StateM => V2.ZK.P15.blockState z (fun _ => 0) 11 k.val)
  funext i
  by_cases h10 : i < 10
  · simp only [h10, ↓reduceDIte]; rfl
  · by_cases h20 : i < 20
    · simp only [h10, h20, ↓reduceDIte]; rfl
    · simp only [h10, h20, ↓reduceDIte, V2.Sound.IOP.Payment.suffixB3, V2Model.B3.bitWord]
      by_cases h22 : i = 22
      · subst h22; simp
      · by_cases h23 : i = 23
        · subst h23; simp
        · simp [h22, h23]

theorem fold_eq_pairLeafFold24 (o : Bool) (leaf : Digest24) :
    ∀ (d : ℕ) (path : Fin d → Bool × Digest24),
      V2Model.B3.fold o leaf d path = pairLeafFold24 opsNK o leaf d path
  | 0, _ => rfl
  | d + 1, path => by
    simp only [V2Model.B3.fold, pairLeafFold24, fold_eq_pairLeafFold24 o leaf d]
    by_cases hd : d = 0
    · subst hd
      simp only [↓reduceIte, merkleStep]
      cases (path ⟨0, by omega⟩).1 <;> simp [pairHash_eq_pairLeafCompress24]
    · simp only [hd, ↓reduceIte]

/-! ## 2. Split-key ledger notes, hypotheses, and Poseidon2 break events -/

/-- Level-0 pair-leaf preimage actually hashed at depth 0 of `B3.fold` for `(pub, w)`. -/
def spentPairPreimageNK (pub : PublicPayment24) (w : SpendWitnessNK) : PairLeafPreimage24 where
  first := if (w.path 0).1 then (w.path 0).2 else inputCommitmentNK pub w
  second := if (w.path 0).1 then inputCommitmentNK pub w else (w.path 0).2
  secondOccupied := w.pair.secondOccupied

theorem pair_step_eq_nk (pub : PublicPayment24) (w : SpendWitnessNK) :
    merkleStep (fun a b => pairLeafCompress24 opsNK a b w.pair.secondOccupied)
      (inputCommitmentNK pub w) (w.path 0).1 (w.path 0).2 =
      pairLeafCompress24 opsNK (spentPairPreimageNK pub w).first
        (spentPairPreimageNK pub w).second (spentPairPreimageNK pub w).secondOccupied := by
  unfold merkleStep spentPairPreimageNK
  cases (w.path 0).1 <;> rfl

theorem spentPairPreimageNK_selected (pub : PublicPayment24) (w : SpendWitnessNK) :
    (if (w.path 0).1 then (spentPairPreimageNK pub w).second
     else (spentPairPreimageNK pub w).first) = inputCommitmentNK pub w := by
  unfold spentPairPreimageNK
  cases (w.path 0).1 <;> rfl

def spendOutputNotesNK (events : List LedgerEvent24) (extW : Nat → Option SpendWitnessNK) :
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

def createdNotesNK (events : List LedgerEvent24) (extW : Nat → Option SpendWitnessNK) :
    Multiset (Digest24 × Nat) :=
  depositNotes24 opsNK events + spendOutputNotesNK events extW

def spentNotesListNK (events : List LedgerEvent24) (extW : Nat → Option SpendWitnessNK) :
    List (Digest24 × Nat) :=
  (List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.terminal _ pub) =>
        match extW i with
        | some w => [(inputCommitmentNK pub w, w.inputValue.val)]
        | none => []
    | _ => []

def spentNotesNK (events : List LedgerEvent24) (extW : Nat → Option SpendWitnessNK) :
    Multiset (Digest24 × Nat) :=
  Multiset.ofList (spentNotesListNK events extW)

def unspentNotesNK (events : List LedgerEvent24) (extW : Nat → Option SpendWitnessNK) :
    Multiset (Digest24 × Nat) :=
  createdNotesNK events extW - spentNotesNK events extW

def unspentValueNK (events : List LedgerEvent24) (extW : Nat → Option SpendWitnessNK) : Nat :=
  notesValue24 (unspentNotesNK events extW)

/-- Upstream ledger hypotheses for deterministic V2-PIN-8 split-key UTXO conservation. -/
structure LedgerHypothesesNK (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitnessNK) : Prop where
  hSpendValid : ∀ (i : Nat) (hi : i < events.length) (laneId : Fin 8) (pub : PublicPayment24),
    events[i]'hi = .terminal laneId pub →
    ∃ w, extW i = some w ∧ SpendRelationNK pub w
  hNullifiersNodup : (ledgerNullifiers24 events).Nodup
  hAuthenticAnchors : ∀ (i : Nat) (hi : i < events.length) (laneId : Fin 8) (pub : PublicPayment24),
    events[i]'hi = .terminal laneId pub →
    ∃ (cIdx : Nat) (hc : cIdx < i) (laneLeaves : Fin 8 → List Digest24),
      events[cIdx]'(Nat.lt_trans hc hi) = .checkpoint laneLeaves ∧
      pub.anchorRoot = forestGlobalRoot opsNK.nodeCompress zeroDigest24 laneLeaves ∧
      ∀ (lane : Fin 8) (leaf : Digest24), leaf ∈ laneLeaves lane →
        ∃ (eIdx : Nat) (he : eIdx < cIdx),
          (events[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hi))).pairLeaf opsNK = some leaf

def seqPairLeafInputsNK (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitnessNK) : List PairLeafPreimage24 :=
  (events.flatMap fun
    | .deposit _ owner amount assetId salt =>
        [⟨opsNK.noteCommitment owner (amount.val : M24) assetId salt, zeroDigest24, false⟩]
    | .terminal _ pub =>
        match pub.kind, pub.recipientCommitment with
        | .privateTransfer, some r => [⟨r, pub.changeCommitment, true⟩]
        | .withdrawal, _ => [⟨pub.changeCommitment, zeroDigest24, false⟩]
        | _, _ => []
    | _ => []) ++
  ((List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.terminal _ pub) =>
        match extW i with
        | some w => [spentPairPreimageNK pub w]
        | none => []
    | _ => [])

def seqSpentPairLeavesNK (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitnessNK) : List (PairLeafPreimage24 × Bool) :=
  (List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.terminal _ pub) =>
        match extW i with
        | some w => [(spentPairPreimageNK pub w, (w.path 0).1)]
        | none => []
    | _ => []

def seqCompressInputsNK (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitnessNK) : List (Digest24 × Digest24) :=
  eventLeafPairs24 opsNK events ++
  (List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.terminal _ pub) =>
        match extW i with
        | some w =>
            let p := spentPairPreimageNK pub w
            let leaf := pairLeafCompress24 opsNK p.first p.second p.secondOccupied
            pathCompressPairs opsNK.nodeCompress leaf 23 (fun j => w.path ⟨j.val + 1, by omega⟩)
        | none => []
    | _ => []

def seqNotePreimagesNK (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitnessNK) : List NotePreimage24 :=
  (List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.deposit _ owner amount assetId salt) => [⟨owner, amount, assetId, salt⟩]
    | some (.terminal _ pub) =>
        match extW i with
        | some w =>
            let inp : NotePreimage24 := ⟨w.owner, w.inputValue, pub.assetId, w.salt⟩
            let chg : NotePreimage24 := ⟨w.changeOwner, w.changeValue, pub.assetId, w.changeSalt⟩
            match pub.kind with
            | .privateTransfer => [inp, ⟨w.recipientOwner, w.outputValue, pub.assetId, w.recipientSalt⟩, chg]
            | .withdrawal => [inp, chg]
        | none => []
    | _ => []

def seqSpendOwnersNK (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitnessNK) : List (Digest24 × Digest24) :=
  (List.range events.length).flatMap fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.terminal _ _) =>
        match extW i with
        | some w => [(w.sk, w.nk)]
        | none => []
    | _ => []

/-- Sequence-local internal Merkle-node (`0x41531005`) collision event (levels `1..23`). -/
def SeqNodeCompressCollisionNK (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitnessNK) : Prop :=
  HasLocalCollision opsNK.nodeCompress (seqCompressInputsNK events extW)

/-- Sequence-local 4-argument note commitment collision event. -/
def SeqNoteCommitmentCollisionNK (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitnessNK) : Prop :=
  ∃ p1 ∈ seqNotePreimagesNK events extW, ∃ p2 ∈ seqNotePreimagesNK events extW,
    p1 ≠ p2 ∧ p1.commit opsNK = p2.commit opsNK

/-- Sequence-local witnessed split-owner compression (`0x41531007`) collision event:
two extracted spend witnesses `(sk₁, nk₁)` and `(sk₂, nk₂)` satisfy
`WitnessedOwnerCompCollision ((sk₁, nk₁), (sk₂, nk₂))`. No `AuthDigestCR` is required. -/
def SeqOwnerCompCollisionNK (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitnessNK) : Prop :=
  ∃ c1 ∈ seqSpendOwnersNK events extW, ∃ c2 ∈ seqSpendOwnersNK events extW,
    WitnessedOwnerCompCollision (c1, c2)

/-- Sequence-local witnessed-child pair-leaf (`0x41531006`) collision event. -/
def SeqPairLeafCollisionNK (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitnessNK) : Prop :=
  ¬ PairLeafCR24 opsNK (seqPairLeafInputsNK events extW)

/-- Sequence-local witnessed-child pair-leaf (`0x41531006`) zero-preimage event. -/
def SeqPairLeafZeroPreimageNK (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitnessNK) : Prop :=
  ¬ PairLeafZeroPreimage24 opsNK (seqSpentPairLeavesNK events extW)

/-- Combined 5-game split-key Poseidon2-24 break event for chronological conservation. -/
def SeqPoseidon2BreakNK (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitnessNK) : Prop :=
  SeqNodeCompressCollisionNK events extW ∨
  SeqNoteCommitmentCollisionNK events extW ∨
  SeqOwnerCompCollisionNK events extW ∨
  SeqPairLeafCollisionNK events extW ∨
  SeqPairLeafZeroPreimageNK events extW

/-! ## 3. Deterministic split-key UTXO conservation (`utxo_conservation_exact_nk`) -/

private theorem mem_eventLeafPairsNK_of_checkpoint {events : List LedgerEvent24}
    {cIdx : Nat} {hc : cIdx < events.length} {laneLeaves : Fin 8 → List Digest24}
    (hEq : events[cIdx]'hc = .checkpoint laneLeaves) :
    ∀ p ∈ forestCompressPairs opsNK.nodeCompress zeroDigest24 laneLeaves,
      p ∈ eventLeafPairs24 opsNK events := by
  intro p hp
  unfold eventLeafPairs24
  refine List.mem_flatMap.mpr ⟨events[cIdx]'hc, List.getElem_mem hc, ?_⟩
  rw [hEq]
  exact hp

private theorem mem_seqPairLeafInputsNK_of_terminal {events : List LedgerEvent24}
    {extW : Nat → Option SpendWitnessNK} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {pub : PublicPayment24} {w : SpendWitnessNK}
    (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    spentPairPreimageNK pub w ∈ seqPairLeafInputsNK events extW := by
  unfold seqPairLeafInputsNK
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  exact List.mem_cons_self

private theorem mem_seqSpentPairLeavesNK_of_terminal {events : List LedgerEvent24}
    {extW : Nat → Option SpendWitnessNK} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {pub : PublicPayment24} {w : SpendWitnessNK}
    (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    (spentPairPreimageNK pub w, (w.path 0).1) ∈ seqSpentPairLeavesNK events extW := by
  unfold seqSpentPairLeavesNK
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  exact List.mem_cons_self

private theorem mem_seqCompressInputsNK_of_terminal_path {events : List LedgerEvent24}
    {extW : Nat → Option SpendWitnessNK} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {pub : PublicPayment24} {w : SpendWitnessNK}
    (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    let p := spentPairPreimageNK pub w
    let leaf := pairLeafCompress24 opsNK p.first p.second p.secondOccupied
    ∀ x ∈ pathCompressPairs opsNK.nodeCompress leaf 23 (fun j => w.path ⟨j.val + 1, by omega⟩),
      x ∈ seqCompressInputsNK events extW := by
  intro p leaf x hx
  unfold seqCompressInputsNK
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  exact hx

private theorem mem_seqNotePreimagesNK_deposit {events : List LedgerEvent24}
    {extW : Nat → Option SpendWitnessNK} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {owner : Digest24} {amount : Fin (2 ^ 30)} {assetId : M24} {salt : Digest24}
    (hEv : events[i]'hi = .deposit laneId owner amount assetId salt) :
    ⟨owner, amount, assetId, salt⟩ ∈ seqNotePreimagesNK events extW := by
  unfold seqNotePreimagesNK
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv]
  exact List.mem_cons_self

private theorem mem_seqNotePreimagesNK_input {events : List LedgerEvent24}
    {extW : Nat → Option SpendWitnessNK} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {pub : PublicPayment24} {w : SpendWitnessNK}
    (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    ⟨w.owner, w.inputValue, pub.assetId, w.salt⟩ ∈ seqNotePreimagesNK events extW := by
  unfold seqNotePreimagesNK
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  cases hK : pub.kind <;> simp [hK]

private theorem mem_seqNotePreimagesNK_recipient {events : List LedgerEvent24}
    {extW : Nat → Option SpendWitnessNK} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {pub : PublicPayment24} {w : SpendWitnessNK}
    (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w)
    (hK : pub.kind = .privateTransfer) :
    ⟨w.recipientOwner, w.outputValue, pub.assetId, w.recipientSalt⟩ ∈ seqNotePreimagesNK events extW := by
  unfold seqNotePreimagesNK
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  simp [hK]

private theorem mem_seqNotePreimagesNK_change {events : List LedgerEvent24}
    {extW : Nat → Option SpendWitnessNK} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {pub : PublicPayment24} {w : SpendWitnessNK}
    (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    ⟨w.changeOwner, w.changeValue, pub.assetId, w.changeSalt⟩ ∈ seqNotePreimagesNK events extW := by
  unfold seqNotePreimagesNK
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  cases hK : pub.kind <;> simp [hK]

private theorem mem_seqSpendOwnersNK_terminal {events : List LedgerEvent24}
    {extW : Nat → Option SpendWitnessNK} {i : Nat} {hi : i < events.length}
    {laneId : Fin 8} {pub : PublicPayment24} {w : SpendWitnessNK}
    (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    (w.sk, w.nk) ∈ seqSpendOwnersNK events extW := by
  unfold seqSpendOwnersNK
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  exact List.mem_cons_self

/-- **Key Step 1 (NK)**: under `LedgerHypothesesNK` and `¬ SeqPoseidon2BreakNK`, every spent note
`(inputCommitmentNK pub w, w.inputValue.val)` belongs to `createdNotesNK events extW`. -/
theorem spent_note_mem_createdNotes_nk {events : List LedgerEvent24}
    {extW : Nat → Option SpendWitnessNK}
    (hHyp : LedgerHypothesesNK events extW)
    (hNoBreak : ¬ SeqPoseidon2BreakNK events extW)
    {i : Nat} (hi : i < events.length) {laneId : Fin 8} {pub : PublicPayment24}
    {w : SpendWitnessNK} (hEv : events[i]'hi = .terminal laneId pub) (hW : extW i = some w) :
    (inputCommitmentNK pub w, w.inputValue.val) ∈ createdNotesNK events extW := by
  have hNoComp : ¬ SeqNodeCompressCollisionNK events extW := fun h => hNoBreak (Or.inl h)
  have hNoNote : ¬ SeqNoteCommitmentCollisionNK events extW := fun h => hNoBreak (Or.inr (Or.inl h))
  have hPairCR : PairLeafCR24 opsNK (seqPairLeafInputsNK events extW) :=
    Classical.not_not.mp fun h => hNoBreak (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hPairZP : PairLeafZeroPreimage24 opsNK (seqSpentPairLeavesNK events extW) :=
    Classical.not_not.mp fun h => hNoBreak (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨w', hW', hR'⟩ := hHyp.hSpendValid i hi laneId pub hEv
  have hwEq : w = w' := Option.some.inj (hW.symm.trans hW')
  subst hwEq
  obtain ⟨cIdx, hc, laneLeaves, hCk, hAnchor, hLeaves⟩ := hHyp.hAuthenticAnchors i hi laneId pub hEv
  have hForestSub : ∀ p ∈ forestCompressPairs opsNK.nodeCompress zeroDigest24 laneLeaves,
      p ∈ seqCompressInputsNK events extW :=
    fun p hp => List.mem_append_left _ (mem_eventLeafPairsNK_of_checkpoint hCk p hp)
  have hPathSub := mem_seqCompressInputsNK_of_terminal_path hEv hW
  have hPairMem := mem_seqPairLeafInputsNK_of_terminal hEv hW
  have hSpentPairMem := mem_seqSpentPairLeavesNK_of_terminal hEv hW
  have hInpPreMem := mem_seqNotePreimagesNK_input hEv hW
  let pairPre := spentPairPreimageNK pub w
  let leafHash : Digest24 := pairLeafCompress24 opsNK pairPre.first pairPre.second pairPre.secondOccupied
  have hInpIsCm : IsNoteCommitment24 opsNK (inputCommitmentNK pub w) :=
    ⟨w.owner, (w.inputValue.val : M24), pub.assetId, w.salt, rfl⟩
  have hSelIsCm : IsNoteCommitment24 opsNK (if (w.path 0).1 then pairPre.second else pairPre.first) := by
    rw [spentPairPreimageNK_selected]; exact hInpIsCm
  have hPairHasCm : IsNoteCommitment24 opsNK pairPre.first ∨ IsNoteCommitment24 opsNK pairPre.second := by
    cases hBit : (w.path 0).1 with
    | false => exact Or.inl (by simpa [hBit] using hSelIsCm)
    | true => exact Or.inr (by simpa [hBit] using hSelIsCm)
  have hRoot : merklePathFold opsNK.nodeCompress leafHash 23 (fun j => w.path ⟨j.val + 1, by omega⟩) =
      forestGlobalRoot opsNK.nodeCompress zeroDigest24 laneLeaves := by
    have hFold := hR'.anchorEq.trans hAnchor
    rw [fold_eq_pairLeafFold24, pairLeafFold24_succ_eq_merklePathFold, pair_step_eq_nk] at hFold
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
          ⟨opsNK.noteCommitment dOwner (dAmt.val : M24) dAsset dSalt, zeroDigest24, false⟩
        have hDepPairMem : depPre ∈ seqPairLeafInputsNK events extW := by
          unfold seqPairLeafInputsNK
          apply List.mem_append_left
          refine List.mem_flatMap.mpr ⟨events[eIdx]'heLen, List.getElem_mem heLen, ?_⟩
          rw [hE]; exact List.mem_cons_self
        have hDepHasCm : IsNoteCommitment24 opsNK depPre.first ∨ IsNoteCommitment24 opsNK depPre.second :=
          Or.inl ⟨dOwner, (dAmt.val : M24), dAsset, dSalt, rfl⟩
        have hPairEq : pairPre = depPre := by
          by_contra hNe
          exact hPairCR pairPre hPairMem depPre hDepPairMem hNe hStepEq ⟨hPairHasCm, hDepHasCm⟩
        have hOccF : w.pair.secondOccupied = false := congrArg PairLeafPreimage24.secondOccupied hPairEq
        have hFirstEq : pairPre.first = opsNK.noteCommitment dOwner (dAmt.val : M24) dAsset dSalt :=
          congrArg PairLeafPreimage24.first hPairEq
        cases hBit : (w.path 0).1 with
        | true =>
          have hT : w.pair.secondOccupied = true := hR'.selectedOccupancy hBit
          rw [hOccF] at hT; cases hT
        | false =>
          have hCommEq : inputCommitmentNK pub w =
              opsNK.noteCommitment dOwner (dAmt.val : M24) dAsset dSalt := by
            have hs := spentPairPreimageNK_selected pub w
            rw [hBit] at hs
            exact hs.symm.trans hFirstEq
          have hPreEq : (⟨w.owner, w.inputValue, pub.assetId, w.salt⟩ : NotePreimage24) =
              ⟨dOwner, dAmt, dAsset, dSalt⟩ := by
            by_contra hNe
            exact hNoNote ⟨_, hInpPreMem, _, mem_seqNotePreimagesNK_deposit hE, hNe, hCommEq⟩
          have hValEq : w.inputValue.val = dAmt.val := by
            have := congrArg NotePreimage24.value hPreEq; exact congrArg Fin.val this
          unfold createdNotesNK
          apply Multiset.mem_add.mpr; left
          unfold depositNotes24
          apply Multiset.mem_coe.mpr
          refine List.mem_flatMap.mpr ⟨events[eIdx]'heLen, List.getElem_mem heLen, ?_⟩
          rw [hE, hCommEq, hValEq]; exact List.mem_cons_self
      | terminal tLane tPub =>
        rw [hE] at hEvLeaf
        obtain ⟨tw, htW, htR⟩ := hHyp.hSpendValid eIdx heLen tLane tPub hE
        have htShape := tPub.kindShape
        cases hKind : tPub.kind with
        | privateTransfer =>
          rw [hKind] at htShape
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp htShape.1
          have hTermLeaf : terminalPairLeaf24 opsNK tPub = some (pairLeafCompress24 opsNK r tPub.changeCommitment true) := by
            simp [terminalPairLeaf24, hKind, hr]
          simp only [LedgerEvent24.pairLeaf, hTermLeaf, Option.some.injEq] at hEvLeaf
          rw [← hEvLeaf] at hStepEq
          let tPre : PairLeafPreimage24 := ⟨r, tPub.changeCommitment, true⟩
          have htPairMem : tPre ∈ seqPairLeafInputsNK events extW := by
            unfold seqPairLeafInputsNK
            apply List.mem_append_left
            refine List.mem_flatMap.mpr ⟨events[eIdx]'heLen, List.getElem_mem heLen, ?_⟩
            rw [hE]; simp [hKind, hr, tPre]
          have hrEq : r = recipientCommitmentNK tPub tw := by
            have hRec := htR.recipientCmEq hKind
            rw [hr] at hRec; exact Option.some.inj hRec
          have htHasCm : IsNoteCommitment24 opsNK tPre.first ∨ IsNoteCommitment24 opsNK tPre.second :=
            Or.inl ⟨tw.recipientOwner, (tw.outputValue.val : M24), tPub.assetId, tw.recipientSalt, hrEq.symm⟩
          have hPairEq : pairPre = tPre := by
            by_contra hNe
            exact hPairCR pairPre hPairMem tPre htPairMem hNe hStepEq ⟨hPairHasCm, htHasCm⟩
          have hFirstEq : pairPre.first = r := congrArg PairLeafPreimage24.first hPairEq
          have hSecondEq : pairPre.second = tPub.changeCommitment := congrArg PairLeafPreimage24.second hPairEq
          cases hBit : (w.path 0).1 with
          | false =>
            have hCommEq : inputCommitmentNK pub w = r := by
              have hs := spentPairPreimageNK_selected pub w; rw [hBit] at hs; exact hs.symm.trans hFirstEq
            have hPreEq : (⟨w.owner, w.inputValue, pub.assetId, w.salt⟩ : NotePreimage24) =
                ⟨tw.recipientOwner, tw.outputValue, tPub.assetId, tw.recipientSalt⟩ := by
              by_contra hNe
              exact hNoNote ⟨_, hInpPreMem, _, mem_seqNotePreimagesNK_recipient hE htW hKind, hNe, hCommEq.trans hrEq⟩
            have hValEq : w.inputValue.val = tw.outputValue.val :=
              congrArg Fin.val (congrArg NotePreimage24.value hPreEq)
            unfold createdNotesNK
            apply Multiset.mem_add.mpr; right
            unfold spendOutputNotesNK
            apply Multiset.mem_coe.mpr
            refine List.mem_flatMap.mpr ⟨eIdx, List.mem_range.mpr heLen, ?_⟩
            rw [List.getElem?_eq_getElem heLen, hE, htW]
            simp [hKind, hr, hCommEq, hValEq]
          | true =>
            have hCommEq : inputCommitmentNK pub w = tPub.changeCommitment := by
              have hs := spentPairPreimageNK_selected pub w; rw [hBit] at hs; exact hs.symm.trans hSecondEq
            have hPreEq : (⟨w.owner, w.inputValue, pub.assetId, w.salt⟩ : NotePreimage24) =
                ⟨tw.changeOwner, tw.changeValue, tPub.assetId, tw.changeSalt⟩ := by
              by_contra hNe
              exact hNoNote ⟨_, hInpPreMem, _, mem_seqNotePreimagesNK_change hE htW, hNe, hCommEq.trans htR.changeCmEq⟩
            have hValEq : w.inputValue.val = tw.changeValue.val :=
              congrArg Fin.val (congrArg NotePreimage24.value hPreEq)
            unfold createdNotesNK
            apply Multiset.mem_add.mpr; right
            unfold spendOutputNotesNK
            apply Multiset.mem_coe.mpr
            refine List.mem_flatMap.mpr ⟨eIdx, List.mem_range.mpr heLen, ?_⟩
            rw [List.getElem?_eq_getElem heLen, hE, htW]
            simp [hKind, hr, hCommEq, hValEq]
        | withdrawal =>
          have hTermLeaf : terminalPairLeaf24 opsNK tPub = some (pairLeafCompress24 opsNK tPub.changeCommitment zeroDigest24 false) := by
            simp [terminalPairLeaf24, hKind]
          simp only [LedgerEvent24.pairLeaf, hTermLeaf, Option.some.injEq] at hEvLeaf
          rw [← hEvLeaf] at hStepEq
          let tPre : PairLeafPreimage24 := ⟨tPub.changeCommitment, zeroDigest24, false⟩
          have htPairMem : tPre ∈ seqPairLeafInputsNK events extW := by
            unfold seqPairLeafInputsNK
            apply List.mem_append_left
            refine List.mem_flatMap.mpr ⟨events[eIdx]'heLen, List.getElem_mem heLen, ?_⟩
            rw [hE]; simp [hKind, tPre]
          have htHasCm : IsNoteCommitment24 opsNK tPre.first ∨ IsNoteCommitment24 opsNK tPre.second :=
            Or.inl ⟨tw.changeOwner, (tw.changeValue.val : M24), tPub.assetId, tw.changeSalt, htR.changeCmEq.symm⟩
          have hPairEq : pairPre = tPre := by
            by_contra hNe
            exact hPairCR pairPre hPairMem tPre htPairMem hNe hStepEq ⟨hPairHasCm, htHasCm⟩
          have hOccF : w.pair.secondOccupied = false := congrArg PairLeafPreimage24.secondOccupied hPairEq
          have hFirstEq : pairPre.first = tPub.changeCommitment := congrArg PairLeafPreimage24.first hPairEq
          cases hBit : (w.path 0).1 with
          | true =>
            have hT : w.pair.secondOccupied = true := hR'.selectedOccupancy hBit
            rw [hOccF] at hT; cases hT
          | false =>
            have hCommEq : inputCommitmentNK pub w = tPub.changeCommitment := by
              have hs := spentPairPreimageNK_selected pub w; rw [hBit] at hs; exact hs.symm.trans hFirstEq
            have hPreEq : (⟨w.owner, w.inputValue, pub.assetId, w.salt⟩ : NotePreimage24) =
                ⟨tw.changeOwner, tw.changeValue, tPub.assetId, tw.changeSalt⟩ := by
              by_contra hNe
              exact hNoNote ⟨_, hInpPreMem, _, mem_seqNotePreimagesNK_change hE htW, hNe, hCommEq.trans htR.changeCmEq⟩
            have hValEq : w.inputValue.val = tw.changeValue.val :=
              congrArg Fin.val (congrArg NotePreimage24.value hPreEq)
            unfold createdNotesNK
            apply Multiset.mem_add.mpr; right
            unfold spendOutputNotesNK
            apply Multiset.mem_coe.mpr
            refine List.mem_flatMap.mpr ⟨eIdx, List.mem_range.mpr heLen, ?_⟩
            rw [List.getElem?_eq_getElem heLen, hE, htW]
            simp [hKind, hCommEq, hValEq]
    · have hEmpty : (laneLeaves lane).getD idx zeroDigest24 = zeroDigest24 := by
        simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hIdx)]
      rw [hEmpty] at hStepEq
      exact False.elim (hPairZP (pairPre, (w.path 0).1) hSpentPairMem ⟨hStepEq, hSelIsCm⟩)
  · exact False.elim (hNoComp hColl)

private theorem nullifiers_distinct_at_nk {events : List LedgerEvent24}
    (hNodup : (ledgerNullifiers24 events).Nodup)
    {i j : Nat} (hi : i < events.length) (hj : j < events.length) (hNe : i ≠ j)
    {l1 l2 : Fin 8} {pub1 pub2 : PublicPayment24}
    (h1 : events[i]'hi = .terminal l1 pub1) (h2 : events[j]'hj = .terminal l2 pub2) :
    pub1.nullifier ≠ pub2.nullifier := by
  have hMap : ∀ (l : List LedgerEvent24), (l.filterMap LedgerEvent24.nullifier?).Nodup →
      ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length), a ≠ b →
        ∀ (la lb : Fin 8) (pa pb : PublicPayment24),
          l[a]'ha = .terminal la pa → l[b]'hb = .terminal lb pb → pa.nullifier ≠ pb.nullifier := by
    intro l
    induction l with
    | nil => intro _ a _ ha; simp at ha
    | cons e es ih =>
      intro hNd a b ha hb hne la lb pa pb hEa hEb
      cases a with
      | zero =>
        cases b with
        | zero => exact False.elim (hne rfl)
        | succ b' =>
          have hE0 : e = .terminal la pa := hEa
          subst hE0
          simp only [List.filterMap_cons, LedgerEvent24.nullifier?, List.nodup_cons] at hNd
          have hEb' : es[b']'(Nat.lt_of_succ_lt_succ hb) = .terminal lb pb := hEb
          intro hEq
          apply hNd.1
          rw [hEq]
          exact List.mem_filterMap.mpr ⟨es[b']'(Nat.lt_of_succ_lt_succ hb),
            List.getElem_mem _, by rw [hEb']; rfl⟩
      | succ a' =>
        cases b with
        | zero =>
          have hE0 : e = .terminal lb pb := hEb
          subst hE0
          simp only [List.filterMap_cons, LedgerEvent24.nullifier?, List.nodup_cons] at hNd
          have hEa' : es[a']'(Nat.lt_of_succ_lt_succ ha) = .terminal la pa := hEa
          intro hEq
          apply hNd.1
          rw [← hEq]
          exact List.mem_filterMap.mpr ⟨es[a']'(Nat.lt_of_succ_lt_succ ha),
            List.getElem_mem _, by rw [hEa']; rfl⟩
        | succ b' =>
          have hTail : (es.filterMap LedgerEvent24.nullifier?).Nodup := by
            cases e <;> simp only [List.filterMap_cons, LedgerEvent24.nullifier?, List.nodup_cons] at hNd
            · exact hNd
            · exact hNd
            · exact hNd.2
          exact ih hTail a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
            (fun h => hne (congrArg Nat.succ h)) la lb pa pb hEa hEb
  exact hMap events hNodup i j hi hj hNe l1 l2 pub1 pub2 h1 h2

/-- **Key Step 2 (NK)**: under `LedgerHypothesesNK` and `¬ SeqPoseidon2BreakNK`,
`spentNotesListNK events extW` has no duplicate entries (uses `WitnessedOwnerCompCollision`,
not `AuthDigestCR`). -/
theorem spentNotes_nodup_nk {events : List LedgerEvent24}
    {extW : Nat → Option SpendWitnessNK}
    (hHyp : LedgerHypothesesNK events extW)
    (hNoBreak : ¬ SeqPoseidon2BreakNK events extW) :
    (spentNotesListNK events extW).Nodup := by
  have hNoNote : ¬ SeqNoteCommitmentCollisionNK events extW := fun h => hNoBreak (Or.inr (Or.inl h))
  have hNoOwner : ¬ SeqOwnerCompCollisionNK events extW := fun h => hNoBreak (Or.inr (Or.inr (Or.inl h)))
  let entry : Nat → List (Digest24 × Nat) := fun i =>
    match (events[i]? : Option LedgerEvent24) with
    | some (.terminal _ pub) =>
        match extW i with
        | some w => [(inputCommitmentNK pub w, w.inputValue.val)]
        | none => []
    | _ => []
  have hDisj : ∀ (l : List Nat), l.Nodup → (∀ i ∈ l, i < events.length) → (l.flatMap entry).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons i is ih =>
      intro hNd hLt
      rw [List.nodup_cons] at hNd
      have hi : i < events.length := hLt i List.mem_cons_self
      have hTail := ih hNd.2 (fun j hj => hLt j (List.mem_cons_of_mem _ hj))
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, hTail, ?_⟩
      · unfold entry
        rw [List.getElem?_eq_getElem hi]
        cases events[i]'hi <;> simp
        rename_i lane pub
        cases extW i <;> simp
      · intro x hxI y hyTail hxy
        subst hxy
        obtain ⟨j, hjMem, hxJ⟩ := List.mem_flatMap.mp hyTail
        have hNe : i ≠ j := fun h => hNd.1 (h ▸ hjMem)
        have hj : j < events.length := hLt j (List.mem_cons_of_mem _ hjMem)
        unfold entry at hxI hxJ
        rw [List.getElem?_eq_getElem hi] at hxI
        rw [List.getElem?_eq_getElem hj] at hxJ
        cases hEi : events[i]'hi with
        | deposit _ _ _ _ _ => rw [hEi] at hxI; cases hxI
        | checkpoint _ => rw [hEi] at hxI; cases hxI
        | terminal li pubi =>
          rw [hEi] at hxI
          cases hWi : extW i with
          | none => rw [hWi] at hxI; cases hxI
          | some wi =>
            rw [hWi] at hxI
            cases hEj : events[j]'hj with
            | deposit _ _ _ _ _ => rw [hEj] at hxJ; cases hxJ
            | checkpoint _ => rw [hEj] at hxJ; cases hxJ
            | terminal lj pubj =>
              rw [hEj] at hxJ
              cases hWj : extW j with
              | none => rw [hWj] at hxJ; cases hxJ
              | some wj =>
                rw [hWj] at hxJ
                have hx1 : x = (inputCommitmentNK pubi wi, wi.inputValue.val) := List.mem_singleton.mp hxI
                have hx2 : x = (inputCommitmentNK pubj wj, wj.inputValue.val) := List.mem_singleton.mp hxJ
                have hCmEq : inputCommitmentNK pubi wi = inputCommitmentNK pubj wj :=
                  congrArg Prod.fst (hx1.symm.trans hx2)
                obtain ⟨wi', hWi', hRi⟩ := hHyp.hSpendValid i hi li pubi hEi
                obtain ⟨wj', hWj', hRj⟩ := hHyp.hSpendValid j hj lj pubj hEj
                have := Option.some.inj (hWi.symm.trans hWi'); subst this
                have := Option.some.inj (hWj.symm.trans hWj'); subst this
                have hPreEq : (⟨wi.owner, wi.inputValue, pubi.assetId, wi.salt⟩ : NotePreimage24) =
                    ⟨wj.owner, wj.inputValue, pubj.assetId, wj.salt⟩ := by
                  by_contra hPreNe
                  exact hNoNote ⟨_, mem_seqNotePreimagesNK_input hEi hWi,
                    _, mem_seqNotePreimagesNK_input hEj hWj, hPreNe, hCmEq⟩
                have hOwnEq : wi.owner = wj.owner := congrArg NotePreimage24.owner hPreEq
                have hSaltEq : wi.salt = wj.salt := congrArg NotePreimage24.salt hPreEq
                have hNfNe := nullifiers_distinct_at_nk hHyp.hNullifiersNodup hi hj hNe hEi hEj
                have hNkNe : wi.nk ≠ wj.nk := by
                  intro hNk
                  apply hNfNe
                  rw [← hRi.nullifierEq, ← hRj.nullifierEq, hNk, hSaltEq]
                exact hNoOwner ⟨(wi.sk, wi.nk), mem_seqSpendOwnersNK_terminal hEi hWi,
                  (wj.sk, wj.nk), mem_seqSpendOwnersNK_terminal hEj hWj,
                  fun hPair => hNkNe (Prod.mk.inj hPair).2, hOwnEq⟩
  exact hDisj (List.range events.length) List.nodup_range (fun _ h => List.mem_range.mp h)

/-- **Key Step 3 (NK)**: multiset containment `spentNotesNK events extW ≤ createdNotesNK events extW`. -/
theorem spentNotes_le_createdNotes_nk {events : List LedgerEvent24}
    {extW : Nat → Option SpendWitnessNK}
    (hHyp : LedgerHypothesesNK events extW)
    (hNoBreak : ¬ SeqPoseidon2BreakNK events extW) :
    spentNotesNK events extW ≤ createdNotesNK events extW := by
  have hNd : (spentNotesNK events extW).Nodup :=
    Multiset.coe_nodup.mpr (spentNotes_nodup_nk hHyp hNoBreak)
  rw [Multiset.le_iff_subset hNd]
  intro x hx
  have hxL : x ∈ spentNotesListNK events extW := Multiset.mem_coe.mp hx
  unfold spentNotesListNK at hxL
  obtain ⟨i, hiRange, hxI⟩ := List.mem_flatMap.mp hxL
  have hi : i < events.length := List.mem_range.mp hiRange
  rw [List.getElem?_eq_getElem hi] at hxI
  cases hEv : events[i]'hi with
  | deposit _ _ _ _ _ => rw [hEv] at hxI; cases hxI
  | checkpoint _ => rw [hEv] at hxI; cases hxI
  | terminal laneId pub =>
    rw [hEv] at hxI
    cases hW : extW i with
    | none => rw [hW] at hxI; cases hxI
    | some w =>
      rw [hW] at hxI
      rw [List.mem_singleton.mp hxI]
      exact spent_note_mem_createdNotes_nk hHyp hNoBreak hi hEv hW

private theorem notesValue24_depositNotes_nk (events : List LedgerEvent24) :
    notesValue24 (depositNotes24 opsNK events) = totalDeposited24 events := by
  unfold notesValue24 depositNotes24 totalDeposited24
  rw [Multiset.map_coe, Multiset.sum_coe]
  induction events with
  | nil => simp
  | cons e es ih =>
    cases e <;> simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ih, Nat.add_zero, Nat.zero_add]

theorem notesValue24_spentNotes_eq_nk {events : List LedgerEvent24}
    {extW : Nat → Option SpendWitnessNK}
    (hHyp : LedgerHypothesesNK events extW) :
    notesValue24 (spentNotesNK events extW) =
      totalWithdrawn24 events + totalFees24 events + notesValue24 (spendOutputNotesNK events extW) := by
  have hStep : ∀ (l : List Nat), (∀ i ∈ l, i < events.length) →
      ((l.flatMap fun i =>
        match (events[i]? : Option LedgerEvent24) with
        | some (.terminal _ pub) =>
            match extW i with | some w => [(inputCommitmentNK pub w, w.inputValue.val)] | none => []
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
        have hBal := hR.valueBalance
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
          have hVar := hR.withdrawalAmountEq hK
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
    unfold totalWithdrawn24; rw [hMapRange]
    congr 1; apply List.map_congr_left; intro i _
    cases events[i]? with | none => rfl | some e => cases e <;> rfl
  have hFee : totalFees24 events =
      ((List.range events.length).map fun i =>
        match (events[i]? : Option LedgerEvent24) with
        | some (.terminal _ pub) => pubFeeAmount24 pub | _ => 0).sum := by
    unfold totalFees24; rw [hMapRange]
    congr 1; apply List.map_congr_left; intro i _
    cases events[i]? with | none => rfl | some e => cases e <;> rfl
  unfold notesValue24 spentNotesNK spentNotesListNK spendOutputNotesNK
  rw [Multiset.map_coe, Multiset.sum_coe, Multiset.map_coe, Multiset.sum_coe, hWdr, hFee]
  exact hMain

private theorem notesValue24_add_nk (a b : Multiset (Digest24 × Nat)) :
    notesValue24 (a + b) = notesValue24 a + notesValue24 b := by
  unfold notesValue24; rw [Multiset.map_add, Multiset.sum_add]

/-- **Exact V2-PIN-8 split-key UTXO conservation**:
`totalDeposited24 events = totalWithdrawn24 events + totalFees24 events + unspentValueNK events extW`. -/
theorem utxo_conservation_exact_nk {events : List LedgerEvent24}
    {extW : Nat → Option SpendWitnessNK}
    (hHyp : LedgerHypothesesNK events extW)
    (hNoBreak : ¬ SeqPoseidon2BreakNK events extW) :
    totalDeposited24 events =
      totalWithdrawn24 events + totalFees24 events + unspentValueNK events extW := by
  have hLe := spentNotes_le_createdNotes_nk hHyp hNoBreak
  have hSplit : createdNotesNK events extW =
      spentNotesNK events extW + unspentNotesNK events extW := by
    unfold unspentNotesNK
    rw [add_comm]
    exact (tsub_add_cancel_of_le hLe).symm
  have hValSplit := congrArg notesValue24 hSplit
  rw [notesValue24_add_nk] at hValSplit
  unfold createdNotesNK at hValSplit
  rw [notesValue24_add_nk, notesValue24_depositNotes_nk, notesValue24_spentNotes_eq_nk hHyp] at hValSplit
  unfold unspentValueNK
  omega

/-- **No Unearned Payout (V2-PIN-8 split-key)**:
`totalWithdrawn24 events + totalFees24 events ≤ totalDeposited24 events`. -/
theorem no_unearned_payout_nk {events : List LedgerEvent24}
    {extW : Nat → Option SpendWitnessNK}
    (hHyp : LedgerHypothesesNK events extW)
    (hNoBreak : ¬ SeqPoseidon2BreakNK events extW) :
    totalWithdrawn24 events + totalFees24 events ≤ totalDeposited24 events := by
  have hEq := utxo_conservation_exact_nk hHyp hNoBreak
  omega

/-! ## 4. Pool execution runtime, markers, custody, and clock enforcement (reusing PIN-7 Pool proofs) -/

/-- Adopted Pool execution runtime for `GameNK`, mirroring `GenesisExecutedTraceRuntime`
on the unchanged V2-PIN-7 Pool ELF (`As2iGenesis24`, `PhysicalHistoryW24`, `AdoptedV1SdkRows24`). -/
structure PoolRuntimeNK {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (spec : VaultCustodySpec G.pool.pid) where
  sdk : AdoptedV1SdkRows24 G.pool.pid G.pool.sys G.pool.cb G.pool.rb G.pool.cl
  genesis : ∀ s, ∃ sPre,
    As2iGenesis24 G.pool.pid G.pool.sys spec G.pool.vault G.pool.cb G.pool.cl
      sPre (G.experiment.run s).initial
  history : ∀ s,
    PhysicalHistoryW24 G.pool.pid G.pool.sys spec G.pool.cb G.pool.cl
      (G.experiment.run s).initial (G.experiment.run s).final (G.experiment.run s).events
  authorisedOfSpend : ∀ s q, q ∈ G.experiment.spends s → ∃ i, G.experiment.authorised s q i

/-- **Proved nullifier marker uniqueness, monotonic retention, and freshness**
directly from `as2i_genesis_derives_all` + `physical_custody_w24`. -/
theorem markers_nk {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) {spec : VaultCustodySpec G.pool.pid}
    (rt : PoolRuntimeNK G spec) :
    ∀ s,
      ((G.experiment.spends s).map ident).Nodup ∧
      Keeps G.pool.pid (G.experiment.run s).initial (G.experiment.run s).final ∧
      (∀ q ∈ G.experiment.spends s,
        ¬ Spent G.pool.pid (G.experiment.run s).initial (ident q) ∧
          Spent G.pool.pid (G.experiment.run s).final (ident q)) := by
  intro s
  obtain ⟨sPre, hGen⟩ := rt.genesis s
  have hAll := as2i_genesis_derives_all (masterKey := G.pool.pid) rt.sdk hGen
  have hCust := physical_custody_w24 rt.sdk hAll.1 hAll.2.2.1 (rt.history s)
  exact ⟨hCust.unique, hCust.retained,
    fun q hq => ⟨hCust.fresh q hq, hCust.occupied q hq⟩⟩

/-- **Proved physical vault custody (native SOL and legacy SPL) with NK witness extraction**:
reuses `physical_custody_w24` and connects `extract_of_authorised_nk` to every vault outflow. -/
theorem physicalCustody_nk {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) {spec : VaultCustodySpec G.pool.pid}
    (rt : PoolRuntimeNK G spec) :
    ∀ s,
      spec.invariant (G.experiment.run s).final ∧
      cash G.pool.vault (G.experiment.run s).initial + ((G.experiment.run s).events.map incoming).sum ≤
        cash G.pool.vault (G.experiment.run s).final + ((G.experiment.run s).events.map outgoing).sum ∧
      (cash G.pool.vault (G.experiment.run s).final < cash G.pool.vault (G.experiment.run s).initial →
        ∃ q i, 0 < paid q.withdrawal + paid q.fee ∧
          G.experiment.authorised s q i ∧
          (¬ G.experiment.missed s → ∃ w, G.experiment.extracted s i w)) ∧
      ∀ profile release pool domain lane seq live pay,
        AspisV2.r1_pool_adapter_w24.binding_24 profile release pool domain lane seq live pay =
        AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain lane seq live
          (Aeneas.Std.Array.to_slice pay) := by
  intro s
  obtain ⟨sPre, hGen⟩ := rt.genesis s
  have hAll := as2i_genesis_derives_all (masterKey := G.pool.pid) rt.sdk hGen
  have hCust := physical_custody_w24 rt.sdk hAll.1 hAll.2.2.1 (rt.history s)
  have hVaultEq : G.pool.vault = spec.toVault := hAll.2.1
  refine ⟨hCust.invariant, ?_, ?_, ?_⟩
  · rw [hVaultEq]; exact hCust.balanceLe
  · intro hDrop
    rw [hVaultEq] at hDrop
    have hBal := hCust.balanceLe
    have hOutPos : 0 < ((G.experiment.run s).events.map outgoing).sum := by omega
    have hHasQ : ∃ q ∈ G.experiment.spends s, 0 < paid q.withdrawal + paid q.fee := by
      have hAux : ∀ (es : List Event), 0 < (es.map outgoing).sum →
          ∃ q ∈ logOf es, 0 < paid q.withdrawal + paid q.fee := by
        intro es
        induction es with
        | nil => intro h; simp at h
        | cons e es ih =>
          intro h
          simp only [List.map_cons, List.sum_cons] at h
          cases e with
          | init _ =>
            simp [outgoing] at h
            obtain ⟨q, hq, hp⟩ := ih h
            exact ⟨q, by simpa [logOf, queries] using hq, hp⟩
          | deposit _ =>
            simp [outgoing] at h
            obtain ⟨q, hq, hp⟩ := ih h
            exact ⟨q, by simpa [logOf, queries] using hq, hp⟩
          | spend q =>
            by_cases hq : 0 < paid q.withdrawal + paid q.fee
            · exact ⟨q, by simp [logOf, queries], hq⟩
            · simp only [outgoing] at h
              have hTail : 0 < (es.map outgoing).sum := by omega
              obtain ⟨q', hq', hp'⟩ := ih hTail
              exact ⟨q', by simp only [logOf, List.flatMap_cons, queries, List.singleton_append]; exact List.mem_cons_of_mem _ hq', hp'⟩
          | checkpoint =>
            simp [outgoing] at h
            obtain ⟨q, hq, hp⟩ := ih h
            exact ⟨q, by simpa [logOf, queries] using hq, hp⟩
      exact hAux (G.experiment.run s).events hOutPos
    obtain ⟨q, hqMem, hqPos⟩ := hHasQ
    obtain ⟨i, hAuth⟩ := rt.authorisedOfSpend s q hqMem
    exact ⟨q, i, hqPos, hAuth, fun hClean => extract_of_authorised_nk G hAuth hClean⟩
  · intro profile release pool domain lane seq live pay
    exact V2.Funds10.cross_crate_binding_24_eq profile release pool domain lane seq live pay

/-- **Proved Pool on-chain clock enforcement (directly from `Expiry6`)**:
every accepted `ASQ2` instruction at the Pool entrypoint satisfies `V2.Expiry6.NotExpired`. -/
theorem pool_clock_enforced_nk :
    ∀ {p : PK} {a : Slice AI} {ix : Slice U8},
      AspisV2Pool.processor.process_instruction p a ix = .ok (.Ok ()) →
      classifyPoolMagic ix = .asq2 →
      V2.Expiry6.NotExpired ix :=
  fun top magic => V2.Expiry6.process_instruction_asq2_not_expired top magic

/-- Every `processAtW24` Pool step records an accepted entrypoint run enforcing `NotExpired`
on every `ASQ2` spend. -/
theorem pool_processAtW24_clock_enforced_nk
    {p : PK} {v : Vault} {cb : PoolCellBytes24} {cl : PoolCellLamports24}
    {s t : PhysicalAccountState24} {e : Event}
    (run : processAtW24 p v cb cl s t e) :
    ∃ (a : Slice AI) (ix : Slice U8),
      AspisV2Pool.processor.process_instruction p a ix = .ok (.Ok ()) ∧
      (classifyPoolMagic ix = .asq2 → V2.Expiry6.NotExpired ix) :=
  V2.Expiry6.processAtW24_spend_not_expired run

/-! ## 5. Chronological conservation + vault custody fed by NK witness extraction (`by_stage_nk`) -/

/-- Chronological ledger + physical vault safety predicate for `ExperimentNK`:
exact UTXO conservation (`totalDeposited24 = totalWithdrawn24 + totalFees24 + unspentValueNK`),
no unearned payout (`totalWithdrawn24 + totalFees24 ≤ totalDeposited24`), and scaled
physical vault balance conservation. -/
def ChronoLedgerSafeNK {I V : Type} {h m n r L k : ℕ}
    (E : ExperimentNK I V h m n r L k) (spec : VaultCustodySpec E.game.pool.pid)
    (events : List LedgerEvent24) (offers : Nat → Option (Fin k))
    (s : V2.Compose.Sample (SeedsNK n) h L) : Prop :=
  totalDeposited24 events =
    totalWithdrawn24 events + totalFees24 events + unspentValueNK events (E.derivedExtWNK s offers) ∧
  totalWithdrawn24 events + totalFees24 events ≤ totalDeposited24 events ∧
  cash E.game.pool.vault (E.run s).initial + totalDeposited24 events * spec.unitScale ≤
    cash E.game.pool.vault (E.run s).final + (totalWithdrawn24 events + totalFees24 events) * spec.unitScale ∧
  cash E.game.pool.vault (E.run s).initial ≤
    cash E.game.pool.vault (E.run s).final + totalDeposited24 events * spec.unitScale

/-- Chronological conservation failure event on `E.law`. -/
def chronoFailureNK {I V : Type} {h m n r L k : ℕ}
    (E : ExperimentNK I V h m n r L k) (spec : VaultCustodySpec E.game.pool.pid)
    (events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24)
    (offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k))
    (s : V2.Compose.Sample (SeedsNK n) h L) : Prop :=
  ¬ ChronoLedgerSafeNK E spec (events s) (offers s) s

/-- Ordered ledger context connecting the physical Pool history to `LedgerEvent24` and
bounding the 5-game Poseidon2-24 break probability by `epsP2Coll24Real (external + reserveWork)`.
Notice: `hSpendValid` is NOT assumed here — it is DERIVED from `¬ G.experiment.starkFailure s`
and `terminalOfferMatch` via `ExperimentNK.derivedExtWNK_valid`! -/
structure GenesisOrderedNoteContextNK {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (spec : VaultCustodySpec G.pool.pid)
    (events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24)
    (offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k))
    (external reserveWork : ℕ) : Prop where
  /-- Physical incoming transfers match deposited note values scaled by `spec.unitScale`. -/
  incomingEq : ∀ s, ((G.experiment.run s).events.map incoming).sum =
    totalDeposited24 (events s) * spec.unitScale
  /-- Physical outgoing transfers match withdrawn + fee values scaled by `spec.unitScale`. -/
  outgoingEq : ∀ s, ((G.experiment.run s).events.map outgoing).sum =
    (totalWithdrawn24 (events s) + totalFees24 (events s)) * spec.unitScale
  /-- Committed ledger nullifiers inject into the physical Pool spend nullifier markers. -/
  nullifierInjective : ∀ s, (ledgerNullifiers24 (events s)).Nodup
  /-- Every terminal event anchors to a strictly earlier checkpoint of authentic prior leaves. -/
  authenticAnchors : ∀ s (i : Nat) (hi : i < (events s).length) (laneId : Fin 8) (pub : PublicPayment24),
    (events s)[i]'hi = .terminal laneId pub →
    ∃ (cIdx : Nat) (hc : cIdx < i) (laneLeaves : Fin 8 → List Digest24),
      (events s)[cIdx]'(Nat.lt_trans hc hi) = .checkpoint laneLeaves ∧
      pub.anchorRoot = forestGlobalRoot opsNK.nodeCompress zeroDigest24 laneLeaves ∧
      ∀ (lane : Fin 8) (leaf : Digest24), leaf ∈ laneLeaves lane →
        ∃ (eIdx : Nat) (he : eIdx < cIdx),
          ((events s)[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hi))).pairLeaf opsNK = some leaf
  /-- Every terminal ledger event corresponds to an authorised settled spend in `G.experiment.spends s`
  whose validated offer payment matches `pub` (so on any non-failing trace, `derivedExtWNK` supplies
  a valid `SpendRelationNK pub w`). -/
  terminalOfferMatch : ∀ s (i : Nat) (hi : i < (events s).length) (laneId : Fin 8) (pub : PublicPayment24),
    (events s)[i]'hi = .terminal laneId pub →
    ∃ (slot : Fin k) (q : V2.Funds10.Query)
      (hVal : Payment.validate (G.experiment.offer s slot).pay = some (G.experiment.offer s slot).pay.toStatement),
      offers s i = some slot ∧
      q ∈ G.experiment.spends s ∧
      G.experiment.authorised s q slot ∧
      V2Model.B3.publicPaymentOfValidated (G.experiment.offer s slot).pay
        (G.experiment.offer s slot).pay.toStatement hVal = pub
  /-- Quantitative 5-game Option B3 / split-key Poseidon2-24 collision and zero-preimage bound
  (`epsP2Coll24Real (external + reserveWork)`). -/
  p2Bound :
    mass G.experiment.law (fun s =>
      SeqPoseidon2BreakNK (events s) (G.experiment.derivedExtWNK s (offers s))) ≤
      epsP2Coll24Real (external + reserveWork)

/-- **Deterministic bridge**: on any sample `s` with neither a clean-trace miss (`¬ missed s`)
nor a sequence-local Poseidon2-24 break (`¬ SeqPoseidon2BreakNK`), the NK experiment satisfies
full chronological UTXO and physical vault conservation (`ChronoLedgerSafeNK`). -/
theorem ordered_utxo_and_vault_conservation_nk {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) {spec : VaultCustodySpec G.pool.pid}
    {events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k)}
    {external reserveWork : ℕ}
    (rt : PoolRuntimeNK G spec)
    (ctx : GenesisOrderedNoteContextNK G spec events offers external reserveWork)
    {s : V2.Compose.Sample (SeedsNK n) h L}
    (hClean : ¬ G.experiment.missed s)
    (hNoP2 : ¬ SeqPoseidon2BreakNK (events s) (G.experiment.derivedExtWNK s (offers s))) :
    ChronoLedgerSafeNK G.experiment spec (events s) (offers s) s := by
  have hHyp : LedgerHypothesesNK (events s) (G.experiment.derivedExtWNK s (offers s)) := by
    refine ⟨?_, ctx.nullifierInjective s, ctx.authenticAnchors s⟩
    intro i hi laneId pub hEv
    obtain ⟨slot, q, hVal, hOff, _, hAuth, hPubEq⟩ := ctx.terminalOfferMatch s i hi laneId pub hEv
    have hEx : ∃ w, G.experiment.extracted s slot w := extract_of_authorised_nk G hAuth hClean
    obtain ⟨sw, hSw, hSp⟩ := G.experiment.derivedExtWNK_valid hOff hVal hEx
    rw [hPubEq] at hSp
    exact ⟨sw, hSw, hSp.1⟩
  have hExact := utxo_conservation_exact_nk hHyp hNoP2
  have hNoUnearned := no_unearned_payout_nk hHyp hNoP2
  have hCust := (physicalCustody_nk G rt s).2.1
  rw [ctx.incomingEq s, ctx.outgoingEq s] at hCust
  have hScaled : (totalWithdrawn24 (events s) + totalFees24 (events s)) * spec.unitScale ≤
      totalDeposited24 (events s) * spec.unitScale :=
    Nat.mul_le_mul_right spec.unitScale hNoUnearned
  have hInitLeFinal : cash G.pool.vault (G.experiment.run s).initial ≤
      cash G.pool.vault (G.experiment.run s).final := by
    have h1 : cash G.pool.vault (G.experiment.run s).initial + totalDeposited24 (events s) * spec.unitScale ≤
        cash G.pool.vault (G.experiment.run s).final + totalDeposited24 (events s) * spec.unitScale :=
      le_trans hCust (Nat.add_le_add_left hScaled _)
    exact Nat.le_of_add_le_add_right h1
  exact ⟨hExact, hNoUnearned, hCust, Nat.le_trans hInitLeFinal (Nat.le_add_right _ _)⟩

/-- **Proved staged soundness and chronological conservation on `G.experiment.law` (`by_stage_nk`)**:
proves both the STARK soundness bound `≤ errorNK Q k L` and the chronological UTXO + physical
vault conservation bound `≤ errorNK Q k L + epsP2Coll24Real (external + reserveWork)`. -/
theorem by_stage_nk {I V : Type} {h m n r L k Q : ℕ}
    (G : GameNK I V h m n r L k) {spec : VaultCustodySpec G.pool.pid}
    {events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k)}
    {external reserveWork : ℕ}
    (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L Q k)
    (rt : PoolRuntimeNK G spec)
    (ctx : GenesisOrderedNoteContextNK G spec events offers external reserveWork) :
    mass G.experiment.law G.experiment.starkFailure ≤ (errorNK Q k L : ℝ) ∧
    mass G.experiment.law (chronoFailureNK G.experiment spec events offers) ≤
      (errorNK Q k L : ℝ) + epsP2Coll24Real (external + reserveWork) := by
  have hStark := starkFailure_le_nk G fits rt.authorisedOfSpend
  have hMissed := missed_le_nk G fits
  have hChrono : mass G.experiment.law (chronoFailureNK G.experiment spec events offers) ≤
      mass G.experiment.law G.experiment.missed +
        mass G.experiment.law (fun s => SeqPoseidon2BreakNK (events s) (G.experiment.derivedExtWNK s (offers s))) := by
    have hSub : ∀ s, chronoFailureNK G.experiment spec events offers s →
        G.experiment.missed s ∨ SeqPoseidon2BreakNK (events s) (G.experiment.derivedExtWNK s (offers s)) := by
      intro s hFail
      by_contra hNeither
      push Not at hNeither
      exact hFail (ordered_utxo_and_vault_conservation_nk G rt ctx hNeither.1 hNeither.2)
    refine le_trans (V2.SimSound.yes_pure_decide_le G.experiment.law _ _ hSub) ?_
    have hOr := V2.SimSound.yes_map_or_le G.experiment.law G.experiment.missed
      (fun s => SeqPoseidon2BreakNK (events s) (G.experiment.derivedExtWNK s (offers s)))
    refine (le_of_eq ?_).trans hOr
    congr 2
    funext s
    exact decide_eq_decide.mpr Iff.rfl
  exact ⟨hStark, hChrono.trans (add_le_add hMissed ctx.p2Bound)⟩

/-- **Single-submission (`Q = 0, k = 1, L ≤ 1369`) staged soundness and conservation** strictly
below `2^-133` and `2^-133 + epsP2Coll24Real (external + reserveWork)` without grinding. -/
theorem by_stage_single_nk {I V : Type} {h m r L : ℕ}
    (G : GameNK I V h m 1 r L 1) {spec : VaultCustodySpec G.pool.pid}
    {events : V2.Compose.Sample (SeedsNK 1) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK 1) h L → Nat → Option (Fin 1)}
    {external reserveWork : ℕ}
    (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L 0 1)
    (rt : PoolRuntimeNK G spec)
    (ctx : GenesisOrderedNoteContextNK G spec events offers external reserveWork) :
    mass G.experiment.law G.experiment.starkFailure < 1 / (2 : ℝ) ^ 133 ∧
    mass G.experiment.law (chronoFailureNK G.experiment spec events offers) <
      1 / (2 : ℝ) ^ 133 + epsP2Coll24Real (external + reserveWork) := by
  have hLen : L ≤ 1369 := by
    have hf := (fits (Classical.arbitrary _) (Classical.arbitrary _)).1
    omega
  have hErr : (errorNK 0 1 L : ℝ) < 1 / (2 : ℝ) ^ 133 := by
    have hq := errorNK_single hLen
    have hcast : (errorNK 0 1 L : ℝ) < ((V2.Sound.unit133 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [V2.Sound.unit133, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hcast
  obtain ⟨hS, hC⟩ := by_stage_nk G fits rt ctx
  exact ⟨hS.trans_lt hErr, by linarith⟩

#print axioms pairHash_eq_pairLeafCompress24
#print axioms fold_eq_pairLeafFold24
#print axioms utxo_conservation_exact_nk
#print axioms no_unearned_payout_nk
#print axioms markers_nk
#print axioms physicalCustody_nk
#print axioms pool_clock_enforced_nk
#print axioms ordered_utxo_and_vault_conservation_nk
#print axioms by_stage_nk
#print axioms by_stage_single_nk
end V2Model.NK.Chrono
