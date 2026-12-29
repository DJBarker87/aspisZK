/-
Copyright (c) 2026 Aspis Contributors.
Model-level D1 salt-derivation history, nullifier uniqueness, unique note
consumption, pair-leaf occupancy, and chronological value conservation for the
split nullifier key circuit (V2-PIN-8, docs/v2-128/NKSPLIT.md).

Key structural change relative to B3:
  - In B3, a single secret `sk` entered both `owner = H(sk)` and
    `nf = H(sk, salt)` and `d1(isRec, sk, salt)`.
  - In V2-PIN-8, `ak = authDigest sk`, `owner = splitOwner ak nk`,
    `nf = nullifierNK nk salt`, and `d1NK isRec nk salt = FG.d1 isRec nk salt`.
  - Unique note consumption therefore reduces to `NoteCommitCollisionNK ∨
    WitnessedOwnerCompCollision` (without requiring `AuthDigestCR`): if two
    distinct settled spends consume the same note commitment and publish
    distinct nullifiers, then either their note commitments collided or they
    share `(owner, salt)` while differing in `nk`, which directly yields a
    witnessed collision on `splitOwner` (`WitnessedOwnerCompCollision`).
-/
import nkmodel.Primitives
import nkmodel.Extract
import nkmodel.Complete

noncomputable section
namespace V2Model.NK.History

open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2Model.B3 V2Model.NK

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Explicit Poseidon2 collision predicates for the split-key ledger -/

/-- Collision in the split-key salt family (`depositSalt` vs `d1NK`, or distinct
`d1NK` branches/inputs). Mirrors `SaltFamilyCR_24` with `nk` in the D1 slot. -/
inductive SaltFamilyCollisionNK : Prop
  /-- Two distinct deposit coordinates `(lane, seq)` yield the same salt. -/
  | depositDeposit (l₁ l₂ : Nat) (s₁ s₂ : Nat) :
      (l₁, s₁) ≠ (l₂, s₂) →
      v2FaerieSaltSpec.depositSalt l₁ s₁ = v2FaerieSaltSpec.depositSalt l₂ s₂ →
      SaltFamilyCollisionNK
  /-- A deposit salt collides with a D1 spend-derived salt (`change` or `recipient`). -/
  | depositD1 (l s : Nat) (isRec : Bool) (nk salt : Digest24) :
      v2FaerieSaltSpec.depositSalt l s = d1NK isRec nk salt →
      SaltFamilyCollisionNK
  /-- Two distinct D1 derivations `(isRec, nk, salt)` yield the same salt. -/
  | d1D1 (b₁ b₂ : Bool) (nk₁ salt₁ nk₂ salt₂ : Digest24) :
      (b₁, nk₁, salt₁) ≠ (b₂, nk₂, salt₂) →
      d1NK b₁ nk₁ salt₁ = d1NK b₂ nk₂ salt₂ →
      SaltFamilyCollisionNK

/-- Collision in the split-key nullifier hash `nullifierNK nk salt`. -/
def NullifierCollisionNK (nk₁ salt₁ nk₂ salt₂ : Digest24) : Prop :=
  (nk₁, salt₁) ≠ (nk₂, salt₂) ∧ nullifierNK nk₁ salt₁ = nullifierNK nk₂ salt₂

/-- Collision in the 4-argument Poseidon2 note commitment `noteCommitment`. -/
def NoteCommitCollisionNK (o₁ : Digest24) (v₁ : ℕ) (a₁ : M24) (s₁ : Digest24)
    (o₂ : Digest24) (v₂ : ℕ) (a₂ : M24) (s₂ : Digest24) : Prop :=
  (o₁, v₁, a₁, s₁) ≠ (o₂, v₂, a₂, s₂) ∧
    modelPoseidon24Ops.noteCommitment o₁ v₁ a₁ s₁ =
    modelPoseidon24Ops.noteCommitment o₂ v₂ a₂ s₂

/-- Any collision in the split-key note commitment or witnessed owner compression. -/
def ConsumptionBreakNK : Prop :=
  (∃ o₁ v₁ a₁ s₁ o₂ v₂ a₂ s₂, NoteCommitCollisionNK o₁ v₁ a₁ s₁ o₂ v₂ a₂ s₂) ∨
  (∃ p, WitnessedOwnerCompCollision p)

/-! ## 2. Split-key ledger history and D1 salt uniqueness -/

/-- A deposit entry in the split-key model ledger. -/
structure DepositEntryNK where
  lane : Nat
  seq : Nat
  owner : Digest24
  value : Nat
  asset : M24

/-- Derived salt and note commitment of a deposit entry. -/
def DepositEntryNK.salt (d : DepositEntryNK) : Digest24 :=
  v2FaerieSaltSpec.depositSalt d.lane d.seq

def DepositEntryNK.commitment (d : DepositEntryNK) : Digest24 :=
  modelPoseidon24Ops.noteCommitment d.owner d.value d.asset d.salt

/-- A settled spend entry in the split-key model ledger. -/
structure SpendEntryNK where
  pub : PublicPayment24
  wit : SpendWitnessNK

/-- Input commitment consumed by a settled spend entry. -/
def SpendEntryNK.inputCm (e : SpendEntryNK) : Digest24 :=
  inputCommitmentNK e.pub e.wit

/-- Output pair leaf committed by a settled spend entry. -/
def SpendEntryNK.outputPair (e : SpendEntryNK) : PairLeafB3 :=
  match e.pub.recipientCommitment with
  | some recCm => ⟨recCm, e.pub.changeCommitment, true⟩
  | none => ⟨e.pub.changeCommitment, zeroDigest24, false⟩

/-- Model-level split-key ledger recording deposits and settled spends. -/
structure LedgerNK where
  deposits : List DepositEntryNK
  spends : List SpendEntryNK

/-- Validity invariants of a settled split-key ledger:
1. Deposit `(lane, seq)` coordinates are unique (enforced by lane sequence counter).
2. Every settled spend satisfies `SpendNK e.pub e.wit` (separate `sk, nk`, D1 salts).
3. Settled spends publish pairwise distinct nullifiers (enforced by nullifier PDAs). -/
structure LedgerValidNK (L : LedgerNK) : Prop where
  depositsDistinct :
    ∀ i j : Fin L.deposits.length, i ≠ j →
      ((L.deposits.get i).lane, (L.deposits.get i).seq) ≠
      ((L.deposits.get j).lane, (L.deposits.get j).seq)
  spendsValid :
    ∀ i : Fin L.spends.length, SpendNK (L.spends.get i).pub (L.spends.get i).wit
  spendsDistinctNullifiers :
    ∀ i j : Fin L.spends.length, i ≠ j →
      (L.spends.get i).pub.nullifier ≠ (L.spends.get j).pub.nullifier

/-- Origin tag for every note created in a split-key ledger `L`. -/
inductive NoteOriginNK (L : LedgerNK)
  | deposit (i : Fin L.deposits.length)
  | spendOutput (i : Fin L.spends.length) (isRec : Bool)
      (hRec : isRec = true → (L.spends.get i).pub.kind = .privateTransfer)

/-- Underlying equality predicate on origins (ignoring proof irrelevance of `hRec`). -/
def NoteOriginNK.tag {L : LedgerNK} : NoteOriginNK L → Sum (Fin L.deposits.length) (Fin L.spends.length × Bool)
  | .deposit i => Sum.inl i
  | .spendOutput i b _ => Sum.inr (i, b)

/-- Salt of any created note origin in `L`. -/
def NoteOriginNK.salt {L : LedgerNK} : NoteOriginNK L → Digest24
  | .deposit i => (L.deposits.get i).salt
  | .spendOutput i false _ => (L.spends.get i).wit.changeSalt
  | .spendOutput i true _ => (L.spends.get i).wit.recipientSalt

/-- Every spend output origin derives its salt via `d1NK` from `(e.wit.nk, e.wit.salt)`. -/
theorem spendOutput_salt_eq_d1NK {L : LedgerNK} (hv : LedgerValidNK L)
    (i : Fin L.spends.length) (b : Bool)
    (hRec : b = true → (L.spends.get i).pub.kind = .privateTransfer) :
    (NoteOriginNK.spendOutput i b hRec).salt =
      d1NK b (L.spends.get i).wit.nk (L.spends.get i).wit.salt := by
  obtain ⟨_, hChg, hRecS⟩ := hv.spendsValid i
  cases b with
  | false => exact hChg
  | true => exact hRecS (hRec rfl)

/-- **D1 salt uniqueness for split nullifier keys**: in any valid split-key ledger `L`,
two distinct note origins with equal salts yield an explicit `SaltFamilyCollisionNK`.
Notably, because `spendsDistinctNullifiers` forbids two distinct spends from sharing
the same `(nk, salt)` pair, D1 output collisions across distinct spends always have
distinct `(nk, salt)` inputs. -/
theorem d1_salt_collision_of_equal_nk {L : LedgerNK} (hv : LedgerValidNK L)
    (o₁ o₂ : NoteOriginNK L) (hne : o₁.tag ≠ o₂.tag) (heq : o₁.salt = o₂.salt) :
    SaltFamilyCollisionNK := by
  cases o₁ with
  | deposit i₁ =>
    cases o₂ with
    | deposit i₂ =>
      have hi : i₁ ≠ i₂ := fun h => hne (by simp [NoteOriginNK.tag, h])
      exact .depositDeposit _ _ _ _ (hv.depositsDistinct i₁ i₂ hi) heq
    | spendOutput j₂ b₂ hr₂ =>
      rw [spendOutput_salt_eq_d1NK hv j₂ b₂ hr₂] at heq
      exact .depositD1 _ _ b₂ _ _ heq
  | spendOutput i₁ b₁ hr₁ =>
    cases o₂ with
    | deposit j₂ =>
      rw [spendOutput_salt_eq_d1NK hv i₁ b₁ hr₁] at heq
      exact .depositD1 _ _ b₁ _ _ heq.symm
    | spendOutput j₂ b₂ hr₂ =>
      rw [spendOutput_salt_eq_d1NK hv i₁ b₁ hr₁, spendOutput_salt_eq_d1NK hv j₂ b₂ hr₂] at heq
      by_cases hij : i₁ = j₂
      · subst hij
        have hb : b₁ ≠ b₂ := fun h => hne (by simp [NoteOriginNK.tag, h])
        exact .d1D1 b₁ b₂ _ _ _ _ (fun h => hb (Prod.mk.inj h).1) heq
      · have hpair : ((L.spends.get i₁).wit.nk, (L.spends.get i₁).wit.salt) ≠
            ((L.spends.get j₂).wit.nk, (L.spends.get j₂).wit.salt) := by
          intro hp
          have hnk := (Prod.mk.inj hp).1
          have hslt := (Prod.mk.inj hp).2
          have hnf₁ := (hv.spendsValid i₁).1.nullifierEq
          have hnf₂ := (hv.spendsValid j₂).1.nullifierEq
          apply hv.spendsDistinctNullifiers i₁ j₂ hij
          rw [← hnf₁, ← hnf₂, hnk, hslt]
        exact .d1D1 b₁ b₂ _ _ _ _ (fun h => hpair (Prod.mk.inj h).2) heq

/-- Corollary: absent `SaltFamilyCollisionNK`, distinct created note origins carry
strictly distinct salts. -/
theorem d1_salt_unique_nk {L : LedgerNK} (hv : LedgerValidNK L)
    (hNoSalt : ¬ SaltFamilyCollisionNK)
    (o₁ o₂ : NoteOriginNK L) (hne : o₁.tag ≠ o₂.tag) :
    o₁.salt ≠ o₂.salt :=
  fun heq => hNoSalt (d1_salt_collision_of_equal_nk hv o₁ o₂ hne heq)

/-- **Nullifier collision from distinct created notes**: if two distinct created note
origins in `L` yield equal nullifiers under any pair of nullifier keys `(nk₁, nk₂)`,
then either their salts collided (`SaltFamilyCollisionNK`) or `(nk₁, salt₁)` and
`(nk₂, salt₂)` collide under `nullifierNK` (`NullifierCollisionNK`). -/
theorem nullifier_collision_of_distinct_origins_nk {L : LedgerNK} (hv : LedgerValidNK L)
    (o₁ o₂ : NoteOriginNK L) (hne : o₁.tag ≠ o₂.tag) (nk₁ nk₂ : Digest24)
    (hNf : nullifierNK nk₁ o₁.salt = nullifierNK nk₂ o₂.salt) :
    SaltFamilyCollisionNK ∨ NullifierCollisionNK nk₁ o₁.salt nk₂ o₂.salt := by
  by_cases hs : o₁.salt = o₂.salt
  · exact Or.inl (d1_salt_collision_of_equal_nk hv o₁ o₂ hne hs)
  · exact Or.inr ⟨fun h => hs (Prod.mk.inj h).2, hNf⟩

/-! ## 3. Unique note consumption under split nullifier keys -/

/-- **Unique note consumption for V2-PIN-8**: if two distinct settled spends `i ≠ j`
in a valid split-key ledger consume the same input note commitment, they produce an
explicit `ConsumptionBreakNK` (`NoteCommitCollisionNK ∨ WitnessedOwnerCompCollision`).
No `AuthDigestCR` assumption is required: equal `(owner, salt)` with unequal
nullifiers forces `nk_i ≠ nk_j`, which directly triggers `WitnessedOwnerCompCollision`. -/
theorem unique_note_consumption_nk {L : LedgerNK} (hv : LedgerValidNK L)
    (i j : Fin L.spends.length) (hne : i ≠ j)
    (hSameCm : (L.spends.get i).inputCm = (L.spends.get j).inputCm) :
    ConsumptionBreakNK := by
  let ei := L.spends.get i
  let ej := L.spends.get j
  have hVi := (hv.spendsValid i).1
  have hVj := (hv.spendsValid j).1
  by_cases hTup :
      (ei.wit.owner, ei.wit.inputValue.val, ei.pub.assetId, ei.wit.salt) =
      (ej.wit.owner, ej.wit.inputValue.val, ej.pub.assetId, ej.wit.salt)
  · -- Same (owner, val, asset, salt): distinct nullifiers force nk_i ≠ nk_j
    have hOwn : ei.wit.owner = ej.wit.owner := (Prod.mk.inj hTup).1
    have hSalt : ei.wit.salt = ej.wit.salt := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hTup).2).2).2
    have hNkNe : ei.wit.nk ≠ ej.wit.nk := by
      intro hNk
      apply hv.spendsDistinctNullifiers i j hne
      rw [← hVi.nullifierEq, ← hVj.nullifierEq, hNk, hSalt]
    right
    refine ⟨((ei.wit.sk, ei.wit.nk), (ej.wit.sk, ej.wit.nk)), ?_, hOwn⟩
    intro hPair
    exact hNkNe (Prod.mk.inj hPair).2
  · -- Distinct commitment inputs with equal digest: NoteCommitCollisionNK
    left
    exact ⟨ei.wit.owner, ei.wit.inputValue.val, ei.pub.assetId, ei.wit.salt,
      ej.wit.owner, ej.wit.inputValue.val, ej.pub.assetId, ej.wit.salt, hTup, hSameCm⟩

/-- Corollary: absent `ConsumptionBreakNK`, the list of consumed input commitments
across all settled spends in a valid split-key ledger has no duplicates (`Nodup`). -/
theorem spent_inputs_nodup_nk {L : LedgerNK} (hv : LedgerValidNK L)
    (hNoBreak : ¬ ConsumptionBreakNK) :
    (L.spends.map SpendEntryNK.inputCm).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j hij
  by_contra hne
  have hi' : (L.spends.map SpendEntryNK.inputCm).get i =
      (L.spends.get ⟨i.val, by simpa using i.isLt⟩).inputCm := by simp
  have hj' : (L.spends.map SpendEntryNK.inputCm).get j =
      (L.spends.get ⟨j.val, by simpa using j.isLt⟩).inputCm := by simp
  rw [hi', hj'] at hij
  exact hNoBreak (unique_note_consumption_nk hv
    ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩
    (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hij)

/-! ## 4. Pair-leaf occupancy and model-level chronological conservation -/

/-- Hash of a model pair leaf (`pairHash`). -/
def pairDigestNK (p : PairLeafB3) : Digest24 :=
  pairHash p.secondOccupied p.firstCommitment p.secondCommitment

/-- Child commitment selected by slot bit `slot` (`false` = first, `true` = second). -/
def pairChildNK (p : PairLeafB3) (slot : Bool) : Digest24 :=
  if slot then p.secondCommitment else p.firstCommitment

/-- A digest opens as a Poseidon2 note commitment. -/
def OpensNoteNK (cm : Digest24) : Prop :=
  ∃ owner val asset salt, modelPoseidon24Ops.noteCommitment owner val asset salt = cm

/-- A pair leaf is witnessed when at least one of its slots opens as a note commitment. -/
def WitnessedPairNK (p : PairLeafB3) : Prop :=
  ∃ slot : Bool, OpensNoteNK (pairChildNK p slot)

/-- Model-level witnessed pair-leaf collision resistance on `seen`. -/
def PairLeafCRNK (seen : List PairLeafB3) : Prop :=
  ∀ x ∈ seen, ∀ y ∈ seen, WitnessedPairNK x → WitnessedPairNK y →
    pairDigestNK x = pairDigestNK y → x = y

/-- Model-level witnessed pair-leaf zero-preimage resistance on `seen`. -/
def PairLeafZeroPreimageNK (seen : List PairLeafB3) : Prop :=
  ∀ x ∈ seen, WitnessedPairNK x → pairDigestNK x ≠ zeroDigest24

/-- Opening of a pair leaf selected during a spend (`SpendRelationNK.selectedOccupancy`
provides `allowed`). -/
structure PairOpeningNK where
  pair : PairLeafB3
  slot : Bool
  childOpens : OpensNoteNK (pairChildNK pair slot)
  allowed : slot = true → pair.secondOccupied = true

/-- A pair opening is historical relative to `seen` pair leaves and `created` note
commitments if its pair lies in `seen` and its digest is either the empty-slot
zero digest or matches a witnessed pair leaf in `seen` whose occupied slots lie
in `created`. -/
def HistoricalPairNK (seen : List PairLeafB3) (created : List Digest24) (o : PairOpeningNK) : Prop :=
  o.pair ∈ seen ∧ (pairDigestNK o.pair = zeroDigest24 ∨
    ∃ x ∈ seen, WitnessedPairNK x ∧ pairDigestNK x = pairDigestNK o.pair ∧
      x.firstCommitment ∈ created ∧
      (x.secondOccupied = true → x.secondCommitment ∈ created))

/-- Every historical split-key spend selects a previously created note commitment,
under `PairLeafCRNK` and `PairLeafZeroPreimageNK`. -/
theorem selected_created_nk {seen : List PairLeafB3} {created : List Digest24} {o : PairOpeningNK}
    (cr : PairLeafCRNK seen) (nz : PairLeafZeroPreimageNK seen)
    (past : HistoricalPairNK seen created o) :
    pairChildNK o.pair o.slot ∈ created := by
  have wit : WitnessedPairNK o.pair := ⟨o.slot, o.childOpens⟩
  obtain ⟨hmem, hempty | ⟨x, hxmem, hxw, hxdig, hfirst, hsecond⟩⟩ := past
  · exact False.elim (nz o.pair hmem wit hempty)
  · have heq := cr o.pair hmem x hxmem wit hxw hxdig.symm
    cases hs : o.slot with
    | false =>
      simpa [pairChildNK, hs, heq] using hfirst
    | true =>
      have hocc := o.allowed hs
      rw [heq] at hocc
      simpa [pairChildNK, hs, heq] using hsecond hocc

/-- Construct the `PairOpeningNK` directly from any valid split-key spend `SpendRelationNK`. -/
def pairOpeningOfSpendNK {pub : PublicPayment24} {w : SpendWitnessNK}
    (hRel : SpendRelationNK pub w) : PairOpeningNK where
  pair := w.pair
  slot := (w.path 0).1
  childOpens := by
    refine ⟨w.owner, w.inputValue.val, pub.assetId, w.salt, ?_⟩
    simpa [pairChildNK, PairLeafB3.selectedCommitment, inputCommitmentNK] using
      hRel.selectedMatchesInput.symm
  allowed := hRel.selectedOccupancy

/-- **Model-level chronological note and value conservation for V2-PIN-8**:
in a valid split-key ledger `L` with historical pair leaves (`HistoricalPairNK`),
under `PairLeafCRNK`, `PairLeafZeroPreimageNK`, and `¬ ConsumptionBreakNK`:
1. Every consumed input commitment is a distinct element of `created`.
2. There exists a multiset `remaining` of unspent created commitments such that
   `created = inputs + remaining` as multisets.
3. The sum of remaining unspent note values equals total deposits minus total
   withdrawn amounts and fees (exact pool value conservation). -/
theorem model_conservation_nk {L : LedgerNK} (hv : LedgerValidNK L)
    (seen : List PairLeafB3) (created : List Digest24) (valOf : Digest24 → ℕ)
    (cr : PairLeafCRNK seen) (nz : PairLeafZeroPreimageNK seen)
    (hNoBreak : ¬ ConsumptionBreakNK)
    (hHist : ∀ i : Fin L.spends.length,
      HistoricalPairNK seen created (pairOpeningOfSpendNK (hv.spendsValid i).1))
    (hValIn : ∀ i : Fin L.spends.length,
      valOf (L.spends.get i).inputCm = (L.spends.get i).wit.inputValue.val)
    (hIssued :
      (created.map valOf).sum =
        (L.deposits.map DepositEntryNK.value).sum +
        (L.spends.map fun e =>
          (if e.pub.kind = .privateTransfer then e.wit.outputValue.val else 0) +
          e.wit.changeValue.val).sum) :
    ∃ remaining : Multiset Digest24,
      (created : Multiset Digest24) =
        ((L.spends.map SpendEntryNK.inputCm : List Digest24) : Multiset Digest24) + remaining ∧
      (L.deposits.map DepositEntryNK.value).sum =
        (L.spends.map fun e =>
          (if e.pub.kind = .withdrawal then e.wit.outputValue.val else 0) +
          e.pub.feeAmount.val).sum +
        (remaining.map valOf).sum := by
  have hNodup : (L.spends.map SpendEntryNK.inputCm).Nodup :=
    spent_inputs_nodup_nk hv hNoBreak
  have hSub : ((L.spends.map SpendEntryNK.inputCm : List Digest24) : Multiset Digest24) ≤
      (created : Multiset Digest24) := by
    refine (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hNodup)).mpr ?_
    intro cm hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (show cm ∈ L.spends.map SpendEntryNK.inputCm from hmem)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    have hsel := selected_created_nk cr nz (hHist i)
    have heq : pairChildNK (pairOpeningOfSpendNK (hv.spendsValid i).1).pair
        (pairOpeningOfSpendNK (hv.spendsValid i).1).slot = (L.spends.get i).inputCm :=
      (hv.spendsValid i).1.selectedMatchesInput
    exact heq ▸ hsel
  obtain ⟨rem, hrem⟩ := exists_add_of_le hSub
  refine ⟨rem, hrem, ?_⟩
  have hSumEq := congrArg (fun m : Multiset Digest24 => (m.map valOf).sum) hrem
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hSumEq
  have hSpentEq : ((L.spends.map SpendEntryNK.inputCm).map valOf).sum =
      (L.spends.map fun e =>
        (if e.pub.kind = .privateTransfer then e.wit.outputValue.val else 0) +
        e.wit.changeValue.val +
        ((if e.pub.kind = .withdrawal then e.wit.outputValue.val else 0) +
          e.pub.feeAmount.val)).sum := by
    rw [List.map_map]
    apply congrArg List.sum
    apply List.ext_getElem (by simp)
    intro idx h1 h2
    simp only [List.getElem_map, Function.comp_def]
    have hidx : idx < L.spends.length := by simpa using h1
    let i : Fin L.spends.length := ⟨idx, hidx⟩
    have hvi := hValIn i
    have hbal := (hv.spendsValid i).1.valueBalance
    simp only [List.get_eq_getElem, i] at hvi hbal
    rw [hvi, hbal]
    cases L.spends[idx].pub.kind <;> simp <;> omega
  have hSplitSum :
      (L.spends.map fun e =>
        (if e.pub.kind = .privateTransfer then e.wit.outputValue.val else 0) +
        e.wit.changeValue.val +
        ((if e.pub.kind = .withdrawal then e.wit.outputValue.val else 0) +
          e.pub.feeAmount.val)).sum =
      (L.spends.map fun e =>
        (if e.pub.kind = .privateTransfer then e.wit.outputValue.val else 0) +
        e.wit.changeValue.val).sum +
      (L.spends.map fun e =>
        (if e.pub.kind = .withdrawal then e.wit.outputValue.val else 0) +
        e.pub.feeAmount.val).sum := by
    induction L.spends with
    | nil => rfl
    | cons e es ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  omega

#print axioms d1_salt_collision_of_equal_nk
#print axioms d1_salt_unique_nk
#print axioms nullifier_collision_of_distinct_origins_nk
#print axioms unique_note_consumption_nk
#print axioms spent_inputs_nodup_nk
#print axioms selected_created_nk
#print axioms model_conservation_nk

end V2Model.NK.History
