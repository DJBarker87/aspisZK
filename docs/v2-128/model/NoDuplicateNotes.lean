import model.SpendRelation

/-!
# No Duplicate Notes and No Empty-Slot Commitments (PIN-3 Faerie Gold vs PIN-2 Counterexample)

For any `SpendProfile ops` instantiating the V2 spend and deposit relation, defines a
`CampaignLedger` recording deposits (at distinct authenticated valid `(lane, pairIdx)`
positions with `lane < 8 ∧ pairIdx < 2^20`) and accepted spends (with distinct public
nullifiers, enforced by the pool's deterministic nullifier markers).

Proves:
1. **PIN-3 (`pin3Profile ops spec`) — No empty-slot commitments (`pin3_no_empty_commitment`)**:
   every output commitment (`change` or transfer `recipient`) and every deposit commitment
   differs from `zeroDigest24` unconditionally (zero cryptographic assumption).
2. **PIN-3 (`pin3Profile ops spec`) — No duplicate nullifiers (`pin3_no_duplicate_notes`)**:
   if two distinct created spendable notes (`origin₁ ≠ origin₂`) in a valid PIN-3 ledger
   share a nullifier (`ops.nullifierHash sk₁ salt₁ = ops.nullifierHash sk₂ salt₂`), then
   one of the explicit named CR collision events holds (`NullifierCollision`,
   `OutputSaltCollision`, `DepositSaltCollision` on valid positions `< 8 × 2^20`, or
   `CrossSaltCollision` on a valid position).
3. **PIN-2 (`pin2Profile ops`) — Duplicate-salt fake payment counterexamples
   (`pin2_duplicate_salt_counterexample`, `pin2_duplicate_salt_counterexample_v2`,
   `pin2_two_deposits_counterexample`, and `pin2_single_transfer_duplicate_counterexample`)**:
   exhibits valid PIN-2 campaign ledgers (including a pure two-deposit ledger with `spends = []`)
   containing two distinct spendable notes for the same victim owner key that share the
   exact same nullifier with zero hash collisions.
4. **PIN-2 (`pin2Profile ops`) — Empty-slot commitment not excluded (`pin2_empty_commitment_allowed`)**:
   exhibits a valid PIN-2 deposit whose commitment equals `zeroDigest24` whenever a
   zero-preimage exists, showing that PIN-2 lacks PIN-3's algebraic non-empty sentinel.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model

open V2.Redirect V2.Redirect2 V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Creation origin of a note in a campaign ledger. Distinct creation events always have
distinct origins. -/
inductive NoteOrigin where
  | deposit (eventIdx lane pairIdx : ℕ)
  | transferRecipient (spendIdx : ℕ)
  | spendChange (spendIdx : ℕ)
  deriving DecidableEq

/-- A note created by either a pool deposit or an accepted spend output. -/
structure CreatedNote where
  origin : NoteOrigin
  owner : Digest24
  value : Fin (2 ^ 30)
  assetId : M24
  salt : Digest24
  commitment : Digest24

/-- One accepted spend entry in a campaign ledger: public statement plus extracted witness. -/
structure SpendEntry where
  pub : PublicPayment24
  wit : SpendWitness24

/-- A campaign ledger recording pool deposits and accepted spends. -/
structure CampaignLedger where
  deposits : List DepositNote
  spends : List SpendEntry

/-- Validity of a `CampaignLedger` under a parameterised `SpendProfile ops`:
1. Every deposit satisfies `ProfileDepositValid prof`.
2. Distinct deposits occupy distinct authenticated `(lane, pairIdx)` positions.
3. Every spend satisfies `ProfileSpendRelation prof`.
4. Distinct accepted spends carry distinct public nullifiers (pool marker uniqueness). -/
structure LedgerValid {ops : HashOps24} (prof : SpendProfile ops) (L : CampaignLedger) : Prop where
  depositsValid : ∀ i (hi : i < L.deposits.length),
    ProfileDepositValid prof (L.deposits[i]'hi)
  depositsDistinctPos : ∀ i j (hi : i < L.deposits.length) (hj : j < L.deposits.length),
    i ≠ j →
    ((L.deposits[i]'hi).lane, (L.deposits[i]'hi).pairIdx) ≠
      ((L.deposits[j]'hj).lane, (L.deposits[j]'hj).pairIdx)
  spendsValid : ∀ i (hi : i < L.spends.length),
    ProfileSpendRelation prof (L.spends[i]'hi).pub (L.spends[i]'hi).wit
  spendsDistinctNullifiers : ∀ i j (hi : i < L.spends.length) (hj : j < L.spends.length),
    i ≠ j → (L.spends[i]'hi).pub.nullifier ≠ (L.spends[j]'hj).pub.nullifier

/-- All notes created by deposits and accepted spend outputs in `L`. -/
def createdNotes (ops : HashOps24) (L : CampaignLedger) : List CreatedNote :=
  (L.deposits.zipIdx.map fun ⟨d, idx⟩ =>
    { origin := .deposit idx d.lane d.pairIdx
      owner := d.owner
      value := d.value
      assetId := d.assetId
      salt := d.salt
      commitment := d.commitment ops }) ++
  (L.spends.zipIdx.flatMap fun ⟨e, idx⟩ =>
    let chg : CreatedNote :=
      { origin := .spendChange idx
        owner := e.wit.changeOwner
        value := e.wit.changeValue
        assetId := e.pub.assetId
        salt := e.wit.changeSalt
        commitment := changeCommitment24 ops e.pub e.wit }
    match e.pub.kind with
    | .privateTransfer =>
      let recNote : CreatedNote :=
        { origin := .transferRecipient idx
          owner := e.wit.recipientOwner
          value := e.wit.outputValue
          assetId := e.pub.assetId
          salt := e.wit.recipientSalt
          commitment := recipientCommitment24 ops e.pub e.wit }
      [recNote, chg]
    | .withdrawal => [chg])

/-- A created note is spendable under secret key `sk` when `ops.ownerKey sk = note.owner`. -/
def SpendableBy (ops : HashOps24) (n : CreatedNote) (sk : Digest24) : Prop :=
  ops.ownerKey sk = n.owner

/-- Property (d.1): no created output or deposit commitment equals the empty-slot sentinel
`zeroDigest24`. -/
def NoEmptyCommitment (ops : HashOps24) (L : CampaignLedger) : Prop :=
  ∀ n ∈ createdNotes ops L, n.commitment ≠ zeroDigest24

/-- Property (d.2): no two created spendable notes with distinct origins share a nullifier. -/
def NoDuplicateNullifiers (ops : HashOps24) (L : CampaignLedger) : Prop :=
  ∀ n₁ ∈ createdNotes ops L, ∀ n₂ ∈ createdNotes ops L,
    n₁.origin ≠ n₂.origin →
    ∀ sk₁ sk₂, SpendableBy ops n₁ sk₁ → SpendableBy ops n₂ sk₂ →
      ops.nullifierHash sk₁ n₁.salt ≠ ops.nullifierHash sk₂ n₂.salt

/-- Explicit named collision witness produced whenever two distinct created notes in a
PIN-3 ledger share a nullifier. Each disjunct is a concrete unequal-input collision in one
of the named width-24 Poseidon2 primitives (`NullifierCR` or `FaerieSaltCR`), with valid
deposit-position bounds (`ValidDepositPos`: `lane < 8 ∧ pairIdx < 2^20`). -/
inductive FaerieCRWitness (ops : HashOps24) (spec : FaerieSaltSpec) : Prop where
  /-- Two distinct `(sk, salt)` pairs yield the same nullifier (`NullifierCR`). -/
  | nullifierCollision (sk₁ salt₁ sk₂ salt₂ : Digest24)
      (hne : (sk₁, salt₁) ≠ (sk₂, salt₂))
      (heq : ops.nullifierHash sk₁ salt₁ = ops.nullifierHash sk₂ salt₂)
  /-- Two distinct `(sk, salt)` spend inputs collide on `changeSalt` (`OutputSaltCR`). -/
  | changeSaltCollision (sk₁ salt₁ sk₂ salt₂ : Digest24)
      (hne : (sk₁, salt₁) ≠ (sk₂, salt₂))
      (heq : spec.changeSalt sk₁ salt₁ = spec.changeSalt sk₂ salt₂)
  /-- Two distinct `(sk, salt)` spend inputs collide on `recipientSalt` (`OutputSaltCR`). -/
  | recipientSaltCollision (sk₁ salt₁ sk₂ salt₂ : Digest24)
      (hne : (sk₁, salt₁) ≠ (sk₂, salt₂))
      (heq : spec.recipientSalt sk₁ salt₁ = spec.recipientSalt sk₂ salt₂)
  /-- Two distinct `(sk, salt)` spend inputs satisfy `changeSalt = recipientSalt` (`OutputSaltCR`). -/
  | changeRecipientSaltCollision (sk₁ salt₁ sk₂ salt₂ : Digest24)
      (hne : (sk₁, salt₁) ≠ (sk₂, salt₂))
      (heq : spec.changeSalt sk₁ salt₁ = spec.recipientSalt sk₂ salt₂)
  /-- Two distinct valid deposit positions `(lane, pairIdx)` yield the same deposit salt (`DepositSaltCR`). -/
  | depositSaltCollision (l₁ i₁ l₂ i₂ : ℕ)
      (hv₁ : ValidDepositPos l₁ i₁) (hv₂ : ValidDepositPos l₂ i₂)
      (hne : (l₁, i₁) ≠ (l₂, i₂))
      (heq : spec.depositSalt l₁ i₁ = spec.depositSalt l₂ i₂)
  /-- A valid deposit salt equals a spend output salt (`CrossSaltCR`). -/
  | depositOutputSaltCollision (l i : ℕ) (hv : ValidDepositPos l i)
      (sk salt : Digest24) (isRecipient : Bool)
      (heq : spec.depositSalt l i =
        if isRecipient then spec.recipientSalt sk salt else spec.changeSalt sk salt)

/-- Internal classification of how a note `n ∈ createdNotes ops L` arose in `L`. -/
private inductive CreatedSource (ops : HashOps24) (L : CampaignLedger) (n : CreatedNote) : Prop where
  | fromDeposit (i : ℕ) (hi : i < L.deposits.length)
      (horig : n.origin = .deposit i (L.deposits[i]'hi).lane (L.deposits[i]'hi).pairIdx)
      (hsalt : n.salt = (L.deposits[i]'hi).salt)
      (hcm : n.commitment = (L.deposits[i]'hi).commitment ops)
  | fromRecipient (i : ℕ) (hi : i < L.spends.length)
      (hkind : (L.spends[i]'hi).pub.kind = .privateTransfer)
      (horig : n.origin = .transferRecipient i)
      (hsalt : n.salt = (L.spends[i]'hi).wit.recipientSalt)
      (hcm : n.commitment = recipientCommitment24 ops (L.spends[i]'hi).pub (L.spends[i]'hi).wit)
  | fromChange (i : ℕ) (hi : i < L.spends.length)
      (horig : n.origin = .spendChange i)
      (hsalt : n.salt = (L.spends[i]'hi).wit.changeSalt)
      (hcm : n.commitment = changeCommitment24 ops (L.spends[i]'hi).pub (L.spends[i]'hi).wit)

private theorem mem_zipIdx_iff {α : Type*} {xs : List α} {a : α} {i : ℕ} :
    (a, i) ∈ xs.zipIdx ↔ ∃ hi : i < xs.length, xs[i]'hi = a := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, heq⟩
    simp only [List.length_zipIdx] at hk
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨hk, rfl⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨i, by simpa using hi, by simp⟩

private theorem createdNote_source (ops : HashOps24) (L : CampaignLedger) {n : CreatedNote}
    (hn : n ∈ createdNotes ops L) : CreatedSource ops L n := by
  unfold createdNotes at hn
  rcases List.mem_append.mp hn with hdep | hsp
  · rcases List.mem_map.mp hdep with ⟨⟨d, i⟩, hmem, rfl⟩
    rcases mem_zipIdx_iff.mp hmem with ⟨hi, rfl⟩
    exact .fromDeposit i hi rfl rfl rfl
  · rcases List.mem_flatMap.mp hsp with ⟨⟨e, i⟩, hmem, hn'⟩
    rcases mem_zipIdx_iff.mp hmem with ⟨hi, rfl⟩
    cases hk : (L.spends[i]'hi).pub.kind with
    | privateTransfer =>
      simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hn'
      rcases hn' with rfl | rfl
      · exact .fromRecipient i hi hk rfl rfl rfl
      · exact .fromChange i hi rfl rfl rfl
    | withdrawal =>
      simp only [hk, List.mem_singleton] at hn'
      subst hn'
      exact .fromChange i hi rfl rfl rfl

/-- **Conclusion (d.1) for PIN-3 (Faerie Gold)**:
No output or deposit commitment in a valid PIN-3 ledger ever equals the empty-slot value
`zeroDigest24`. This holds unconditionally, with zero cryptographic assumption. -/
theorem pin3_no_empty_commitment (ops : HashOps24) (spec : FaerieSaltSpec)
    (L : CampaignLedger) (hL : LedgerValid (pin3Profile ops spec) L) :
    NoEmptyCommitment ops L := by
  intro n hn
  rcases createdNote_source ops L hn with
    ⟨i, hi, _, _, hcm⟩ | ⟨i, hi, hk, _, _, hcm⟩ | ⟨i, hi, _, _, hcm⟩
  · rw [hcm]
    exact ne_zeroDigest_of_sentinel (hL.depositsValid i hi).2.2.2
  · rw [hcm]
    exact ne_zeroDigest_of_sentinel ((hL.spendsValid i hi).2.2.2.2.2 hk)
  · rw [hcm]
    exact ne_zeroDigest_of_sentinel (hL.spendsValid i hi).2.2.2.2.1

/-- Distinct accepted spends in a valid ledger must have distinct `(sk, salt)` pairs,
because their public nullifiers are distinct and `nullifierHash` is deterministic. -/
private theorem distinct_spends_distinct_inputs {ops : HashOps24} {prof : SpendProfile ops}
    {L : CampaignLedger} (hL : LedgerValid prof L)
    {i j : ℕ} (hi : i < L.spends.length) (hj : j < L.spends.length) (hne : i ≠ j) :
    ((L.spends[i]'hi).wit.sk, (L.spends[i]'hi).wit.salt) ≠
      ((L.spends[j]'hj).wit.sk, (L.spends[j]'hj).wit.salt) := by
  intro heq
  rcases Prod.mk.inj heq with ⟨hsk, hsalt⟩
  have hnf1 := (hL.spendsValid i hi).1.nullifierEq
  have hnf2 := (hL.spendsValid j hj).1.nullifierEq
  exact hL.spendsDistinctNullifiers i j hi hj hne (by rw [hnf1, hnf2, hsk, hsalt])

/-- **Conclusion (d.2) for PIN-3 (Faerie Gold)**:
If two distinct created spendable notes in a valid PIN-3 ledger share a nullifier,
then an explicit named collision witness (`FaerieCRWitness ops spec`, with valid deposit
positions `lane < 8 ∧ pairIdx < 2^20`) exists.
Equivalently, absent `NullifierCR` and `FaerieSaltCR` collisions, two distinct spendable
notes never share a nullifier. -/
theorem pin3_no_duplicate_notes (ops : HashOps24) (spec : FaerieSaltSpec)
    (L : CampaignLedger) (hL : LedgerValid (pin3Profile ops spec) L)
    (hnoCR : ¬ FaerieCRWitness ops spec) :
    NoDuplicateNullifiers ops L := by
  intro n₁ hn₁ n₂ hn₂ horig sk₁ sk₂ _ _ hnf
  apply hnoCR
  by_cases hinp : (sk₁, n₁.salt) = (sk₂, n₂.salt)
  · have hsaltEq : n₁.salt = n₂.salt := (Prod.mk.inj hinp).2
    rcases createdNote_source ops L hn₁ with
      ⟨i₁, hi₁, ho₁, hs₁, _⟩ | ⟨i₁, hi₁, hk₁, ho₁, hs₁, _⟩ | ⟨i₁, hi₁, ho₁, hs₁, _⟩ <;>
    rcases createdNote_source ops L hn₂ with
      ⟨i₂, hi₂, ho₂, hs₂, _⟩ | ⟨i₂, hi₂, hk₂, ho₂, hs₂, _⟩ | ⟨i₂, hi₂, ho₂, hs₂, _⟩
    · -- deposit vs deposit
      have hneIdx : i₁ ≠ i₂ := by
        intro h; subst h; exact horig (ho₁.trans ho₂.symm)
      have hnePos := hL.depositsDistinctPos i₁ i₂ hi₁ hi₂ hneIdx
      have hv₁ := (hL.depositsValid i₁ hi₁).2.1
      have hv₂ := (hL.depositsValid i₂ hi₂).2.1
      have hd₁ := (hL.depositsValid i₁ hi₁).2.2.1
      have hd₂ := (hL.depositsValid i₂ hi₂).2.2.1
      exact .depositSaltCollision _ _ _ _ hv₁ hv₂ hnePos
        (by rw [← hd₁, ← hd₂, ← hs₁, ← hs₂, hsaltEq])
    · -- deposit vs transferRecipient
      have hv₁ := (hL.depositsValid i₁ hi₁).2.1
      have hd₁ := (hL.depositsValid i₁ hi₁).2.2.1
      have hr₂ := (hL.spendsValid i₂ hi₂).2.2.1 hk₂
      exact .depositOutputSaltCollision _ _ hv₁ _ _ true (by
        simp only [↓reduceIte]; rw [← hd₁, ← hr₂, ← hs₁, ← hs₂, hsaltEq])
    · -- deposit vs spendChange
      have hv₁ := (hL.depositsValid i₁ hi₁).2.1
      have hd₁ := (hL.depositsValid i₁ hi₁).2.2.1
      have hc₂ := (hL.spendsValid i₂ hi₂).2.1
      exact .depositOutputSaltCollision _ _ hv₁ _ _ false (by
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hd₁, ← hc₂, ← hs₁, ← hs₂, hsaltEq])
    · -- transferRecipient vs deposit
      have hr₁ := (hL.spendsValid i₁ hi₁).2.2.1 hk₁
      have hv₂ := (hL.depositsValid i₂ hi₂).2.1
      have hd₂ := (hL.depositsValid i₂ hi₂).2.2.1
      exact .depositOutputSaltCollision _ _ hv₂ _ _ true (by
        simp only [↓reduceIte]; rw [← hd₂, ← hr₁, ← hs₁, ← hs₂, hsaltEq])
    · -- transferRecipient vs transferRecipient
      have hneIdx : i₁ ≠ i₂ := by
        intro h; subst h; exact horig (ho₁.trans ho₂.symm)
      have hneIn := distinct_spends_distinct_inputs hL hi₁ hi₂ hneIdx
      have hr₁ := (hL.spendsValid i₁ hi₁).2.2.1 hk₁
      have hr₂ := (hL.spendsValid i₂ hi₂).2.2.1 hk₂
      exact .recipientSaltCollision _ _ _ _ hneIn (by rw [← hr₁, ← hr₂, ← hs₁, ← hs₂, hsaltEq])
    · -- transferRecipient vs spendChange
      by_cases hsame : i₁ = i₂
      · subst hsame
        have hr₁ := (hL.spendsValid i₁ hi₁).2.2.1 hk₁
        have hc₂ := (hL.spendsValid i₁ hi₂).2.1
        exact absurd (by rw [← hc₂, ← hr₁, ← hs₁, ← hs₂, hsaltEq])
          (spec.output_disjoint (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt)
      · have hneIn := distinct_spends_distinct_inputs hL hi₂ hi₁ (Ne.symm hsame)
        have hr₁ := (hL.spendsValid i₁ hi₁).2.2.1 hk₁
        have hc₂ := (hL.spendsValid i₂ hi₂).2.1
        exact .changeRecipientSaltCollision _ _ _ _ hneIn
          (by rw [← hc₂, ← hr₁, ← hs₁, ← hs₂, hsaltEq])
    · -- spendChange vs deposit
      have hc₁ := (hL.spendsValid i₁ hi₁).2.1
      have hv₂ := (hL.depositsValid i₂ hi₂).2.1
      have hd₂ := (hL.depositsValid i₂ hi₂).2.2.1
      exact .depositOutputSaltCollision _ _ hv₂ _ _ false (by
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hd₂, ← hc₁, ← hs₁, ← hs₂, hsaltEq])
    · -- spendChange vs transferRecipient
      by_cases hsame : i₁ = i₂
      · subst hsame
        have hc₁ := (hL.spendsValid i₁ hi₁).2.1
        have hr₂ := (hL.spendsValid i₁ hi₂).2.2.1 hk₂
        exact absurd (by rw [← hc₁, ← hr₂, ← hs₁, ← hs₂, hsaltEq])
          (spec.output_disjoint (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt)
      · have hneIn := distinct_spends_distinct_inputs hL hi₁ hi₂ hsame
        have hc₁ := (hL.spendsValid i₁ hi₁).2.1
        have hr₂ := (hL.spendsValid i₂ hi₂).2.2.1 hk₂
        exact .changeRecipientSaltCollision _ _ _ _ hneIn
          (by rw [← hc₁, ← hr₂, ← hs₁, ← hs₂, hsaltEq])
    · -- spendChange vs spendChange
      have hneIdx : i₁ ≠ i₂ := by
        intro h; subst h; exact horig (ho₁.trans ho₂.symm)
      have hneIn := distinct_spends_distinct_inputs hL hi₁ hi₂ hneIdx
      have hc₁ := (hL.spendsValid i₁ hi₁).2.1
      have hc₂ := (hL.spendsValid i₂ hi₂).2.1
      exact .changeSaltCollision _ _ _ _ hneIn (by rw [← hc₁, ← hc₂, ← hs₁, ← hs₂, hsaltEq])
  · exact .nullifierCollision sk₁ n₁.salt sk₂ n₂.salt hinp hnf

/-! ## Counterexamples for the Current `V2-PIN-2` Relation (`pin2Profile`) -/

/-- Helper constructing a valid PIN-2 private-transfer `SpendEntry` spending an attacker
note `(skA, saltA)` of value `200` and creating two outputs (recipient and change) both
addressed to victim `pkV = ops.ownerKey skV` with the attacker-chosen duplicate salt `dupSalt`. -/
def dupSaltTransferEntry (ops : HashOps24) (skA saltA skV dupSalt : Digest24) : SpendEntry :=
  let pkV := ops.ownerKey skV
  let inVal : Fin (2 ^ 30) := ⟨200, by decide⟩
  let outVal : Fin (2 ^ 30) := ⟨100, by decide⟩
  let chgVal : Fin (2 ^ 30) := ⟨100, by decide⟩
  let asset : M24 := 1
  let inCm := ops.noteCommitment (ops.ownerKey skA) (inVal.val : M24) asset saltA
  let pair : PairLeaf24 :=
    { firstCommitment := inCm
      secondCommitment := zeroDigest24
      secondOccupied := false
      occupancyValid := ⟨fun _ => rfl, fun h => by cases h⟩ }
  let path : Fin 24 → Bool × Digest24 := fun _ => (false, zeroDigest24)
  let wit : SpendWitness24 :=
    { sk := skA
      salt := saltA
      inputValue := inVal
      outputValue := outVal
      changeValue := chgVal
      recipientOwner := pkV
      recipientSalt := dupSalt
      changeOwner := pkV
      changeSalt := dupSalt
      pair := pair
      path := path }
  let recCm := ops.noteCommitment pkV (outVal.val : M24) asset dupSalt
  let chgCm := ops.noteCommitment pkV (chgVal.val : M24) asset dupSalt
  let pub : PublicPayment24 :=
    { kind := .privateTransfer
      assetId := asset
      anchorRoot := merklePathFold ops.nodeCompress inCm 24 path
      nullifier := ops.nullifierHash skA saltA
      recipientCommitment := some recCm
      changeCommitment := chgCm
      withdrawnAmount := ⟨0, by decide⟩
      feeAmount := ⟨0, by decide⟩
      kindShape := ⟨rfl, rfl⟩ }
  ⟨pub, wit⟩

theorem dupSaltTransferEntry_valid (ops : HashOps24) (skA saltA skV dupSalt : Digest24) :
    ProfileSpendRelation (pin2Profile ops)
      (dupSaltTransferEntry ops skA saltA skV dupSalt).pub
      (dupSaltTransferEntry ops skA saltA skV dupSalt).wit := by
  refine ⟨?_, trivial⟩
  exact
    { nullifierEq := rfl
      balanceEq := rfl
      changeEq := rfl
      variantEq := rfl
      pairSelectedEq := rfl
      pairSiblingEq := rfl
      slotSpendable := fun h => by cases h
      anchorEq := rfl }

/-- Constructive PIN-2 Faerie Gold duplicate-salt fake payment ledger:
a deposit to victim `skV` with `dupSalt` followed by a valid PIN-2 private transfer
to victim `skV` reusing the exact same `dupSalt`. Both notes are spendable by `skV`,
occupy distinct creation origins (`.deposit 0 0 0 ≠ .transferRecipient 0`), satisfy
every PIN-2 validity rule, involve zero hash collisions, yet yield the identical nullifier. -/
def pin2FakePaymentLedger (ops : HashOps24) (skA saltA skV dupSalt : Digest24) : CampaignLedger where
  deposits :=
    [{ lane := 0
       pairIdx := 0
       laneLt := by decide
       pairIdxLt := by decide
       owner := ops.ownerKey skV
       value := ⟨100, by decide⟩
       assetId := 1
       salt := dupSalt }]
  spends := [dupSaltTransferEntry ops skA saltA skV dupSalt]

theorem pin2FakePaymentLedger_valid (ops : HashOps24) (skA saltA skV dupSalt : Digest24) :
    LedgerValid (pin2Profile ops) (pin2FakePaymentLedger ops skA saltA skV dupSalt) where
  depositsValid i hi := by
    simp only [pin2FakePaymentLedger, List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨Nat.zero_lt_succ 99, trivial⟩
  depositsDistinctPos i j hi hj hne := by
    simp only [pin2FakePaymentLedger, List.length_singleton] at hi hj
    omega
  spendsValid i hi := by
    simp only [pin2FakePaymentLedger, List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact dupSaltTransferEntry_valid ops skA saltA skV dupSalt
  spendsDistinctNullifiers i j hi hj hne := by
    simp only [pin2FakePaymentLedger, List.length_singleton] at hi hj
    omega

/-- **Counterexample for PIN-2 (`pin2_duplicate_salt_counterexample`)**:
Under the current `V2-PIN-2` spend and deposit relation (`pin2Profile`), `NoDuplicateNullifiers`
is **false** for every hash instantiation `ops` (in particular for `modelPoseidon24Ops`). -/
theorem pin2_duplicate_salt_counterexample (ops : HashOps24) (skA saltA skV dupSalt : Digest24) :
    ∃ L : CampaignLedger,
      LedgerValid (pin2Profile ops) L ∧ ¬ NoDuplicateNullifiers ops L := by
  refine ⟨pin2FakePaymentLedger ops skA saltA skV dupSalt,
    pin2FakePaymentLedger_valid ops skA saltA skV dupSalt, ?_⟩
  intro hno
  let L := pin2FakePaymentLedger ops skA saltA skV dupSalt
  have hmem1 :
      ({ origin := .deposit 0 0 0
         owner := ops.ownerKey skV
         value := ⟨100, by decide⟩
         assetId := 1
         salt := dupSalt
         commitment := ops.noteCommitment (ops.ownerKey skV) 100 1 dupSalt } : CreatedNote) ∈
      createdNotes ops L := by
    simp [L, pin2FakePaymentLedger, createdNotes, DepositNote.commitment]
  have hmem2 :
      ({ origin := .transferRecipient 0
         owner := ops.ownerKey skV
         value := ⟨100, by decide⟩
         assetId := 1
         salt := dupSalt
         commitment := ops.noteCommitment (ops.ownerKey skV) 100 1 dupSalt } : CreatedNote) ∈
      createdNotes ops L := by
    simp [L, pin2FakePaymentLedger, dupSaltTransferEntry, createdNotes, recipientCommitment24]
  exact hno _ hmem1 _ hmem2 (fun h => by cases h) skV skV rfl rfl rfl

/-- Pure two-deposit PIN-2 duplicate-salt counterexample (`spends = []`, requiring no
unanchored spend entry): two valid deposits at `(0, 0)` and `(0, 1)` with identical chosen
salt `dupSalt` create two distinct spendable notes with identical nullifiers. -/
theorem pin2_two_deposits_counterexample (ops : HashOps24) (skV dupSalt : Digest24) :
    ∃ L : CampaignLedger,
      L.spends = [] ∧
      LedgerValid (pin2Profile ops) L ∧
      ¬ NoDuplicateNullifiers ops L := by
  let d0 : DepositNote := ⟨0, 0, by decide, by decide, ops.ownerKey skV, ⟨100, by decide⟩, 1, dupSalt⟩
  let d1 : DepositNote := ⟨0, 1, by decide, by decide, ops.ownerKey skV, ⟨100, by decide⟩, 1, dupSalt⟩
  let L : CampaignLedger := ⟨[d0, d1], []⟩
  refine ⟨L, rfl, ?_, ?_⟩
  · exact
      { depositsValid := fun i hi => by
          simp only [L, List.length_cons, List.length_nil] at hi
          match i with
          | 0 => exact ⟨Nat.zero_lt_succ 99, trivial⟩
          | 1 => exact ⟨Nat.zero_lt_succ 99, trivial⟩
          | _ + 2 => omega
        depositsDistinctPos := fun i j hi hj hne => by
          simp only [L, List.length_cons, List.length_nil] at hi hj
          match i, j with
          | 0, 0 => exact (hne rfl).elim
          | 0, 1 => simp [L, d0, d1]
          | 1, 0 => simp [L, d0, d1]
          | 1, 1 => exact (hne rfl).elim
          | _ + 2, _ => omega
          | _, _ + 2 => omega
        spendsValid := fun i hi => by simp [L] at hi
        spendsDistinctNullifiers := fun i _ hi _ _ => by simp [L] at hi }
  · intro hno
    have hmem0 :
        ({ origin := .deposit 0 0 0
           owner := d0.owner
           value := d0.value
           assetId := d0.assetId
           salt := d0.salt
           commitment := d0.commitment ops } : CreatedNote) ∈
        createdNotes ops L := by
      simp [L, d0, createdNotes]
    have hmem1 :
        ({ origin := .deposit 1 0 1
           owner := d1.owner
           value := d1.value
           assetId := d1.assetId
           salt := d1.salt
           commitment := d1.commitment ops } : CreatedNote) ∈
        createdNotes ops L := by
      simp [L, d1, createdNotes]
    exact hno _ hmem0 _ hmem1 (fun h => by cases h) skV skV rfl rfl rfl

/-- Concrete instantiation of the PIN-2 duplicate-salt counterexample on `modelPoseidon24Ops`
(Plonky3 width-24 Poseidon2), using a pure two-deposit ledger with zero unanchored spends. -/
theorem pin2_duplicate_salt_counterexample_v2 :
    ∃ L : CampaignLedger,
      LedgerValid (pin2Profile modelPoseidon24Ops) L ∧
      ¬ NoDuplicateNullifiers modelPoseidon24Ops L :=
  let ⟨L, _, hV, hN⟩ := pin2_two_deposits_counterexample modelPoseidon24Ops
    (fun i => (i.val + 21 : M)) (fun i => (i.val + 31 : M))
  ⟨L, hV, hN⟩

/-- Single-transfer variant of the PIN-2 counterexample (zero deposits needed):
within a single valid PIN-2 private transfer, setting `recipientSalt = changeSalt` creates
two distinct spendable outputs (`.transferRecipient 0 ≠ .spendChange 0`) with the exact
same nullifier. -/
theorem pin2_single_transfer_duplicate_counterexample (ops : HashOps24)
    (skA saltA skV dupSalt : Digest24) :
    ∃ L : CampaignLedger,
      L.deposits = [] ∧
      LedgerValid (pin2Profile ops) L ∧
      ¬ NoDuplicateNullifiers ops L := by
  let L : CampaignLedger := ⟨[], [dupSaltTransferEntry ops skA saltA skV dupSalt]⟩
  refine ⟨L, rfl, ?_, ?_⟩
  · exact
      { depositsValid := fun i hi => by simp [L] at hi
        depositsDistinctPos := fun i j hi _ _ => by simp [L] at hi
        spendsValid := fun i hi => by
          simp only [L, List.length_singleton] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact dupSaltTransferEntry_valid ops skA saltA skV dupSalt
        spendsDistinctNullifiers := fun i j hi hj hne => by
          simp only [L, List.length_singleton] at hi hj
          omega }
  · intro hno
    have hmemRec :
        ({ origin := .transferRecipient 0
           owner := ops.ownerKey skV
           value := ⟨100, by decide⟩
           assetId := 1
           salt := dupSalt
           commitment := ops.noteCommitment (ops.ownerKey skV) 100 1 dupSalt } : CreatedNote) ∈
        createdNotes ops L := by
      simp [L, dupSaltTransferEntry, createdNotes, recipientCommitment24]
    have hmemChg :
        ({ origin := .spendChange 0
           owner := ops.ownerKey skV
           value := ⟨100, by decide⟩
           assetId := 1
           salt := dupSalt
           commitment := ops.noteCommitment (ops.ownerKey skV) 100 1 dupSalt } : CreatedNote) ∈
        createdNotes ops L := by
      simp [L, dupSaltTransferEntry, createdNotes, changeCommitment24]
    exact hno _ hmemRec _ hmemChg (fun h => by cases h) skV skV rfl rfl rfl

/-- In contrast with `pin3_no_empty_commitment`, `pin2Profile` imposes no algebraic sentinel
ruling out `cm = zeroDigest24`: whenever `ops.noteCommitment` admits a zero preimage,
a valid PIN-2 ledger violates `NoEmptyCommitment`. -/
theorem pin2_empty_commitment_allowed (ops : HashOps24)
    (pk salt : Digest24) (val : Fin (2 ^ 30)) (hpos : 0 < val.val) (asset : M24)
    (hzero : ops.noteCommitment pk (val.val : M24) asset salt = zeroDigest24) :
    ∃ L : CampaignLedger,
      LedgerValid (pin2Profile ops) L ∧ ¬ NoEmptyCommitment ops L := by
  let d : DepositNote := ⟨0, 0, by decide, by decide, pk, val, asset, salt⟩
  let L : CampaignLedger := ⟨[d], []⟩
  refine ⟨L, ?_, ?_⟩
  · exact
      { depositsValid := fun i hi => by
          simp only [L, List.length_singleton] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact ⟨hpos, trivial⟩
        depositsDistinctPos := fun i j hi hj hne => by
          simp only [L, List.length_singleton] at hi hj
          omega
        spendsValid := fun i hi => by simp [L] at hi
        spendsDistinctNullifiers := fun i j hi _ _ => by simp [L] at hi }
  · intro hno
    have hmem :
        ({ origin := .deposit 0 0 0
           owner := pk
           value := val
           assetId := asset
           salt := salt
           commitment := zeroDigest24 } : CreatedNote) ∈
        createdNotes ops L := by
      simp [L, d, createdNotes, DepositNote.commitment, hzero]
    exact hno _ hmem rfl

#print axioms pin3_no_empty_commitment
#print axioms pin3_no_duplicate_notes
#print axioms pin2_duplicate_salt_counterexample
#print axioms pin2_two_deposits_counterexample
#print axioms pin2_duplicate_salt_counterexample_v2
#print axioms pin2_single_transfer_duplicate_counterexample
#print axioms pin2_empty_commitment_allowed
end V2Model
