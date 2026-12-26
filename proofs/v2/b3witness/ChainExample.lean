import b3model.Adaptive
import b3model.Bridge
import b3witness.ChainCert

noncomputable section
namespace V2Model.B3Witness.Chain
open V2Model.B3 Redirect3 FG V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Cost2 V2.Cost2.Security V2.Sound V2.Sound.IOP
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2Model.D1Inst.Chain (dig sk pk recipient pkEq)
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

abbrev X := Keys 1
abbrev Out := Bool × Result × Result × V2.Sound.RO.Digest × V2.Sound.RO.Digest

def recipOwner : Key := dig recipient
def salt0 : Key := v2FaerieSaltSpec.depositSalt 0 0
def deposit (x : X) : DepositNote := ⟨0, 0, by decide, by decide, owner (x 0), 1000, 77, salt0⟩
def cm0 (x : X) : Digest24 := (deposit x).commitment modelPoseidon24Ops

def chgSalt0 (x : X) : Key := d1 false (x 0) salt0
def recSalt0 (x : X) : Key := d1 true (x 0) salt0
def recCM0 (x : X) : Digest24 := modelPoseidon24Ops.noteCommitment recipOwner ((600 : ℕ) : M) 77 (recSalt0 x)
def chgCM0 (x : X) : Digest24 := modelPoseidon24Ops.noteCommitment (owner (x 0)) ((363 : ℕ) : M) 77 (chgSalt0 x)

def chgSalt1 (x : X) : Key := d1 false (x 0) (chgSalt0 x)
def chgCM1 (x : X) : Digest24 := modelPoseidon24Ops.noteCommitment (owner (x 0)) ((76 : ℕ) : M) 77 (chgSalt1 x)

def path0 (i : Fin 24) : Bool × Digest24 :=
  (false, emptyNode modelPoseidon24Ops.nodeCompress zeroDigest24 (i.val - 1))

/-- Pair leaf emitted by the transfer (`o = true`, slot 0 = recipient, slot 1 = change). -/
def leaf1 (x : X) : Payment.Digest := pairHash true (recCM0 x) (chgCM0 x)

/-- Pair leaf emitted by the withdrawal (`o = false`, slot 0 = change, slot 1 = 0). -/
def leaf2 (x : X) : Payment.Digest := pairHash false (chgCM1 x) zeroDigest24

/-- 24-level Merkle path for the withdrawal spending slot 1 (`selected_second = true`)
of the transfer's output pair `leaf1 x`. -/
def path1 (x : X) (i : Fin 24) : Bool × Digest24 :=
  if i.val = 0 then (true, recCM0 x)
  else (false, emptyNode modelPoseidon24Ops.nodeCompress zeroDigest24 (i.val - 1))

def wit0 (x : X) : SpendWitnessB3 :=
  ⟨x 0, salt0, 1000, 600, 363, recipOwner, recSalt0 x, owner (x 0), chgSalt0 x,
   ⟨cm0 x, zeroDigest24, false⟩, path0⟩

def wit1 (x : X) : SpendWitnessB3 :=
  ⟨x 0, chgSalt0 x, 363, 250, 76, zeroDigest24, zeroDigest24, owner (x 0), chgSalt1 x,
   ⟨recCM0 x, chgCM0 x, true⟩, path1 x⟩

/-- Spend 0: transfer of 1000 into 600 recipient + 363 change + 37 fee (`o = true`). -/
def pay0 (x : X) : Payment.Public where
  transfer := true
  asset := 77
  fee := 37
  amount := 0
  anchor := fold false (cm0 x) 24 path0
  nullifier := nf (joinInput (x 0) salt0)
  recipient := recCM0 x
  change := chgCM0 x
  nextRoot := merklePathFold modelPoseidon24Ops.nodeCompress (leaf1 x) 20
    (fun i => (false, Payment.emptyAt i.val))
  appendIndex := 0
  frontier := Payment.emptyAt
  after i := if i = 0 then leaf1 x else Payment.emptyAt i
  pool := fun _ => 65
  domain := fun _ => 85
  payout := fun _ => 153
  destination := fun _ => 0
  livePool := fun _ => 65
  liveDomain := fun _ => 85
  sequenceNumber := 0
  next := 1
  current := Payment.emptyAt 20

/-- Spend 1: withdrawal of 363 change into 250 payout + 76 change + 37 fee (`o = false`),
continuing directly from `pay0`'s post-append tree state (`appendIndex = 1`, `next = 2`,
`current = (pay0 x).nextRoot`, `frontier = (pay0 x).after`, `carry = 1`). -/
def pay1 (x : X) : Payment.Public where
  transfer := false
  asset := 77
  fee := 37
  amount := 250
  anchor := fold true (chgCM0 x) 24 (path1 x)
  nullifier := nf (joinInput (x 0) (chgSalt0 x))
  recipient := zeroDigest24
  change := chgCM1 x
  nextRoot := merklePathFold modelPoseidon24Ops.nodeCompress (leaf2 x) 20
    (fun i => if i.val = 0 then (true, leaf1 x) else (false, Payment.emptyAt i.val))
  appendIndex := 1
  frontier := (pay0 x).after
  after i :=
    if i = 1 then (merkleStep modelPoseidon24Ops.nodeCompress (leaf2 x) true (leaf1 x) : Payment.Digest)
    else Payment.emptyAt i
  pool := fun _ => 65
  domain := fun _ => 85
  payout := fun _ => 153
  destination := fun _ => 136
  livePool := fun _ => 65
  liveDomain := fun _ => 85
  sequenceNumber := 1
  next := 2
  current := (pay0 x).nextRoot

theorem valid0 (x : X) : Payment.validPublic (pay0 x) := by
  have nz (a : Fin 256) (ha : a ≠ 0) : (fun _ : Fin 32 => a) ≠ 0 :=
    fun e => ha (congrFun e 0)
  have hfee : (37 : M) ≠ 0 := by decide
  refine ⟨⟨nz 65 (by decide), nz 85 (by decide), ?_, iff_of_false hfee (nz 153 (by decide)),
    fun h => absurd h (by change true ≠ false; decide)⟩, ⟨rfl, rfl, rfl, ?_, rfl, ?_⟩,
    ⟨?_, fun _ => rfl, fun _ _ _ => rfl⟩, ⟨?_, ?_, ?_⟩⟩
  · change (37 : M).val < 2^30; decide
  · exact Nat.zero_lt_succ _
  · intro j _ hj
    have hz : Payment.carry (pay0 x).toStatement = 0 := by
      change ((List.range 20).find? fun j => !(Nat.testBit 0 j)).getD 20 = 0
      decide
    rw [hz] at hj
    change (if j = 0 then (leaf1 x : Payment.Digest) else Payment.emptyAt j) =
      if _ then Payment.emptyAt j else Payment.emptyAt j
    rw [ite_self]; exact ite_eq_right hj
  · exact Nat.zero_le _
  · change 1 ≤ 2^20; decide
  · exact fun h => (Nat.one_ne_zero h).elim
  · intro j _ hj
    have ne : j ≠ 0 := by
      intro eq; subst j
      change Nat.testBit 1 0 = false at hj; revert hj; decide
    exact ite_eq_right ne

theorem valid1 (x : X) : Payment.validPublic (pay1 x) := by
  have nz (a : Fin 256) (ha : a ≠ 0) : (fun _ : Fin 32 => a) ≠ 0 :=
    fun e => ha (congrFun e 0)
  have hfee : (37 : M) ≠ 0 := by decide
  refine ⟨⟨nz 65 (by decide), nz 85 (by decide), ?_, iff_of_false hfee (nz 153 (by decide)),
    fun _ => ⟨?_, ?_, nz 136 (by decide)⟩⟩, ⟨rfl, rfl, rfl, ?_, rfl, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · change (37 : M).val < 2^30; decide
  · change 0 < (250 : M).val; decide
  · change (250 : M).val < 2^30; decide
  · change 1 < 2^20; decide
  · intro j _ hj
    have hc : Payment.carry (pay1 x).toStatement = 1 := by
      change ((List.range 20).find? fun j => !(Nat.testBit 1 j)).getD 20 = 1
      decide
    rw [hc] at hj ⊢
    change (if j = 1 then (merkleStep modelPoseidon24Ops.nodeCompress (leaf2 x) true (leaf1 x) : Payment.Digest)
      else Payment.emptyAt j) =
      if j < 1 ∨ Nat.testBit 1 j = false then Payment.emptyAt j else (pay0 x).after j
    rw [ite_eq_right hj]
    by_cases h0 : j = 0
    · subst j; simp
    · have hbit : Nat.testBit 1 j = false := by
        cases j with
        | zero => exact (h0 rfl).elim
        | succ k =>
          cases k with
          | zero => exact (hj rfl).elim
          | succ m =>
            change Nat.testBit 1 (m + 2) = false
            exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2^2)
              (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hbit]
  · change 1 ≤ 2^20; decide
  · exact fun h => False.elim (by exact (by decide : (1 : ℕ) ≠ 0) h)
  · intro j _ hj
    have ne : j ≠ 0 := by
      intro eq; subst j
      change Nat.testBit 1 0 = false at hj; revert hj; decide
    change (if j = 0 then leaf1 x else Payment.emptyAt j) = Payment.emptyAt j
    exact ite_eq_right ne
  · change 2 ≤ 2^20; decide
  · exact fun h => False.elim (by exact (by decide : (2 : ℕ) ≠ 0) h)
  · intro j _ hj
    have ne : j ≠ 1 := by
      intro eq; subst j
      change Nat.testBit 2 1 = false at hj; revert hj; decide
    exact ite_eq_right ne

def req0 (x : X) : PublicPayment := ⟨pay0 x, valid0 x, ⟨1, fun _ => 187, ⟨0, by decide⟩⟩, fun _ => 0⟩
def req1 (x : X) : PublicPayment := ⟨pay1 x, valid1 x, ⟨1, fun _ => 187, ⟨0, by decide⟩⟩, fun _ => 0⟩

theorem spend0 (x : X) : Spend (pubOf (req0 x)) (wit0 x) := by
  refine ⟨⟨rfl, ?_, rfl, rfl, rfl, rfl, fun h => absurd h (by change false ≠ true; decide), rfl⟩,
    rfl, fun _ => rfl⟩
  change 1000 = 600 + 363 + (37 : M).val
  decide

theorem spend1 (x : X) : Spend (pubOf (req1 x)) (wit1 x) := by
  refine ⟨⟨rfl, ?_, rfl, ?_, rfl, rfl, fun _ => rfl, rfl⟩, rfl, fun h => by contradiction⟩
  · change 363 = 250 + 76 + (37 : M).val
    decide
  · change (250 : M).val = 250
    decide

/-- Direct B3 linkage: spend 1 selects slot 1 (`true`) of spend 0's output pair leaf (`o = true`),
consuming spend 0's change commitment and change salt. -/
theorem linked (x : X) :
    (wit0 x).path 0 = (false, zeroDigest24) ∧
    (wit1 x).path 0 = (true, recCM0 x) ∧
    (wit1 x).pair.secondOccupied = true ∧
    (wit1 x).pair.hash = leaf1 x ∧
    (fromOutput (req0 x) (spend0 x)).pair.hash = (wit1 x).pair.hash ∧
    inputCommitmentB3 modelPoseidon24Ops (pubOf (req1 x)) (wit1 x) = (pubOf (req0 x)).changeCommitment ∧
    (wit1 x).salt = (wit0 x).changeSalt ∧
    (wit1 x).inputValue = (wit0 x).changeValue :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Continuous append-tree transition from `pay0` to `pay1`. -/
theorem appendContinuous (x : X) :
    (pay0 x).appendIndex = 0 ∧ (pay0 x).next = 1 ∧
    (pay1 x).appendIndex = (pay0 x).next ∧
    (pay1 x).sequenceNumber = (pay0 x).next ∧
    (pay1 x).next = 2 ∧
    (pay1 x).current = (pay0 x).nextRoot ∧
    (pay1 x).frontier = (pay0 x).after ∧
    (pay1 x).after 1 = merkleStep modelPoseidon24Ops.nodeCompress (leaf2 x) true (leaf1 x) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def target0 : Note 1 := ⟨.deposit 0 0, 0, .deposit 0 0 0⟩
def target1 : Note 1 := ⟨.output target0.path 0 false, 0, .spendChange 0⟩
def targetRec : Note 1 := ⟨.output target0.path 0 true, 0, .transferRecipient 0⟩
def targetChg1 : Note 1 := ⟨.output target1.path 0 false, 0, .spendChange 1⟩

def entry0 (x : X) : SpendEntryB3 := ⟨pubOf (req0 x), wit0 x⟩
def entry1 (x : X) : SpendEntryB3 := ⟨pubOf (req1 x), wit1 x⟩

def offerOf (p : PublicPayment) : Offer :=
  ⟨p.data, p.envelope, [], [], fun _ => 0, ⟨fun _ => 0, 0⟩⟩

/-- Adaptive client strategy that genuinely uses the prover's reply `r0`,
queries the shared random oracle on the proof bytes returned by both calls (`r = 2`),
and retains both prover replies, both oracle replies and the branch flag in `Out`. -/
def chainStrategy (_ : PublicPayment × PublicPayment) : Dialogue (Fin 2) Out 2 2 :=
  .pay 0 fun _ r0 =>
    .ask (match r0 with | .proof _ b => b | _ => []) fun d0 =>
      match r0 with
      | .proof _ _ =>
          .pay 1 fun _ r1 =>
            .ask (match r1 with | .proof _ b => b | _ => []) fun d1 =>
              .done (PMF.pure (true, r0, r1, d0, d1))
      | _ =>
          .pay 0 fun _ r1 =>
            .ask (match r1 with | .proof _ b => b | _ => []) fun d1 =>
              .done (PMF.pure (false, r0, r1, d0, d1))

def chainGame : Game d1 (Fin 2) Out 1 2 2 2 where
  start := PublicPayment × PublicPayment
  initialView x := (req0 x, req1 x)
  wallet x i := if i = 0 then req0 x else req1 x
  spend _ i := if i = 0 then target0 else target1
  recipient i := decide (i = 0)
  plaintext _ _ := []
  strategy := chainStrategy
  submit p _ _ i := if i = 0 then offerOf p.1 else offerOf p.2
  accept _ a := ∃ x, a = offerOf (req0 x) ∨ a = offerOf (req1 x)
  inventory x _ :=
    (if recipOwner = owner (x 0) then [targetRec] else []) ++
    (if (entry0 x).pub.nullifier ≠ (entry1 x).pub.nullifier then [targetChg1] else [])
  serial x i := by fin_cases i <;> rfl
  limit := by decide

def chainWallet : Wallet chainGame where
  wit x i := if i = 0 then wit0 x else wit1 x
  valid x i := by fin_cases i; exact spend0 x; exact spend1 x
  key x i := by fin_cases i <;> rfl
  salt x i := by fin_cases i <;> rfl

def chainRecovery : Recovery chainGame where
  observe b t := ((Live.sim b.family b.client t).tr_ask, [1, 0])
  recover _ _ _ := none
  ok _ _ := True
  opened _ _ _ := by
    intro b v i _ fresh
    fin_cases i
    · exact (fresh 0 (by change (0 : Fin 2) ∈ [1, 0]; simp) rfl).elim
    · exact (fresh 1 (by change (1 : Fin 2) ∈ [1, 0]; simp) rfl).elim

def chainEntries : SpendsB3 chainGame chainRecovery where
  extractB3 z i := if i = 0 then entry0 z.1 else entry1 z.1
  correct z _ i _ := by
    fin_cases i
    · exact ⟨rfl, spend0 z.1⟩
    · exact ⟨rfl, spend1 z.1⟩

theorem chainBound : BoundEntries chainGame chainRecovery chainEntries := by
  intro z _ i a _
  fin_cases i
  · exact ⟨(Payment.validated _ _).mpr ⟨valid0 z.1, rfl⟩, rfl⟩
  · exact ⟨(Payment.validated _ _).mpr ⟨valid1 z.1, rfl⟩, rfl⟩

/-- Intermediate B3 ledger after the deposit and transfer (used only on the
nullifier-collision branch where `entry1` shares `entry0`'s nullifier). -/
def midLedger (x : X) : CampaignLedgerB3 := ⟨[deposit x], [entry0 x]⟩

/-- Full post-payment B3 ledger containing the deposit, transfer `entry0` and withdrawal `entry1`. -/
def settled (x : X) : CampaignLedgerB3 := ⟨[deposit x], [entry0 x, entry1 x]⟩

/-- Pool-semantics ledger: `entry1` is settled whenever its nullifier differs from `entry0`'s. -/
def chainLedger (x : X) : CampaignLedgerB3 :=
  if (entry0 x).pub.nullifier ≠ (entry1 x).pub.nullifier then settled x else midLedger x

theorem midLedger_valid (x : X) : LedgerValidB3 d1 (midLedger x) where
  depositsValid i hi := by
    have eq : i = 0 := by simp [midLedger] at hi; omega
    subst eq
    exact ⟨by change 0 < (1000 : ℕ); decide, (deposit x).validPos, rfl⟩
  depositsDistinctPos i j hi hj ne := by
    simp only [midLedger, List.length_singleton] at hi hj
    exact (ne (by omega)).elim
  spendsValid i hi := by
    have eq : i = 0 := by simp [midLedger] at hi; omega
    subst eq
    exact spend0 x
  spendsDistinctNullifiers i j hi hj ne := by
    simp only [midLedger, List.length_singleton] at hi hj
    exact (ne (by omega)).elim

theorem settled_valid_of (x : X) (hnf : (entry0 x).pub.nullifier ≠ (entry1 x).pub.nullifier) :
    LedgerValidB3 d1 (settled x) where
  depositsValid i hi := by
    have eq : i = 0 := by simp [settled] at hi; omega
    subst eq
    exact ⟨by change 0 < (1000 : ℕ); decide, (deposit x).validPos, rfl⟩
  depositsDistinctPos i j hi hj ne := by
    simp only [settled, List.length_singleton] at hi hj
    exact (ne (by omega)).elim
  spendsValid i hi := by
    change i < 2 at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact spend0 x
    · exact spend1 x
  spendsDistinctNullifiers i j hi hj ne := by
    change i < 2 at hi; change j < 2 at hj
    rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnf
    · exact hnf.symm

theorem chainLedger_valid (x : X) : LedgerValidB3 d1 (chainLedger x) := by
  unfold chainLedger
  split
  · exact settled_valid_of x ‹_›
  · exact midLedger_valid x

def chainBook : HistoryB3 chainGame chainRecovery where
  ledger z := chainLedger z.1
  valid z _ := chainLedger_valid z.1
  registered z _ b hb := by
    have htar : targets chainGame z.1 (view chainGame chainRecovery z) =
        [target1, target0] ++
        ((if recipOwner = owner (z.1 0) then [targetRec] else []) ++
         (if (entry0 z.1).pub.nullifier ≠ (entry1 z.1).pub.nullifier then [targetChg1] else [])) := rfl
    rw [htar] at hb
    unfold backed chainLedger
    have hk0 : (entry0 z.1).pub.kind = .privateTransfer := rfl
    have hk1 : (entry1 z.1).pub.kind = .withdrawal := rfl
    by_cases hnf : (entry0 z.1).pub.nullifier ≠ (entry1 z.1).pub.nullifier
    · rw [ite_eq_left hnf]
      rw [ite_eq_left hnf] at hb
      simp only [settled, notesB3, createdNotesB3, List.zipIdx_cons,
        List.zipIdx_nil, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        hk0, hk1, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      by_cases hown : recipOwner = owner (z.1 0)
      · rw [ite_eq_left hown] at hb
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl, rfl, rfl⟩
        · exact ⟨_, Or.inl rfl, rfl, rfl, rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl), rfl, rfl, hown⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl, rfl, rfl⟩
      · rw [ite_eq_right hown] at hb
        simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl, rfl, rfl⟩
        · exact ⟨_, Or.inl rfl, rfl, rfl, rfl⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl, rfl, rfl⟩
    · rw [ite_eq_right hnf]
      rw [ite_eq_right hnf] at hb
      simp only [midLedger, notesB3, createdNotesB3, List.zipIdx_cons,
        List.zipIdx_nil, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        hk0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      by_cases hown : recipOwner = owner (z.1 0)
      · rw [ite_eq_left hown] at hb
        simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨_, Or.inr (Or.inr rfl), rfl, rfl, rfl⟩
        · exact ⟨_, Or.inl rfl, rfl, rfl, rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl), rfl, rfl, hown⟩
      · rw [ite_eq_right hown] at hb
        simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact ⟨_, Or.inr (Or.inr rfl), rfl, rfl, rfl⟩
        · exact ⟨_, Or.inl rfl, rfl, rfl, rfl⟩

theorem chainRegistry : Complete chainGame chainRecovery chainBook := by
  intro z _ c hc j own
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have htar : targets chainGame z.1 (view chainGame chainRecovery z) =
      [target1, target0] ++
      ((if recipOwner = owner (z.1 0) then [targetRec] else []) ++
       (if (entry0 z.1).pub.nullifier ≠ (entry1 z.1).pub.nullifier then [targetChg1] else [])) := rfl
  rw [htar]
  have hk0 : (entry0 z.1).pub.kind = .privateTransfer := rfl
  have hk1 : (entry1 z.1).pub.kind = .withdrawal := rfl
  change c ∈ notesB3 (chainLedger z.1) at hc
  unfold chainLedger at hc
  by_cases hnf : (entry0 z.1).pub.nullifier ≠ (entry1 z.1).pub.nullifier
  · rw [ite_eq_left hnf] at hc
    simp only [settled, notesB3, createdNotesB3, List.zipIdx_cons,
      List.zipIdx_nil, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      hk0, hk1, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨target0, by simp, rfl, rfl, rfl⟩
    · have hown : recipOwner = owner (z.1 0) := own
      exact ⟨targetRec, by simp [hown], rfl, rfl, rfl⟩
    · exact ⟨target1, by simp, rfl, rfl, rfl⟩
    · exact ⟨targetChg1, by simp [hnf], rfl, rfl, rfl⟩
  · rw [ite_eq_right hnf] at hc
    simp only [midLedger, notesB3, createdNotesB3, List.zipIdx_cons,
      List.zipIdx_nil, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      hk0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨target0, by simp, rfl, rfl, rfl⟩
    · have hown : recipOwner = owner (z.1 0) := own
      exact ⟨targetRec, by simp [hown], rfl, rfl, rfl⟩
    · exact ⟨target1, by simp, rfl, rfl, rfl⟩

#print axioms spend0
#print axioms spend1
#print axioms linked
#print axioms appendContinuous
#print axioms chainBound
#print axioms midLedger_valid
#print axioms settled_valid_of
#print axioms chainLedger_valid
#print axioms chainRegistry
end V2Model.B3Witness.Chain
