import model5.PublicPin3
import model4.Offer
import model4.Normal

/-!
# Parametric GoodKey-Guarded PIN-3 Withdrawal Witness Family (`V2Model.Model5`)

Constructs a genuine parametric PIN-3 withdrawal family anchored at the frozen
`5406a314` withdrawal (`V2Model.Withdrawal.pay`):
- `withdrawalParams : SpendParams` and `withdrawalSchedule : Pin3Schedule 1 1`
  record the key-independent spend parameters (amounts `1000 -> 700 + 37 + 263`,
  asset `77`, `changeOwner`, 24-level inclusion bits/siblings, `appendIndex = 5`,
  `frontier`, and input note salt) matching the frozen withdrawal.
- `payOf (p : PublicPin3 1 1) : Payment.Public` builds the on-chain public
  payment purely from `p : PublicPin3 1 1` (zero secret-key access) and is
  proved `Payment.validPublic (payOf p)` unconditionally for all `p`.
- `symWitness (x : Keys 1) : Witness M` builds the symbolic 57-block Poseidon2 +
  path + amounts + balance + row-1019 sentinel + row-1023 normalized witness
  for EVERY wallet key `x : Keys 1` satisfying `sentinelGood withdrawalSchedule x`
  (density `≈ 1 - 2/p`), and proves:
  1. `Valid (Pin3.relation (payOf (publishPin3 withdrawalSchedule x)).toStatement v2Geometry (symWitness x))`,
  2. `normal (coeffWitness (symWitness x))`,
  3. `opening (symWitness x) = input withdrawalSchedule.base x 0`.
- At `x = Withdrawal.testKeys`: `sentinelGood withdrawalSchedule Withdrawal.testKeys`
  and `payOf (publishPin3 withdrawalSchedule Withdrawal.testKeys) = Withdrawal.pay`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.Model5.ParametricWithdrawal

open V2 V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.Geom
open V2.Redirect V2.Redirect2 V2.ZK.P15 V2.ZK3 V2.ZK3.Honest V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2Model V2Model.Withdrawal V2Model.Model5
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-! ### 1. Exact symbolic block lemmas connecting `blockState` to `modelPoseidon24Ops` -/

theorem blockState_congr_sum {init1 abs1 init2 abs2 : StateM}
    (h : ∀ i, (if i < 14 then init1 i + abs1 i else init1 i) =
              (if i < 14 then init2 i + abs2 i else init2 i)) :
    ∀ k, 1 ≤ k → blockState init1 abs1 k = blockState init2 abs2 k := by
  have h1 : blockState init1 abs1 1 = blockState init2 abs2 1 := by
    simp only [blockState, funext h]
  intro k hk
  match k with
  | 0 => omega
  | 1 => exact h1
  | 2 => simp only [blockState, h1]
  | 3 => simp only [blockState, h1]
  | 4 => simp only [blockState, h1]
  | 5 => simp only [blockState, h1]
  | 6 => simp only [blockState, h1]
  | 7 => simp only [blockState, h1]
  | 8 => simp only [blockState, h1]
  | 9 => simp only [blockState, h1]
  | 10 => simp only [blockState, h1]
  | 11 => simp only [blockState, h1]
  | k + 12 => simp only [blockState]

def fin10 (n : ℕ) : Fin 10 := ⟨n % 10, Nat.mod_lt _ (by decide)⟩
def fin24 (n : ℕ) : Fin 24 := ⟨n % 24, Nat.mod_lt _ (by decide)⟩

def domInit (dom len : M) : StateM :=
  fun i => if i = 14 then dom else if i = 15 then len else 0

def nodeInit (right : Payment.Digest) : StateM :=
  fun i =>
    if 10 ≤ i ∧ i < 20 then right (fin10 (i - 10))
    else if i = 23 then (0x41531005 : M)
    else 0

def pad10 (d : Payment.Digest) : StateM :=
  fun i => if i < 10 then d (fin10 i) else 0

def noteAbs1 (pk salt : Payment.Digest) : StateM :=
  fun i =>
    if i < 10 then pk (fin10 i)
    else if i < 14 then salt (fin10 (i - 10))
    else 0

def noteAbs2 (salt : Payment.Digest) (val asset : M) : StateM :=
  fun i =>
    if i < 6 then salt (fin10 (i + 4))
    else if i = 6 then val
    else if i = 7 then asset
    else 0

def nfAbs1 (sk salt : Payment.Digest) : StateM :=
  fun i =>
    if i < 10 then sk (fin10 i)
    else if i < 14 then salt (fin10 (i - 10))
    else 0

def nfAbs2 (salt : Payment.Digest) : StateM :=
  fun i => if i < 6 then salt (fin10 (i + 4)) else 0

theorem fin10_of_lt {n : ℕ} (h : n < 10) : fin10 n = ⟨n, h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

theorem fin24_of_lt {n : ℕ} (h : n < 24) : fin24 n = ⟨n, h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

theorem blockState_nodeCompress (left right : Payment.Digest) (i : Fin 10) :
    blockState (nodeInit right) (pad10 left) 11 i.val =
      modelPoseidon24Ops.nodeCompress left right i := by
  unfold modelPoseidon24Ops
  dsimp only
  have h := blockState_congr_sum (init1 := nodeInit right) (abs1 := pad10 left)
    (init2 := fun k =>
      if hk : k < 10 then left ⟨k, hk⟩
      else if hk2 : k < 20 then right ⟨k - 10, by omega⟩
      else if k = 23 then (0x41531005 : M)
      else 0)
    (abs2 := fun _ => 0)
    (fun k => by
      unfold nodeInit pad10
      by_cases h10 : k < 10
      · have h14 : k < 14 := by omega
        have hn10 : ¬ (10 ≤ k ∧ k < 20) := by omega
        have hn23 : k ≠ 23 := by omega
        simp [h10, h14, hn10, hn23, fin10_of_lt h10]
      · by_cases h14 : k < 14
        · have h20 : k < 20 := by omega
          have h1020 : 10 ≤ k ∧ k < 20 := by omega
          simp [h10, h14, h20, h1020, fin10_of_lt (show k - 10 < 10 by omega)]
        · by_cases h20 : k < 20
          · have h1020 : 10 ≤ k ∧ k < 20 := by omega
            simp [h10, h14, h20, h1020, fin10_of_lt (show k - 10 < 10 by omega)]
          · have hn1020 : ¬ (10 ≤ k ∧ k < 20) := by omega
            simp [h10, h14, h20, hn1020])
    11 (by decide)
  exact congrFun h i.val

theorem blockState_owner (sk : Payment.Digest) (i : Fin 10) :
    blockState (domInit (0x41530001 : M) (10 : M)) (pad10 sk) 11 i.val =
      owner sk i := by
  unfold owner domInit pad10
  have h := blockState_congr_sum
    (init1 := fun k => if k = 14 then (0x41530001 : M) else if k = 15 then (10 : M) else 0)
    (abs1 := fun k => if k < 10 then sk (fin10 k) else 0)
    (init2 := fun k => if k = 14 then (0x41530001 : M) else if k = 15 then (10 : M) else 0)
    (abs2 := fun k => if hk : k < 10 then sk ⟨k, hk⟩ else 0)
    (fun k => by
      by_cases h10 : k < 10
      · simp [h10, show k < 14 by omega, fin10_of_lt h10]
      · simp [h10]) 11 (by decide)
  exact congrFun h i.val

theorem noteAbs1_eq (pk salt : Payment.Digest) :
    noteAbs1 pk salt = fun i =>
      if hi : i < 10 then pk ⟨i, hi⟩
      else if hi2 : i < 14 then salt ⟨i - 10, by omega⟩
      else 0 := by
  funext i; unfold noteAbs1
  by_cases h10 : i < 10
  · simp [h10, fin10_of_lt h10]
  · by_cases h14 : i < 14
    · simp [h10, h14, fin10_of_lt (show i - 10 < 10 by omega)]
    · simp [h10, h14]

theorem noteAbs2_eq (salt : Payment.Digest) (val asset : M) :
    noteAbs2 salt val asset = fun i =>
      if hi : i < 6 then salt ⟨i + 4, by omega⟩
      else if i = 6 then val
      else if i = 7 then asset
      else 0 := by
  funext i; unfold noteAbs2
  by_cases h6 : i < 6
  · simp [h6, fin10_of_lt (show i + 4 < 10 by omega)]
  · simp [h6]

theorem blockState_noteCommitment (pk : Payment.Digest) (val asset : M)
    (salt : Payment.Digest) (i : Fin 10) :
    blockState (blockState (domInit (0x41530003 : M) (22 : M)) (noteAbs1 pk salt) 11)
      (noteAbs2 salt val asset) 11 i.val =
      modelPoseidon24Ops.noteCommitment pk val asset salt i := by
  unfold modelPoseidon24Ops domInit
  dsimp only
  rw [noteAbs1_eq, noteAbs2_eq]

theorem nfAbs1_eq_first (sk salt : Payment.Digest) :
    nfAbs1 sk salt = V2.Redirect.first (joinInput sk salt) := by
  funext i; unfold nfAbs1 V2.Redirect.first joinInput
  by_cases h10 : i < 10
  · simp [h10, show i < 14 by omega, fin10_of_lt h10]
  · by_cases h14 : i < 14
    · simp [h10, h14, fin10_of_lt (show i - 10 < 10 by omega)]
    · simp [h10, h14]

theorem nfAbs2_eq_second (sk salt : Payment.Digest) :
    nfAbs2 salt = V2.Redirect.second (joinInput sk salt) := by
  funext i; unfold nfAbs2 V2.Redirect.second joinInput
  by_cases h6 : i < 6
  · have h10 : ¬ 14 + i < 10 := by omega
    simp only [h6, ↓reduceIte, ↓reduceDIte, h10, fin10_of_lt (show i + 4 < 10 by omega)]
    congr 1; apply Fin.ext; dsimp; omega
  · simp [h6]

theorem blockState_nf_full (sk salt : Payment.Digest) :
    blockState (blockState (domInit (0x41530002 : M) (20 : M)) (nfAbs1 sk salt) 11)
      (nfAbs2 salt) 11 = nullifierFinalState sk salt := by
  unfold nullifierFinalState domInit V2.Redirect.initial25
  rw [nfAbs1_eq_first sk salt, nfAbs2_eq_second sk salt]

theorem joinInput_eq_input {h m : ℕ} (s : Schedule h m) (x : Keys h) (l : Fin m) :
    joinInput (x (s.idx l)) (s.salt l) = input s x l := by
  funext i; unfold joinInput input
  by_cases h10 : i.val < 10 <;> simp [h10]

/-! ### 2. Frozen spend parameters and schedule anchored at `5406a314` -/

def frozenSalt : Payment.Digest := Withdrawal.schedule.salt 0

def frozenChangeOwner : Payment.Digest := fun i => (Withdrawal.value 492 i.val : M)

def frozenPathBits : Fin 24 → Bool :=
  fun l => decide (Withdrawal.value (913 + 4 * l.val) 0 = 1)

def frozenPathSiblings : Fin 24 → Payment.Digest :=
  fun l i =>
    let bit := Withdrawal.value (913 + 4 * l.val) 0
    (Withdrawal.value (914 + 4 * l.val) (10 * (1 - bit) + i.val) : M)

def withdrawalParams : SpendParams where
  transfer := false
  inputAmount := (1000 : M)
  outputAmount := (700 : M)
  fee := (37 : M)
  changeAmount := (263 : M)
  asset := (77 : M)
  changeOwner := frozenChangeOwner
  recipientOwner := fun _ => 0
  inputPathBits := frozenPathBits
  inputSiblings := frozenPathSiblings
  appendIndex := 5
  frontier := Withdrawal.pay.frontier

def withdrawalSchedule : Pin3Schedule 1 1 where
  base := Withdrawal.schedule
  params _ := withdrawalParams

theorem frozenPathBits_zero : frozenPathBits ⟨0, by decide⟩ = false := by
  unfold frozenPathBits; decide +kernel

theorem frozenPathSiblings_zero (i : Fin 10) : frozenPathSiblings ⟨0, by decide⟩ i = 0 := by
  unfold frozenPathSiblings
  fin_cases i <;> decide +kernel

/-! ### 3. Public payment builder from `PublicPin3 1 1` (zero secret-key access) -/

def payOf (p : PublicPin3 1 1) : Payment.Public where
  transfer := false
  anchor := p.anchor 0
  nullifier := p.serial 0
  recipient := fun _ => 0
  change := p.change 0
  amount := (700 : M)
  fee := (37 : M)
  asset := (77 : M)
  appendIndex := 5
  frontier := Withdrawal.pay.frontier
  nextRoot := p.nextRoot 0
  after j :=
    if j = 1 then p.after 0 1
    else if j = 2 then Withdrawal.pay.frontier 2
    else Payment.emptyAt j
  pool := Withdrawal.pay.pool
  domain := Withdrawal.pay.domain
  payout := Withdrawal.pay.payout
  destination := Withdrawal.pay.destination
  livePool := Withdrawal.pay.livePool
  liveDomain := Withdrawal.pay.liveDomain
  sequenceNumber := 5
  next := 6
  current := Withdrawal.pay.current

def stmtOf (p : PublicPin3 1 1) : Payment.Statement := (payOf p).toStatement

theorem carry_stmtOf (p : PublicPin3 1 1) : Payment.carry (stmtOf p) = 1 := by
  change ((List.range 20).find? (fun j => !(5 : ℕ).testBit j)).getD 20 = 1
  decide

theorem payOf_validPublic (p : PublicPin3 1 1) : Payment.validPublic (payOf p) := by
  have hc : Payment.carry (stmtOf p) = 1 := carry_stmtOf p
  have hbase := Withdrawal.publicValid
  refine ⟨hbase.1, ?_, hbase.2.2.1, ?_⟩
  · refine ⟨hbase.2.1.1, hbase.2.1.2.1, rfl, (by decide : 5 < 2^20), rfl, ?_⟩
    intro j hj hne
    change j ≠ Payment.carry (stmtOf p) at hne
    rw [hc] at hne
    change (payOf p).after j =
      if j < Payment.carry (stmtOf p) ∨ (5 : ℕ).testBit j = false then emptyAt j else Withdrawal.pay.frontier j
    rw [hc]
    unfold payOf; dsimp only
    rw [ite_eq_right hne]
    by_cases h2 : j = 2
    · subst h2; rfl
    · rw [ite_eq_right h2]
      have hbits : ∀ k : Fin 20, k.val ≠ 1 → k.val ≠ 2 → k.val < 1 ∨ (5 : ℕ).testBit k.val = false := by decide
      rw [ite_eq_left (hbits ⟨j, hj⟩ hne h2)]
  · refine ⟨(by decide : 6 ≤ 2^20), fun h => absurd h (by decide : (6 : ℕ) ≠ 0), ?_⟩
    intro j hj hbit
    have hbit' : (6 : ℕ).testBit j = false := hbit
    have h1 : j ≠ 1 := by rintro rfl; exact absurd hbit' (by decide)
    have h2 : j ≠ 2 := by rintro rfl; exact absurd hbit' (by decide)
    unfold payOf; dsimp only; rw [ite_eq_right h1, ite_eq_right h2]

def requestOf (p : PublicPin3 1 1) : V2.ZK3.Campaign.Seeded.Online.Wire.PublicPayment where
  data := payOf p
  valid := payOf_validPublic p
  envelope := Withdrawal.envelope
  fingerprints := fun _ => 0

def familyOf (p : PublicPin3 1 1) : Unit → V2.ZK3.Campaign.Seeded.Online.Wire.PublicPayment :=
  fun _ => requestOf p

/-! ### 4. Symbolic 57-block Poseidon2 trace for arbitrary `x : Keys 1` -/

def symSk (x : Keys 1) : Payment.Digest := x 0
def symOwn (x : Keys 1) : Payment.Digest := owner (symSk x)
def symInMid (x : Keys 1) : StateM :=
  blockState (domInit (0x41530003 : M) (22 : M)) (noteAbs1 (symOwn x) frozenSalt) 11
def symInCm (x : Keys 1) : Payment.Digest :=
  schedInCommitment withdrawalSchedule x 0
def symNfMid (x : Keys 1) : StateM :=
  blockState (domInit (0x41530002 : M) (20 : M)) (nfAbs1 (symSk x) frozenSalt) 11
def symNfFull (x : Keys 1) : StateM :=
  nullifierFinalState (symSk x) frozenSalt
def symChangeSalt (x : Keys 1) : Payment.Digest :=
  v2FaerieSaltSpec.changeSalt (symSk x) frozenSalt
def symChMid (x : Keys 1) : StateM :=
  blockState (domInit (0x41530003 : M) (22 : M)) (noteAbs1 frozenChangeOwner (symChangeSalt x)) 11
def symChCm (x : Keys 1) : Payment.Digest :=
  schedChangeCommitment withdrawalSchedule x 0
def symLeaf (x : Keys 1) : Payment.Digest :=
  appendLeaf false (fun _ => 0) (symChCm x)

def symIncCur (x : Keys 1) (l : ℕ) : Payment.Digest :=
  merkleRootAux frozenPathBits frozenPathSiblings (symInCm x) l

def symIncLeft (x : Keys 1) (l : Fin 24) : Payment.Digest :=
  if frozenPathBits l then frozenPathSiblings l else symIncCur x l.val

def symIncRight (x : Keys 1) (l : Fin 24) : Payment.Digest :=
  if frozenPathBits l then symIncCur x l.val else frozenPathSiblings l

def symAppCur (x : Keys 1) (j : ℕ) : Payment.Digest :=
  appendLevel 5 Withdrawal.pay.frontier (symLeaf x) j

def symInit (x : Keys 1) (b : ℕ) : StateM :=
  if b = 0 then domInit (0x41530001 : M) (10 : M)
  else if b = 1 then domInit (0x41530003 : M) (22 : M)
  else if b = 2 then symInMid x
  else if b = 3 then 0
  else if 4 ≤ b ∧ b < 25 then nodeInit (symIncRight x (fin24 (b - 4)))
  else if b = 25 then domInit (0x41530002 : M) (20 : M)
  else if b = 26 then symNfMid x
  else if b = 27 ∨ b = 28 ∨ b = 29 then 0
  else if b = 30 then domInit (0x41530003 : M) (22 : M)
  else if b = 31 then symChMid x
  else if b = 32 then 0
  else if b = 33 then nodeInit (fun _ => 0)
  else if 34 ≤ b ∧ b < 54 then
    let j := b - 34
    if (5 : ℕ).testBit j then nodeInit (symAppCur x j)
    else nodeInit (Payment.emptyAt j)
  else if 54 ≤ b ∧ b < 57 then nodeInit (symIncRight x (fin24 (b - 33)))
  else 0

def symAbs (x : Keys 1) (b : ℕ) : StateM :=
  if b = 0 then pad10 (symSk x)
  else if b = 1 then noteAbs1 (symOwn x) frozenSalt
  else if b = 2 then noteAbs2 frozenSalt (1000 : M) (77 : M)
  else if b = 3 then 0
  else if 4 ≤ b ∧ b < 25 then pad10 (symIncLeft x (fin24 (b - 4)))
  else if b = 25 then nfAbs1 (symSk x) frozenSalt
  else if b = 26 then nfAbs2 frozenSalt
  else if b = 27 ∨ b = 28 ∨ b = 29 then 0
  else if b = 30 then noteAbs1 frozenChangeOwner (symChangeSalt x)
  else if b = 31 then noteAbs2 (symChangeSalt x) (263 : M) (77 : M)
  else if b = 32 then 0
  else if b = 33 then pad10 (symChCm x)
  else if 34 ≤ b ∧ b < 54 then
    let j := b - 34
    if (5 : ℕ).testBit j then pad10 (Withdrawal.pay.frontier j)
    else pad10 (symAppCur x j)
  else if 54 ≤ b ∧ b < 57 then pad10 (symIncLeft x (fin24 (b - 33)))
  else 0

def symTailRow (x : Keys 1) (r c : ℕ) : M :=
  if 912 ≤ r ∧ r < 1008 ∧ r % 4 = 1 then
    let l := fin24 ((r - 913) / 4)
    if c = 0 then (if frozenPathBits l then 1 else 0)
    else if 1 ≤ c ∧ c < 11 then symIncCur x l.val (fin10 (c - 1))
    else 0
  else if 912 ≤ r ∧ r < 1008 ∧ r % 4 = 2 then
    let l := fin24 ((r - 914) / 4)
    if c < 10 then symIncLeft x l (fin10 c)
    else if c < 20 then symIncRight x l (fin10 (c - 10))
    else 0
  else if r = 1019 then
    if c = 0 then symInCm x ⟨9, by decide⟩
    else if c = 1 then (symInCm x ⟨9, by decide⟩)⁻¹
    else if c = 2 then symChCm x ⟨9, by decide⟩
    else if c = 3 then (symChCm x ⟨9, by decide⟩)⁻¹
    else 0
  else Withdrawal.row Withdrawal.table r c

def symRaw (x : Keys 1) (r c : ℕ) : M :=
  if r / 16 < 57 then blockRowM (symInit x (r / 16)) (symAbs x (r / 16)) (r % 16) c
  else symTailRow x r c

def symWitness (x : Keys 1) : IOP.Witness M := fun c i =>
  if (Payment.number i).val = 1023 then
    -(∑ r ∈ Finset.univ.erase (⟨1023, by decide⟩ : Fin 1024),
      if ZK3.Concrete.inactive (Payment.swapDigits r).val then symRaw x r.val c.val else 0)
  else symRaw x (Payment.number i).val c.val

/-! ### 5. Normalization and opening link for every `x : Keys 1` -/

private theorem table_1017_zero : ∀ j : Fin 13, Withdrawal.value 1017 j.val = 0 := by decide +kernel
private theorem table_1018_zero : ∀ j : Fin 13, Withdrawal.value 1018 j.val = 0 := by decide +kernel
private theorem table_1010_10 : (Withdrawal.value 1010 10 : M) = (700 : M) := congrArg Nat.cast (by decide +kernel : Withdrawal.value 1010 10 = 700)
private theorem table_1008_10 : Withdrawal.row Withdrawal.table 1008 10 = (1000 : M) := congrArg Nat.cast (by decide +kernel : Withdrawal.value 1008 10 = 1000)
private theorem table_1012_10 : Withdrawal.row Withdrawal.table 1012 10 = (263 : M) := congrArg Nat.cast (by decide +kernel : Withdrawal.value 1012 10 = 263)
private theorem table_L11 : Withdrawal.row Withdrawal.table 1008 10 = Withdrawal.row Withdrawal.table 1014 0 := congrArg Nat.cast (by decide +kernel : Withdrawal.value 1008 10 = Withdrawal.value 1014 0)
private theorem table_L12 : Withdrawal.row Withdrawal.table 1010 10 = Withdrawal.row Withdrawal.table 1014 1 := congrArg Nat.cast (by decide +kernel : Withdrawal.value 1010 10 = Withdrawal.value 1014 1)
private theorem table_L13 : Withdrawal.row Withdrawal.table 1012 10 = Withdrawal.row Withdrawal.table 1015 1 := congrArg Nat.cast (by decide +kernel : Withdrawal.value 1012 10 = Withdrawal.value 1015 1)
private theorem table_L14 : Withdrawal.row Withdrawal.table 1014 2 = Withdrawal.row Withdrawal.table 1015 0 := congrArg Nat.cast (by decide +kernel : Withdrawal.value 1014 2 = Withdrawal.value 1015 0)
private theorem table_1014_2 : Withdrawal.value 1014 2 = 300 := by decide +kernel
private theorem amt_vals_1008 :
    Withdrawal.value 1008 10 = 1000 ∧ Withdrawal.value 1009 10 = 0 ∧ Withdrawal.value 1020 10 = 0 ∧
    ∀ j : Fin 30, (if j.val < 10 then (Withdrawal.value 1008 j.val : M) else if j.val < 20 then
      (Withdrawal.value 1009 (j.val - 10) : M) else (Withdrawal.value 1020 (j.val - 20) : M)) =
      V2.ZK3.P15.bitM 1000 j.val := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro j; fin_cases j <;> decide +kernel
private theorem amt_vals_1010 :
    Withdrawal.value 1010 10 = 700 ∧ Withdrawal.value 1011 10 = 0 ∧ Withdrawal.value 1022 10 = 0 ∧
    ∀ j : Fin 30, (if j.val < 10 then (Withdrawal.value 1010 j.val : M) else if j.val < 20 then
      (Withdrawal.value 1011 (j.val - 10) : M) else (Withdrawal.value 1022 (j.val - 20) : M)) =
      V2.ZK3.P15.bitM 700 j.val := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro j; fin_cases j <;> decide +kernel
private theorem amt_vals_1012 :
    Withdrawal.value 1012 10 = 263 ∧ Withdrawal.value 1013 10 = 0 ∧ Withdrawal.value 1016 10 = 0 ∧
    ∀ j : Fin 30, (if j.val < 10 then (Withdrawal.value 1012 j.val : M) else if j.val < 20 then
      (Withdrawal.value 1013 (j.val - 10) : M) else (Withdrawal.value 1016 (j.val - 20) : M)) =
      V2.ZK3.P15.bitM 263 j.val := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro j; fin_cases j <;> decide +kernel
private theorem bal_vals_300 :
    (Withdrawal.value 1014 0 : M) - Withdrawal.value 1014 1 - Withdrawal.value 1014 2 = 0 ∧
    (Withdrawal.value 1015 0 : M) - Withdrawal.value 1015 1 - (37 : M) = 0 ∧
    ∀ j : Fin 30, (if j.val < 16 then (Withdrawal.value 1014 (3 + j.val) : M)
      else (Withdrawal.value 1015 (j.val - 14) : M)) = V2.ZK3.P15.bitM 300 j.val := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro j; fin_cases j <;> decide +kernel
private theorem bin_1000 : ∑ j : Fin 30, (2 : M) ^ j.val * V2.ZK3.P15.bitM 1000 j.val = (1000 : M) := by decide +kernel
private theorem bin_700 : ∑ j : Fin 30, (2 : M) ^ j.val * V2.ZK3.P15.bitM 700 j.val = (700 : M) := by decide +kernel
private theorem bin_263 : ∑ j : Fin 30, (2 : M) ^ j.val * V2.ZK3.P15.bitM 263 j.val = (263 : M) := by decide +kernel
private theorem bin_300 : ∑ j : Fin 30, (2 : M) ^ j.val * V2.ZK3.P15.bitM 300 j.val = (300 : M) := by decide +kernel

section SymbolicProofs
attribute [local irreducible] Withdrawal.table Withdrawal.wTraceLog

theorem symInit_inc_lo (x : Keys 1) (l : Fin 24) (hl : l.val < 21) :
    symInit x (4 + l.val) = nodeInit (symIncRight x l) := by
  unfold symInit
  have h4 : 4 ≤ 4 + l.val ∧ 4 + l.val < 25 := by omega
  simp only [show 4 + l.val ≠ 0 by omega, show 4 + l.val ≠ 1 by omega,
    show 4 + l.val ≠ 2 by omega, show 4 + l.val ≠ 3 by omega, h4, and_self, ↓reduceIte]
  rw [show 4 + l.val - 4 = l.val by omega, fin24_of_lt l.isLt]

theorem symAbs_inc_lo (x : Keys 1) (l : Fin 24) (hl : l.val < 21) :
    symAbs x (4 + l.val) = pad10 (symIncLeft x l) := by
  unfold symAbs
  have h4 : 4 ≤ 4 + l.val ∧ 4 + l.val < 25 := by omega
  simp only [show 4 + l.val ≠ 0 by omega, show 4 + l.val ≠ 1 by omega,
    show 4 + l.val ≠ 2 by omega, show 4 + l.val ≠ 3 by omega, h4, and_self, ↓reduceIte]
  rw [show 4 + l.val - 4 = l.val by omega, fin24_of_lt l.isLt]

theorem symInit_inc_hi (x : Keys 1) (l : Fin 24) (hl : ¬ l.val < 21) :
    symInit x (54 + (l.val - 21)) = nodeInit (symIncRight x l) := by
  unfold symInit
  have h54 : 54 ≤ 54 + (l.val - 21) ∧ 54 + (l.val - 21) < 57 := by omega
  simp only [show 54 + (l.val - 21) ≠ 0 by omega, show 54 + (l.val - 21) ≠ 1 by omega,
    show 54 + (l.val - 21) ≠ 2 by omega, show 54 + (l.val - 21) ≠ 3 by omega,
    show ¬ (4 ≤ 54 + (l.val - 21) ∧ 54 + (l.val - 21) < 25) by omega,
    show 54 + (l.val - 21) ≠ 25 by omega, show 54 + (l.val - 21) ≠ 26 by omega,
    show ¬ (54 + (l.val - 21) = 27 ∨ 54 + (l.val - 21) = 28 ∨ 54 + (l.val - 21) = 29) by omega,
    show 54 + (l.val - 21) ≠ 30 by omega, show 54 + (l.val - 21) ≠ 31 by omega,
    show 54 + (l.val - 21) ≠ 32 by omega, show 54 + (l.val - 21) ≠ 33 by omega,
    show ¬ (34 ≤ 54 + (l.val - 21) ∧ 54 + (l.val - 21) < 54) by omega,
    h54, and_self, ↓reduceIte]
  rw [show 54 + (l.val - 21) - 33 = l.val by omega, fin24_of_lt l.isLt]

theorem symAbs_inc_hi (x : Keys 1) (l : Fin 24) (hl : ¬ l.val < 21) :
    symAbs x (54 + (l.val - 21)) = pad10 (symIncLeft x l) := by
  unfold symAbs
  have h54 : 54 ≤ 54 + (l.val - 21) ∧ 54 + (l.val - 21) < 57 := by omega
  simp only [show 54 + (l.val - 21) ≠ 0 by omega, show 54 + (l.val - 21) ≠ 1 by omega,
    show 54 + (l.val - 21) ≠ 2 by omega, show 54 + (l.val - 21) ≠ 3 by omega,
    show ¬ (4 ≤ 54 + (l.val - 21) ∧ 54 + (l.val - 21) < 25) by omega,
    show 54 + (l.val - 21) ≠ 25 by omega, show 54 + (l.val - 21) ≠ 26 by omega,
    show ¬ (54 + (l.val - 21) = 27 ∨ 54 + (l.val - 21) = 28 ∨ 54 + (l.val - 21) = 29) by omega,
    show 54 + (l.val - 21) ≠ 30 by omega, show 54 + (l.val - 21) ≠ 31 by omega,
    show 54 + (l.val - 21) ≠ 32 by omega, show 54 + (l.val - 21) ≠ 33 by omega,
    show ¬ (34 ≤ 54 + (l.val - 21) ∧ 54 + (l.val - 21) < 54) by omega,
    h54, and_self, ↓reduceIte]
  rw [show 54 + (l.val - 21) - 33 = l.val by omega, fin24_of_lt l.isLt]

theorem symInit_app (x : Keys 1) (j : Fin 20) :
    symInit x (34 + j.val) =
      if (5 : ℕ).testBit j.val then nodeInit (symAppCur x j.val) else nodeInit (Payment.emptyAt j.val) := by
  unfold symInit
  have h34 : 34 ≤ 34 + j.val ∧ 34 + j.val < 54 := by omega
  simp only [show 34 + j.val ≠ 0 by omega, show 34 + j.val ≠ 1 by omega,
    show 34 + j.val ≠ 2 by omega, show 34 + j.val ≠ 3 by omega,
    show ¬ (4 ≤ 34 + j.val ∧ 34 + j.val < 25) by omega,
    show 34 + j.val ≠ 25 by omega, show 34 + j.val ≠ 26 by omega,
    show ¬ (34 + j.val = 27 ∨ 34 + j.val = 28 ∨ 34 + j.val = 29) by omega,
    show 34 + j.val ≠ 30 by omega, show 34 + j.val ≠ 31 by omega,
    show 34 + j.val ≠ 32 by omega, show 34 + j.val ≠ 33 by omega,
    h34, and_self, ↓reduceIte, show 34 + j.val - 34 = j.val by omega]

theorem symAbs_app (x : Keys 1) (j : Fin 20) :
    symAbs x (34 + j.val) =
      if (5 : ℕ).testBit j.val then pad10 (Withdrawal.pay.frontier j.val) else pad10 (symAppCur x j.val) := by
  unfold symAbs
  have h34 : 34 ≤ 34 + j.val ∧ 34 + j.val < 54 := by omega
  simp only [show 34 + j.val ≠ 0 by omega, show 34 + j.val ≠ 1 by omega,
    show 34 + j.val ≠ 2 by omega, show 34 + j.val ≠ 3 by omega,
    show ¬ (4 ≤ 34 + j.val ∧ 34 + j.val < 25) by omega,
    show 34 + j.val ≠ 25 by omega, show 34 + j.val ≠ 26 by omega,
    show ¬ (34 + j.val = 27 ∨ 34 + j.val = 28 ∨ 34 + j.val = 29) by omega,
    show 34 + j.val ≠ 30 by omega, show 34 + j.val ≠ 31 by omega,
    show 34 + j.val ≠ 32 by omega, show 34 + j.val ≠ 33 by omega,
    h34, and_self, ↓reduceIte, show 34 + j.val - 34 = j.val by omega]

theorem symInit_b25 (x : Keys 1) : symInit x 25 = domInit (0x41530002 : M) (20 : M) := by
  unfold symInit; simp
theorem symAbs_b25 (x : Keys 1) : symAbs x 25 = nfAbs1 (symSk x) frozenSalt := by
  unfold symAbs; simp
theorem symInit_b26 (x : Keys 1) : symInit x 26 = symNfMid x := by
  unfold symInit; simp
theorem symAbs_b26 (x : Keys 1) : symAbs x 26 = nfAbs2 frozenSalt := by
  unfold symAbs; simp
theorem symInit_b30 (x : Keys 1) : symInit x 30 = domInit (0x41530003 : M) (22 : M) := by
  unfold symInit; simp
theorem symAbs_b30 (x : Keys 1) : symAbs x 30 = noteAbs1 frozenChangeOwner (symChangeSalt x) := by
  unfold symAbs; simp
theorem symInit_b31 (x : Keys 1) : symInit x 31 = symChMid x := by
  unfold symInit; simp
theorem symAbs_b31 (x : Keys 1) : symAbs x 31 = noteAbs2 (symChangeSalt x) (263 : M) (77 : M) := by
  unfold symAbs; simp
theorem symInit_b33 (x : Keys 1) : symInit x 33 = nodeInit (fun _ => 0) := by
  unfold symInit; simp
theorem symAbs_b33 (x : Keys 1) : symAbs x 33 = pad10 (symChCm x) := by
  unfold symAbs; simp

theorem symCell (x : Keys 1) {r c : ℕ} (hr : r < 1023) (hc : c < 27) :
    Payment.cell (Payment.ordered v2Geometry (symWitness x)) r c =
      algebraMap M F (symRaw x r c) := by
  simp only [Payment.cell, Payment.ordered, symWitness, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply, Nat.mod_eq_of_lt (show r < 1024 by omega), Nat.mod_eq_of_lt hc,
    show r ≠ 1023 by omega, ↓reduceIte]
  rfl

theorem symWitness_normal (x : Keys 1) : normal (coeffWitness (symWitness x)) := by
  funext c
  unfold ZK3.Concrete.observe
  simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Pi.zero_apply, smul_eq_mul]
  let r1023 : Fin 1024 := ⟨1023, by decide⟩
  let π : Equiv.Perm (Fin 1024) := Payment.involution.toPerm Payment.swapDigits
  have h1023 : ZK3.Concrete.inactive (1023 : ℕ) = true := by decide
  rw [← Equiv.sum_comp π]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1023)]
  have hterm : ∀ r : Fin 1024,
      (if ZK3.Concrete.inactive (π r).val = true then (1 : M) else 0) *
        coeffWitness (symWitness x) c (Payment.number.symm (π r)) =
      if ZK3.Concrete.inactive (Payment.swapDigits r).val = true then
        symWitness x c (Payment.number.symm r) else 0 := by
    intro r
    have hpi : π r = Payment.swapDigits r := rfl
    have hcw : coeffWitness (symWitness x) c (Payment.number.symm (π r)) =
        symWitness x c (Payment.number.symm r) := by
      rw [hpi]
      unfold coeffWitness IOP.unpermute
      rw [V2.ZK3.P15.perm_number_symm, Payment.involution]
    rw [hcw]
    by_cases h : ZK3.Concrete.inactive (Payment.swapDigits r).val = true
    · rw [ite_eq_left (by rwa [hpi]), ite_eq_left h, one_mul]
    · rw [ite_eq_right (by rwa [hpi]), ite_eq_right h, zero_mul]
  rw [hterm r1023]
  rw [Finset.sum_congr rfl fun r _ => hterm r]
  have hsw : Payment.swapDigits r1023 = r1023 := V2.ZK3.P15.swapDigits_1023
  rw [hsw, ite_eq_left h1023]
  have h1023_val : symWitness x c (Payment.number.symm r1023) =
      -(∑ r ∈ Finset.univ.erase r1023,
        if ZK3.Concrete.inactive (Payment.swapDigits r).val then symRaw x r.val c.val else 0) := by
    unfold symWitness; simp [r1023]
  rw [h1023_val]
  have hrest : (∑ r ∈ Finset.univ.erase r1023,
      if ZK3.Concrete.inactive (Payment.swapDigits r).val = true then
        symWitness x c (Payment.number.symm r) else 0) =
      ∑ r ∈ Finset.univ.erase r1023,
        if ZK3.Concrete.inactive (Payment.swapDigits r).val = true then
          symRaw x r.val c.val else 0 := by
    apply Finset.sum_congr rfl
    intro r hr
    have hne : r.val ≠ 1023 := fun h => (Finset.ne_of_mem_erase hr) (Fin.ext h)
    unfold symWitness; simp [hne]
  rw [hrest, neg_add_cancel]

private theorem symRaw_init (x : Keys 1) (b c : ℕ) (hb : b < 57) (hc : c < 24) :
    symRaw x (16 * b) c = symInit x b c := by
  unfold symRaw
  have hdiv : (16 * b) / 16 = b := by omega
  have hmod : (16 * b) % 16 = 0 := by omega
  rw [hdiv, hmod, ite_eq_left hb, V2.ZK3.P15.blockRowM_lt24 _ _ _ (by decide) _ hc,
    V2.ZK3.P15.blockState_zero]

private theorem symRaw_out (x : Keys 1) (b c : ℕ) (hb : b < 57) (hc : c < 24) :
    symRaw x (16 * b + 11) c = blockState (symInit x b) (symAbs x b) 11 c := by
  unfold symRaw
  have hdiv : (16 * b + 11) / 16 = b := by omega
  have hmod : (16 * b + 11) % 16 = 11 := by omega
  rw [hdiv, hmod, ite_eq_left hb, V2.ZK3.P15.blockRowM_lt24 _ _ _ (by decide) _ hc]

private theorem symRaw_abs (x : Keys 1) (b c : ℕ) (hb : b < 57) (hc : c < 24) :
    symRaw x (16 * b + 12) c = symAbs x b c := by
  unfold symRaw
  have hdiv : (16 * b + 12) / 16 = b := by omega
  have hmod : (16 * b + 12) % 16 = 12 := by omega
  rw [hdiv, hmod, ite_eq_left hb]
  simp [blockRowM, hc]

private theorem symRaw_tail (x : Keys 1) {r c : ℕ} (hr : 912 ≤ r) :
    symRaw x r c = symTailRow x r c := by
  unfold symRaw; rw [ite_eq_right (by omega)]

theorem symWitness_opening (x : Keys 1) :
    opening (symWitness x) = input withdrawalSchedule.base x 0 := by
  funext i
  have hi20 : i.val < 20 := i.isLt
  unfold opening V2.Redirect.word input withdrawalSchedule
  dsimp only [Withdrawal.schedule]
  by_cases h14 : i.val < 14
  · rw [ite_eq_left h14]
    have hw : symWitness x ⟨i.val % 27, by omega⟩ (number.symm ⟨412 % 1024, by omega⟩) =
        symRaw x (16 * 25 + 12) i.val := by
      unfold symWitness; simp [Nat.mod_eq_of_lt (show i.val < 27 by omega)]
    rw [hw, symRaw_abs x 25 i.val (by decide) (by omega), symAbs_b25]
    unfold nfAbs1 symSk frozenSalt
    by_cases h10 : i.val < 10
    · simp [h10, fin10_of_lt h10]
    · simp only [h10, ↓reduceIte, h14, fin10_of_lt (show i.val - 10 < 10 by omega)]
      rfl
  · rw [ite_eq_right h14]
    have hlt6 : i.val - 14 < 6 := by omega
    have hw : symWitness x ⟨(i.val - 14) % 27, by omega⟩ (number.symm ⟨428 % 1024, by omega⟩) =
        symRaw x (16 * 26 + 12) (i.val - 14) := by
      unfold symWitness; simp [Nat.mod_eq_of_lt (show i.val - 14 < 27 by omega)]
    rw [hw, symRaw_abs x 26 (i.val - 14) (by decide) (by omega), symAbs_b26]
    unfold nfAbs2 frozenSalt Withdrawal.schedule
    dsimp only
    have hn10 : ¬ i.val < 10 := by omega
    simp only [hlt6, ↓reduceIte, hn10, fin10_of_lt (show i.val - 14 + 4 < 10 by omega)]
    congr 1; apply Fin.ext; dsimp; omega

/-! ### 6. Symbolic block outputs -/

theorem symOut_b0 (x : Keys 1) (i : Fin 10) :
    blockState (symInit x 0) (symAbs x 0) 11 i.val = symOwn x i := by
  unfold symInit symAbs symOwn; simp only [↓reduceIte]
  exact blockState_owner (symSk x) i

theorem symOut_b1 (x : Keys 1) :
    blockState (symInit x 1) (symAbs x 1) 11 = symInMid x := by
  unfold symInit symAbs symInMid; simp

theorem symOut_b2 (x : Keys 1) (i : Fin 10) :
    blockState (symInit x 2) (symAbs x 2) 11 i.val = symInCm x i := by
  unfold symInit symAbs symInCm schedInCommitment withdrawalSchedule withdrawalParams symInMid symOwn
  dsimp only [Withdrawal.schedule]
  simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  exact blockState_noteCommitment (owner (symSk x)) 1000 77 frozenSalt i

theorem symOut_b25 (x : Keys 1) :
    blockState (symInit x 25) (symAbs x 25) 11 = symNfMid x := by
  rw [symInit_b25, symAbs_b25]; rfl

theorem symOut_b26 (x : Keys 1) :
    blockState (symInit x 26) (symAbs x 26) 11 = symNfFull x := by
  rw [symInit_b26, symAbs_b26]
  exact blockState_nf_full (symSk x) frozenSalt

theorem symOut_b30 (x : Keys 1) :
    blockState (symInit x 30) (symAbs x 30) 11 = symChMid x := by
  rw [symInit_b30, symAbs_b30]; rfl

theorem symOut_b31 (x : Keys 1) (i : Fin 10) :
    blockState (symInit x 31) (symAbs x 31) 11 i.val = symChCm x i := by
  rw [symInit_b31, symAbs_b31]
  exact blockState_noteCommitment frozenChangeOwner 263 77 (symChangeSalt x) i

theorem symOut_b33 (x : Keys 1) (i : Fin 10) :
    blockState (symInit x 33) (symAbs x 33) 11 i.val = symLeaf x i := by
  rw [symInit_b33, symAbs_b33]
  exact blockState_nodeCompress (symChCm x) (fun _ => 0) i

theorem symOut_inc (x : Keys 1) (l : Fin 24) (i : Fin 10) :
    let b := if l.val < 21 then 4 + l.val else 54 + (l.val - 21)
    blockState (symInit x b) (symAbs x b) 11 i.val = symIncCur x (l.val + 1) i := by
  dsimp only
  have hstep : symIncCur x (l.val + 1) i =
      modelPoseidon24Ops.nodeCompress (symIncLeft x l) (symIncRight x l) i := by
    unfold symIncCur merkleRootAux symIncLeft symIncRight
    rw [dite_eq_left l.isLt]
    cases frozenPathBits l <;> rfl
  rw [hstep]
  by_cases hl : l.val < 21
  · rw [ite_eq_left hl, symInit_inc_lo x l hl, symAbs_inc_lo x l hl]
    exact blockState_nodeCompress (symIncLeft x l) (symIncRight x l) i
  · rw [ite_eq_right hl, symInit_inc_hi x l hl, symAbs_inc_hi x l hl]
    exact blockState_nodeCompress (symIncLeft x l) (symIncRight x l) i

theorem symOut_app (x : Keys 1) (j : Fin 20) (i : Fin 10) :
    blockState (symInit x (34 + j.val)) (symAbs x (34 + j.val)) 11 i.val =
      symAppCur x (j.val + 1) i := by
  rw [symInit_app x j, symAbs_app x j]
  change blockState _ _ 11 i.val =
    (if (5 : ℕ).testBit j.val then modelPoseidon24Ops.nodeCompress (Withdrawal.pay.frontier j.val) (symAppCur x j.val)
     else modelPoseidon24Ops.nodeCompress (symAppCur x j.val) (Payment.emptyAt j.val)) i
  by_cases hbit : (5 : ℕ).testBit j.val = true
  · rw [ite_eq_left hbit, ite_eq_left hbit, ite_eq_left hbit]
    exact blockState_nodeCompress (Withdrawal.pay.frontier j.val) (symAppCur x j.val) i
  · rw [ite_eq_right hbit, ite_eq_right hbit, ite_eq_right hbit]
    exact blockState_nodeCompress (symAppCur x j.val) (Payment.emptyAt j.val) i

/-! ### 7. Proof of `Valid (Pin3.relation (stmtOf (publishPin3 withdrawalSchedule x)) v2Geometry (symWitness x))` -/

private theorem xor12_fin : ∀ b : Fin 64, ∀ lr : Fin 16,
    (16 * b.val + lr.val) ^^^ 12 = 16 * b.val + (lr.val ^^^ 12) := by
  decide +kernel

private theorem xor12_lt16 : ∀ lr : Fin 16, lr.val ^^^ 12 < 16 := by
  decide

private theorem sym_poseidon_zero (x : Keys 1) (r g : ℕ) (hr : r < 1024) :
    Payment.poseidon r
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) r)
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) (r + 1))
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) (r ^^^ 12)) g = 0 := by
  by_cases hcond : r / 16 < 57 ∧ r % 16 < 11
  · rcases hcond with ⟨hb, hlr⟩
    let b := r / 16
    let lr := r % 16
    have hr_eq : r = 16 * b + lr := by omega
    have hr1_eq : r + 1 = 16 * b + (lr + 1) := by omega
    have hrx_eq : r ^^^ 12 = 16 * b + (lr ^^^ 12) := by
      conv_lhs => rw [hr_eq]; exact xor12_fin ⟨b, by omega⟩ ⟨lr, by omega⟩
    have hxr_lt : lr ^^^ 12 < 16 := xor12_lt16 ⟨lr, by omega⟩
    have hblk (k : ℕ) (hk : k < 16) (c : ℕ) (hc : c < 27) :
        Payment.cell (Payment.ordered v2Geometry (symWitness x)) (16 * b + k) c =
          V2.ZK3.P15.liftState (blockRowM (symInit x b) (symAbs x b) k) c := by
      rw [symCell x (by omega) hc]
      unfold symRaw V2.ZK3.P15.liftState
      rw [show (16 * b + k) / 16 = b by omega, show (16 * b + k) % 16 = k by omega, ite_eq_left hb]
    rw [V2.ZK3.P15.poseidon_state_congr r g
      (z₂ := V2.ZK3.P15.liftState (blockRowM (symInit x b) (symAbs x b) lr))
      (y₂ := V2.ZK3.P15.liftState (blockRowM (symInit x b) (symAbs x b) (lr + 1)))
      (x₂ := V2.ZK3.P15.liftState (blockRowM (symInit x b) (symAbs x b) (lr ^^^ 12)))
      (fun c hc => by rw [hr_eq]; exact hblk lr (by omega) c hc)
      (fun c hc => by rw [hr1_eq]; exact hblk (lr + 1) (by omega) c (by omega))
      (fun c hc => by rw [hrx_eq]; exact hblk (lr ^^^ 12) hxr_lt c (by omega))]
    rw [hr_eq]
    exact V2.ZK3.P15.blockRowM_poseidon _ _ b lr g hb hlr
  · unfold Payment.poseidon; rw [ite_eq_right hcond]

private theorem sym_tail_eq_table (x : Keys 1) {r c : ℕ}
    (hr1 : r = 1000 ∨ (1008 ≤ r ∧ r ≤ 1018) ∨ r = 1020 ∨ r = 1022) (hc : c < 24) :
    Payment.cell (Payment.ordered v2Geometry (symWitness x)) r c =
      algebraMap M F (Withdrawal.value r c : M) := by
  have hr_lt : r < 1023 := by omega
  have hr_ge : 912 ≤ r := by omega
  rw [symCell x hr_lt (by omega), symRaw_tail x hr_ge]
  unfold symTailRow
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

private theorem sym_initial_zero (x : Keys 1) (r i : ℕ) (hr : r < 1024) (hl : r % 16 = 0) (hi : i < 24) :
    Payment.initial (stmtOf (publishPin3 withdrawalSchedule x)) (r / 16)
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) r) i = 0 := by
  have hreq : r = 16 * (r / 16) := by omega
  unfold Payment.initial Payment.node Payment.fixed Payment.note stmtOf payOf
  dsimp only
  generalize hb_eq : r / 16 = b
  rw [hb_eq] at hreq
  by_cases hnode : (4 ≤ b ∧ b < 25) ∨ (33 ≤ b ∧ b < 57)
  · rw [ite_eq_left hnode]
    by_cases hi10 : 10 ≤ i ∧ i < 20
    · rw [ite_eq_left hi10]
    · rw [ite_eq_right hi10]
      have hb57 : b < 57 := by omega
      rw [symCell x (by omega) (by omega), hreq, symRaw_init x b i hb57 hi]
      have hval : symInit x b i = if i = 23 then (0x41531005 : M) else 0 := by
        rcases hnode with h4 | h33
        · have := symInit_inc_lo x ⟨b - 4, by omega⟩ (by dsimp; omega)
          rw [show 4 + (b - 4) = b by omega] at this
          rw [this]; unfold nodeInit; simp [hi10]
        · by_cases hb33 : b = 33
          · subst hb33; rw [symInit_b33]; unfold nodeInit; simp [hi10]
          · by_cases hb54 : 34 ≤ b ∧ b < 54
            · have := symInit_app x ⟨b - 34, by omega⟩
              rw [show 34 + (b - 34) = b by omega] at this
              rw [this]
              by_cases hbit : (5 : ℕ).testBit (b - 34) = true
              · rw [ite_eq_left hbit]; unfold nodeInit; simp [hi10]
              · rw [ite_eq_right hbit]; unfold nodeInit; simp [hi10]
            · have := symInit_inc_hi x ⟨b - 33, by omega⟩ (by dsimp; omega)
              rw [show 54 + (b - 33 - 21) = b by omega] at this
              rw [this]; unfold nodeInit; simp [hi10]
      rw [hval]
      split_ifs <;> simp [map_ofNat]
  · rw [ite_eq_right hnode]
    split
    · rename_i hcond
      have hb_cases : b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 25 ∨ b = 27 ∨ b = 28 ∨ b = 29 ∨ b = 30 ∨ b = 32 := by
        simp only [Bool.false_eq_true, false_and, or_false, true_and] at hcond
        omega
      have hb57 : b < 57 := by omega
      rw [symCell x (by omega) (by omega), hreq, symRaw_init x b i hb57 hi]
      rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hsi : symInit x 0 = domInit (0x41530001 : M) (10 : M) := by unfold symInit; simp
        rw [hsi]; unfold domInit; by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15, map_ofNat]
      · have hsi : symInit x 1 = domInit (0x41530003 : M) (22 : M) := by unfold symInit; simp
        rw [hsi]; unfold domInit; by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15, map_ofNat]
      · have hsi : symInit x 3 = 0 := by unfold symInit; simp
        rw [hsi]; by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15]
      · rw [symInit_b25]; unfold domInit; by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15, map_ofNat]
      · have hsi : symInit x 27 = 0 := by unfold symInit; simp
        rw [hsi]; by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15]
      · have hsi : symInit x 28 = 0 := by unfold symInit; simp
        rw [hsi]; by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15]
      · have hsi : symInit x 29 = 0 := by unfold symInit; simp
        rw [hsi]; by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15]
      · rw [symInit_b30]; unfold domInit; by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15, map_ofNat]
      · have hsi : symInit x 32 = 0 := by unfold symInit; simp
        rw [hsi]; by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15]
    · rfl

private theorem sym_padding_zero (x : Keys 1) (r i : ℕ) (hb : r / 16 < 57) (hl : r % 16 = 12)
    (hi : i < 24) (hc : Payment.chunk (stmtOf (publishPin3 withdrawalSchedule x)) (r / 16) ≤ i) :
    Payment.cell (Payment.ordered v2Geometry (symWitness x)) r i = 0 := by
  have hreq : r = 16 * (r / 16) + 12 := by omega
  rw [symCell x (by omega) (by omega), hreq, symRaw_abs x (r / 16) i hb hi]
  generalize hb_eq : r / 16 = b at hb hc
  have hzero : symAbs x b i = 0 := by
    unfold Payment.chunk Payment.fixed Payment.node stmtOf payOf at hc
    dsimp only at hc
    by_cases h0 : b = 0
    · subst h0; have : 10 ≤ i := by simpa using hc
      unfold symAbs pad10; simp [show ¬ i < 10 by omega]
    · by_cases h1 : b = 1
      · subst h1; have : 14 ≤ i := by simpa using hc
        unfold symAbs noteAbs1; simp [show ¬ i < 10 by omega, show ¬ i < 14 by omega]
      · by_cases h2 : b = 2
        · subst h2; have : 8 ≤ i := by simpa using hc
          unfold symAbs noteAbs2; simp [show ¬ i < 6 by omega, show i ≠ 6 by omega, show i ≠ 7 by omega]
        · by_cases h3 : b = 3
          · subst h3; unfold symAbs; simp
          · by_cases h4 : 4 ≤ b ∧ b < 25
            · have h10 : 10 ≤ i := by
                have hnf : ¬ (b = 3 ∨ b = 29 ∨ b = 32 ∨ b = 27 ∨ b = 28) := by omega
                simp only [show b ≠ 3 by omega, show b ≠ 29 by omega, show b ≠ 32 by omega,
                  show b ≠ 27 by omega, show b ≠ 28 by omega, show b ≠ 26 by omega,
                  show b ≠ 2 by omega, show b ≠ 31 by omega, show b ≠ 0 by omega,
                  Bool.false_eq_true, false_and, true_and, or_false, or_self, ↓reduceIte, h4, true_or] at hc
                exact hc
              have := symAbs_inc_lo x ⟨b - 4, by omega⟩ (by dsimp; omega)
              rw [show 4 + (b - 4) = b by omega] at this
              rw [this]; unfold pad10; simp [show ¬ i < 10 by omega]
            · by_cases h25 : b = 25
              · subst h25; have : 14 ≤ i := by simpa using hc
                rw [symAbs_b25]; unfold nfAbs1; simp [show ¬ i < 10 by omega, show ¬ i < 14 by omega]
              · by_cases h26 : b = 26
                · subst h26; have : 6 ≤ i := by simpa using hc
                  rw [symAbs_b26]; unfold nfAbs2; simp [show ¬ i < 6 by omega]
                · by_cases h27 : b = 27 ∨ b = 28 ∨ b = 29
                  · unfold symAbs; simp [h0, h1, h2, h3, h4, h25, h26, h27]
                  · by_cases h30 : b = 30
                    · subst h30; have : 14 ≤ i := by simpa using hc
                      rw [symAbs_b30]; unfold noteAbs1; simp [show ¬ i < 10 by omega, show ¬ i < 14 by omega]
                    · by_cases h31 : b = 31
                      · subst h31; have : 8 ≤ i := by simpa using hc
                        rw [symAbs_b31]; unfold noteAbs2; simp [show ¬ i < 6 by omega, show i ≠ 6 by omega, show i ≠ 7 by omega]
                      · by_cases h32 : b = 32
                        · subst h32; unfold symAbs; simp
                        · have h10 : 10 ≤ i := by
                            have h33 : 33 ≤ b ∧ b < 57 := by omega
                            simp only [show b ≠ 3 by omega, show b ≠ 29 by omega, show b ≠ 32 by omega,
                              show b ≠ 27 by omega, show b ≠ 28 by omega, show b ≠ 26 by omega,
                              show b ≠ 2 by omega, show b ≠ 31 by omega, show b ≠ 0 by omega,
                              Bool.false_eq_true, false_and, true_and, or_false, or_self, ↓reduceIte, h33, or_true] at hc
                            exact hc
                          by_cases h33 : b = 33
                          · subst h33; rw [symAbs_b33]; unfold pad10; simp [show ¬ i < 10 by omega]
                          · by_cases h34 : 34 ≤ b ∧ b < 54
                            · have := symAbs_app x ⟨b - 34, by omega⟩
                              rw [show 34 + (b - 34) = b by omega] at this
                              rw [this]; split_ifs <;> (unfold pad10; simp [show ¬ i < 10 by omega])
                            · have := symAbs_inc_hi x ⟨b - 33, by omega⟩ (by dsimp; omega)
                              rw [show 54 + (b - 33 - 21) = b by omega] at this
                              rw [this]; unfold pad10; simp [show ¬ i < 10 by omega]
  rw [hzero, map_zero]

private theorem sym_path_zero (x : Keys 1) (r i : ℕ) (hb : 57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1) :
    Payment.path (Payment.cell (Payment.ordered v2Geometry (symWitness x)) r)
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) (r + 1)) i = 0 := by
  let l : Fin 24 := ⟨(r - 913) / 4, by omega⟩
  have hr1 : 912 ≤ r ∧ r < 1008 ∧ r % 4 = 1 := by omega
  have hr2 : 912 ≤ r + 1 ∧ r + 1 < 1008 ∧ (r + 1) % 4 = 2 := by omega
  have hl1 : fin24 ((r - 913) / 4) = l := fin24_of_lt l.isLt
  have hl2 : fin24 ((r + 1 - 914) / 4) = l := by
    rw [show (r + 1 - 914) / 4 = l.val by dsimp [l]; omega, fin24_of_lt l.isLt]
  have hbit : Payment.cell (Payment.ordered v2Geometry (symWitness x)) r 0 =
      algebraMap M F (if frozenPathBits l then 1 else 0) := by
    rw [symCell x (by omega) (by decide), symRaw_tail x (by omega)]
    unfold symTailRow; rw [ite_eq_left hr1]; simp [hl1]
  have hz (k : ℕ) (hk : k < 10) :
      Payment.cell (Payment.ordered v2Geometry (symWitness x)) r (k + 1) =
        algebraMap M F (symIncCur x l.val ⟨k, hk⟩) := by
    rw [symCell x (by omega) (by omega), symRaw_tail x (by omega)]
    unfold symTailRow; rw [ite_eq_left hr1]
    simp [hl1, show k + 1 ≠ 0 by omega, show 1 ≤ k + 1 ∧ k + 1 < 11 by omega, fin10_of_lt hk]
  have hy_left (k : ℕ) (hk : k < 10) :
      Payment.cell (Payment.ordered v2Geometry (symWitness x)) (r + 1) k =
        algebraMap M F (symIncLeft x l ⟨k, hk⟩) := by
    rw [symCell x (by omega) (by omega), symRaw_tail x (by omega)]
    unfold symTailRow; rw [ite_eq_right (by omega), ite_eq_left hr2, ite_eq_left hk, hl2, fin10_of_lt hk]
  have hy_right (k : ℕ) (hk : k < 10) :
      Payment.cell (Payment.ordered v2Geometry (symWitness x)) (r + 1) (10 + k) =
        algebraMap M F (symIncRight x l ⟨k, hk⟩) := by
    rw [symCell x (by omega) (by omega), symRaw_tail x (by omega)]
    unfold symTailRow
    rw [ite_eq_right (by omega), ite_eq_left hr2, ite_eq_right (by omega), ite_eq_left (by omega),
      hl2, show 10 + k - 10 = k by omega, fin10_of_lt hk]
  unfold Payment.path
  rw [hbit]
  cases hfb : frozenPathBits l
  · simp only [Bool.false_eq_true, ↓reduceIte, map_zero]
    split
    · exact zero_mul _
    · split
      · rename_i h1 h2
        let k := i - 1
        have hk : k < 10 := by dsimp [k]; omega
        have hi_eq : i = k + 1 := by dsimp [k]; omega
        have hi_sub : i - 1 = k := rfl
        rw [hi_sub, hy_left k hk, hi_eq, hz k hk]
        unfold symIncLeft; rw [hfb]; simp
      · split <;> simp
  · simp only [↓reduceIte, map_one, sub_self]
    split
    · exact mul_zero _
    · split
      · exact zero_mul _
      · split
        · rename_i h1 h2 h3
          let k := i - 11
          have hk : k < 10 := by dsimp [k]; omega
          have h10 : i - 1 = 10 + k := by dsimp [k]; omega
          have h11 : i - 10 = k + 1 := by dsimp [k]; omega
          rw [h10, h11, hy_right k hk, hz k hk]
          unfold symIncRight; rw [hfb]; simp
        · rfl

private theorem sym_amountOf (x : Keys 1) (r n i : ℕ)
    (hr : 1008 ≤ r ∧ r ≤ 1012)
    (hx : r ^^^ 12 = 1016 ∨ r ^^^ 12 = 1020 ∨ r ^^^ 12 = 1022)
    (a : Withdrawal.value r 10 = n) (b : Withdrawal.value (r + 1) 10 = 0)
    (c : Withdrawal.value (r ^^^ 12) 10 = 0)
    (vals : ∀ j : Fin 30,
      (if j.val < 10 then (Withdrawal.value r j.val : M) else if j.val < 20 then
        (Withdrawal.value (r + 1) (j.val - 10) : M) else (Withdrawal.value (r ^^^ 12) (j.val - 20) : M)) =
      V2.ZK3.P15.bitM n j.val)
    (bin : ∑ j : Fin 30, (2 : M) ^ j.val * V2.ZK3.P15.bitM n j.val = (n : M)) :
    Payment.amount
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) r)
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) (r + 1))
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) (r ^^^ 12)) i = 0 := by
  have hx' : r ^^^ 12 = 1000 ∨ (1008 ≤ r ^^^ 12 ∧ r ^^^ 12 ≤ 1018) ∨ r ^^^ 12 = 1020 ∨ r ^^^ 12 = 1022 := by
    rcases hx with h | h | h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  let v : Payment.State := fun j =>
    if j < 10 then Payment.cell (Payment.ordered v2Geometry (symWitness x)) r j
    else if j < 20 then Payment.cell (Payment.ordered v2Geometry (symWitness x)) (r + 1) (j - 10)
    else Payment.cell (Payment.ordered v2Geometry (symWitness x)) (r ^^^ 12) (j - 20)
  have eq (j : ℕ) (hj : j < 30) : v j = algebraMap M F (V2.ZK3.P15.bitM n j) := by
    have e := vals ⟨j, hj⟩
    dsimp only at e; unfold v; rw [← e]
    split_ifs
    · exact sym_tail_eq_table x (Or.inr (Or.inl (by omega))) (by omega)
    · exact sym_tail_eq_table x (Or.inr (Or.inl (by omega))) (by omega)
    · exact sym_tail_eq_table x hx' (by omega)
  obtain ⟨u, t⟩ := Withdrawal.binary n v eq bin
  unfold Payment.amount; dsimp only
  split_ifs
  · rw [sym_tail_eq_table x (Or.inr (Or.inl (by omega))) (by decide), a, sub_eq_zero]; exact u.symm
  · rw [sym_tail_eq_table x (Or.inr (Or.inl (by omega))) (by decide), b, Nat.cast_zero, map_zero]
  · rw [sym_tail_eq_table x hx' (by decide), c, Nat.cast_zero, map_zero]
  · exact t i

private theorem sym_amounts_zero (x : Keys 1) (r i : ℕ) (hr : r = 1008 ∨ r = 1010 ∨ r = 1012) :
    Payment.amount
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) r)
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) (r + 1))
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) (r ^^^ 12)) i = 0 := by
  rcases hr with rfl | rfl | rfl
  · exact sym_amountOf x 1008 1000 i (by decide) (Or.inr (Or.inl (by decide)))
      amt_vals_1008.1 amt_vals_1008.2.1 amt_vals_1008.2.2.1 amt_vals_1008.2.2.2 bin_1000
  · exact sym_amountOf x 1010 700 i (by decide) (Or.inr (Or.inr (by decide)))
      amt_vals_1010.1 amt_vals_1010.2.1 amt_vals_1010.2.2.1 amt_vals_1010.2.2.2 bin_700
  · exact sym_amountOf x 1012 263 i (by decide) (Or.inl (by decide))
      amt_vals_1012.1 amt_vals_1012.2.1 amt_vals_1012.2.2.1 amt_vals_1012.2.2.2 bin_263

private theorem sym_balance_zero (x : Keys 1) (i : ℕ) :
    Payment.conservation (stmtOf (publishPin3 withdrawalSchedule x))
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) 1014)
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) 1015) i = 0 := by
  let v : Payment.State := fun j =>
    if j < 16 then Payment.cell (Payment.ordered v2Geometry (symWitness x)) 1014 (3 + j)
    else Payment.cell (Payment.ordered v2Geometry (symWitness x)) 1015 (j - 14)
  have eq (j : ℕ) (hj : j < 30) : v j = algebraMap M F (V2.ZK3.P15.bitM 300 j) := by
    have e := bal_vals_300.2.2 ⟨j, hj⟩
    dsimp only at e; unfold v; rw [← e]
    split
    · exact sym_tail_eq_table x (Or.inr (Or.inl (by decide))) (by omega)
    · exact sym_tail_eq_table x (Or.inr (Or.inl (by decide))) (by omega)
  obtain ⟨u, t⟩ := Withdrawal.binary 300 v eq bin_300
  unfold Payment.conservation stmtOf payOf; dsimp only
  split_ifs
  · rw [sym_tail_eq_table x (Or.inr (Or.inl (by decide))) (by decide), table_1014_2, sub_eq_zero]
    exact u.symm
  · rw [sym_tail_eq_table x (Or.inr (Or.inl (by decide))) (by decide),
      sym_tail_eq_table x (Or.inr (Or.inl (by decide))) (by decide),
      sym_tail_eq_table x (Or.inr (Or.inl (by decide))) (by decide),
      ← map_sub, ← map_sub, bal_vals_300.1, map_zero]
  · rw [sym_tail_eq_table x (Or.inr (Or.inl (by decide))) (by decide),
      sym_tail_eq_table x (Or.inr (Or.inl (by decide))) (by decide),
      ← map_sub, ← map_sub, bal_vals_300.2.1, map_zero]
  · exact t i

private theorem sym_occupancy_zero (x : Keys 1) (r i : ℕ) (hr : r = 1017 ∨ r = 1018) :
    Payment.occupancy (stmtOf (publishPin3 withdrawalSchedule x)) r
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) r) i = 0 := by
  have hz : ∀ c < 13, Payment.cell (Payment.ordered v2Geometry (symWitness x)) r c = 0 := by
    intro c hc
    rw [sym_tail_eq_table x (Or.inr (Or.inl (by omega))) (by omega)]
    have hv : Withdrawal.value r c = 0 := by
      rcases hr with rfl | rfl
      · exact table_1017_zero ⟨c, hc⟩
      · exact table_1018_zero ⟨c, hc⟩
    rw [hv, Nat.cast_zero, map_zero]
  unfold Payment.occupancy stmtOf payOf
  dsimp only
  rw [hz 0 (by decide), hz 1 (by decide), hz 11 (by decide), hz 12 (by decide)]
  split_ifs <;> try simp
  all_goals first | exact hz _ (by omega) | assumption

private theorem sym_digests_zero (x : Keys 1) (r : ℕ) (k : Fin 10) :
    Payment.digests (stmtOf (publishPin3 withdrawalSchedule x)) r
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) r) k = 0 := by
  have hc : Payment.carry (stmtOf (publishPin3 withdrawalSchedule x)) = 1 := carry_stmtOf _
  unfold Payment.digests
  dsimp only
  rw [hc]
  split
  · rename_i hl
    have eqBlk (b : ℕ) (hb : b < 57) (d : Payment.Digest)
        (hv : blockState (symInit x b) (symAbs x b) 11 k.val = d k) :
        (if r / 16 = b then
          Payment.cell (Payment.ordered v2Geometry (symWitness x)) r k.val - algebraMap M F (d k)
        else 0) = 0 := by
      split
      · rename_i hrb
        have hreq : r = 16 * b + 11 := by omega
        rw [symCell x (by omega) (by omega), hreq, symRaw_out x b k.val hb (by omega), hv, sub_self]
      · rfl
    have h56 : blockState (symInit x 56) (symAbs x 56) 11 k.val =
        (stmtOf (publishPin3 withdrawalSchedule x)).anchor k := by
      have h := symOut_inc x ⟨23, by decide⟩ k
      exact h
    have h26 : blockState (symInit x 26) (symAbs x 26) 11 k.val =
        (stmtOf (publishPin3 withdrawalSchedule x)).nullifier k := by
      rw [symOut_b26]
      unfold stmtOf payOf publishPin3 symNfFull
      dsimp only
      rw [← joinInput_eq_input withdrawalSchedule.base x 0]
      exact (congrFun (modelPoseidon24Ops_nullifier_eq_state (symSk x) frozenSalt) k).symm
    have h31 : blockState (symInit x 31) (symAbs x 31) 11 k.val =
        (stmtOf (publishPin3 withdrawalSchedule x)).change k :=
      symOut_b31 x k
    have hrec0 : schedRecipientCommitment withdrawalSchedule x 0 = fun _ => 0 := by
      unfold schedRecipientCommitment withdrawalSchedule withdrawalParams; rfl
    have h53 : blockState (symInit x 53) (symAbs x 53) 11 k.val =
        (stmtOf (publishPin3 withdrawalSchedule x)).nextRoot k := by
      have h := symOut_app x ⟨19, by decide⟩ k
      unfold stmtOf payOf publishPin3
      dsimp only
      rw [hrec0]
      exact h
    have h34 : blockState (symInit x 34) (symAbs x 34) 11 k.val =
        (stmtOf (publishPin3 withdrawalSchedule x)).after 1 k := by
      have h := symOut_app x ⟨0, by decide⟩ k
      have hcarry5 : carryOf 5 = 1 := by decide
      unfold stmtOf payOf publishPin3 appendAfter
      dsimp only
      rw [hrec0]
      change blockState (symInit x 34) (symAbs x 34) 11 k.val =
        (if 1 = carryOf 5 ∧ carryOf 5 < 20 then symAppCur x (carryOf 5)
         else if 1 < carryOf 5 ∨ (5 : ℕ).testBit 1 = false then emptyAt 1 else pay.frontier 1) k
      rw [hcarry5]
      simpa using h
    rw [eqBlk 56 (by decide) _ h56, eqBlk 26 (by decide) _ h26,
      ite_eq_right (by simp [stmtOf, payOf] : ¬ (r / 16 = 28 ∧ (stmtOf (publishPin3 withdrawalSchedule x)).transfer = true)),
      eqBlk 31 (by decide) _ h31, eqBlk 53 (by decide) _ h53]
    simp only [and_iff_right (by decide : 1 < 20)]
    rw [eqBlk 34 (by decide) _ h34]
    simp only [add_zero]
  · split
    · rename_i hne hb
      set j := r / 16 - 34
      have hj : j < 20 := by omega
      have hrb : 34 ≤ r / 16 ∧ r / 16 < 54 := by omega
      change (if (5 : ℕ).testBit j = true then _ else _) = 0
      by_cases hbit : (5 : ℕ).testBit j = true
      · rw [ite_eq_left hbit]
        split
        · rename_i hmod
          have hreq : r = 16 * (34 + j) + 12 := by omega
          rw [symCell x (by omega) (by omega), hreq, symRaw_abs x (34 + j) k.val (by omega) (by omega),
            symAbs_app x ⟨j, hj⟩]
          rw [ite_eq_left hbit]
          unfold pad10
          rw [ite_eq_left k.isLt, fin10_of_lt k.isLt]
          exact sub_self _
        · rfl
      · rw [ite_eq_right hbit]
        split
        · rename_i hmod
          have hreq : r = 16 * (34 + j) := by omega
          rw [symCell x (by omega) (by omega), hreq, symRaw_init x (34 + j) (10 + k.val) (by omega) (by omega),
            symInit_app x ⟨j, hj⟩]
          rw [ite_eq_right hbit]
          unfold nodeInit
          rw [ite_eq_left (show 10 ≤ 10 + k.val ∧ 10 + k.val < 20 by omega),
            show 10 + k.val - 10 = k.val by omega, fin10_of_lt k.isLt]
          unfold Payment.emptyAt
          rw [map_natCast]
          exact sub_self _
        · rfl
    · rfl

private theorem sym_scalar_zero (x : Keys 1) (r i : ℕ) :
    Payment.scalar (stmtOf (publishPin3 withdrawalSchedule x)) r
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) r) i = 0 := by
  unfold Payment.scalar stmtOf payOf
  simp only [Bool.false_eq_true, false_and, or_false, true_and]
  split_ifs <;> try rfl
  · subst r
    rw [symCell x (by decide) (by decide)]
    have h44 : symRaw x (16 * 2 + 12) 7 = (77 : M) := by
      rw [symRaw_abs x 2 7 (by decide) (by decide)]
      unfold symAbs noteAbs2; simp
    change algebraMap M F (symRaw x (16 * 2 + 12) 7) - algebraMap M F 77 = 0
    rw [h44, sub_self]
  · subst r
    rw [symCell x (by decide) (by decide)]
    have h508 : symRaw x (16 * 31 + 12) 7 = (77 : M) := by
      rw [symRaw_abs x 31 7 (by decide) (by decide), symAbs_b31]
      unfold noteAbs2; simp
    change algebraMap M F (symRaw x (16 * 31 + 12) 7) - algebraMap M F 77 = 0
    rw [h508, sub_self]
  · subst r
    rw [sym_tail_eq_table x (Or.inr (Or.inl (by decide))) (by decide), table_1010_10, sub_self]

private theorem sym_sentinel_zero (x : Keys 1) (hgood : sentinelGood withdrawalSchedule x) (i : ℕ) :
    Payment.Pin3.sentinel (Payment.cell (Payment.ordered v2Geometry (symWitness x)) 1019) i = 0 := by
  obtain ⟨hin, hch, _⟩ := hgood 0
  have hin' : symInCm x ⟨9, by decide⟩ ≠ 0 := hin
  have hch' : symChCm x ⟨9, by decide⟩ ≠ 0 := hch
  have hcell (c : ℕ) (hc : c < 4) :
      Payment.cell (Payment.ordered v2Geometry (symWitness x)) 1019 c =
        algebraMap M F (symTailRow x 1019 c) := by
    rw [symCell x (by decide) (by omega), symRaw_tail x (by decide)]
  unfold Payment.Pin3.sentinel
  split_ifs
  · rw [hcell 0 (by decide), hcell 1 (by decide), ← map_mul]
    have h0 : symTailRow x 1019 0 = symInCm x ⟨9, by decide⟩ := by unfold symTailRow; simp
    have h1 : symTailRow x 1019 1 = (symInCm x ⟨9, by decide⟩)⁻¹ := by unfold symTailRow; simp
    rw [h0, h1, mul_inv_cancel₀ hin', map_one, sub_self]
  · rw [hcell 2 (by decide), hcell 3 (by decide), ← map_mul]
    have h2 : symTailRow x 1019 2 = symChCm x ⟨9, by decide⟩ := by unfold symTailRow; simp
    have h3 : symTailRow x 1019 3 = (symChCm x ⟨9, by decide⟩)⁻¹ := by unfold symTailRow; simp
    rw [h2, h3, mul_inv_cancel₀ hch', map_one, sub_self]
  · rfl

private theorem sym_paid_zero (x : Keys 1) (hgood : sentinelGood withdrawalSchedule x)
    (r i : ℕ) (hr : r < 1024) :
    Payment.Pin3.payment (stmtOf (publishPin3 withdrawalSchedule x)) r
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) r)
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) (r + 1))
      (Payment.cell (Payment.ordered v2Geometry (symWitness x)) (r ^^^ 12)) i = 0 := by
  unfold Payment.Pin3.payment
  split
  · subst r; exact sym_sentinel_zero x hgood i
  · unfold Payment.payment
    split
    · split
      · exact sym_occupancy_zero x _ _ (by assumption)
      · split
        · exact sym_initial_zero x _ _ hr (by assumption) (by assumption)
        · rfl
    · split
      · split
        · rename_i p; exact sym_padding_zero x _ _ p.1 p.2.1 (by omega) p.2.2
        · split
          · exact sym_path_zero x _ _ (by assumption)
          · rfl
      · split
        · split
          · exact sym_amounts_zero x _ _ (by assumption)
          · split
            · subst r; exact sym_balance_zero x _
            · rfl
        · split
          · exact sym_digests_zero x _ _
          · exact sym_scalar_zero x _ _

/-! ### 8. Symbolic copy-link verification across all 139 PIN-3 edges -/

private theorem enabled_stmtOf_eq (p : PublicPin3 1 1) (i : Link3) :
    Pin3.enabled (stmtOf p) i = Pin3.enabled Withdrawal.stmt i := by
  unfold Pin3.enabled stmtOf payOf Withdrawal.stmt
  rfl

theorem edge_app_spec :
    ∀ j : Fin 20,
      let e3 := Pin3.edge ⟨21 + 2 * j.val, by omega⟩
      let e4 := Pin3.edge ⟨22 + 2 * j.val, by omega⟩
      e3.kind = 3 ∧ e3.level = j.val ∧
      e3.src.r = 16 * (33 + j.val) + 11 ∧ e3.src.start = 0 ∧ e3.src.width = 10 ∧
      e3.dst.r = 16 * (34 + j.val) + 12 ∧ e3.dst.start = 0 ∧ e3.dst.width = 10 ∧
      e4.kind = 4 ∧ e4.level = j.val ∧
      e4.src.r = 16 * (33 + j.val) + 11 ∧ e4.src.start = 0 ∧ e4.src.width = 10 ∧
      e4.dst.r = 16 * (34 + j.val) ∧ e4.dst.start = 10 ∧ e4.dst.width = 10 := by
  decide +kernel

theorem edge_inc_spec :
    ∀ l : Fin 24,
      let bPrev := if l.val = 0 then 2 else if l.val - 1 < 21 then 4 + (l.val - 1) else 54 + (l.val - 1 - 21)
      let bCur := if l.val < 21 then 4 + l.val else 54 + (l.val - 21)
      let e0 := Pin3.edge ⟨61 + 3 * l.val, by omega⟩
      let e1 := Pin3.edge ⟨61 + 3 * l.val + 1, by omega⟩
      let e2 := Pin3.edge ⟨61 + 3 * l.val + 2, by omega⟩
      e0.src.r = 16 * bPrev + 11 ∧ e0.src.start = 0 ∧ e0.src.width = 10 ∧
      e0.dst.r = 913 + 4 * l.val ∧ e0.dst.start = 1 ∧ e0.dst.width = 10 ∧
      e1.src.r = 914 + 4 * l.val ∧ e1.src.start = 0 ∧ e1.src.width = 10 ∧
      e1.dst.r = 16 * bCur + 12 ∧ e1.dst.start = 0 ∧ e1.dst.width = 10 ∧
      e2.src.r = 914 + 4 * l.val ∧ e2.src.start = 10 ∧ e2.src.width = 10 ∧
      e2.dst.r = 16 * bCur ∧ e2.dst.start = 10 ∧ e2.dst.width = 10 := by
  decide +kernel

private theorem sym_link_of_raw (x : Keys 1) (i : Link3)
    (h135 : i.val ≠ 135) (h136 : i.val ≠ 136)
    (hw : (Pin3.edge i).src.width = (Pin3.edge i).dst.width)
    (hsr : (Pin3.edge i).src.r < 1023) (hdr : (Pin3.edge i).dst.r < 1023)
    (hmatch : ∀ k : ℕ, k < (Pin3.edge i).src.width →
      (Pin3.edge i).src.start + k < 27 ∧ (Pin3.edge i).dst.start + k < 27 ∧
      symRaw x (Pin3.edge i).src.r ((Pin3.edge i).src.start + k) =
        symRaw x (Pin3.edge i).dst.r ((Pin3.edge i).dst.start + k)) :
    Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) i (Pin3.edge i).src =
      Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) i (Pin3.edge i).dst := by
  unfold Pin3.pattern
  rw [← hw]
  apply congrArg (_ + Polynomial.X * ·)
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hs, hd, heq⟩ := hmatch k (Finset.mem_range.mp hk)
  rw [symCell x hsr hs, symCell x hdr hd, heq]
  simp [Pin3.offset, h135, h136]

private theorem sym_link_of_raw_eq (x : Keys 1) (i : Link3)
    (sr ss dr ds w : ℕ)
    (h135 : i.val ≠ 135) (h136 : i.val ≠ 136)
    (hsr : (Pin3.edge i).src.r = sr) (hss : (Pin3.edge i).src.start = ss)
    (hdr : (Pin3.edge i).dst.r = dr) (hds : (Pin3.edge i).dst.start = ds)
    (hsw : (Pin3.edge i).src.width = w) (hdw : (Pin3.edge i).dst.width = w)
    (hs_lt : sr < 1023) (hd_lt : dr < 1023)
    (hss_lt : ss + w ≤ 27) (hds_lt : ds + w ≤ 27)
    (heq : ∀ k : ℕ, k < w → symRaw x sr (ss + k) = symRaw x dr (ds + k)) :
    Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) i (Pin3.edge i).src =
      Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) i (Pin3.edge i).dst := by
  apply sym_link_of_raw x i h135 h136 (hsw.trans hdw.symm) (by rw [hsr]; exact hs_lt) (by rw [hdr]; exact hd_lt)
  intro k hk
  have hkw : k < w := hsw ▸ hk
  refine ⟨by rw [hss]; omega, by rw [hds]; omega, ?_⟩
  rw [hsr, hss, hdr, hds]
  exact heq k hkw

private theorem sym_links_app (x : Keys 1) (i : Link3)
    (hlo : 21 ≤ i.val) (hhi : i.val < 61)
    (hen : Pin3.enabled (stmtOf (publishPin3 withdrawalSchedule x)) i = true) :
    Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) i (Pin3.edge i).src =
      Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) i (Pin3.edge i).dst := by
  let j : Fin 20 := ⟨(i.val - 21) / 2, by omega⟩
  have hsp := edge_app_spec j
  have hsrc_out (k : Fin 10) : symRaw x (16 * (33 + j.val) + 11) k.val = symAppCur x j.val k := by
    rw [symRaw_out x (33 + j.val) k.val (by omega) (by omega)]
    cases hj0 : j.val with
    | zero => exact symOut_b33 x k
    | succ m =>
      have hm : m < 20 := by omega
      rw [show 33 + (m + 1) = 34 + m by omega]
      exact symOut_app x ⟨m, hm⟩ k
  by_cases hpar : (i.val - 21) % 2 = 0
  · have hi_eq : i = ⟨21 + 2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hi_eq] at hen ⊢
    obtain ⟨hk3, hlv, hsr, hss, hsw, hdr, hds, hdw, _⟩ := hsp
    have hbitF : (5 : ℕ).testBit j.val = false := by
      unfold Pin3.enabled at hen
      simp only [hk3, hlv, stmtOf, payOf] at hen
      simpa using hen
    apply sym_link_of_raw_eq x _ (16 * (33 + j.val) + 11) 0 (16 * (34 + j.val) + 12) 0 10
      (by dsimp; omega) (by dsimp; omega) hsr hss hdr hds hsw hdw (by omega) (by omega) (by decide) (by decide)
    intro k hk10
    rw [Nat.zero_add, hsrc_out ⟨k, hk10⟩, symRaw_abs x (34 + j.val) k (by omega) (by omega),
      symAbs_app x j, ite_eq_right (by simp [hbitF])]
    unfold pad10; rw [ite_eq_left hk10, fin10_of_lt hk10]
  · have hi_eq : i = ⟨22 + 2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hi_eq] at hen ⊢
    obtain ⟨_, _, _, _, _, _, _, _, hk4, hlv, hsr, hss, hsw, hdr, hds, hdw⟩ := hsp
    have hbitT : (5 : ℕ).testBit j.val = true := by
      unfold Pin3.enabled at hen
      simp only [hk4, hlv, stmtOf, payOf] at hen
      simpa using hen
    apply sym_link_of_raw_eq x _ (16 * (33 + j.val) + 11) 0 (16 * (34 + j.val)) 10 10
      (by dsimp; omega) (by dsimp; omega) hsr hss hdr hds hsw hdw (by omega) (by omega) (by decide) (by decide)
    intro k hk10
    rw [Nat.zero_add, hsrc_out ⟨k, hk10⟩, symRaw_init x (34 + j.val) (10 + k) (by omega) (by omega),
      symInit_app x j, ite_eq_left hbitT]
    unfold nodeInit
    rw [ite_eq_left (show 10 ≤ 10 + k ∧ 10 + k < 20 by omega),
      show 10 + k - 10 = k by omega, fin10_of_lt hk10]

private theorem sym_links_inc (x : Keys 1) (i : Link3)
    (hlo : 61 ≤ i.val) (hhi : i.val < 133) :
    Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) i (Pin3.edge i).src =
      Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) i (Pin3.edge i).dst := by
  let l : Fin 24 := ⟨(i.val - 61) / 3, by omega⟩
  have hsp := edge_inc_spec l
  let bPrev := if l.val = 0 then 2 else if l.val - 1 < 21 then 4 + (l.val - 1) else 54 + (l.val - 1 - 21)
  let bCur := if l.val < 21 then 4 + l.val else 54 + (l.val - 21)
  have hrem : (i.val - 61) % 3 = 0 ∨ (i.val - 61) % 3 = 1 ∨ (i.val - 61) % 3 = 2 := by omega
  rcases hrem with h0 | h1 | h2
  · have hi_eq : i = ⟨61 + 3 * l.val, by omega⟩ := Fin.ext (by dsimp [l]; omega)
    rw [hi_eq]
    obtain ⟨hsr, hss, hsw, hdr, hds, hdw, _⟩ := hsp
    have hbPrev_lt : bPrev < 57 := by dsimp [bPrev]; split_ifs <;> omega
    apply sym_link_of_raw x _ (by dsimp; omega) (by dsimp; omega)
      (by exact hsw.trans hdw.symm) (by rw [hsr]; exact show 16 * bPrev + 11 < 1023 by omega)
      (by rw [hdr]; omega)
    intro k hk
    have hk10 : k < 10 := by rw [← hsw]; exact hk
    rw [hsr, hss, hdr, hds, Nat.zero_add]
    refine ⟨by omega, by omega, ?_⟩
    have hprev_out : symRaw x (16 * bPrev + 11) k = symIncCur x l.val ⟨k, hk10⟩ := by
      rw [symRaw_out x bPrev k hbPrev_lt (by omega)]
      cases hl0 : l.val with
      | zero =>
        have : bPrev = 2 := by dsimp [bPrev]; rw [hl0]; rfl
        rw [this]; exact symOut_b2 x ⟨k, hk10⟩
      | succ m =>
        have hm : m < 24 := by omega
        have : bPrev = if m < 21 then 4 + m else 54 + (m - 21) := by dsimp [bPrev]; simp [hl0]
        rw [this]; exact symOut_inc x ⟨m, hm⟩ ⟨k, hk10⟩
    change symRaw x (16 * bPrev + 11) k = symRaw x (913 + 4 * l.val) (1 + k)
    rw [hprev_out, symRaw_tail x (by omega)]
    unfold symTailRow
    rw [ite_eq_left (by omega)]
    simp only [show 1 + k ≠ 0 by omega, show 1 ≤ 1 + k ∧ 1 + k < 11 by omega, and_self, ↓reduceIte]
    rw [show (913 + 4 * l.val - 913) / 4 = l.val by omega, fin24_of_lt l.isLt,
      show 1 + k - 1 = k by omega, fin10_of_lt hk10]
  · have hi_eq : i = ⟨61 + 3 * l.val + 1, by omega⟩ := Fin.ext (by dsimp [l]; omega)
    rw [hi_eq]
    obtain ⟨_, _, _, _, _, _, hsr, hss, hsw, hdr, hds, hdw, _⟩ := hsp
    have hbCur_lt : bCur < 57 := by dsimp [bCur]; split_ifs <;> omega
    apply sym_link_of_raw x _ (by dsimp; omega) (by dsimp; omega)
      (by exact hsw.trans hdw.symm) (by rw [hsr]; omega)
      (by rw [hdr]; exact show 16 * bCur + 12 < 1023 by omega)
    intro k hk
    have hk10 : k < 10 := by rw [← hsw]; exact hk
    simp only [hsr, hss, hdr, hds, Nat.zero_add]
    refine ⟨by omega, by omega, ?_⟩
    change symRaw x (914 + 4 * l.val) k = symRaw x (16 * bCur + 12) k
    rw [symRaw_tail x (by omega), symRaw_abs x bCur k hbCur_lt (by omega)]
    unfold symTailRow
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hk10,
      show (914 + 4 * l.val - 914) / 4 = l.val by omega, fin24_of_lt l.isLt, fin10_of_lt hk10]
    dsimp only [bCur]
    by_cases hl21 : l.val < 21
    · rw [ite_eq_left hl21, symAbs_inc_lo x l hl21]; unfold pad10; rw [ite_eq_left hk10, fin10_of_lt hk10]
    · rw [ite_eq_right hl21, symAbs_inc_hi x l hl21]; unfold pad10; rw [ite_eq_left hk10, fin10_of_lt hk10]
  · have hi_eq : i = ⟨61 + 3 * l.val + 2, by omega⟩ := Fin.ext (by dsimp [l]; omega)
    rw [hi_eq]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsr, hss, hsw, hdr, hds, hdw⟩ := hsp
    have hbCur_lt : bCur < 57 := by dsimp [bCur]; split_ifs <;> omega
    apply sym_link_of_raw x _ (by dsimp; omega) (by dsimp; omega)
      (by exact hsw.trans hdw.symm) (by rw [hsr]; omega)
      (by rw [hdr]; exact show 16 * bCur < 1023 by omega)
    intro k hk
    have hk10 : k < 10 := by rw [← hsw]; exact hk
    rw [hsr, hss, hdr, hds]
    refine ⟨by omega, by omega, ?_⟩
    change symRaw x (914 + 4 * l.val) (10 + k) = symRaw x (16 * bCur) (10 + k)
    rw [symRaw_tail x (by omega), symRaw_init x bCur (10 + k) hbCur_lt (by omega)]
    unfold symTailRow
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show (914 + 4 * l.val - 914) / 4 = l.val by omega,
      fin24_of_lt l.isLt, show 10 + k - 10 = k by omega, fin10_of_lt hk10]
    dsimp only [bCur]
    by_cases hl21 : l.val < 21
    · rw [ite_eq_left hl21, symInit_inc_lo x l hl21]; unfold nodeInit
      rw [ite_eq_left (show 10 ≤ 10 + k ∧ 10 + k < 20 by omega),
        show 10 + k - 10 = k by omega, fin10_of_lt hk10]
    · rw [ite_eq_right hl21, symInit_inc_hi x l hl21]; unfold nodeInit
      rw [ite_eq_left (show 10 ≤ 10 + k ∧ 10 + k < 20 by omega),
        show 10 + k - 10 = k by omega, fin10_of_lt hk10]

private theorem sym_links_small_aux (x : Keys 1) (m : Fin 21)
    (hen : Pin3.enabled (stmtOf (publishPin3 withdrawalSchedule x)) ⟨m.val, by omega⟩ = true) :
    Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) ⟨m.val, by omega⟩
      (Pin3.edge ⟨m.val, by omega⟩).src =
      Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) ⟨m.val, by omega⟩
      (Pin3.edge ⟨m.val, by omega⟩).dst := by
  match m with
  | ⟨0, _⟩ => -- L0: 27[0:24] -> 32[0:24]
    apply sym_link_of_raw_eq x ⟨0, by decide⟩ (16 * 1 + 11) 0 (16 * 2) 0 24
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; rw [Nat.zero_add, symRaw_out x 1 k (by decide) hk, symRaw_init x 2 k (by decide) hk, symOut_b1]; simp [symInit]
  | ⟨1, _⟩ => -- L1: 411[0:24] -> 416[0:24]
    apply sym_link_of_raw_eq x ⟨1, by decide⟩ (16 * 25 + 11) 0 (16 * 26) 0 24
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; rw [Nat.zero_add, symRaw_out x 25 k (by decide) hk, symRaw_init x 26 k (by decide) hk, symOut_b25, symInit_b26]
  | ⟨2, _⟩ => exact absurd (show Pin3.enabled Withdrawal.stmt ⟨2, by decide⟩ = true from enabled_stmtOf_eq _ _ ▸ hen) (by decide)
  | ⟨3, _⟩ => -- L3: 491[0:24] -> 496[0:24]
    apply sym_link_of_raw_eq x ⟨3, by decide⟩ (16 * 30 + 11) 0 (16 * 31) 0 24
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; rw [Nat.zero_add, symRaw_out x 30 k (by decide) hk, symRaw_init x 31 k (by decide) hk, symOut_b30, symInit_b31]
  | ⟨4, _⟩ => -- L4: 11[0:10] -> 28[0:10]
    apply sym_link_of_raw_eq x ⟨4, by decide⟩ 11 0 (16 * 1 + 12) 0 10
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; rw [Nat.zero_add]
    change symRaw x (16 * 0 + 11) k = symRaw x (16 * 1 + 12) k
    rw [symRaw_out x 0 k (by decide) (by omega), symRaw_abs x 1 k (by decide) (by omega),
      symOut_b0 x ⟨k, hk⟩]; simp [symAbs, noteAbs1, hk, fin10_of_lt hk]
  | ⟨5, _⟩ => -- L5: 12[0:10] -> 412[0:10]
    apply sym_link_of_raw_eq x ⟨5, by decide⟩ 12 0 (16 * 25 + 12) 0 10
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; rw [Nat.zero_add]
    change symRaw x (16 * 0 + 12) k = symRaw x (16 * 25 + 12) k
    rw [symRaw_abs x 0 k (by decide) (by omega), symRaw_abs x 25 k (by decide) (by omega), symAbs_b25]
    simp [symAbs, pad10, nfAbs1, hk]
  | ⟨6, _⟩ => -- L6: 28[10:14] -> 412[10:14]
    apply sym_link_of_raw_eq x ⟨6, by decide⟩ (16 * 1 + 12) 10 (16 * 25 + 12) 10 4
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; rw [symRaw_abs x 1 (10 + k) (by decide) (by omega), symRaw_abs x 25 (10 + k) (by decide) (by omega), symAbs_b25]
    simp [symAbs, noteAbs1, nfAbs1, show ¬ (10 + k < 10) by omega, show 10 + k < 14 by omega]
  | ⟨7, _⟩ => -- L7: 44[0:6] -> 428[0:6]
    apply sym_link_of_raw_eq x ⟨7, by decide⟩ (16 * 2 + 12) 0 (16 * 26 + 12) 0 6
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; rw [Nat.zero_add, symRaw_abs x 2 k (by decide) (by omega), symRaw_abs x 26 k (by decide) (by omega), symAbs_b26]
    simp [symAbs, noteAbs2, nfAbs2, hk]
  | ⟨8, _⟩ => -- L8: 44[6:7] -> 1008[10:11]
    apply sym_link_of_raw_eq x ⟨8, by decide⟩ (16 * 2 + 12) 6 1008 10 1
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; obtain rfl : k = 0 := by omega
    rw [Nat.add_zero, Nat.add_zero, symRaw_abs x 2 6 (by decide) (by decide), symRaw_tail x (by decide)]
    unfold symAbs noteAbs2 symTailRow; simp [table_1008_10]
  | ⟨9, _⟩ => exact absurd (show Pin3.enabled Withdrawal.stmt ⟨9, by decide⟩ = true from enabled_stmtOf_eq _ _ ▸ hen) (by decide)
  | ⟨10, _⟩ => -- L10: 508[6:7] -> 1012[10:11]
    apply sym_link_of_raw_eq x ⟨10, by decide⟩ (16 * 31 + 12) 6 1012 10 1
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; obtain rfl : k = 0 := by omega
    rw [Nat.add_zero, Nat.add_zero, symRaw_abs x 31 6 (by decide) (by decide), symAbs_b31, symRaw_tail x (by decide)]
    unfold noteAbs2 symTailRow; simp [table_1012_10]
  | ⟨11, _⟩ => -- L11: 1008[10:11] -> 1014[0:1]
    apply sym_link_of_raw_eq x ⟨11, by decide⟩ 1008 10 1014 0 1
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; obtain rfl : k = 0 := by omega
    rw [Nat.add_zero, Nat.add_zero, symRaw_tail x (by decide), symRaw_tail x (by decide)]
    unfold symTailRow; simp [table_L11]
  | ⟨12, _⟩ => -- L12: 1010[10:11] -> 1014[1:2]
    apply sym_link_of_raw_eq x ⟨12, by decide⟩ 1010 10 1014 1 1
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; obtain rfl : k = 0 := by omega
    rw [Nat.add_zero, Nat.add_zero, symRaw_tail x (by decide), symRaw_tail x (by decide)]
    unfold symTailRow; simp [table_L12]
  | ⟨13, _⟩ => -- L13: 1012[10:11] -> 1015[1:2]
    apply sym_link_of_raw_eq x ⟨13, by decide⟩ 1012 10 1015 1 1
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; obtain rfl : k = 0 := by omega
    rw [Nat.add_zero, Nat.add_zero, symRaw_tail x (by decide), symRaw_tail x (by decide)]
    unfold symTailRow; simp [table_L13]
  | ⟨14, _⟩ => -- L14: 1014[2:3] -> 1015[0:1]
    apply sym_link_of_raw_eq x ⟨14, by decide⟩ 1014 2 1015 0 1
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; obtain rfl : k = 0 := by omega
    rw [Nat.add_zero, Nat.add_zero, symRaw_tail x (by decide), symRaw_tail x (by decide)]
    unfold symTailRow; simp [table_L14]
  | ⟨15, _⟩ => -- L15: 64[10:20] -> 1017[2:12]
    apply sym_link_of_raw_eq x ⟨15, by decide⟩ (16 * 4) 10 1017 2 10
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk
    rw [symRaw_init x 4 (10 + k) (by decide) (by omega), symRaw_tail x (by decide)]
    have h0 : symInit x 4 (10 + k) = 0 := by
      have h4 := symInit_inc_lo x ⟨0, by decide⟩ (by decide)
      change symInit x 4 = nodeInit (symIncRight x ⟨0, by decide⟩) at h4
      rw [h4]; unfold nodeInit symIncRight
      rw [ite_eq_left (show 10 ≤ 10 + k ∧ 10 + k < 20 by omega),
        show 10 + k - 10 = k by omega, fin10_of_lt hk, frozenPathBits_zero]
      exact frozenPathSiblings_zero ⟨k, hk⟩
    have h1 : symTailRow x 1017 (2 + k) = 0 := by
      unfold symTailRow
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      change (Withdrawal.value 1017 (2 + k) : M) = 0
      rw [table_1017_zero ⟨2 + k, by omega⟩, Nat.cast_zero]
    rw [h0, h1]
  | ⟨16, _⟩ => -- L16: 913[0:1] -> 1017[12:13]
    apply sym_link_of_raw_eq x ⟨16, by decide⟩ 913 0 1017 12 1
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; obtain rfl : k = 0 := by omega
    rw [Nat.add_zero, Nat.add_zero, symRaw_tail x (by decide), symRaw_tail x (by decide)]
    have h0 : symTailRow x 913 0 = 0 := by
      unfold symTailRow
      rw [ite_eq_left (by decide), ite_eq_left rfl]
      change (if frozenPathBits ⟨0, by decide⟩ then (1 : M) else 0) = 0
      rw [frozenPathBits_zero]; rfl
    have h1 : symTailRow x 1017 12 = 0 := by
      unfold symTailRow
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      change (Withdrawal.value 1017 12 : M) = 0
      rw [table_1017_zero ⟨12, by decide⟩, Nat.cast_zero]
    rw [h0, h1]
  | ⟨17, _⟩ => exact absurd (show Pin3.enabled Withdrawal.stmt ⟨17, by decide⟩ = true from enabled_stmtOf_eq _ _ ▸ hen) (by decide)
  | ⟨18, _⟩ => exact absurd (show Pin3.enabled Withdrawal.stmt ⟨18, by decide⟩ = true from enabled_stmtOf_eq _ _ ▸ hen) (by decide)
  | ⟨19, _⟩ => -- L19: 507[0:10] -> 540[0:10]
    apply sym_link_of_raw_eq x ⟨19, by decide⟩ (16 * 31 + 11) 0 (16 * 33 + 12) 0 10
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk
    rw [Nat.zero_add, symRaw_out x 31 k (by decide) (by omega), symRaw_abs x 33 k (by decide) (by omega),
      symOut_b31 x ⟨k, hk⟩, symAbs_b33]
    unfold pad10; rw [ite_eq_left hk, fin10_of_lt hk]
  | ⟨20, _⟩ => -- L20: 1018[2:12] -> 528[10:20]
    apply sym_link_of_raw_eq x ⟨20, by decide⟩ 1018 2 (16 * 33) 10 10
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk
    rw [symRaw_tail x (by decide), symRaw_init x 33 (10 + k) (by decide) (by omega), symInit_b33]
    have h0 : symTailRow x 1018 (2 + k) = 0 := by
      unfold symTailRow
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      change (Withdrawal.value 1018 (2 + k) : M) = 0
      rw [table_1018_zero ⟨2 + k, by omega⟩, Nat.cast_zero]
    have h1 : nodeInit (fun _ => 0) (10 + k) = 0 := by
      unfold nodeInit; rw [ite_eq_left (show 10 ≤ 10 + k ∧ 10 + k < 20 by omega)]
    rw [h0, h1]
  | ⟨_ + 21, hlt⟩ => omega

private theorem sym_links_small (x : Keys 1) (i : Link3)
    (hhi : i.val < 21)
    (hen : Pin3.enabled (stmtOf (publishPin3 withdrawalSchedule x)) i = true) :
    Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) i (Pin3.edge i).src =
      Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) i (Pin3.edge i).dst :=
  sym_links_small_aux x ⟨i.val, hhi⟩ hen

private theorem sym_links_fg_aux (x : Keys 1) (m : Fin 6)
    (hen : Pin3.enabled (stmtOf (publishPin3 withdrawalSchedule x)) ⟨133 + m.val, by omega⟩ = true) :
    Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) ⟨133 + m.val, by omega⟩
      (Pin3.edge ⟨133 + m.val, by omega⟩).src =
      Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) ⟨133 + m.val, by omega⟩
      (Pin3.edge ⟨133 + m.val, by omega⟩).dst := by
  match m with
  | ⟨0, _⟩ => -- L133: 427[14:18] -> 492[10:14]
    apply sym_link_of_raw_eq x ⟨133, by decide⟩ (16 * 26 + 11) 14 (16 * 30 + 12) 10 4
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk
    rw [symRaw_out x 26 (14 + k) (by decide) (by omega), symRaw_abs x 30 (10 + k) (by decide) (by omega),
      symOut_b26, symAbs_b30]
    unfold noteAbs1 symChangeSalt v2FaerieSaltSpec symNfFull
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show 10 + k - 10 = k by omega,
      fin10_of_lt (by omega)]
  | ⟨1, _⟩ => -- L134: 427[18:24] -> 508[0:6]
    apply sym_link_of_raw_eq x ⟨134, by decide⟩ (16 * 26 + 11) 18 (16 * 31 + 12) 0 6
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk
    rw [Nat.zero_add, symRaw_out x 26 (18 + k) (by decide) (by omega), symRaw_abs x 31 k (by decide) (by omega),
      symOut_b26, symAbs_b31]
    unfold noteAbs2 symChangeSalt v2FaerieSaltSpec symNfFull
    rw [ite_eq_left hk, fin10_of_lt (by omega), show 18 + k = 14 + (k + 4) by omega]
  | ⟨2, _⟩ => exact absurd (show Pin3.enabled Withdrawal.stmt ⟨135, by decide⟩ = true from enabled_stmtOf_eq _ _ ▸ hen) (by decide)
  | ⟨3, _⟩ => exact absurd (show Pin3.enabled Withdrawal.stmt ⟨136, by decide⟩ = true from enabled_stmtOf_eq _ _ ▸ hen) (by decide)
  | ⟨4, _⟩ => -- L137: 43[9:10] -> 1019[0:1]
    apply sym_link_of_raw_eq x ⟨137, by decide⟩ (16 * 2 + 11) 9 1019 0 1
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; obtain rfl : k = 0 := by omega
    rw [Nat.add_zero, Nat.add_zero, symRaw_out x 2 9 (by decide) (by decide), symOut_b2 x ⟨9, by decide⟩, symRaw_tail x (by decide)]
    simp [symTailRow]
  | ⟨5, _⟩ => -- L138: 540[9:10] -> 1019[2:3]
    apply sym_link_of_raw_eq x ⟨138, by decide⟩ (16 * 33 + 12) 9 1019 2 1
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    intro k hk; obtain rfl : k = 0 := by omega
    rw [Nat.add_zero, Nat.add_zero, symRaw_abs x 33 9 (by decide) (by decide), symAbs_b33, symRaw_tail x (by decide)]
    unfold pad10 symTailRow
    simp [fin10_of_lt (show 9 < 10 by decide)]
  | ⟨_ + 6, hlt⟩ => omega

private theorem sym_links_fg (x : Keys 1) (i : Link3)
    (hlo : 133 ≤ i.val)
    (hen : Pin3.enabled (stmtOf (publishPin3 withdrawalSchedule x)) i = true) :
    Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) i (Pin3.edge i).src =
      Pin3.pattern (Payment.ordered v2Geometry (symWitness x)) i (Pin3.edge i).dst := by
  have heq : i = ⟨133 + (i.val - 133), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [heq] at hen ⊢
  exact sym_links_fg_aux x ⟨i.val - 133, by omega⟩ hen

theorem symWitness_valid (x : Keys 1) (hgood : sentinelGood withdrawalSchedule x) :
    Valid (Pin3.relation (stmtOf (publishPin3 withdrawalSchedule x)) v2Geometry) (symWitness x) := by
  refine ⟨?_, Pin3.copy_identity (stmtOf (publishPin3 withdrawalSchedule x))
      (Pin3.completeAir (stmtOf (publishPin3 withdrawalSchedule x)) v2Geometry) _ ?_⟩
  · intro i j
    unfold Pin3.relation Pin3.lanes
    dsimp only
    by_cases hj : j.val < 7
    · rw [ite_eq_left hj]
      exact sym_poseidon_zero x (number i).val j.val (number i).isLt
    · rw [ite_eq_right hj]
      unfold Payment.pack
      apply Finset.sum_eq_zero
      intro k _
      rw [sym_paid_zero x hgood (number i).val (4 * (j.val - 7) + k.val) (number i).isLt, mul_zero]
  · intro i hi
    have hen : Pin3.enabled (stmtOf (publishPin3 withdrawalSchedule x)) i = true :=
      (Finset.mem_filter.mp hi).2
    by_cases h1 : i.val < 21
    · exact sym_links_small x i h1 hen
    · by_cases h2 : i.val < 61
      · exact sym_links_app x i (by omega) h2 hen
      · by_cases h3 : i.val < 133
        · exact sym_links_inc x i (by omega) h3
        · exact sym_links_fg x i (by omega) hen

end SymbolicProofs


#print axioms payOf_validPublic
#print axioms symWitness_normal
#print axioms symWitness_opening
#print axioms symWitness_valid
end V2Model.Model5.ParametricWithdrawal
