import OwnerGame
import funds.UtxoConservation24

/-!
# Parameterised V2 Spend Relation: PIN-2 Baseline and PIN-3 Faerie Gold

Defines the pure model-level width-24 Plonky3 Poseidon2 operations (`modelPoseidon24Ops`)
directly from `V2.ZK.P15.blockState` (without importing any Aeneas-emitted Rust module, so
every theorem depends only on the three standard Lean axioms), parameterises the V2 spend
and deposit relation by a `SpendProfile`, and states the PIN-3 AIR trace relation
(`Pin3AirRelation`, matching `FAERIE-V2.md` §§2–3: derived output salts via links 133–136
with `RECIPIENT_SALT_OFFSET_24`, and row-1019 non-empty sentinels via links 137–138).

Two concrete profiles instantiate `SpendProfile`:
1. `pin2Profile`: the current `V2-PIN-2` relation (`SpendRelation24` with free output and
   deposit salts and no non-empty commitment sentinel on deposits or first slots).
2. `pin3Profile`: the Faerie Gold (`V2-PIN-3`) relation, which enforces `ValidDepositPos`
   (`lane < 8 ∧ pairIdx < 2^20`, matching `FAERIE-V2.md` §2.3 `is_valid_deposit_position_24`
   and ruling out mod-`p` wraparound), derives output salts from the spent note's nullifier
   sponge capacity, derives deposit salts from valid `(lane, pairIdx)` positions, and enforces
   the non-empty commitment sentinel (`cm 9 ≠ 0`) on all created notes and spent inputs.

Also provides a verified pure `Nat`-list Poseidon2-24 block evaluator (`poseidonBlockNat`,
proved equal to `V2.ZK.P15.blockState _ _ 11` via `blockState_eq_poseidonBlockNat`) for
fast kernel verification of concrete non-empty PIN-3 ledger sentinels in `NonVacuity.lean`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model

open V2.Redirect V2.Redirect2 V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Join a 10-limb key and 10-limb salt into a 20-limb `Input20`. -/
def joinInput (sk salt : Digest24) : Input20 :=
  fun i => if hi : i.val < 10 then sk ⟨i.val, hi⟩ else salt ⟨i.val - 10, by omega⟩

theorem keyPart_joinInput (sk salt : Digest24) :
    keyPart (joinInput sk salt) = sk := by
  funext i
  simp only [keyPart, joinInput, i.isLt, ↓reduceDIte, Fin.eta]
  rfl

/-- Extract the 10-limb salt suffix of an `Input20`. -/
def saltPart (x : Input20) : Digest24 :=
  fun i => x ⟨10 + i.val, by omega⟩

theorem saltPart_joinInput (sk salt : Digest24) :
    saltPart (joinInput sk salt) = salt := by
  funext i
  simp only [saltPart, joinInput, show ¬(10 + i.val < 10) by omega, ↓reduceDIte,
    show 10 + i.val - 10 = i.val by omega, Fin.eta]

theorem joinInput_injective {sk₁ salt₁ sk₂ salt₂ : Digest24}
    (h : joinInput sk₁ salt₁ = joinInput sk₂ salt₂) : sk₁ = sk₂ ∧ salt₁ = salt₂ :=
  ⟨(keyPart_joinInput sk₁ salt₁).symm.trans ((congrArg keyPart h).trans (keyPart_joinInput sk₂ salt₂)),
   (saltPart_joinInput sk₁ salt₁).symm.trans ((congrArg saltPart h).trans (saltPart_joinInput sk₂ salt₂))⟩

/-- Full 24-lane width-24 Poseidon2 final state of the two-block nullifier sponge
(domain `0x41530002`, length `20`). Lanes `0..9` hold the public nullifier (`V2.Redirect.nf`);
lanes `14..23` hold the 10 capacity words used for Faerie Gold output-salt derivation. -/
def nullifierFinalState (sk salt : Digest24) : StateM :=
  let x := joinInput sk salt
  blockState (blockState initial25 (first x) 11) (second x) 11

/-- Pure model-level width-24 Plonky3 Poseidon2 operations (`HashOps24`) matching
`crates/aspis-statement/src/poseidon24.rs`, `P6/Lanes.lean`, `Redirect.nf`, and
`Redirect2.owner` identically over `M = ZMod (2^31 - 1)`. -/
def modelPoseidon24Ops : HashOps24 where
  ownerKey := V2.Redirect2.owner
  nullifierHash := fun sk salt => V2.Redirect.nf (joinInput sk salt)
  noteCommitment := fun pk val asset salt =>
    let init : StateM := fun i =>
      if i = 14 then (0x41530003 : M) else if i = 15 then (22 : M) else 0
    let b1 : StateM := fun i =>
      if hi : i < 10 then pk ⟨i, hi⟩
      else if hi2 : i < 14 then salt ⟨i - 10, by omega⟩
      else 0
    let mid := blockState init b1 11
    let b2 : StateM := fun i =>
      if hi : i < 6 then salt ⟨i + 4, by omega⟩
      else if i = 6 then val
      else if i = 7 then asset
      else 0
    fun i => blockState mid b2 11 i.val
  nodeCompress := fun left right =>
    let init : StateM := fun i =>
      if hi : i < 10 then left ⟨i, hi⟩
      else if hi2 : i < 20 then right ⟨i - 10, by omega⟩
      else if i = 23 then (0x41531005 : M)
      else 0
    fun i => blockState init (fun _ => 0) 11 i.val
  pairLeafCompress := fun first second secondOccupied =>
    let init : StateM := fun i =>
      if hi : i < 10 then first ⟨i, hi⟩
      else if hi2 : i < 20 then second ⟨i - 10, by omega⟩
      else if i = 22 then (if secondOccupied then 1 else 0)
      else if i = 23 then (0x41531006 : M)
      else 0
    fun i => blockState init (fun _ => 0) 11 i.val

theorem modelPoseidon24Ops_ownerKey_eq (sk : Digest24) :
    modelPoseidon24Ops.ownerKey sk = V2.Redirect2.owner sk := rfl

theorem modelPoseidon24Ops_nullifier_eq (sk salt : Digest24) :
    modelPoseidon24Ops.nullifierHash sk salt = V2.Redirect.nf (joinInput sk salt) := rfl

theorem modelPoseidon24Ops_nullifier_eq_state (sk salt : Digest24) :
    modelPoseidon24Ops.nullifierHash sk salt = fun i => nullifierFinalState sk salt i.val := rfl

/-- Valid deposit position matching `FAERIE-V2.md` §2.3 `is_valid_deposit_position_24`:
`lane < 8` and `pairIdx < PAIR_CAPACITY_24 = 2^20 < p = 2^31 - 1`. -/
def ValidDepositPos (lane pairIdx : ℕ) : Prop :=
  lane < 8 ∧ pairIdx < 2 ^ 20

/-- Valid deposit positions inject faithfully into `M × M` (`p = 2^31 - 1`),
ruling out all mod-`p` wraparound collisions in `v2FaerieSaltSpec.depositSalt`. -/
theorem validDepositPos_cast_injective {l₁ i₁ l₂ i₂ : ℕ}
    (h₁ : ValidDepositPos l₁ i₁) (h₂ : ValidDepositPos l₂ i₂)
    (hL : (l₁ : M) = (l₂ : M)) (hI : (i₁ : M) = (i₂ : M)) :
    (l₁, i₁) = (l₂, i₂) := by
  have hp : V2.Sound.p = 2 ^ 31 - 1 := rfl
  have hl1 : l₁ < V2.Sound.p := by have := h₁.1; omega
  have hl2 : l₂ < V2.Sound.p := by have := h₂.1; omega
  have hi1 : i₁ < V2.Sound.p := by have := h₁.2; omega
  have hi2 : i₂ < V2.Sound.p := by have := h₂.2; omega
  have h1 : l₁ % V2.Sound.p = l₂ % V2.Sound.p := by
    have := congrArg ZMod.val hL
    simpa [ZMod.val_natCast] using this
  have h2 : i₁ % V2.Sound.p = i₂ % V2.Sound.p := by
    have := congrArg ZMod.val hI
    simpa [ZMod.val_natCast] using this
  rw [Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at h1
  rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] at h2
  exact Prod.ext h1 h2

/-- A pool deposit event creating one note at a valid `(lane, pairIdx)` position
(`lane < 8` and `pairIdx < 2^20`, matching `FAERIE-V2.md` §2.3 and §5.1). -/
structure DepositNote where
  lane : ℕ
  pairIdx : ℕ
  laneLt : lane < 8
  pairIdxLt : pairIdx < 2 ^ 20
  owner : Digest24
  value : Fin (2 ^ 30)
  assetId : M24
  salt : Digest24

theorem DepositNote.validPos (d : DepositNote) : ValidDepositPos d.lane d.pairIdx :=
  ⟨d.laneLt, d.pairIdxLt⟩

/-- Commitment of a deposited note under `ops`. -/
def DepositNote.commitment (ops : HashOps24) (d : DepositNote) : Digest24 :=
  ops.noteCommitment d.owner (d.value.val : M24) d.assetId d.salt

/-- Parameterised extension of the core V2 spend and deposit relation.
Instantiated by `pin2Profile` (V2-PIN-2) and `pin3Profile` (V2-PIN-3 Faerie Gold). -/
structure SpendProfile (ops : HashOps24) where
  spendExtra : PublicPayment24 → SpendWitness24 → Prop
  depositExtra : DepositNote → Prop

/-- Spend relation instantiated at `prof`: core `SpendRelation24` plus profile predicates. -/
def ProfileSpendRelation {ops : HashOps24} (prof : SpendProfile ops)
    (pub : PublicPayment24) (w : SpendWitness24) : Prop :=
  SpendRelation24 ops pub w ∧ prof.spendExtra pub w

/-- Deposit validity instantiated at `prof`: positive deposit amount plus profile predicates. -/
def ProfileDepositValid {ops : HashOps24} (prof : SpendProfile ops) (d : DepositNote) : Prop :=
  0 < d.value.val ∧ prof.depositExtra d

/-- Current `V2-PIN-2` spend and deposit profile: unconstrained output and deposit salts,
no non-empty sentinel on deposits or first-slot commitments. -/
def pin2Profile (ops : HashOps24) : SpendProfile ops where
  spendExtra _ _ := True
  depositExtra _ := True

theorem profileSpendRelation_pin2_iff (ops : HashOps24)
    (pub : PublicPayment24) (w : SpendWitness24) :
    ProfileSpendRelation (pin2Profile ops) pub w ↔ SpendRelation24 ops pub w := by
  simp [ProfileSpendRelation, pin2Profile]

/-- Abstract Faerie Gold salt-derivation specification (parameterised so any concrete
offset, lane window, or domain tag in `FAERIE-V2.md` instantiates it directly). -/
structure FaerieSaltSpec where
  changeSalt : Digest24 → Digest24 → Digest24
  recipientSalt : Digest24 → Digest24 → Digest24
  depositSalt : ℕ → ℕ → Digest24
  /-- Unconditional separation of the two output salts within a single transfer. -/
  output_disjoint : ∀ sk salt, changeSalt sk salt ≠ recipientSalt sk salt

/-- Fixed nonzero 10-limb recipient salt offset `RECIPIENT_SALT_OFFSET_24` from
`docs/v2-128/FAERIE-V2.md` §2.2 (derived from `SHA-256("Aspis/FaerieGold/recipient-offset/v2/{0,1}")`,
each limb strictly in `(0, p)`). -/
def recipientSaltOffset24 : Fin 10 → M := fun i =>
  match i.val with
  | 0 => (0x7bdadee9 : M)
  | 1 => (0x3be856f4 : M)
  | 2 => (0x2bc8f149 : M)
  | 3 => (0x5ee51f40 : M)
  | 4 => (0x0472058a : M)
  | 5 => (0x35aff69e : M)
  | 6 => (0x630ea046 : M)
  | 7 => (0x30f37b3c : M)
  | 8 => (0x09bdd504 : M)
  | _ => (0x520438da : M)

/-- Concrete width-24 Faerie Gold salt derivation matching `docs/v2-128/FAERIE-V2.md` §2:
* `changeSalt sk salt` reads the 10 capacity lanes `14..23` of `nullifierFinalState sk salt`.
* `recipientSalt sk salt` adds `recipientSaltOffset24` lane-wise modulo `p = 2^31 - 1`,
  ensuring unconditional separation from `changeSalt` for every input.
* `depositSalt lane pairIdx` runs one Poseidon2-24 sponge block with domain `0x41530006`
  and length `2` over `(lane, pairIdx)`. -/
def v2FaerieSaltSpec : FaerieSaltSpec where
  changeSalt sk salt := fun i => nullifierFinalState sk salt (14 + i.val)
  recipientSalt sk salt := fun i =>
    nullifierFinalState sk salt (14 + i.val) + recipientSaltOffset24 i
  depositSalt lane pairIdx :=
    let init : StateM := fun i =>
      if i = 14 then (0x41530006 : M) else if i = 15 then (2 : M) else 0
    let msg : StateM := fun i =>
      if i = 0 then (lane : M) else if i = 1 then (pairIdx : M) else 0
    fun i => blockState init msg 11 i.val
  output_disjoint sk salt h := by
    have h0 := congrFun h ⟨0, by decide⟩
    simp only [Nat.add_zero, recipientSaltOffset24] at h0
    have h1 : (0 : M) = (0x7bdadee9 : M) := by
      have := congrArg (fun z => z - nullifierFinalState sk salt 14) h0
      simp at this
      exact this
    exact (by decide : (0 : M) ≠ (0x7bdadee9 : M)) h1

/-- Non-empty commitment sentinel matching V2's second-slot occupancy check:
lane `9` is nonzero (algebraically enforced by an inverse gate `cm 9 * inv = 1`),
which unconditionally rules out `cm = zeroDigest24`. -/
def NonEmptySentinel (cm : Digest24) : Prop :=
  cm ⟨9, by decide⟩ ≠ 0

theorem ne_zeroDigest_of_sentinel {cm : Digest24} (h : NonEmptySentinel cm) :
    cm ≠ zeroDigest24 := by
  intro heq
  apply h
  rw [heq]
  rfl

/-- `V2-PIN-3` (Faerie Gold) spend and deposit profile for a given `FaerieSaltSpec`:
1. Output change salt equals `spec.changeSalt w.sk w.salt`.
2. Transfer recipient salt equals `spec.recipientSalt w.sk w.salt`.
3. Deposit position satisfies `ValidDepositPos d.lane d.pairIdx` (`lane < 8 ∧ pairIdx < 2^20`).
4. Deposit salt equals `spec.depositSalt d.lane d.pairIdx`.
5. Non-empty sentinel (`cm 9 ≠ 0`) holds on the spent input commitment, every output
   commitment (`change` and transfer `recipient`), and every deposit commitment. -/
def pin3Profile (ops : HashOps24) (spec : FaerieSaltSpec) : SpendProfile ops where
  spendExtra pub w :=
    w.changeSalt = spec.changeSalt w.sk w.salt ∧
    (pub.kind = .privateTransfer → w.recipientSalt = spec.recipientSalt w.sk w.salt) ∧
    NonEmptySentinel (inputCommitment24 ops pub w) ∧
    NonEmptySentinel (changeCommitment24 ops pub w) ∧
    (pub.kind = .privateTransfer → NonEmptySentinel (recipientCommitment24 ops pub w))
  depositExtra d :=
    ValidDepositPos d.lane d.pairIdx ∧
    d.salt = spec.depositSalt d.lane d.pairIdx ∧
    NonEmptySentinel (d.commitment ops)

/-- Every valid PIN-3 (Faerie Gold) spend is also a valid PIN-2 spend. -/
theorem pin3_implies_pin2 (ops : HashOps24) (spec : FaerieSaltSpec)
    {pub : PublicPayment24} {w : SpendWitness24}
    (h : ProfileSpendRelation (pin3Profile ops spec) pub w) :
    ProfileSpendRelation (pin2Profile ops) pub w :=
  ⟨h.1, trivial⟩

/-- Every valid PIN-3 deposit is also a valid PIN-2 deposit. -/
theorem pin3_deposit_implies_pin2 (ops : HashOps24) (spec : FaerieSaltSpec)
    {d : DepositNote} (h : ProfileDepositValid (pin3Profile ops spec) d) :
    ProfileDepositValid (pin2Profile ops) d :=
  ⟨h.1, trivial⟩

/-! ## PIN-3 AIR Spend Relation (`FAERIE-V2.md` §§2–3: 139 Links & Row-1019 Sentinels) -/

/-- Logical base-field cell `(row, col)` of an extracted Circle STARK witness `w : Witness M`. -/
def traceCellM (w : Witness M) (r c : ℕ) : M :=
  w ⟨c % 27, by omega⟩ (Payment.number.symm ⟨r % 1024, by omega⟩)

/-- The six extra PIN-3 Faerie Gold copy links (`133..138`) and two row-`1019` inverse
sentinels specified in `docs/v2-128/FAERIE-V2.md` §§3.2–3.3 on top of the 133-link PIN-2
AIR (`Payment.relation`):
* Link `133` (`ChangeSaltHead`): row `427` cols `14..17` → row `492` cols `10..13`;
* Link `134` (`ChangeSaltTail`): row `427` cols `18..23` → row `508` cols `0..5`;
* Link `135` (`RecipientSaltHead`, transfer): row `492` cols `10..13` + `d[0..3]` → row `444` cols `10..13`;
* Link `136` (`RecipientSaltTail`, transfer): row `508` cols `0..5` + `d[4..9]` → row `460` cols `0..5`;
* Link `137` (`InputCmSentinel`): row `43` col `9` → row `1019` col `0`, with `z[0] * z[1] = 1`;
* Link `138` (`FirstOutputCmSentinel`): row `540` col `9` → row `1019` col `2`, with `z[2] * z[3] = 1`. -/
structure Pin3TraceExtra (s : Payment.Statement) (w : Witness M) : Prop where
  link133_changeSaltHead : ∀ k : Fin 4,
    traceCellM w 427 (14 + k.val) = traceCellM w 492 (10 + k.val)
  link134_changeSaltTail : ∀ k : Fin 6,
    traceCellM w 427 (18 + k.val) = traceCellM w 508 k.val
  link135_recipientSaltHead : s.transfer = true → ∀ k : Fin 4,
    traceCellM w 492 (10 + k.val) + recipientSaltOffset24 ⟨k.val, by omega⟩ =
      traceCellM w 444 (10 + k.val)
  link136_recipientSaltTail : s.transfer = true → ∀ k : Fin 6,
    traceCellM w 508 k.val + recipientSaltOffset24 ⟨4 + k.val, by omega⟩ =
      traceCellM w 460 k.val
  link137_inputSentinelCopy : traceCellM w 43 9 = traceCellM w 1019 0
  link138_firstOutputSentinelCopy : traceCellM w 540 9 = traceCellM w 1019 2
  row1019_inputSentinelInv : traceCellM w 1019 0 * traceCellM w 1019 1 = 1
  row1019_firstOutputSentinelInv : traceCellM w 1019 2 * traceCellM w 1019 3 = 1

/-- Complete PIN-3 AIR spend relation on `Witness M`: the 133-link PIN-2 `Payment.relation`
plus `Pin3TraceExtra` (giving all 139 copy links, derived output salts, and row-1019 sentinels
of `FAERIE-V2.md` §§2–3). -/
def Pin3AirRelation (s : Payment.Statement) (D : Geometry M F G) (w : Witness M) : Prop :=
  Valid (Payment.relation s D) w ∧ Pin3TraceExtra s w

theorem pin3Air_implies_pin2Air {s : Payment.Statement} {D : Geometry M F G} {w : Witness M}
    (h : Pin3AirRelation s D w) : Valid (Payment.relation s D) w :=
  h.1

theorem pin3Trace_sentinels_nonzero {s : Payment.Statement} {w : Witness M}
    (h : Pin3TraceExtra s w) :
    traceCellM w 43 9 ≠ 0 ∧ traceCellM w 540 9 ≠ 0 := by
  constructor
  · intro h0
    have h1 := h.row1019_inputSentinelInv
    rw [← h.link137_inputSentinelCopy, h0, zero_mul] at h1
    exact (by decide : (0 : M) ≠ 1) h1
  · intro h0
    have h1 := h.row1019_firstOutputSentinelInv
    rw [← h.link138_firstOutputSentinelCopy, h0, zero_mul] at h1
    exact (by decide : (0 : M) ≠ 1) h1

theorem pin3Trace_output_salts_disjoint {s : Payment.Statement} {w : Witness M}
    (h : Pin3TraceExtra s w) (ht : s.transfer = true) :
    traceCellM w 492 10 ≠ traceCellM w 444 10 := by
  intro heq
  have h135 := h.link135_recipientSaltHead ht ⟨0, by decide⟩
  simp only [Nat.add_zero, recipientSaltOffset24] at h135
  rw [← heq] at h135
  have h0 : (0x7bdadee9 : M) = 0 := by
    have := congrArg (fun z => z - traceCellM w 492 10) h135
    simp at this
    exact this
  exact (by decide : (0x7bdadee9 : M) ≠ 0) h0

/-! ## Verified Computable Poseidon2-24 Block Evaluator (for Concrete PIN-3 Sentinels) -/

section ConcretePoseidon24

/-- Mersenne-31 prime modulus `p = 2^31 - 1` as a `Nat`. -/
def pNat : ℕ := 2147483647

/-- Fifth power modulo `p = 2^31 - 1` in `Nat` (3 multiplications). -/
def pow5Mod (x : ℕ) : ℕ :=
  let x1 := x % pNat
  let x2 := (x1 * x1) % pNat
  let x4 := (x2 * x2) % pNat
  (x4 * x1) % pNat

/-- External linear layer on a 24-element `List ℕ` modulo `p = 2^31 - 1`. -/
def externalNat (z : List ℕ) : List ℕ :=
  let mixed := List.ofFn fun i : Fin 24 =>
    let j := 4 * (i.val / 4)
    let a := z.getD j 0
    let b := z.getD (j + 1) 0
    let c := z.getD (j + 2) 0
    let d := z.getD (j + 3) 0
    (match i.val % 4 with
     | 0 => 2 * a + 3 * b + c + d
     | 1 => a + 2 * b + 3 * c + d
     | 2 => a + b + 2 * c + 3 * d
     | _ => 3 * a + b + c + 2 * d) % pNat
  List.ofFn fun i : Fin 24 =>
    let r := i.val % 4
    let s := mixed.getD r 0 + mixed.getD (4 + r) 0 + mixed.getD (8 + r) 0 +
             mixed.getD (12 + r) 0 + mixed.getD (16 + r) 0 + mixed.getD (20 + r) 0
    (mixed.getD i.val 0 + s) % pNat

/-- One full Poseidon2-24 round `r` on a 24-element `List ℕ`. -/
def fullNat (r : ℕ) (z : List ℕ) : List ℕ :=
  let rc := Payment.fullConstants[r]?.getD []
  externalNat (List.ofFn fun i : Fin 24 => pow5Mod (z.getD i.val 0 + rc.getD i.val 0))

/-- One partial Poseidon2-24 round `r` on a 24-element `List ℕ`. -/
def partialNat (r : ℕ) (z : List ℕ) : List ℕ :=
  let c := Payment.partialConstants[r]?.getD 0
  let y0 := pow5Mod (z.getD 0 0 + c)
  let y := List.ofFn fun i : Fin 24 => if i.val = 0 then y0 else z.getD i.val 0 % pNat
  let s := (y.foldl (· + ·) 0) % pNat
  List.ofFn fun i : Fin 24 =>
    if i.val = 0 then (s + 2 * pNat - 2 * y0) % pNat
    else (s + (2 ^ (i.val - 1)) * y.getD i.val 0) % pNat

/-- Complete 30-round Poseidon2-24 block matching `V2.ZK.P15.blockState init abs 11` on lanes `0..23`. -/
def poseidonBlockNat (init abs : List ℕ) : List ℕ :=
  let s0 := externalNat (List.ofFn fun i : Fin 24 =>
    if i.val < 14 then (init.getD i.val 0 + abs.getD i.val 0) % pNat
    else init.getD i.val 0 % pNat)
  let s1 := fullNat 1 (fullNat 0 s0)
  let s2 := fullNat 3 (fullNat 2 s1)
  let s3 := partialNat 3 (partialNat 2 (partialNat 1 (partialNat 0 s2)))
  let s4 := partialNat 7 (partialNat 6 (partialNat 5 (partialNat 4 s3)))
  let s5 := partialNat 11 (partialNat 10 (partialNat 9 (partialNat 8 s4)))
  let s6 := partialNat 15 (partialNat 14 (partialNat 13 (partialNat 12 s5)))
  let s7 := partialNat 17 (partialNat 16 s6)
  let s8 := partialNat 19 (partialNat 18 s7)
  let s9 := partialNat 21 (partialNat 20 s8)
  let s10 := fullNat 5 (fullNat 4 s9)
  fullNat 7 (fullNat 6 s10)

/-- Predicate stating that `StateM` matches a 24-element `List ℕ` modulo `p = 2^31 - 1` on lanes `0..23`. -/
def StateMatches (zM : StateM) (zL : List ℕ) : Prop :=
  ∀ i < 24, zM i = ((zL.getD i 0 : ℕ) : M)

private theorem natCast_mod_p (n : ℕ) : (((n % pNat : ℕ) : M)) = (n : M) := by
  have hp : pNat = V2.Sound.p := rfl
  rw [hp, ZMod.natCast_mod]

private theorem pow5Mod_cast (n : ℕ) : ((pow5Mod n : ℕ) : M) = ((n : M) ^ 5) := by
  unfold pow5Mod
  simp only [natCast_mod_p, Nat.cast_mul]
  ring

private theorem getD_ofFn_lt {f : Fin 24 → ℕ} {i : ℕ} (hi : i < 24) :
    (List.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]

private def mixM (zM : StateM) (k : ℕ) : M :=
  let j := 4 * (k / 4)
  let a := zM j; let b := zM (j + 1); let c := zM (j + 2); let d := zM (j + 3)
  match k % 4 with
  | 0 => 2 * a + 3 * b + c + d
  | 1 => a + 2 * b + 3 * c + d
  | 2 => a + b + 2 * c + 3 * d
  | _ => 3 * a + b + c + 2 * d

private def mixNat (zL : List ℕ) (k : ℕ) : ℕ :=
  let j := 4 * (k / 4)
  let a := zL.getD j 0; let b := zL.getD (j + 1) 0
  let c := zL.getD (j + 2) 0; let d := zL.getD (j + 3) 0
  (match k % 4 with
   | 0 => 2 * a + 3 * b + c + d
   | 1 => a + 2 * b + 3 * c + d
   | 2 => a + b + 2 * c + 3 * d
   | _ => 3 * a + b + c + 2 * d) % pNat

private theorem mixM_eq_mixNat {zM : StateM} {zL : List ℕ} (h : StateMatches zM zL)
    {k : ℕ} (hk : k < 24) : mixM zM k = ((mixNat zL k : ℕ) : M) := by
  unfold mixM mixNat
  dsimp only
  rw [natCast_mod_p, h (4 * (k / 4)) (by omega), h (4 * (k / 4) + 1) (by omega),
      h (4 * (k / 4) + 2) (by omega), h (4 * (k / 4) + 3) (by omega)]
  have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h4 with hm | hm | hm | hm <;> simp [hm]

private theorem externalNat_matches {zM : StateM} {zL : List ℕ} (h : StateMatches zM zL) :
    StateMatches (externalM zM) (externalNat zL) := by
  intro i hi
  change mixM zM i + ∑ g : Fin 6, mixM zM (4 * g.val + i % 4) =
    ((externalNat zL).getD i 0 : M)
  unfold externalNat
  dsimp only
  rw [getD_ofFn_lt hi, natCast_mod_p]
  rw [getD_ofFn_lt hi,
      getD_ofFn_lt (show i % 4 < 24 by omega),
      getD_ofFn_lt (show 4 + i % 4 < 24 by omega),
      getD_ofFn_lt (show 8 + i % 4 < 24 by omega),
      getD_ofFn_lt (show 12 + i % 4 < 24 by omega),
      getD_ofFn_lt (show 16 + i % 4 < 24 by omega),
      getD_ofFn_lt (show 20 + i % 4 < 24 by omega)]
  change mixM zM i + ∑ g : Fin 6, mixM zM (4 * g.val + i % 4) =
    (((mixNat zL i + (mixNat zL (i % 4) + mixNat zL (4 + i % 4) + mixNat zL (8 + i % 4) +
      mixNat zL (12 + i % 4) + mixNat zL (16 + i % 4) + mixNat zL (20 + i % 4))) : ℕ) : M)
  rw [Fin.sum_univ_six]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).val = 3 by decide, show (4 : Fin 6).val = 4 by decide,
    show (5 : Fin 6).val = 5 by decide, Nat.mul_zero, Nat.zero_add,
    Nat.mul_one, show 4 * 2 = 8 by decide, show 4 * 3 = 12 by decide,
    show 4 * 4 = 16 by decide, show 4 * 5 = 20 by decide]
  rw [mixM_eq_mixNat h hi,
      mixM_eq_mixNat h (show i % 4 < 24 by omega),
      mixM_eq_mixNat h (show 4 + i % 4 < 24 by omega),
      mixM_eq_mixNat h (show 8 + i % 4 < 24 by omega),
      mixM_eq_mixNat h (show 12 + i % 4 < 24 by omega),
      mixM_eq_mixNat h (show 16 + i % 4 < 24 by omega),
      mixM_eq_mixNat h (show 20 + i % 4 < 24 by omega)]
  push_cast
  ring

private theorem fullNat_matches (r : ℕ) {zM : StateM} {zL : List ℕ} (h : StateMatches zM zL) :
    StateMatches (fullM r zM) (fullNat r zL) := by
  unfold fullM fullNat
  apply externalNat_matches
  intro i hi
  rw [getD_ofFn_lt hi, pow5Mod_cast]
  dsimp only
  rw [h i hi]
  have hrc : (Payment.fullConstants[r]?.getD []).getD i 0 =
      ((Payment.fullConstants[r]?.getD [])[i]?.getD 0) := by
    simp [List.getD]
  rw [hrc, Nat.cast_add]

private theorem foldl_add_ofFn (f : Fin 24 → ℕ) :
    (((List.ofFn f).foldl (· + ·) 0 : ℕ) : M) = ∑ j : Fin 24, ((f j : ℕ) : M) := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      ((l.foldl (· + ·) acc : ℕ) : M) = (acc : M) + (l.map (fun n : ℕ => (n : M))).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a t ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.cast_add, add_assoc]
  rw [hgen, Nat.cast_zero, zero_add]
  have hmap : (List.ofFn f).map (fun n : ℕ => (n : M)) = List.ofFn (fun j : Fin 24 => ((f j : ℕ) : M)) := by
    rw [List.map_ofFn]; rfl
  rw [hmap, List.sum_ofFn]

private theorem partialNat_matches (r : ℕ) {zM : StateM} {zL : List ℕ} (h : StateMatches zM zL) :
    StateMatches (partialRoundM r zM (zM 0)) (partialNat r zL) := by
  intro i hi
  unfold partialRoundM partialNat
  dsimp only
  rw [getD_ofFn_lt hi]
  have hy : ∀ j : Fin 24,
      (if j.val = 0 then (zM 0 + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else zM j.val) =
      (((if j.val = 0 then pow5Mod (zL.getD 0 0 + (Payment.partialConstants[r]?.getD 0))
         else zL.getD j.val 0 % pNat) : ℕ) : M) := by
    intro j
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte, pow5Mod_cast, h 0 (by decide), Nat.cast_add]
    · simp only [hj, ↓reduceIte, natCast_mod_p, h j.val j.isLt]
  have hsum :
      (∑ j : Fin 24,
        if j.val = 0 then (zM 0 + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5
        else zM j.val) =
      (((List.ofFn fun j : Fin 24 =>
          if j.val = 0 then pow5Mod (zL.getD 0 0 + (Payment.partialConstants[r]?.getD 0))
          else zL.getD j.val 0 % pNat).foldl (· + ·) 0 % pNat : ℕ) : M) := by
    rw [natCast_mod_p, foldl_add_ofFn]
    exact Finset.sum_congr rfl fun j _ => hy j
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte]
    rw [natCast_mod_p]
    have hle : 2 * pow5Mod (zL.getD 0 0 + (Payment.partialConstants[r]?.getD 0)) ≤
        ((List.ofFn fun j : Fin 24 =>
          if j.val = 0 then pow5Mod (zL.getD 0 0 + (Payment.partialConstants[r]?.getD 0))
          else zL.getD j.val 0 % pNat).foldl (· + ·) 0 % pNat) + 2 * pNat := by
      have hlt : pow5Mod (zL.getD 0 0 + (Payment.partialConstants[r]?.getD 0)) < pNat := by
        unfold pow5Mod; exact Nat.mod_lt _ (by decide)
      omega
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        show (pNat : M) = 0 from by decide, mul_zero, add_zero, ← hsum]
    have hy0 := hy ⟨0, by decide⟩
    simp only [↓reduceIte] at hy0
    rw [← hy0]
    simp
  · simp only [hi0, ↓reduceIte]
    rw [natCast_mod_p, getD_ofFn_lt hi, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← hsum, ← hy ⟨i, hi⟩]
    simp [hi0]

/-- Soundness of the computable `Nat`-list Poseidon2-24 block evaluator against
`V2.ZK.P15.blockState`: if `initM` matches `initL` on `0..23` and `absM` matches `absL` on
`0..13`, then `blockState initM absM 11` matches `poseidonBlockNat initL absL` on all 24 lanes. -/
theorem blockState_eq_poseidonBlockNat {initM absM : StateM} {initL absL : List ℕ}
    (hinit : StateMatches initM initL)
    (habs : ∀ i < 14, absM i = ((absL.getD i 0 : ℕ) : M)) :
    StateMatches (blockState initM absM 11) (poseidonBlockNat initL absL) := by
  unfold poseidonBlockNat
  dsimp only
  have h0 : StateMatches (externalM fun i => if i < 14 then initM i + absM i else initM i)
      (externalNat (List.ofFn fun i : Fin 24 =>
        if i.val < 14 then (initL.getD i.val 0 + absL.getD i.val 0) % pNat
        else initL.getD i.val 0 % pNat)) := by
    apply externalNat_matches
    intro i hi
    rw [getD_ofFn_lt hi]
    by_cases h14 : i < 14
    · simp only [h14, ↓reduceIte, natCast_mod_p, Nat.cast_add, hinit i hi, habs i h14]
    · simp only [h14, ↓reduceIte, natCast_mod_p, hinit i hi]
  rw [blockState]; apply fullNat_matches; apply fullNat_matches
  rw [blockState]; apply fullNat_matches; apply fullNat_matches
  rw [blockState, pairNext]; apply partialNat_matches; apply partialNat_matches
  rw [blockState, pairNext]; apply partialNat_matches; apply partialNat_matches
  rw [blockState, pairNext]; apply partialNat_matches; apply partialNat_matches
  rw [blockState, quadNext]; apply partialNat_matches; apply partialNat_matches; apply partialNat_matches; apply partialNat_matches
  rw [blockState, quadNext]; apply partialNat_matches; apply partialNat_matches; apply partialNat_matches; apply partialNat_matches
  rw [blockState, quadNext]; apply partialNat_matches; apply partialNat_matches; apply partialNat_matches; apply partialNat_matches
  rw [blockState, quadNext]; apply partialNat_matches; apply partialNat_matches; apply partialNat_matches; apply partialNat_matches
  rw [blockState]; apply fullNat_matches; apply fullNat_matches
  rw [blockState]; apply fullNat_matches; apply fullNat_matches
  exact h0

end ConcretePoseidon24

#print axioms joinInput_injective
#print axioms modelPoseidon24Ops_ownerKey_eq
#print axioms modelPoseidon24Ops_nullifier_eq
#print axioms validDepositPos_cast_injective
#print axioms ne_zeroDigest_of_sentinel
#print axioms pin3_implies_pin2
#print axioms pin3_deposit_implies_pin2
#print axioms pin3Trace_sentinels_nonzero
#print axioms pin3Trace_output_salts_disjoint
#print axioms blockState_eq_poseidonBlockNat
end V2Model
