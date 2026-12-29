import b3model.Spend
import b3model.Pair

/-!
# Split-Key Primitives, Spend Relation, and Named Cryptographic Assumptions

Defines the split-nullifier-key Poseidon2 primitives (`authDigest`, `splitOwner`),
the split-key spend witness (`SpendWitnessNK`) and spend relation (`SpendRelationNK`,
`SpendNK`) matching `docs/v2-128/NKSPLIT.md` and `docs/v2-128/nksplit/overlay.py`,
and the explicit named cryptographic assumptions (`Poseidon2WitnessedOwnerCompCR`,
`Poseidon2AuthPreimageRes`, `SplitNullifierSaltPR`) as `Prop` structures with
quantitative bounds, literature citations, and docstrings.

Zero `sorry`, zero custom `axiom` declarations, standard Lean axioms only.
-/

noncomputable section
namespace V2Model.NK

open V2.Redirect V2.Redirect2 V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2Model V2Model.FG V2Model.B3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Split-key Poseidon2 domain constants and primitives -/

/-- Authentication sponge domain tag (`AUTH_DOMAIN` in `nksplit/overlay.py`, Block 3). -/
def authDomain : M := 0x41530009

/-- Split-owner compression tweak (`OWNER_TWEAK` in `nksplit/overlay.py`, Block 0). -/
def ownerTweak : M := 0x41531007

/-- All ten V2-PIN-8 Poseidon2 domain and tweak constants are pairwise distinct in `M`. -/
theorem domain_tags_distinct :
    ([0x41530001, 0x41530002, 0x41530003, 0x41530006, 0x41530007,
      0x41530008, authDomain, 0x41531005, 0x41531006, ownerTweak] : List M).Nodup := by
  decide

/-- Initial state of the authentication sponge (Block 3): domain `0x41530009`, length `10`. -/
def authInitState : StateM := fun i =>
  if i = 14 then authDomain else if i = 15 then (10 : M) else 0

/-- Authentication digest `ak = H(0x41530009, sk)`: first ten words of the width-24
Poseidon2 rate-14 sponge on the 10-word authentication secret `sk`. -/
def authDigest (sk : Digest24) : Digest24 :=
  let msg : StateM := fun i => if hi : i < 10 then sk ⟨i, hi⟩ else 0
  fun k => blockState authInitState msg 11 k.val

/-- Split-key owner compression `owner = P(nk || ak || 0 || 0 || 0 || 0x41531007)[0..10]`.
Matches `split_owner` in `docs/v2-128/nksplit/overlay.py` and Block 0 of the split circuit. -/
def splitOwner (ak nk : Digest24) : Digest24 :=
  let st : StateM := fun i =>
    if hi : i < 10 then nk ⟨i, hi⟩
    else if hj : i < 20 then ak ⟨i - 10, by omega⟩
    else if i = 23 then ownerTweak
    else 0
  fun k => blockState st (fun _ => 0) 11 k.val

/-- Equivalent absorbed-form presentation of `splitOwner` matching Block 0 in the AIR:
initial state holds `ak` in lanes `10..19` and `ownerTweak` in lane `23`; absorption
row 12 absorbs `nk` into lanes `0..9`. -/
theorem splitOwner_eq_absorbed (ak nk : Digest24) :
    splitOwner ak nk =
      let pre : StateM := fun i =>
        if hi : 10 ≤ i ∧ i < 20 then ak ⟨i - 10, by omega⟩
        else if i = 23 then ownerTweak
        else 0
      let abs : StateM := fun i => if hi : i < 10 then nk ⟨i, hi⟩ else 0
      fun k => blockState pre abs 11 k.val := by
  funext k
  dsimp only [splitOwner]
  have hst :
      (fun i => if i < 14 then
        (if hi : 10 ≤ i ∧ i < 20 then ak ⟨i - 10, by omega⟩
         else if i = 23 then ownerTweak else 0) +
        (if hi : i < 10 then nk ⟨i, hi⟩ else 0)
       else
        (if hi : 10 ≤ i ∧ i < 20 then ak ⟨i - 10, by omega⟩
         else if i = 23 then ownerTweak else 0)) =
      (fun i =>
        if hi : i < 10 then nk ⟨i, hi⟩
        else if hj : i < 20 then ak ⟨i - 10, by omega⟩
        else if i = 23 then ownerTweak
        else 0) := by
    funext i
    by_cases h10 : i < 10
    · have h14 : i < 14 := by omega
      have h20 : ¬(10 ≤ i ∧ i < 20) := by omega
      have h23 : i ≠ 23 := by omega
      simp [h10, h14, h20, h23]
    · by_cases h14 : i < 14
      · have h20 : i < 20 := by omega
        have h1020 : 10 ≤ i ∧ i < 20 := by omega
        simp [h10, h14, h20, h1020]
      · by_cases h20 : i < 20
        · have h1020 : 10 ≤ i ∧ i < 20 := by omega
          simp [h10, h14, h20, h1020]
        · simp [h10, h14, h20]
  exact congrArg (fun f : StateM => f k.val) (V2Model.B3.absorbed _ _ _ hst).symm

/-- Nullifier derived from the separate nullifier key `nk` and note salt:
`nf = H(0x41530002, nk || salt)`. -/
def nullifierNK (nk salt : Digest24) : Digest24 :=
  modelPoseidon24Ops.nullifierHash nk salt

/-- D1 output salt derived from the final nullifier state using `nk` and `salt`.
`isRecipient = false` gives the change salt (`0x41530007`); `true` gives the
recipient salt (`0x41530008`). -/
def d1NK (isRecipient : Bool) (nk salt : Digest24) : Digest24 :=
  FG.d1 isRecipient nk salt

/-! ## 2. Split-key spend witness and payment relation -/

/-- Private witness for a split-key V2-PIN-8 payment. Unlike B3 (`SpendWitnessB3`),
the spending authentication secret `sk` and the per-note nullifier key `nk` are
separate 10-word witnesses. -/
structure SpendWitnessNK where
  sk : Digest24
  nk : Digest24
  salt : Digest24
  inputValue : Fin (2 ^ 30)
  outputValue : Fin (2 ^ 30)
  changeValue : Fin (2 ^ 30)
  recipientOwner : Digest24
  recipientSalt : Digest24
  changeOwner : Digest24
  changeSalt : Digest24
  pair : PairLeafB3
  path : Fin 24 → Bool × Digest24

/-- Derived authentication digest `ak = authDigest w.sk`. -/
def SpendWitnessNK.ak (w : SpendWitnessNK) : Digest24 := authDigest w.sk

/-- Derived note owner `owner = splitOwner (authDigest w.sk) w.nk`. -/
def SpendWitnessNK.owner (w : SpendWitnessNK) : Digest24 := splitOwner (authDigest w.sk) w.nk

/-- Input note commitment computed from the split-key owner and note fields. -/
def inputCommitmentNK (pub : PublicPayment24) (w : SpendWitnessNK) : Digest24 :=
  modelPoseidon24Ops.noteCommitment w.owner w.inputValue.val pub.assetId w.salt

/-- Recipient output commitment computed from the witness fields. -/
def recipientCommitmentNK (pub : PublicPayment24) (w : SpendWitnessNK) : Digest24 :=
  modelPoseidon24Ops.noteCommitment w.recipientOwner w.outputValue.val pub.assetId w.recipientSalt

/-- Change output commitment computed from the witness fields. -/
def changeCommitmentNK (pub : PublicPayment24) (w : SpendWitnessNK) : Digest24 :=
  modelPoseidon24Ops.noteCommitment w.changeOwner w.changeValue.val pub.assetId w.changeSalt

/-- Core split-key payment relation (excluding D1 output salt derivation):
checks nullifier derivation from `nk`, natural-number value conservation, change
and recipient commitments, withdrawal amount matching, pair-leaf occupancy and
selected input commitment, and the 24-level B3 Merkle path to `pub.anchorRoot`. -/
structure SpendRelationNK (pub : PublicPayment24) (w : SpendWitnessNK) : Prop where
  nullifierEq : nullifierNK w.nk w.salt = pub.nullifier
  valueBalance : w.inputValue.val = w.outputValue.val + w.changeValue.val + pub.feeAmount.val
  changeCmEq : pub.changeCommitment = changeCommitmentNK pub w
  withdrawalAmountEq : pub.kind = .withdrawal → pub.withdrawnAmount.val = w.outputValue.val
  recipientCmEq : pub.kind = .privateTransfer →
    pub.recipientCommitment = some (recipientCommitmentNK pub w)
  selectedOccupancy : (w.path 0).1 = true → w.pair.secondOccupied = true
  selectedMatchesInput : w.pair.selectedCommitment (w.path 0).1 = inputCommitmentNK pub w
  anchorEq : B3.fold w.pair.secondOccupied (inputCommitmentNK pub w) 24 w.path = pub.anchorRoot

/-- Full split-key payment relation including D1 output salt derivation from `nk` and `salt`. -/
def SpendNK (pub : PublicPayment24) (w : SpendWitnessNK) : Prop :=
  SpendRelationNK pub w ∧
  w.changeSalt = d1NK false w.nk w.salt ∧
  (pub.kind = .privateTransfer → w.recipientSalt = d1NK true w.nk w.salt)

/-! ## 3. Named, bounded, cited cryptographic assumptions for split keys

Each assumption below is a `Prop` passed explicitly as a theorem hypothesis rather
than a global `axiom`. Bounds use the standard 128-bit classical scale `min(1, v / 2^128)`
for the fixed Plonky3 0.6.1 width-24 Poseidon2 permutation over M31 (8 full rounds,
22 partial rounds; Grassi, Khovratovich, Schofnegger, ASIACRYPT 2023).
-/

/-- Standard 128-bit linear advantage ceiling `min(1, v / 2^128)` at metered work `v`. -/
def level128 (v : ℕ) : ℝ := min 1 ((v : ℝ) / (2 : ℝ) ^ 128)

theorem level128_nonneg (v : ℕ) : 0 ≤ level128 v := by
  unfold level128
  exact le_min zero_le_one (by positivity)

theorem level128_mono {u v : ℕ} (h : u ≤ v) : level128 u ≤ level128 v := by
  unfold level128
  exact min_le_min_left 1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

/-- Witnessed collision predicate for the split-owner compression `splitOwner`:
two distinct pairs `(ak₁, nk₁) ≠ (ak₂, nk₂)` map to the same 10-word owner digest,
and BOTH sides supply valid 10-word authentication preimages `sk₁, sk₂` with
`authDigest sk₁ = ak₁` and `authDigest sk₂ = ak₂`.

As explained in `docs/v2-128/NKSPLIT.md`, `splitOwner` fixes only four input words
(`0, 0, 0, 0x41531007`), so generic compression resistance relies on both sides
witnessing their authentication preimages `ak_i = H(0x41530009, sk_i)`. -/
def WitnessedOwnerCompCollision (c : (Digest24 × Digest24) × (Digest24 × Digest24)) : Prop :=
  let (sk₁, nk₁) := c.1
  let (sk₂, nk₂) := c.2
  (authDigest sk₁, nk₁) ≠ (authDigest sk₂, nk₂) ∧
  splitOwner (authDigest sk₁) nk₁ = splitOwner (authDigest sk₂) nk₂

/-- **Named assumption (`Poseidon2WitnessedOwnerCompCR`)**.
128-bit classical resistance against finding a `WitnessedOwnerCompCollision` for
Plonky3 0.6.1 Poseidon2-24 over M31 (`p = 2^31 - 1`, 8 full / 22 partial rounds,
`AUTH_DOMAIN = 0x41530009`, `OWNER_TWEAK = 0x41531007`).

*Bound*: at metered classical work `v` (including verification cost of 4 permutations:
two authentication sponges and two owner compressions), success probability is at most
`bound v` (default `level128 v = min(1, v / 2^128)`).
*Citation*: Grassi, Khovratovich, Schofnegger, "Poseidon2: A Faster Version of the
Poseidon Hash Function", ASIACRYPT 2023; witnessed compression analysis in
`docs/v2-128/PROOF128.md` and `docs/v2-128/NKSPLIT.md`. -/
structure Poseidon2WitnessedOwnerCompCR {Ω : Type}
    (μ : PMF Ω) (out : Ω → Option ((Digest24 × Digest24) × (Digest24 × Digest24)))
    (work : ℕ) (bound : ℕ → ℝ := level128) : Prop where
  prob_le :
    V2.Campaign.mass μ (fun ω =>
      ∃ c, out ω = some c ∧ WitnessedOwnerCompCollision c) ≤ bound (work + 4)

/-- **Named assumption (`Poseidon2AuthPreimageRes`)**.
128-bit classical one-wayness (preimage resistance) of the authentication sponge
`ak = authDigest (dk authSeed)` under joint exposure of the full viewing material
and prior protocol observations independent of `authSeed`.

*Bound*: for a uniformly sampled 32-byte seed `authSeed` mapped through the rejection
sampler `dk`, any algorithm of metered classical work `v` given `ak` and auxiliary
views independent of `authSeed` outputs `sk'` with `authDigest sk' = ak` with
probability at most `bound v` (default `level128 v = min(1, v / 2^128)`).
*Citation*: Grassi, Khovratovich, Schofnegger, ASIACRYPT 2023 (Plonky3 0.6.1
Poseidon2-24 over M31); `docs/v2-128/NKSPLIT.md`. -/
structure Poseidon2AuthPreimageRes {Seed Aux : Type}
    (seedLaw : PMF Seed) (dk : Seed → Digest24)
    (auxLaw : PMF Aux) (adv : Digest24 → Aux → PMF (Option Digest24))
    (work : ℕ) (bound : ℕ → ℝ := level128) : Prop where
  prob_le :
    V2.Campaign.mass
      (seedLaw.bind fun s => auxLaw.bind fun aux =>
        (adv (authDigest (dk s)) aux).map fun guess => (s, guess))
      (fun p => ∃ sk', p.2 = some sk' ∧ authDigest sk' = authDigest (dk p.1)) ≤
    bound (work + 1)

/-- **Named assumption (`SplitNullifierSaltPR`)**.
Joint pseudorandomness of undisclosed nullifiers `nullifierNK nk_i salt_i` and D1
output salts `d1NK r nk_i salt_i` given the corresponding owner images
`splitOwner ak nk_i` against outsiders and incoming viewers who do not hold `full`
or `nk_i`.

*Bound*: distinguishing the real tuple `(owners, nullifiers, d1Salts)` derived from
independent uniform `nk_i` from `(owners, uniform_nullifiers, uniform_d1Salts)` within
test class `T` has advantage at most `eps`.
*Citation*: Plonky3 0.6.1 Poseidon2-24 over M31 (Grassi et al., ASIACRYPT 2023);
`docs/v2-128/NKSPLIT.md` §Security argument and assumptions. -/
structure SplitNullifierSaltPR {X : Type}
    (T : Set (X → PMF Bool)) (realView idealView : PMF X) (eps : ℝ) : Prop where
  adv_le : ∀ k ∈ T, |V2.ZK.yes (realView.bind k) - V2.ZK.yes (idealView.bind k)| ≤ eps

#print axioms domain_tags_distinct
#print axioms splitOwner_eq_absorbed
#print axioms level128_nonneg
#print axioms level128_mono
end V2Model.NK
