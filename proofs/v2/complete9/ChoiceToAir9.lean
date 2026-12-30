import complete9.Invariants9
import AspisV2Pin8.Funs

/-!
# Arbitrary Honest Payment Choice to Split-Key Spend Witness and Validated Statement (`complete9/ChoiceToAir9`)

For ANY reachable state `S` (`Reachable9`), ANY unspent note owned by the honest R16 split-key
wallet (from a deposit, received transfer, or change, on native SOL or legacy SPL), ANY
checkpoint containing that note, and ANY valid transfer or withdrawal choice whose expiry slot
has not passed (`currentSlot ≤ expirySlot`), this module:

1. Verifies the V2-PIN-8 verifier constant `COPY_LINKS_24_COUNT = 139`.
2. Converts `Digest24` to canonical Rust `Array M31 10#usize` and proves
   `AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical` and
   `AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.pair_forest_output_lane_24`.
3. Extracts the canonical V2-PIN-8 split-key spend witness (`SpendWitnessNK9`), carry bit
   (`carryBit9`), and Rust-typed `PaymentPublic24`.
4. Proves:
   - `choice_spend_relation_valid9`: all split-key spend-relation, 24-level Merkle inclusion,
     D1 output salt, 20-level append-tree transition, nullifier freshness, vault solvency,
     master v5 + stored-bump, and non-expiry obligations hold simultaneously;
   - `choice_paymentPublic24_validate9`: `AspisV2Pin8...PaymentPublic24.validate = .ok (.Ok ())`;
   - `choice_output_lane_exact9`: `pair_forest_output_lane_24` returns the exact chosen lane;
   - `choice_step_next_reachable9`: executing the choice reaches a valid successor state `S'`.
-/

noncomputable section
namespace V2.Complete9

open Aeneas Aeneas.Std
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.KeysProof
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! ## 1. V2-PIN-8 Verifier Constants -/

/-- Exact V2-PIN-8 `COPY_LINKS_24_COUNT = 139#usize` in `AspisV2Pin8`. -/
theorem pin8_copy_links_count :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT = 139#usize := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT; rfl

/-! ## 2. Canonical `Digest24` to Rust `Array M31 10#usize` Bridge -/

/-- Convert a field element `x : M` (`ZMod (2^31 - 1)`) to a canonical Rust `M31` (`U32`). -/
def mToRustM31 (x : M) : AspisV2.aspis_core.field.M31 :=
  U32.ofNat (ZMod.val x) (by
    have hlt : ZMod.val x < 2147483647 := ZMod.val_lt x
    scalar_tac)

theorem mToRustM31_lt_P (x : M) :
    (mToRustM31 x).val < AspisV2Pin8.aspis_core.field.P.val := by
  unfold mToRustM31 AspisV2Pin8.aspis_core.field.P
  have hlt : ZMod.val x < 2147483647 := ZMod.val_lt x
  simpa using hlt

/-- Convert a symbolic `Digest24` (`Fin 10 → M`) into a Rust `Array M31 10#usize`. -/
def digestToRust24 (d : Digest24) : Array AspisV2.aspis_core.field.M31 10#usize :=
  Array.make 10#usize (List.ofFn fun i : Fin 10 => mToRustM31 (d i))

theorem digestToRust24_index (d : Digest24) (i : Usize) (hi : i.val < 10) :
    Array.index_usize (digestToRust24 d) i = Result.ok (mToRustM31 (d ⟨i.val, hi⟩)) := by
  unfold digestToRust24 Array.index_usize
  simp [Array.make, hi]
  have hlt : i.val < 10 := hi
  interval_cases h : i.val <;> rfl

/-- Every `digestToRust24 d` passes `AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical`. -/
theorem digest24_canonical_of_digestToRust24 (d : Digest24) :
    AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical (digestToRust24 d) = Result.ok true := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical
    AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical_loop
  have hloop : ∀ (rem : ℕ) (i : Usize), i.val + rem = 10 →
      loop (fun i1 => AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical_loop.body (digestToRust24 d) i1) i =
        Result.ok true := by
    intro rem
    induction rem with
    | zero =>
      intro i hi
      rw [loop]
      unfold AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical_loop.body
        AspisV2Pin8.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
      have hge : ¬ (i < 10#usize) := by
        intro h; have : i.val < 10 := by scalar_tac
        omega
      simp [hge]
    | succ r ih =>
      intro i hi
      have hbody :
          AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical_loop.body (digestToRust24 d) i =
            Result.ok (ControlFlow.cont (Std.Usize.wrapping_add i 1#usize)) := by
        unfold AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical_loop.body
          AspisV2Pin8.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
        have hlt : i < 10#usize := by scalar_tac
        simp only [hlt, ↓reduceIte]
        rw [digestToRust24_index d i (by omega)]
        simp only [bind_ok]
        have hnotge : ¬ (mToRustM31 (d ⟨i.val, by omega⟩) ≥ AspisV2Pin8.aspis_core.field.P) := by
          intro hge
          have h1 : AspisV2Pin8.aspis_core.field.P.val ≤ (mToRustM31 (d ⟨i.val, by omega⟩)).val := by
            scalar_tac
          have h2 := mToRustM31_lt_P (d ⟨i.val, by omega⟩)
          omega
        simp only [hnotge, ↓reduceIte, lift, bind_ok]
      rw [loop, hbody, bind_ok]
      have hnext : (Std.Usize.wrapping_add i 1#usize).val + r = 10 := by
        have hval : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
          have hadd := UScalar.wrapping_add_val_eq i 1#usize
          have hsz : i.val + 1 < UScalar.size UScalarTy.Usize :=
            Nat.lt_of_le_of_lt (by change i.val + 1 ≤ 10; omega) (UScalar.hSize (10#usize))
          change (UScalar.wrapping_add i 1#usize).val = i.val + 1
          rw [hadd, show (1#usize).val = 1 from rfl, Nat.mod_eq_of_lt hsz]
        omega
      exact ih (Std.Usize.wrapping_add i 1#usize) hnext
  exact hloop 10 0#usize (by decide)

/-- `pair_forest_output_lane_24` on `digestToRust24 d` returns the exact lane `(d 0).val % 8`. -/
theorem pair_forest_output_lane_24_of_digestToRust24 (d : Digest24) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.pair_forest_output_lane_24 (digestToRust24 d) =
      Result.ok (core.result.Result.Ok
        (U8.ofNat (ZMod.val (d 0) % 8) (by have := Nat.mod_lt (ZMod.val (d 0)) (by decide : 0 < 8); scalar_tac))) := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.pair_forest_output_lane_24
  rw [digest24_canonical_of_digestToRust24 d]
  simp only [↓reduceIte, bind_ok]
  rw [digestToRust24_index d 0#usize (by decide)]
  simp only [bind_ok, lift]
  congr 2
  apply UScalar.eq_of_val_eq
  have hfin : (⟨(0#usize).val, by decide⟩ : Fin 10) = 0 := Fin.ext rfl
  rw [hfin]
  have hcast : (UScalar.cast .U8 (mToRustM31 (d 0))).val = ZMod.val (d 0) % 256 := by
    change ((mToRustM31 (d 0)).bv.setWidth 8).toNat = ZMod.val (d 0) % 256
    rw [BitVec.toNat_setWidth]
    rfl
  have hand : ((UScalar.cast .U8 (mToRustM31 (d 0))) &&& 7#u8).val =
      (UScalar.cast .U8 (mToRustM31 (d 0))).val &&& 7 := by
    simp [UScalar.val_and]
  rw [hand, hcast]
  have hmod7 : ∀ x : ℕ, (x % 256 &&& 7) = x % 8 := by
    intro x
    have h7 : (7 : ℕ) = 2 ^ 3 - 1 := by decide
    rw [h7, Nat.and_two_pow_sub_one_eq_mod]
    have hdvd : 8 ∣ 256 := by decide
    exact Nat.mod_mod_of_dvd x hdvd
  simpa using hmod7 (ZMod.val (d 0))

/-! ## 3. Carry Bit Helper for Any Non-Full Lane (`n < 2^20`) -/

/-- Lowest bit index `c ≤ 20` where `n.testBit c = false` (or `20` when all 20 low bits are `1`,
i.e., `n = 2^20 - 1` is the final append into a 20-level lane). -/
def carryBit9Aux (n : ℕ) : ℕ → ℕ
  | 0 => 20
  | k + 1 =>
    let idx := 20 - (k + 1)
    if n.testBit idx then carryBit9Aux n k else idx

def carryBit9 (n : ℕ) : ℕ := carryBit9Aux n 20

theorem carryBit9_spec (n : ℕ) :
    carryBit9 n ≤ 20 ∧
    (carryBit9 n < 20 →
      n.testBit (carryBit9 n) = false ∧ ∀ j < carryBit9 n, n.testBit j = true) := by
  have haux : ∀ k ≤ 20, (∀ j < 20 - k, n.testBit j = true) →
      carryBit9Aux n k ≤ 20 ∧
      (carryBit9Aux n k < 20 →
        n.testBit (carryBit9Aux n k) = false ∧ ∀ j < carryBit9Aux n k, n.testBit j = true) := by
    intro k
    induction k with
    | zero =>
      intro _ _
      unfold carryBit9Aux
      exact ⟨le_rfl, fun h => absurd h (by omega)⟩
    | succ k ih =>
      intro hk hones
      unfold carryBit9Aux
      by_cases hb : n.testBit (20 - (k + 1)) = true
      · simp only [hb, ↓reduceIte]
        apply ih (by omega)
        intro j hj
        by_cases hlt : j < 20 - (k + 1)
        · exact hones j hlt
        · have heq : j = 20 - (k + 1) := by omega
          rw [heq]; exact hb
      · have hb0 : n.testBit (20 - (k + 1)) = false := Bool.eq_false_iff.mpr hb
        rw [ite_eq_right hb]
        exact ⟨by omega, fun _ => ⟨hb0, hones⟩⟩
  exact haux 20 le_rfl (fun j hj => by omega)

/-! ## 4. Arbitrary Honest Payment Choice from Any Reachable State -/

/-- Rust zero 32-byte array helper. -/
def zeroArr32 : Array U8 32#usize := Array.repeat 32#usize 0#u8

/-- Convert a 32-byte key (`B32 = Fin 32 → Fin 256`) to `Array U8 32#usize`. -/
def b32ToArr (b : B32) : Array U8 32#usize :=
  Array.make 32#usize (List.ofFn fun i : Fin 32 => U8.ofNat (b i).val (by have := (b i).isLt; scalar_tac))

/-- An honest payment chosen by the split-key R16 wallet from ANY reachable state `S` at
slot `currentSlot`:
- spends ANY unspent owned note `o ∈ S.wallet.owned` (deposit, received transfer, or change;
  SOL or legacy SPL);
- anchors to ANY checkpoint `c ∈ S.pool.checkpoints` that contains the note;
- chooses either `.privateTransfer` or `.withdrawal`, with `fee = 0` or `fee > 0`;
- has `currentSlot ≤ expirySlot.val`;
- targets the canonical output lane `(nf 0).val % 8` with remaining room (`< 2^20`). -/
structure HonestPaymentChoice9
    (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (dk : B32 → Digest24) (enc40 : Digest24 → B40)
    (cfg : PoolConfig9) (accountSeed : B32)
    (S : SystemState9 cfg) (currentSlot : ℕ) where
  /-- Chosen owned note from `S.wallet.owned`. -/
  owned : OwnedNote9
  hOwnedMem : owned ∈ S.wallet.owned
  hNoteIdx : owned.noteIdx < S.pool.notes.length
  hUnspent : (S.pool.notes[owned.noteIdx]).spent = false
  /-- Chosen checkpoint containing the input note. -/
  ckpt : Checkpoint9
  ckptSeq : U64
  hCkptMem : ckpt ∈ S.pool.checkpoints
  hInCkpt : (S.pool.notes[owned.noteIdx]).leafIdx < (ckpt.laneLeaves (S.pool.notes[owned.noteIdx]).lane).length
  /-- Payment kind: `.privateTransfer` or `.withdrawal`. -/
  kind : PaymentKind24
  /-- Output value (recipient note on transfer; withdrawn amount on withdrawal). -/
  outVal : Fin (2 ^ 30)
  /-- Change note value. -/
  chgVal : Fin (2 ^ 30)
  /-- Fee amount (`0` or `> 0`). -/
  feeVal : Fin (2 ^ 30)
  hBal : (S.pool.notes[owned.noteIdx]).value.val = outVal.val + chgVal.val + feeVal.val
  /-- Non-zero payment amount (`> 0` for both private transfers and withdrawals, matching
  `build_transfer_trace_24` and `build_withdrawal_trace_24`). -/
  hOutPos : 0 < outVal.val
  /-- Recipient owner (used on transfer) and optional wallet issue index if self-transfer. -/
  recOwner : Digest24
  walletRec : Option (Fin (2 ^ 20))
  hRecOwner : ∀ k, walletRec = some k →
    recOwner = deriveOwner9 H dk enc40 cfg.poolBytes cfg.domainBytes accountSeed (.issueAddr k)
  /-- Change owner (always derived via R16 split-key change tree if `walletChg = true`). -/
  chgOwner : Digest24
  walletChg : Bool
  hChgOwner : walletChg = true →
    chgOwner = deriveOwner9 H dk enc40 cfg.poolBytes cfg.domainBytes accountSeed
      (.changeSalt (d1NK9 false owned.nk (S.pool.notes[owned.noteIdx]).salt))
  /-- Non-expired payment slot. -/
  expirySlot : U32
  hNotExpired : currentSlot ≤ expirySlot.val
  /-- Public Solana accounts and binding metadata. -/
  poolArr : Array U8 32#usize
  domainArr : Array U8 32#usize
  hPoolNz : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 poolArr zeroArr32 = Result.ok false
  hDomainNz : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 domainArr zeroArr32 = Result.ok false
  destAccount : Array U8 32#usize
  hDestNz : kind = .withdrawal →
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 destAccount zeroArr32 = Result.ok false
  feePayoutAccount : Array U8 32#usize
  hFeeZero : feeVal.val = 0 →
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 feePayoutAccount zeroArr32 = Result.ok true
  hFeePos : 0 < feeVal.val →
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 feePayoutAccount zeroArr32 = Result.ok false
  deliveryDigest : Array U8 32#usize
  /-- Canonical output lane derived from the nullifier has room. -/
  hLaneRoom : (S.pool.lanes ⟨ZMod.val (nullifierNK9 owned.nk (S.pool.notes[owned.noteIdx]).salt 0) % 8,
      Nat.mod_lt _ (by decide)⟩).appendIndex < 2 ^ 20

namespace HonestPaymentChoice9

variable {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
  {dk : B32 → Digest24} {enc40 : Digest24 → B40}
  {cfg : PoolConfig9} {accountSeed : B32}
  {S : SystemState9 cfg} {currentSlot : ℕ}

def inNote (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : CreatedNote9 :=
  S.pool.notes[ch.owned.noteIdx]'ch.hNoteIdx

def nullifier (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : Digest24 :=
  nullifierNK9 ch.owned.nk ch.inNote.salt

def outLane (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : Fin 8 :=
  ⟨ZMod.val (ch.nullifier 0) % 8, Nat.mod_lt _ (by decide)⟩

def outLaneU8 (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : U8 :=
  U8.ofNat (ZMod.val (ch.nullifier 0) % 8) (by have := Nat.mod_lt (ZMod.val (ch.nullifier 0)) (by decide : 0 < 8); scalar_tac)

def recSalt (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : Digest24 :=
  d1NK9 true ch.owned.nk ch.inNote.salt

def chgSalt (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : Digest24 :=
  d1NK9 false ch.owned.nk ch.inNote.salt

def recCm (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : Digest24 :=
  noteCommit9 ch.recOwner ch.outVal.val cfg.assetId ch.recSalt

def chgCm (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : Digest24 :=
  noteCommit9 ch.chgOwner ch.chgVal.val cfg.assetId ch.chgSalt

def outputPairLeaf (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : Digest24 :=
  match ch.kind with
  | .privateTransfer => pairHash9 true ch.recCm ch.chgCm
  | .withdrawal => pairHash9 false ch.chgCm zeroDigest24

def beforeLane (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : LaneState9 :=
  S.pool.lanes ch.outLane

def afterLane (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : LaneState9 :=
  ⟨ch.beforeLane.leaves ++ [ch.outputPairLeaf]⟩

def carry (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : ℕ :=
  carryBit9 ch.beforeLane.appendIndex

def payoutUnits (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : ℕ :=
  match ch.kind with
  | .privateTransfer => ch.feeVal.val
  | .withdrawal => ch.outVal.val + ch.feeVal.val

/-- Canonical V2-PIN-8 split-key spend witness constructed by the honest wallet for `ch`. -/
structure SpendWitnessNK9 where
  sk : Digest24
  nk : Digest24
  ak : Digest24
  owner : Digest24
  inputVal : Fin (2 ^ 30)
  outVal : Fin (2 ^ 30)
  chgVal : Fin (2 ^ 30)
  feeVal : Fin (2 ^ 30)
  salt : Digest24
  secondOccupied : Bool
  path : Fin 24 → Bool × Digest24
  recOwner : Digest24
  recSalt : Digest24
  chgOwner : Digest24
  chgSalt : Digest24

def toSpendWitness (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : SpendWitnessNK9 where
  sk := walletSk9 H dk cfg.poolBytes cfg.domainBytes accountSeed
  nk := ch.owned.nk
  ak := walletAk9 H dk cfg.poolBytes cfg.domainBytes accountSeed
  owner := ch.inNote.owner
  inputVal := ch.inNote.value
  outVal := ch.outVal
  chgVal := ch.chgVal
  feeVal := ch.feeVal
  salt := ch.inNote.salt
  secondOccupied := ch.inNote.secondOccupied
  path := fullNotePath9 ch.ckpt ch.inNote
  recOwner := ch.recOwner
  recSalt := ch.recSalt
  chgOwner := ch.chgOwner
  chgSalt := ch.chgSalt

/-- Convert `ch` to the exact Rust-translated `AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24`. -/
def toPaymentPublic24 (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24 :=
  let assetM31 := mToRustM31 cfg.assetId
  let anchorArr := digestToRust24 ch.ckpt.globalRoot
  let nfArr := digestToRust24 ch.nullifier
  let chgArr := digestToRust24 ch.chgCm
  let feeU32 := U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac)
  match ch.kind with
  | .privateTransfer =>
    .PrivateTransfer
      { pool := ch.poolArr
        deployment_domain := ch.domainArr
        anchor_sequence := ch.ckptSeq
        anchor_root := anchorArr
        nullifier := nfArr
        asset_id := assetM31
        recipient_commitment := digestToRust24 ch.recCm
        change_commitment := chgArr
        fee_amount := feeU32
        fee_payout_token_account := ch.feePayoutAccount
        delivery_digest := ch.deliveryDigest
        expiry_slot := ch.expirySlot }
  | .withdrawal =>
    .Withdrawal
      { pool := ch.poolArr
        deployment_domain := ch.domainArr
        anchor_sequence := ch.ckptSeq
        anchor_root := anchorArr
        nullifier := nfArr
        asset_id := assetM31
        amount := U32.ofNat ch.outVal.val (by have := ch.outVal.isLt; scalar_tac)
        destination_token_account := ch.destAccount
        change_commitment := chgArr
        fee_amount := feeU32
        fee_payout_token_account := ch.feePayoutAccount
        delivery_digest := ch.deliveryDigest
        expiry_slot := ch.expirySlot }

/-- Successor state after executing `ch` via `Step9`. -/
def postState (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : SystemState9 cfg :=
  match ch.kind with
  | .privateTransfer =>
    transferPostState9 H dk enc40 cfg accountSeed S ⟨ch.owned.noteIdx, ch.hNoteIdx⟩ ch.owned.nk
      ch.outVal ch.chgVal ch.feeVal ch.recOwner ch.chgOwner ch.outLane ch.walletRec ch.walletChg
  | .withdrawal =>
    withdrawalPostState9 H dk enc40 cfg accountSeed S ⟨ch.owned.noteIdx, ch.hNoteIdx⟩ ch.owned.nk
      ch.outVal ch.chgVal ch.feeVal ch.chgOwner ch.outLane ch.walletChg

end HonestPaymentChoice9

/-! ## 5. Main Reachable-State Choice-to-Witness and Statement Validation Theorems -/

/-- Complete V2-PIN-8 split-key spend-relation validity bundle for any honest payment choice. -/
structure ChoiceValidBundle9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : Prop where
  masterV5 : S.pool.masterVersion = 5#u16 ∧ S.pool.storedBump = cfg.assetMode.expectedBump
  authKey : ch.toSpendWitness.ak = authDigest9 ch.toSpendWitness.sk
  splitOwner : ch.toSpendWitness.owner = splitOwner9 ch.toSpendWitness.ak ch.toSpendWitness.nk
  merkleInclusion : b3Fold9 ch.toSpendWitness.secondOccupied
      (noteCommit9 ch.toSpendWitness.owner ch.toSpendWitness.inputVal.val cfg.assetId ch.toSpendWitness.salt)
      24 ch.toSpendWitness.path = ch.ckpt.globalRoot
  nullifierFresh : ch.nullifier ∉ S.pool.spentNullifiers
  conservation : ch.toSpendWitness.inputVal.val = ch.outVal.val + ch.chgVal.val + ch.feeVal.val
  appendRoot : appendFoldStep9 ch.beforeLane.appendIndex ch.beforeLane.frontier ch.outputPairLeaf 20 =
      ch.afterLane.root
  carryLe : ch.carry ≤ 20
  appendCarry : ch.carry < 20 →
      appendFoldStep9 ch.beforeLane.appendIndex ch.beforeLane.frontier ch.outputPairLeaf ch.carry =
      ch.afterLane.frontier ch.carry
  vaultSolvent : cfg.rentMin + ch.payoutUnits * cfg.assetMode.unitScale ≤ S.pool.vaultBalance
  notExpired : currentSlot ≤ ch.expirySlot.val

/-- **Headline Choice-to-Witness Theorem (`choice_spend_relation_valid9`)**:
for ANY reachable state `S` (`Reachable9`), `HistoryNoCollision9`, and ANY honest payment choice
`ch` (deposit, transfer, or change note; SOL or legacy SPL; transfer or withdrawal; fee 0 or > 0;
expiry not passed), ALL V2-PIN-8 split-key spend-relation, Merkle-inclusion, append-tree,
nullifier-freshness, solvency, master-v5, and non-expiry properties hold. -/
theorem choice_spend_relation_valid9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (hNoColl : HistoryNoCollision9)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    ChoiceValidBundle9 ch := by
  have hInv := reachable9_invariants H dk enc40 cfg accountSeed hReach
  obtain ⟨_, _, hOwnEq⟩ := hInv.walletOwnedValid ch.owned ch.hOwnedMem
  have hAsset : ch.inNote.asset = cfg.assetId := (hInv.noteInLane ⟨ch.owned.noteIdx, ch.hNoteIdx⟩).1
  have hIncl := reachable9_merkle_inclusion hReach ⟨ch.owned.noteIdx, ch.hNoteIdx⟩ ch.ckpt ch.hCkptMem ch.hInCkpt
  have hFresh := reachable9_unspent_nullifier_fresh hReach hNoColl ⟨ch.owned.noteIdx, ch.hNoteIdx⟩ ch.hUnspent ch.owned.nk
  have hCarry := carryBit9_spec ch.beforeLane.appendIndex
  have hSol := reachable9_vault_covers_unspent hReach ⟨ch.owned.noteIdx, ch.hNoteIdx⟩ ch.hUnspent ch.hBal
  refine
    { masterV5 := hInv.masterV5
      authKey := rfl
      splitOwner := hOwnEq
      merkleInclusion := by
        change b3Fold9 ch.inNote.secondOccupied
          (noteCommit9 ch.inNote.owner ch.inNote.value.val cfg.assetId ch.inNote.salt)
          24 (fullNotePath9 ch.ckpt ch.inNote) = ch.ckpt.globalRoot
        rw [← hAsset]
        exact hIncl
      nullifierFresh := hFresh
      conservation := ch.hBal
      appendRoot := appendFoldStep9_root ch.beforeLane ch.outputPairLeaf ch.hLaneRoom
      carryLe := hCarry.1
      appendCarry := fun hlt =>
        appendFoldStep9_carry ch.beforeLane ch.outputPairLeaf ch.carry (hCarry.2 hlt).1 (hCarry.2 hlt).2
      vaultSolvent := by
        unfold HonestPaymentChoice9.payoutUnits
        cases ch.kind
        · exact hSol.2
        · exact hSol.1
      notExpired := ch.hNotExpired }

private theorem value_limit_val :
    AspisV2Pin8.aspis_statement.spend.VALUE_LIMIT = Result.ok (1073741824#u32) := by
  unfold AspisV2Pin8.aspis_statement.spend.VALUE_LIMIT
  change UScalar.shiftLeft_IScalar 1#u32 30#i32 = Result.ok 1073741824#u32
  unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
  simp only [show (30#i32).val ≥ 0 by decide, ↓reduceIte]
  have hlt : (30#i32).toNat < UScalarTy.U32.numBits := by decide
  simp only [hlt, ↓reduceIte]
  rfl

/-- **Rust `PaymentPublic24.validate` Theorem (`choice_paymentPublic24_validate9`)**:
the Rust-typed `PaymentPublic24` produced by ANY honest payment choice `ch` from ANY reachable
state passes `AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate`. -/
theorem choice_paymentPublic24_validate9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate ch.toPaymentPublic24 =
      Result.ok (core.result.Result.Ok ()) := by
  have hAssetLt : ¬ (mToRustM31 cfg.assetId ≥ AspisV2Pin8.aspis_core.field.P) := by
    intro hge
    have h1 : AspisV2Pin8.aspis_core.field.P.val ≤ (mToRustM31 cfg.assetId).val := by scalar_tac
    have h2 := mToRustM31_lt_P cfg.assetId
    omega
  have hFeeLt : ¬ (U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac) ≥ 1073741824#u32) := by
    intro hge
    have h1 : 1073741824 ≤ (U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac)).val := by scalar_tac
    have h2 := ch.feeVal.isLt
    simp at h1; omega
  have hFeePair : ∃ b : Bool,
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 ch.feePayoutAccount zeroArr32 = Result.ok b ∧
      ((U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac) = 0#u32) != b) = false := by
    by_cases h0 : ch.feeVal.val = 0
    · refine ⟨true, ch.hFeeZero h0, ?_⟩
      have hu : U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac) = 0#u32 := by
        apply UScalar.eq_of_val_eq; simp [h0]
      simp [hu]
    · have hpos : 0 < ch.feeVal.val := Nat.pos_of_ne_zero h0
      refine ⟨false, ch.hFeePos hpos, ?_⟩
      have hu : ¬ (U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac) = 0#u32) := by
        intro heq; apply h0; have := congrArg UScalar.val heq; simpa using this
      simp [hu]
  obtain ⟨bFee, hbFee, hbFeeCheck⟩ := hFeePair
  unfold HonestPaymentChoice9.toPaymentPublic24 AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate
  cases hk : ch.kind
  · change (do
      let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 ch.poolArr zeroArr32
      if b then Result.ok (core.result.Result.Err ())
      else
        let b1 ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 ch.domainArr zeroArr32
        if b1 then Result.ok (core.result.Result.Err ())
        else if mToRustM31 cfg.assetId ≥ AspisV2Pin8.aspis_core.field.P then Result.ok (core.result.Result.Err ())
        else
          let b2 ← AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical (digestToRust24 ch.ckpt.globalRoot)
          if b2 then
            let b3 ← AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical (digestToRust24 ch.nullifier)
            if b3 then
              let b4 ← AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical (digestToRust24 ch.recCm)
              if b4 then
                let b5 ← AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical (digestToRust24 ch.chgCm)
                if b5 then
                  let i1 ← AspisV2Pin8.aspis_statement.spend.VALUE_LIMIT
                  if U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac) ≥ i1 then Result.ok (core.result.Result.Err ())
                  else
                    let b6 ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 ch.feePayoutAccount zeroArr32
                    if ((U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac) = 0#u32) != b6) then Result.ok (core.result.Result.Err ())
                    else Result.ok (core.result.Result.Ok ())
                else Result.ok (core.result.Result.Err ())
              else Result.ok (core.result.Result.Err ())
            else Result.ok (core.result.Result.Err ())
          else Result.ok (core.result.Result.Err ())) = Result.ok (core.result.Result.Ok ())
    rw [ch.hPoolNz, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ch.hDomainNz, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, hAssetLt]
    rw [digest24_canonical_of_digestToRust24, bind_ok]; simp only [↓reduceIte]
    rw [digest24_canonical_of_digestToRust24, bind_ok]; simp only [↓reduceIte]
    rw [digest24_canonical_of_digestToRust24, bind_ok]; simp only [↓reduceIte]
    rw [digest24_canonical_of_digestToRust24, bind_ok]; simp only [↓reduceIte]
    rw [value_limit_val, bind_ok]; simp only [hFeeLt, ↓reduceIte]
    rw [hbFee, bind_ok, hbFeeCheck]; rfl
  · have hPos : 0 < ch.outVal.val := ch.hOutPos
    have hAmtNz : ¬ (U32.ofNat ch.outVal.val (by have := ch.outVal.isLt; scalar_tac) = 0#u32) := by
      intro heq; have := congrArg UScalar.val heq; simp at this; omega
    have hAmtLt : ¬ (U32.ofNat ch.outVal.val (by have := ch.outVal.isLt; scalar_tac) ≥ 1073741824#u32) := by
      intro hge
      have h1 : 1073741824 ≤ (U32.ofNat ch.outVal.val (by have := ch.outVal.isLt; scalar_tac)).val := by scalar_tac
      have h2 := ch.outVal.isLt
      simp at h1; omega
    have hDest := ch.hDestNz hk
    change (do
      let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 ch.poolArr zeroArr32
      if b then Result.ok (core.result.Result.Err ())
      else
        let b1 ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 ch.domainArr zeroArr32
        if b1 then Result.ok (core.result.Result.Err ())
        else if mToRustM31 cfg.assetId ≥ AspisV2Pin8.aspis_core.field.P then Result.ok (core.result.Result.Err ())
        else if U32.ofNat ch.outVal.val (by have := ch.outVal.isLt; scalar_tac) = 0#u32 then Result.ok (core.result.Result.Err ())
        else
          let i1 ← AspisV2Pin8.aspis_statement.spend.VALUE_LIMIT
          if U32.ofNat ch.outVal.val (by have := ch.outVal.isLt; scalar_tac) ≥ i1 then Result.ok (core.result.Result.Err ())
          else
            let b2 ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 ch.destAccount zeroArr32
            if b2 then Result.ok (core.result.Result.Err ())
            else
              let b3 ← AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical (digestToRust24 ch.ckpt.globalRoot)
              if b3 then
                let b4 ← AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical (digestToRust24 ch.nullifier)
                if b4 then
                  let b5 ← AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical (digestToRust24 ch.chgCm)
                  if b5 then
                    if U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac) ≥ i1 then Result.ok (core.result.Result.Err ())
                    else
                      let b6 ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 ch.feePayoutAccount zeroArr32
                      if ((U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac) = 0#u32) != b6) then Result.ok (core.result.Result.Err ())
                      else Result.ok (core.result.Result.Ok ())
                  else Result.ok (core.result.Result.Err ())
                else Result.ok (core.result.Result.Err ())
              else Result.ok (core.result.Result.Err ())) = Result.ok (core.result.Result.Ok ())
    rw [ch.hPoolNz, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ch.hDomainNz, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, hAssetLt, hAmtNz]
    rw [value_limit_val, bind_ok]; simp only [hAmtLt, ↓reduceIte]
    rw [hDest, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [digest24_canonical_of_digestToRust24, bind_ok]; simp only [↓reduceIte]
    rw [digest24_canonical_of_digestToRust24, bind_ok]; simp only [↓reduceIte]
    rw [digest24_canonical_of_digestToRust24, bind_ok]; simp only [↓reduceIte, hFeeLt]
    rw [hbFee, bind_ok, hbFeeCheck]; rfl

/-- **Exact Output-Lane Agreement (`choice_output_lane_exact9`)**:
`AspisV2Pin8...PaymentPublic24.nullifier` followed by `pair_forest_output_lane_24` returns the
exact chosen output lane `ch.outLaneU8`. -/
theorem choice_output_lane_exact9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    (do
      let nf ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier ch.toPaymentPublic24
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.pair_forest_output_lane_24 nf) =
      Result.ok (core.result.Result.Ok ch.outLaneU8) := by
  unfold HonestPaymentChoice9.toPaymentPublic24
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier
  cases ch.kind <;>
    simp only [bind_ok] <;>
    exact pair_forest_output_lane_24_of_digestToRust24 ch.nullifier

/-- **Reachability Closure (`choice_step_next_reachable9`)**:
executing any honest payment choice `ch` from a reachable state `S` (under `HistoryNoCollision9`)
produces a valid `Step9` transition and a new `Reachable9` state `ch.postState`. -/
theorem choice_step_next_reachable9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (hNoColl : HistoryNoCollision9)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    Step9 H dk enc40 cfg accountSeed S ch.postState ∧
    Reachable9 H dk enc40 cfg accountSeed ch.postState := by
  have hB := choice_spend_relation_valid9 hReach hNoColl ch
  have hStep : Step9 H dk enc40 cfg accountSeed S ch.postState := by
    unfold HonestPaymentChoice9.postState
    cases hk : ch.kind
    · exact Step9.transfer S ⟨ch.owned.noteIdx, ch.hNoteIdx⟩
        (walletSk9 H dk cfg.poolBytes cfg.domainBytes accountSeed) ch.owned.nk
        ch.outVal ch.chgVal ch.feeVal ch.recOwner ch.chgOwner ch.walletRec ch.walletChg
        ch.hUnspent hB.splitOwner ch.hBal hB.nullifierFresh ch.outLane rfl ch.hLaneRoom
        ch.hRecOwner ch.hChgOwner
    · exact Step9.withdrawal S ⟨ch.owned.noteIdx, ch.hNoteIdx⟩
        (walletSk9 H dk cfg.poolBytes cfg.domainBytes accountSeed) ch.owned.nk
        ch.outVal ch.chgVal ch.feeVal ch.chgOwner ch.walletChg
        ch.hOutPos ch.hUnspent hB.splitOwner ch.hBal hB.nullifierFresh ch.outLane rfl
        ch.hLaneRoom ch.hChgOwner
  exact ⟨hStep, Relation.ReflTransGen.tail hReach hStep⟩

#print axioms pin8_copy_links_count
#print axioms digest24_canonical_of_digestToRust24
#print axioms pair_forest_output_lane_24_of_digestToRust24
#print axioms choice_spend_relation_valid9
#print axioms choice_paymentPublic24_validate9
#print axioms choice_output_lane_exact9
#print axioms choice_step_next_reachable9

end V2.Complete9
