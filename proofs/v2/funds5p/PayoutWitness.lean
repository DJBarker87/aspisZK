import funds5p.Pin3Bridge
import funds5p.InitState
import funds2.NonVacuity24

/-!
# Funds Pass 8 — Initialised `s0` Payout Witness (`250 + 37`), Whole-Structure Inhabitation, and Two-Checkpoint Extension on Frozen V2-PIN-3

Repairs `REFEREE-FUNDS7.md` Defect 1 against frozen V2-PIN-3 `AspisV2Pool/Funs.lean`
(`d9243c1d`):

1. **`pin3_payout_base_units_live`** (unconditional, standard axioms only): live Lean kernel
   evaluation of frozen `AspisV2Pool.vault.value_to_base_units_v1` (`d9243c1d`) for SOL
   (`1000 → 1,000,000,000`, `250 → 250,000,000`, `37 → 37,000,000`) and 6-decimal SPL
   (`250 → 250,000`, `37 → 37,000`).

2. **`pin3_prepFreeImageRun_nonvacuous_Q_ge_1`** (unconditional): empty-trace non-vacuity of
   `PrepFreeImageRun` and `pin3_conditional_funds_Q96` at every `Q ≥ 1`.

3. **`payout250_spend_relation_proved` & `payout250_valid_forest_trace`** (unconditional,
   zero opaque SDK axioms): concrete `250 + 37` SOL withdrawal (`deposit 1000 → checkpoint 0 →
   withdraw 250 + fee 37 + change 713`) over real `poseidon24Ops` (`V2.Funds3.Poseidon24Match`),
   with concrete PIN-3 deposit salt `saltDigest 0 0`, concrete Faerie Gold derived change salt,
   proved `SpendRelation24 poseidon24Ops payout250_pub payout250_witness`, proved
   `ValidForestTrace24`, and proved `¬ MissingSpendWitness24`.

4. **Repaired `NarrowSdkPayoutExecution24` & `pin3_populated_prepFreeImageRun_250_37`**
   (genuinely initialised `payout250_s0` from `V2.Funds5P.InitState`):
   - Replaces pass-7's empty-data `payout250_s0` with `V2.Funds5P.InitState.payout250_s0`,
     carrying the exact `AS2I` `384`-byte master image (`payout250_master0_bytes`), all eight
     `928`-byte empty lane images (`payout250_lane0_bytes 0..7`, proved emitted by frozen
     `d9243c1d` `genesis_lane_images_24`), the `890,880`-lamport native vault, and a `100` SOL
     funded depositor account;
   - Every intermediate call artefact of `tx0` (`AS2D`), `tx1` (`AS2C`), and `tx2` (`ASQ2`)
     remains pinned per call (`CkCallWriteLinks24` and `CkCallHistory24`), carrying zero target
     conclusions (`FundsConservedAndSolvent24`, `713,890,880`-lamport floor, `SpendRelation24`,
     `ImageTrace`, `PrepFreeRootWitness24`, or replay rejection are all derived).

5. **Live `d9243c1d` `load_deposit_inputs_24` & `is_native_sol_identity_v1` evaluation on `s0`**
   (`payout250_is_native_sol_live`, `payout250_load_deposit_inputs_24_live`):
   proves forwards on frozen `d9243c1d` that `load_deposit_inputs_24` succeeds live on
   `payout250_s0` and `payout250_ixD` under `sdk : AdoptedV1SdkRows24`, decoding
   `payout250_init_master` (384 bytes) and `payout250_init_lane 0` (928 bytes) directly from
   `payout250_s0`.

6. **Concrete 200-byte checkpoints `ck0`/`ck1`, full whole-structure inhabitation, and
   non-vacuous populated payout with two-checkpoint extension**
   (`payout250_two_checkpoint_state_chain_unconditional`,
   `narrow_sdk_payout_inhabited_with_two_checkpoints`,
   `pin3_populated_payout_nonvacuous_with_two_checkpoints`):
   - Constructs all 13 physical states `s0 → sPagePrep → sDepSettled → s1 → sCkCreated → sCkMid
     → s2 → sMarkerPrep → sTermSettled → s3 → sCk1Created → sCk1Mid → s4` on 17 pairwise-distinct
     keys and proves every `AtomPoolOwnerWriteRow24`, `WriteAt`, `PageSteps`, `DebitSteps`,
     `MarkerShape`, `DepositWrites`, `TracksLanes`, `TerminalWrites`, `CkCallWriteLinks24`,
     `CkCallHistory24`, and live `d9243c1d` master/lane/checkpoint decode;
   - Inhabits the ENTIRE `NarrowSdkPayoutExecution24` structure on initialised `payout250_s0`
     together with a simultaneous two-checkpoint extension (`ck0` and `ck1` both decoding live
     in `s4` with `bytesAt s4 ck0Key ≠ bytesAt s4 ck1Key`), and feeds that inhabitant into
     `pin3_populated_prepFreeImageRun_250_37`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace V2.Funds5P.PayoutWitness

open scoped Classical V2.Sound.Concrete
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Funds.DoubleSpend V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds2.VaultCustody24
open V2.Funds2.CheckpointProvenance24 V2.Funds2.SoundnessReduction24 V2.Funds2.TheoremA5V2Pin2
open V2.Funds2.NonVacuity24
open V2.Funds3.Poseidon24Match V2.Funds3.CpiBridgeO5 V2.Funds3.WholeDispatch24
open V2.Funds4.Cost3Soundness24
open V2.Funds5
open V2.Funds5P V2.Funds5P.Pin3Bridge V2.Funds5P.InitState

/-! ## 1. Live Frozen PIN-3 Base-Unit Arithmetic (`250 + 37`, SOL & SPL) -/

private theorem value_to_base_units_v1_of_unit (x : U32) (dec : U8) (unit y : U64)
    (hUnit : vault.value_unit_from_decimals dec = .ok (.Ok unit))
    (hxy : x.val * unit.val = y.val) :
    vault.value_to_base_units_v1 x dec = .ok (.Ok y) := by
  have hMax : U64.max = 2 ^ 64 - 1 := by scalar_tac
  unfold vault.value_to_base_units_v1
  rw [hUnit, bind_ok, try_branch_ok, bind_ok]
  dsimp only
  rw [result_lift_eq_ok, bind_ok, result_lift_eq_ok, bind_ok]
  have hMul : U64.checked_mul (core.convert.num.FromU64U32.from x) unit = some y := by
    have hSpec := U64.checked_mul_bv_spec (core.convert.num.FromU64U32.from x) unit
    have hVal : (core.convert.num.FromU64U32.from x).val = x.val := by scalar_tac
    have hYLe : y.val ≤ U64.max := by scalar_tac
    cases h : U64.checked_mul (core.convert.num.FromU64U32.from x) unit with
    | none => rw [h, hVal] at hSpec; exfalso; omega
    | some c =>
      rw [h, hVal] at hSpec
      congr 1; exact UScalar.eq_of_val_eq (by omega)
  rw [hMul]

private theorem spl6_unit_eq_thousand :
    vault.value_unit_from_decimals 6#u8 = .ok (.Ok 1000#u64) := by
  unfold vault.value_unit_from_decimals
  rfl

/-- Live kernel evaluation of frozen PIN-3 `AspisV2Pool.vault.value_to_base_units_v1` (`d9243c1d`)
for the measured `1000` deposit, `250` withdrawal, and `37` fee in native SOL (9 decimals,
scale `1,000,000` lamports/unit) and 6-decimal SPL (scale `1,000` base units/unit). -/
theorem pin3_payout_base_units_live :
    vault.value_to_base_units_v1 1000#u32 vault.NATIVE_SOL_DECIMALS = .ok (.Ok 1000000000#u64) ∧
    vault.value_to_base_units_v1 250#u32 vault.NATIVE_SOL_DECIMALS = .ok (.Ok 250000000#u64) ∧
    vault.value_to_base_units_v1 37#u32 vault.NATIVE_SOL_DECIMALS = .ok (.Ok 37000000#u64) ∧
    vault.value_to_base_units_v1 250#u32 6#u8 = .ok (.Ok 250000#u64) ∧
    vault.value_to_base_units_v1 37#u32 6#u8 = .ok (.Ok 37000#u64) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact value_to_base_units_v1_of_unit 1000#u32 vault.NATIVE_SOL_DECIMALS 1000000#u64 1000000000#u64
      native_sol_unit_eq_million (by norm_num)
  · exact value_to_base_units_v1_of_unit 250#u32 vault.NATIVE_SOL_DECIMALS 1000000#u64 250000000#u64
      native_sol_unit_eq_million (by norm_num)
  · exact value_to_base_units_v1_of_unit 37#u32 vault.NATIVE_SOL_DECIMALS 1000000#u64 37000000#u64
      native_sol_unit_eq_million (by norm_num)
  · exact value_to_base_units_v1_of_unit 250#u32 6#u8 1000#u64 250000#u64
      spl6_unit_eq_thousand (by norm_num)
  · exact value_to_base_units_v1_of_unit 37#u32 6#u8 1000#u64 37000#u64
      spl6_unit_eq_thousand (by norm_num)

/-! ## 2. Unconditional Non-Vacuity of `PrepFreeImageRun` & `Pin3Bridge` at `Q ≥ 1` -/

/-- **Unconditional non-vacuity of `PrepFreeImageRun` and `V2.Funds5P.Pin3Bridge.pin3_conditional_funds_Q96`**
at EVERY `Q ≥ 1`: zero `hPagePrepVaultSame`, zero `hMarkerPrepVaultSame`, zero `d43f8547` verifier premises. -/
theorem pin3_prepFreeImageRun_nonvacuous_Q_ge_1
    {program_id system masterKey vaultKey : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent 890880)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (u : Exchange.User) (Q : ℕ) :
    let nv : NativeVaultSpec24 := ⟨vaultKey, 890880, by decide⟩
    ∃ (trs : Exchange.Words Q →
        PrepFreeImageRun program_id system masterKey [nv] nv
          cellBytes refBytes cellLamports rent),
      (∀ y, (prepFreeTraceEvents24 (trs y).txs).length = 0) ∧
      (∀ (y : Exchange.Words Q) (i : Nat) (hi : i < (prepFreeTraceEvents24 (trs y).txs).length)
          (laneId : Fin 8) (pub : PublicPayment24),
        (prepFreeTraceEvents24 (trs y).txs)[i]'hi = LedgerEvent24.terminal laneId pub →
        ∃ offer : V2.Campaign.Offer,
          Nonempty (RecordedPin3Asq2CpiRecord24 Q (Exchange.byteRun u Q [] y) offer pub)) ∧
      (∀ y, FundsConservedAndSolvent24
        (prepFreeTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos (trs y))
        (canonicalSpendExtractor24 poseidon24Ops (prepFreeTraceEvents24 (trs y).txs))) := by
  dsimp only
  set nv : NativeVaultSpec24 := ⟨vaultKey, 890880, by decide⟩
  let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.new U8
  let s0 : PhysicalAccountState24 := fun key =>
    if key = vaultKey then
      { copied_owner := program_id, copied_lamports := 890880#u64, copied_data := emptyVec }
    else { copied_owner := system, copied_lamports := 0#u64, copied_data := emptyVec }
  let tr0 : PrepFreeImageRun program_id system masterKey [nv] nv
      cellBytes refBytes cellLamports rent := {
    hNvMem := List.mem_cons_self
    hDistinctVaultKeys := fun nv' hMem hNe => by
      simp only [List.mem_singleton] at hMem; exact absurd hMem hNe
    sInit := s0
    sAfter := s0
    nfToBytes := nfToBytesCanonical24
    hNfToBytesInj := nfToBytesCanonical24_injective
    txs := []
    hThread := rfl
    hVaultInitSafe := fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨by simp [s0, nv], by simp [s0, nv, emptyVec], by simp [s0, nv]⟩
    images := trivial }
  refine ⟨fun _ => tr0, fun _ => rfl, fun _ i hi _ _ _ => absurd hi (Nat.not_lt_zero _), fun _ => ?_⟩
  have hDet := (theoremA5_V2_pin2_deterministic sdk.hPoolNeSys
    (prepFreeTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos tr0)
    (canonicalSpendExtractor24 poseidon24Ops (prepFreeTraceEvents24 tr0.txs))).2.2.2.2.2.2
  have hEv0 : (prepFreeTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos tr0).events = [] := rfl
  refine hDet ?_ ?_
  · rw [hEv0]; rintro ⟨i, hi, _⟩; exact Nat.not_lt_zero i hi
  · rw [hEv0]
    simp [SeqPoseidon2Break24, SeqNodeCompressCollision24, SeqNoteCommitmentCollision24,
      SeqOwnerKeyCollision24, SeqNodeZeroPreimage24, HasLocalCollision, seqSpendSks24,
      seqNotePreimages24, seqCompressInputs24, eventLeafPairs24]

/-! ## 3. Unconditional Symbolic `250 + 37` SOL Withdrawal over Real `poseidon24Ops` -/

/-- Concrete secret key for the `250 + 37` SOL withdrawal witness over real `poseidon24Ops`. -/
def payout250_sk : Digest24 := fun i => (i.val + 1 : M24)
def payout250_owner : Digest24 := poseidon24Ops.ownerKey payout250_sk
def payout250_asset : M24 := 1
/-- Exact frozen V2-PIN-3 deposit salt for lane `0`, leaf index `0` (`derive_deposit_salt_24(0, 0)`). -/
def payout250_salt : Digest24 := V2.Funds5.saltDigest 0 0
/-- Exact V2-PIN-3 Faerie Gold derived change salt (`v2FaerieSaltSpec.changeSalt sk salt`). -/
def payout250_change_salt : Digest24 := V2Model.v2FaerieSaltSpec.changeSalt payout250_sk payout250_salt
def payout250_deposit_amt : Fin (2 ^ 30) := ⟨1000, by decide⟩
def payout250_withdraw_amt : Fin (2 ^ 30) := ⟨250, by decide⟩
def payout250_fee_amt : Fin (2 ^ 30) := ⟨37, by decide⟩
def payout250_change_amt : Fin (2 ^ 30) := ⟨713, by decide⟩

def payout250_in_cm : Digest24 :=
  poseidon24Ops.noteCommitment payout250_owner (payout250_deposit_amt.val : M24)
    payout250_asset payout250_salt

def payout250_pair_leaf : Digest24 :=
  poseidon24Ops.nodeCompress payout250_in_cm zeroDigest24

def payout250_step0 : PinnedForestStep24 poseidon24Ops :=
  .deposit 0 payout250_owner payout250_deposit_amt payout250_asset payout250_salt

def payout250_st1 : ForestSnapshot24 :=
  (stepForest24 poseidon24Ops (genesisForestSnapshot24 poseidon24Ops) payout250_step0).1

/-- Concrete `250 + 37` SOL withdrawal `PublicPayment24` over real `poseidon24Ops`:
anchored at checkpoint `0` (immediately after depositing `1000` into lane `0`, leaf `0`),
spending the deposited note with `withdrawnAmount = 250`, `feeAmount = 37`, and
change `713` under the PIN-3 Faerie Gold derived change salt. -/
def payout250_pub : PublicPayment24 where
  kind := .withdrawal
  assetId := payout250_asset
  anchorRoot := forestSuperRoot poseidon24Ops.nodeCompress payout250_st1.laneRoots
  nullifier := poseidon24Ops.nullifierHash payout250_sk payout250_salt
  recipientCommitment := none
  changeCommitment :=
    poseidon24Ops.noteCommitment payout250_owner (payout250_change_amt.val : M24)
      payout250_asset payout250_change_salt
  withdrawnAmount := payout250_withdraw_amt
  feeAmount := payout250_fee_amt
  kindShape := ⟨rfl, by decide⟩

/-- 24-level Merkle path from slot 0 of pair leaf 0 in lane 0 to the global forest root
after one deposit into lane 0. -/
def payout250_path : Fin 24 → Bool × Digest24 := fun i =>
  if i.val = 0 then (false, zeroDigest24)
  else if i.val < 21 then
    (false, emptyNode poseidon24Ops.nodeCompress zeroDigest24 (i.val - 1))
  else if i.val = 21 then
    (false, emptyNode poseidon24Ops.nodeCompress zeroDigest24 20)
  else if i.val = 22 then
    (false, emptyNode poseidon24Ops.nodeCompress zeroDigest24 21)
  else
    (false, emptyNode poseidon24Ops.nodeCompress zeroDigest24 22)

/-- Concrete `SpendWitness24` for `payout250_pub` over real `poseidon24Ops`. -/
def payout250_witness : SpendWitness24 where
  sk := payout250_sk
  salt := payout250_salt
  inputValue := payout250_deposit_amt
  outputValue := payout250_withdraw_amt
  changeValue := payout250_change_amt
  recipientOwner := zeroDigest24
  recipientSalt := zeroDigest24
  changeOwner := payout250_owner
  changeSalt := payout250_change_salt
  pair := {
    firstCommitment := payout250_in_cm
    secondCommitment := zeroDigest24
    secondOccupied := false
    occupancyValid := ⟨fun _ => rfl, fun h => absurd h (by decide)⟩ }
  path := payout250_path

private theorem subtreeAt_singleton_left {D : Type} (c : D → D → D) (z leaf : D) :
    ∀ d : Nat,
      subtreeAt c z d 0 [leaf] =
        merklePathFold c leaf d (fun i => (false, emptyNode c z i.val)) := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    have hRight : subtreeAt c z d (2 ^ d) [leaf] = emptyNode c z d := by
      cases d with
      | zero => rfl
      | succ d' =>
        unfold subtreeAt
        have hGe : ([leaf] : List D).length ≤ 2 ^ (d' + 1) := by
          have : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_pow _ _ (by decide)
          simp [this]
        rw [ite_eq_left hGe]
    unfold subtreeAt
    simp only [List.length_singleton, Nat.zero_add, Nat.not_le_of_gt (Nat.zero_lt_one), ↓reduceIte]
    rw [ih, hRight]
    rfl

private theorem merklePathFold_shift_one {D : Type} (c : D → D → D) (a : D) (path : Fin 24 → Bool × D) :
    ∀ k (hk : k ≤ 23),
      merklePathFold c a (k + 1) (fun i => path ⟨i.val, by omega⟩) =
        merklePathFold c (merkleStep c a (path 0).1 (path 0).2) k
          (fun i => path ⟨i.val + 1, by omega⟩) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    unfold merklePathFold
    simp only [Fin.val_castSucc]
    rw [ih (by omega)]

private theorem merklePathFold_congr {D : Type} (c : D → D → D) (a : D) {d : Nat}
    (p1 p2 : Fin d → Bool × D) (h : ∀ i, p1 i = p2 i) :
    merklePathFold c a d p1 = merklePathFold c a d p2 := by
  have hp : p1 = p2 := funext h
  rw [hp]

private theorem emptyNode_succ {D : Type} (c : D → D → D) (z : D) (d : Nat) :
    emptyNode c z (d + 1) = c (emptyNode c z d) (emptyNode c z d) := rfl

private theorem merklePathFold_succ {D : Type} (c : D → D → D) (a : D) (d : Nat)
    (p : Fin (d + 1) → Bool × D) :
    merklePathFold c a (d + 1) p =
      merkleStep c (merklePathFold c a d (fun i => p i.castSucc))
        (p ⟨d, Nat.lt_succ_self d⟩).1 (p ⟨d, Nat.lt_succ_self d⟩).2 := rfl

private theorem empty_subtree_20 {D : Type} (c : D → D → D) (z : D) :
    subtreeAt c z 20 0 [] = emptyNode c z 20 := rfl

/-- **Unconditional symbolic spend-relation proof over real `poseidon24Ops`** (zero opaque SDK
axioms, zero Poseidon or `emptyNode` kernel unfolding): `payout250_witness` satisfies
`SpendRelation24 poseidon24Ops payout250_pub payout250_witness`. -/
theorem payout250_spend_relation_proved :
    SpendRelation24 poseidon24Ops payout250_pub payout250_witness := by
  refine ⟨rfl, by decide, rfl, rfl, rfl, rfl, fun h => absurd h (by decide), ?_⟩
  have hSplit :
      merklePathFold poseidon24Ops.nodeCompress (inputCommitment24 poseidon24Ops payout250_pub payout250_witness)
        24 payout250_witness.path =
      merklePathFold poseidon24Ops.nodeCompress payout250_pair_leaf 23
        (fun i => payout250_path ⟨i.val + 1, by omega⟩) :=
    merklePathFold_shift_one poseidon24Ops.nodeCompress payout250_in_cm payout250_path 23 (le_rfl)
  rw [hSplit]
  rw [merklePathFold_succ, merklePathFold_succ, merklePathFold_succ]
  have hp23 : payout250_path ⟨23, by decide⟩ =
      (false, emptyNode poseidon24Ops.nodeCompress zeroDigest24 22) := by
    simp [payout250_path]
  have hp22 : payout250_path ⟨22, by decide⟩ =
      (false, emptyNode poseidon24Ops.nodeCompress zeroDigest24 21) := by
    simp [payout250_path]
  have hp21 : payout250_path ⟨21, by decide⟩ =
      (false, emptyNode poseidon24Ops.nodeCompress zeroDigest24 20) := by
    simp [payout250_path]
  simp only [Fin.val_castSucc]
  rw [hp23, hp22, hp21]
  simp only [merkleStep, Bool.false_eq_true, ↓reduceIte]
  have hLane0 :
      merklePathFold poseidon24Ops.nodeCompress payout250_pair_leaf 20
        (fun i => (false, emptyNode poseidon24Ops.nodeCompress zeroDigest24 i.val)) =
      subtreeAt poseidon24Ops.nodeCompress zeroDigest24 20 0 [payout250_pair_leaf] :=
    (subtreeAt_singleton_left poseidon24Ops.nodeCompress zeroDigest24 payout250_pair_leaf 20).symm
  have hCong :
      merklePathFold poseidon24Ops.nodeCompress payout250_pair_leaf 20
        (fun i => payout250_path ⟨i.val + 1, by omega⟩) =
      merklePathFold poseidon24Ops.nodeCompress payout250_pair_leaf 20
        (fun i => (false, emptyNode poseidon24Ops.nodeCompress zeroDigest24 i.val)) := by
    refine merklePathFold_congr _ _ _ _ fun i => ?_
    have hi := i.isLt
    unfold payout250_path
    simp only [show i.val + 1 ≠ 0 by omega, show i.val + 1 < 21 by omega, ↓reduceIte, Nat.add_sub_cancel]
  rw [hCong, hLane0]
  have hL0 : payout250_st1.laneRoots 0 =
      subtreeAt poseidon24Ops.nodeCompress zeroDigest24 20 0 [payout250_pair_leaf] := by
    simp [payout250_st1, payout250_step0, stepForest24, genesisForestSnapshot24,
      payout250_pair_leaf, payout250_in_cm]
  have hLOther : ∀ l : Fin 8, l ≠ 0 →
      payout250_st1.laneRoots l = emptyNode poseidon24Ops.nodeCompress zeroDigest24 20 := by
    intro l hl
    simp [payout250_st1, payout250_step0, stepForest24, genesisForestSnapshot24, hl, empty_subtree_20]
  unfold payout250_pub forestSuperRoot
  dsimp only
  rw [hL0, hLOther 1 (by decide), hLOther 2 (by decide), hLOther 3 (by decide),
    hLOther 4 (by decide), hLOther 5 (by decide), hLOther 6 (by decide), hLOther 7 (by decide)]
  rw [emptyNode_succ _ _ 21, emptyNode_succ _ _ 20]

/-- Unconditional pure-forest accounting and zero-missing-witness proof for the concrete
`1000 → checkpoint 0 → 250 + 37` withdrawal sequence over real `poseidon24Ops`. -/
theorem payout250_valid_forest_trace :
    let steps : List (PinnedForestStep24 poseidon24Ops) :=
      [ payout250_step0,
        .checkpoint 0#u64,
        .terminal 0 payout250_pub 0#u64 rfl ]
    let evs := forestTraceEvents24 poseidon24Ops (genesisForestSnapshot24 poseidon24Ops) steps
    ValidForestTrace24 poseidon24Ops (genesisForestSnapshot24 poseidon24Ops) steps ∧
    totalDeposited24 evs = 1000 ∧
    totalWithdrawn24 evs = 250 ∧
    totalFees24 evs = 37 ∧
    ¬ MissingSpendWitness24 poseidon24Ops evs (fun _ => some payout250_witness) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ValidForestTrace24, payout250_step0, payout250_st1, payout250_pub,
      stepForest24, genesisForestSnapshot24]
  · simp [forestTraceEvents24, stepForest24, payout250_step0, totalDeposited24, payout250_deposit_amt]
  · simp [forestTraceEvents24, stepForest24, payout250_step0, totalWithdrawn24,
      pubWithdrawnAmount24, payout250_pub, payout250_withdraw_amt]
  · simp [forestTraceEvents24, stepForest24, payout250_step0, totalFees24,
      pubFeeAmount24, payout250_pub, payout250_fee_amt]
  · rintro ⟨i, hi, laneId, pub, hev, hBad⟩
    have hEvs :
        forestTraceEvents24 poseidon24Ops (genesisForestSnapshot24 poseidon24Ops)
          [payout250_step0, .checkpoint 0#u64, .terminal 0 payout250_pub 0#u64 rfl] =
        [ .deposit 0 payout250_owner payout250_deposit_amt payout250_asset payout250_salt,
          .checkpoint payout250_st1.laneLeaves,
          .terminal 0 payout250_pub ] := by
      simp [forestTraceEvents24, stepForest24, payout250_step0, payout250_st1]
    simp only [hEvs, List.length_cons, List.length_nil] at hi
    match i with
    | 0 => simp [hEvs] at hev
    | 1 => simp [hEvs] at hev
    | 2 =>
      simp only [hEvs, List.getElem_cons_succ, List.getElem_cons_zero] at hev
      cases hev
      exact hBad ⟨payout250_witness, rfl, payout250_spend_relation_proved⟩
    | n + 3 => omega

/-! ## 4. Repaired `NarrowSdkPayoutExecution24` on Genuinely Initialised `payout250_s0` -/

/-- Per-call checkpoint write links for one executed `AS2C` call writing concrete `bytesC`
to checkpoint account `cC` and `imgC` to master account `mC` across `(sCkCreated → sCkMid → sPost)`.
Pinned strictly to the concrete call's inputs and resulting states (no universal quantifier over
arbitrary `write_checkpoint_accounts_24` calls). -/
def CkCallWriteLinks24 (sCkCreated sCkMid sPost : PhysicalAccountState24)
    (cC mC : solana_account_info.AccountInfo)
    (bytesC : Array U8 200#usize) (imgC : Array U8 384#usize) : Prop :=
  WriteAt sCkCreated sCkMid cC 0#usize 200#usize (Array.to_slice bytesC) ∧
  WriteAt sCkMid sPost mC 0#usize 384#usize (Array.to_slice imgC)

/-- Per-call checkpoint history link tying the checkpoint account `aQ[1]` read by `tx2`
in state `sPost` strictly to the concrete 200-byte checkpoint `bytesC` written by `tx1`
(no universal quantifier over arbitrary succeeding `write_checkpoint_accounts_24` calls). -/
def CkCallHistory24 (sPost : PhysicalAccountState24)
    (aQ : Slice solana_account_info.AccountInfo) (bytesC : Array U8 200#usize) : Prop :=
  ∀ c, Slice.index_usize aQ 1#usize = .ok c → bytesAt sPost c.key = Array.to_slice bytesC

/-- **Per-Call Pinned Opaque-SDK Execution Inputs (`NarrowSdkPayoutExecution24`) on Genuinely
Initialised `payout250_s0`**:
isolates ONLY the opaque `AspisV2Pool/FunsExternal.lean` SDK call outcomes and adjacent
physical-state transitions for the 3 committed Pool instructions (`AS2D`, `AS2C`, `ASQ2`)
starting from `V2.Funds5P.InitState.payout250_s0` (384-byte `AS2I` master, eight 928-byte
`AS2I` empty lanes, `890,880`-lamport vault, `100` SOL funded depositor) and producing the
concrete `payout250_pub` withdrawal.

Pass 8 repair (`REFEREE-FUNDS7.md` Defect 1):
- `hMatchD` and `hPagePrepCpi` now pin the `AS2D` entry state to the genuinely initialised
  `V2.Funds5P.InitState.payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys`
  rather than the pass-7 empty-data state;
- `hKeysDist` records pairwise distinctness of the 11 genesis keys (`vaultKey`, `masterKey`,
  `depositorKey`, `laneKeys 0..7`);
- Every per-call field of `tx0` (`AS2D`), `tx1` (`AS2C`), and `tx2` (`ASQ2`) remains strictly
  per-call pinned and carries zero target conclusions (`FundsConservedAndSolvent24`,
  `713,890,880`-lamport floor, `SpendRelation24`, `ImageTrace`, `PrepFreeRootWitness24`, and
  replay rejection are all derived in `pin3_populated_prepFreeImageRun_250_37`). -/
structure NarrowSdkPayoutExecution24
    (program_id system masterKey vaultKey depositorKey : solana_pubkey.Pubkey)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes24) (refBytes : PoolRefBytes24) (cellLamports : PoolCellLamports24)
    (rent : solana_rent.Rent) where
  hKeysDist : Payout250GenesisKeysDistinct masterKey vaultKey depositorKey laneKeys
  hRentSysvar : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent)
  s1 : PhysicalAccountState24
  s2 : PhysicalAccountState24
  s3 : PhysicalAccountState24
  -- 1. AS2D (deposit 1000 into lane 0, leaf 0) — per-call artefacts of executed tx0
  aD : Slice solana_account_info.AccountInfo
  ixD : Slice U8
  hProcD : processor.process_instruction program_id aD ixD = .ok (.Ok ())
  hMagicD : classifyPoolMagic ixD = .as2d
  hMatchD : AccountsMatchState24 cellBytes cellLamports
    (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys) aD
  hMasterD : ∀ m, Slice.index_usize aD 0#usize = .ok m → m.key = masterKey
  inputsD : pair_forest_w24.DepositInputs24
  dD : pair_forest_w24.PairForestDepositW24Request
  laneAccD : solana_account_info.AccountInfo
  curPageD : solana_account_info.AccountInfo
  modeD : pair_forest_w24.DepositPageMode24
  startD : Usize
  expectedD : Usize
  sliceD : Slice solana_account_info.AccountInfo
  plan0D : pair_forest_w24.DepositTransferPlan24
  pageD : Usize
  lenD : Option Usize
  updD : Option U64
  planD : vault.NativeDepositTransferPlanV1
  hLoadD : pair_forest_w24.load_deposit_inputs_24 program_id aD ixD = .ok (.Ok inputsD)
  hDecD : pair_forest_w24.decode_pair_forest_deposit_w24_instruction ixD = .ok (.Ok dD)
  hLaneAccD : Slice.index_usize aD 1#usize = .ok laneAccD
  hCurPageD : Slice.index_usize aD 2#usize = .ok curPageD
  hNativeD : vault.is_native_sol_identity_v1 inputsD.master.identity = .ok true
  hSelD : pair_forest_w24.select_deposit_page_mode_24 program_id aD laneAccD curPageD
    inputsD.lane inputsD.next_seq true = .ok (.Ok (modeD, startD, expectedD))
  hRangeD : nativeRange aD startD = .ok sliceD
  hPlan0D : pair_forest_w24.plan_deposit_transfer_24 program_id aD inputsD startD expectedD true rent =
    .ok (.Ok plan0D)
  hPrepPageD : pair_forest_w24.prepare_deposit_writable_page_24 rt program_id aD laneAccD curPageD
    modeD true startD rent () = .ok (.Ok (pageD, lenD, updD), ())
  hAdjD : pair_forest_w24.adjust_deposit_transfer_plan_24 plan0D updD = .ok (.Ok (.Native planD))
  hDepositParams :
    dD.lane_id.val = 0 ∧
    digest24OfArray dD.owner_key = payout250_owner ∧
    inputsD.amount.val = 1000 ∧
    (inputsD.master.identity.asset_id.val : M24) = payout250_asset ∧
    inputsD.lane.tree.next_leaf_index.val = 0
  sPagePrep : PhysicalAccountState24
  sDepSettled : PhysicalAccountState24
  hPagePrepCpi : AtomPoolOwnerWriteRow24 program_id
    (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys) sPagePrep
  hDepSysCpi : AtomPoolOwnerWriteRow24 program_id sPagePrep sDepSettled
  hDepLinks :
    (∀ v, Slice.index_usize sliceD 1#usize = .ok v → v.key = vaultKey) ∧
    NativeCopy sliceD planD sDepSettled ∧
    DepositWrites aD modeD pageD inputsD sDepSettled s1
  -- 2. AS2C (checkpoint 0) — per-call artefacts of executed tx1
  aC : Slice solana_account_info.AccountInfo
  ixC : Slice U8
  hProcC : processor.process_instruction program_id aC ixC = .ok (.Ok ())
  hMagicC : classifyPoolMagic ixC = .as2c
  hMatchC : AccountsMatchState24 cellBytes cellLamports s1 aC
  hMasterC : ∀ m, Slice.index_usize aC 0#usize = .ok m → m.key = masterKey
  mC : solana_account_info.AccountInfo
  cC : solana_account_info.AccountInfo
  masterC : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1
  lanesC : Slice solana_account_info.AccountInfo
  ckC : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24
  bytesC : Array U8 200#usize
  imgC : Array U8 384#usize
  hmC : Slice.index_usize aC 0#usize = .ok mC
  hcC : Slice.index_usize aC 9#usize = .ok cC
  hDecMC : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 (bytesAt s1 mC.key) =
    .ok (.Ok masterC)
  hRangeC : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo) aC
    { start := 1#usize, «end» := 9#usize } = .ok lanesC
  hReadC : pair_forest_w24.read_checkpoint_lanes_w24 program_id mC.key masterC lanesC =
    .ok (.Ok (ckC.global_root, ckC.lane_sequences))
  hKeyBytesC : AspisV2Pool.solana_pubkey.Pubkey.to_bytes mC.key = .ok ckC.master
  hDomC : ckC.deployment_domain = masterC.identity.deployment_domain
  hSeqC : ckC.sequence = masterC.next_checkpoint_sequence
  hPdaC : ∃ addrC, pair_forest.pool_v1_pair_forest_checkpoint_address program_id mC.key
    masterC.next_checkpoint_sequence = .ok (addrC, ckC.bump)
  hEncC : pair_forest_w24.encode_checkpoint_24 ckC = .ok bytesC
  hMasterImgC : ∃ nextSeqC, U64.checked_add masterC.next_checkpoint_sequence 1#u64 = some nextSeqC ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
      { masterC with
        has_checkpoint := true,
        next_checkpoint_sequence := nextSeqC,
        last_checkpoint_lane_sequences := ckC.lane_sequences } = .ok (.Ok imgC)
  sCkCreated : PhysicalAccountState24
  sCkMid : PhysicalAccountState24
  hCkCpi : AtomPoolOwnerWriteRow24 program_id s1 sCkCreated
  hCkLinks :
    masterC.next_checkpoint_sequence = 0#u64 ∧
    TracksLanes lanesC s1 payout250_st1 ∧
    aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode (Array.to_slice bytesC) = .ok (.Ok ckC) ∧
    CkCallWriteLinks24 sCkCreated sCkMid s2 cC mC bytesC imgC
  -- 3. ASQ2 (withdrawal 250 + fee 37 matching `payout250_pub`) — per-call artefacts of executed tx2
  aQ : Slice solana_account_info.AccountInfo
  ixQ : Slice U8
  hProcQ : processor.process_instruction program_id aQ ixQ = .ok (.Ok ())
  hMagicQ : classifyPoolMagic ixQ = .asq2
  hMatchQ : AccountsMatchState24 cellBytes cellLamports s2 aQ
  hMasterQ : ∀ m, Slice.index_usize aQ 0#usize = .ok m → m.key = masterKey
  sMarkerPrep : PhysicalAccountState24
  sTermSettled : PhysicalAccountState24
  hMarkerPrepCpi : AtomPoolOwnerWriteRow24 program_id s2 sMarkerPrep
  hCkHistory : CkCallHistory24 s2 aQ bytesC
  mQ : solana_account_info.AccountInfo
  nQ : Usize
  reqBytesQ : Slice U8
  hintsSliceQ : Slice U8
  b0Q : U8
  b1Q : U8
  b2Q : U8
  b3Q : U8
  reqQ : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24
  masterQ : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1
  laneQ : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24
  nativeQ : Bool
  wdQ : Bool
  feeAmtQ : U32
  hasFeeQ : Bool
  layoutQ : pair_forest_w24.SpendLayout24
  wQ : Option pair_forest_w24.CustodyPlan24
  fQ : Option pair_forest_w24.CustodyPlan24
  markerQ : solana_account_info.AccountInfo
  nfQ : Array aspis_core.field.M31 10#usize
  nfBytesQ : Array U8 40#usize
  retBytesQ : Slice U8
  bytesQ : Array U8 928#usize
  rootQ : Array aspis_core.field.M31 10#usize
  iQ : U64
  hReqLenQ : aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES = .ok nQ
  hmQ : Slice.index_usize aQ 0#usize = .ok mQ
  hSliceQ : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) ixQ { «end» := nQ } =
    .ok reqBytesQ
  hHintsQ : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) ixQ { start := nQ } =
    .ok hintsSliceQ
  hb0Q : Slice.index_usize hintsSliceQ 0#usize = .ok b0Q
  hb1Q : Slice.index_usize hintsSliceQ 1#usize = .ok b1Q
  hb2Q : Slice.index_usize hintsSliceQ 2#usize = .ok b2Q
  hb3Q : Slice.index_usize hintsSliceQ 3#usize = .ok b3Q
  hDecQ : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode reqBytesQ = .ok (.Ok reqQ)
  hInputsQ : pair_forest_w24.decode_and_validate_inputs_w24 program_id aQ reqQ = .ok (.Ok (masterQ, laneQ))
  hWdQ : pair_forest_w24.is_withdrawal_24 reqQ.payment = .ok wdQ
  hFeeAmtQ : aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount reqQ.payment = .ok feeAmtQ
  hHasFeeQ : pair_forest_w24.validate_terminal_fee_and_hints_w24 wdQ feeAmtQ b2Q b3Q = .ok (.Ok hasFeeQ)
  hNatQ : vault.is_native_sol_identity_v1 masterQ.identity = .ok nativeQ
  hLayoutQ : pair_forest_w24.plan_spend_layout_w24 program_id aQ laneQ wdQ hasFeeQ nativeQ b0Q b1Q =
    .ok (.Ok layoutQ)
  hMkQ : Slice.index_usize aQ layoutQ.marker_index = .ok markerQ
  hPlanQ : pair_forest_w24.plan_custody_transfers_w24 program_id aQ mQ masterQ reqQ layoutQ.token_start
    { vault_authority := b2Q, vault_token_account := b3Q } nativeQ rent = .ok (.Ok (wQ, fQ))
  hNfQ : aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier reqQ.payment = .ok nfQ
  hEncNfQ : aspis_statement.poseidon24.encode_digest24_canonical nfQ = .ok nfBytesQ
  hVerCpiQ : TerminalVerifierCpiReturn24 aQ reqBytesQ layoutQ retBytesQ
  hVerRetQ : pair_forest_w24.verify_return_data_w24 reqQ mQ.key laneQ retBytesQ = .ok (.Ok (bytesQ, rootQ, iQ))
  hTermLinks :
    nativeQ = true ∧
    reqQ.output_lane.val = 0 ∧
    reqQ.checkpoint_sequence = 0#u64 ∧
    (∀ fit : PaymentFits reqQ.payment, poolPayment reqQ.payment fit = payout250_pub) ∧
    nfToBytesCanonical24 (digest24OfArray nfQ) = nfBytesQ ∧
    MarkerShape program_id markerQ.key sMarkerPrep ∧
    (∀ v, Slice.index_usize aQ layoutQ.token_start = .ok v → v.key = vaultKey) ∧
    DebitSteps aQ layoutQ.token_start wdQ wQ fQ sMarkerPrep sTermSettled ∧
    TerminalWrites aQ layoutQ.marker_index bytesQ nfBytesQ layoutQ.page laneQ.tree.root rootQ iQ sTermSettled s3

private theorem checkpoint24_eq {a b : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24}
    (h1 : a.master = b.master) (h2 : a.deployment_domain = b.deployment_domain)
    (h3 : a.sequence = b.sequence) (h4 : a.global_root = b.global_root)
    (h5 : a.lane_sequences = b.lane_sequences) (h6 : a.bump = b.bump) : a = b := by
  cases a; cases b; simp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; rfl

private theorem asq2_kind_eq {l1 l2 : Fin 8} {p1 p2 : PublicPayment24} {s1 s2 : U64}
    {h1 : (terminalPairLeaf24 poseidon24Ops p1).isSome}
    {h2 : (terminalPairLeaf24 poseidon24Ops p2).isSome}
    (hl : l1 = l2) (hp : p1 = p2) (hs : s1 = s2) :
    WholeRootKind24.asq2 (ops := poseidon24Ops) l1 p1 s1 h1 =
      WholeRootKind24.asq2 (ops := poseidon24Ops) l2 p2 s2 h2 := by
  subst hl hp hs; rfl

/-! ## 5. Derived Populated `PrepFreeImageRun` (`250 + 37` SOL Withdrawal + Non-Empty `tx3` + Live Replay Rejection) -/

/-- **Derived Populated Non-Empty `PrepFreeImageRun` (`250 + 37` SOL Withdrawal, Non-Empty `tx3`,
Live Replay Rejection on Frozen `d9243c1d`)**:
from per-call pinned `NarrowSdkPayoutExecution24` on genuinely initialised `payout250_s0`,
constructs a 4-transaction `PrepFreeImageRun` (`AS2D 1000`, `AS2C 0`, `ASQ2 250+37`, rolled-back
`tx3` with non-empty `roots`) by deriving every root witness and `ImageTrace` directly through
`prepFree_deposit_root_exact`, `prepFree_checkpoint_root_exact`, `prepFree_terminal_root_exact`,
and `ReadPublished`, and derives the `713,890,880`-lamport vault floor and live `d9243c1d`
nullifier-marker replay rejection. -/
theorem pin3_populated_prepFreeImageRun_250_37
    {program_id system masterKey vaultKey depositorKey : solana_pubkey.Pubkey}
    {laneKeys : Fin 8 → solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent 890880)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (exec : NarrowSdkPayoutExecution24 program_id system masterKey vaultKey depositorKey laneKeys
      cellBytes refBytes cellLamports rent) :
    let nv : NativeVaultSpec24 := ⟨vaultKey, 890880, by decide⟩
    ∃ imgRun : PrepFreeImageRun program_id system masterKey [nv] nv
        cellBytes refBytes cellLamports rent,
      let run := prepFreeTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos imgRun
      imgRun.sAfter = exec.s3 ∧
      imgRun.txs.length = 4 ∧
      (∀ tx ∈ imgRun.txs, 0 < tx.roots.length) ∧
      totalDeposited24 run.events = 1000 ∧
      totalWithdrawn24 run.events = 250 ∧
      totalFees24 run.events = 37 ∧
      0 < totalWithdrawn24 run.events ∧
      (run.sInit nv.vaultKey).copied_lamports.val = 890880 ∧
      ¬ MissingSpendWitness24 poseidon24Ops run.events (fun _ => some payout250_witness) ∧
      (¬ SeqPoseidon2Break24 poseidon24Ops run.events (fun _ => some payout250_witness) →
        FundsConservedAndSolvent24 run (fun _ => some payout250_witness) ∧
        713890880 ≤ (run.sAfter nv.vaultKey).copied_lamports.val) ∧
      (committedMarkerNullifiers24 run.markerTxs).length = 1 ∧
      (committedMarkerNullifiers24 run.markerTxs).Nodup ∧
      (∃ (mkKey : solana_pubkey.Pubkey)
         (master_acct : solana_account_info.AccountInfo)
         (mint : Array U8 32#usize) (bump : U8),
        master_acct.key = masterKey ∧
        MarkerOccupied24 program_id imgRun.sAfter mkKey ∧
        (∀ (payer marker' sys : solana_account_info.AccountInfo) (created_len : Option Usize),
          AccountMatchesState24 cellBytes cellLamports imgRun.sAfter marker' →
          marker'.key = mkKey →
          pair_forest_w24.prepare_marker_account_24
            processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
            () program_id master_acct mint bump
            (nfToBytesCanonical24 payout250_pub.nullifier) payer marker' sys rent ≠
            .ok (.Ok created_len, ()))) := by
  dsimp only
  set nv : NativeVaultSpec24 := ⟨vaultKey, 890880, by decide⟩
  set s0 := payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys
  -- 1. Derive `wAs2d` directly via `prepFree_deposit_root_exact` and pin to `exec`'s tx0 artefacts
  have hNatDAll : ∀ i, pair_forest_w24.load_deposit_inputs_24 program_id exec.aD exec.ixD = .ok (.Ok i) →
      vault.is_native_sol_identity_v1 i.master.identity = .ok true := by
    intro i hi
    have heq : i = exec.inputsD := core.result.Result.Ok.inj (Result.ok_injective (hi.symm.trans exec.hLoadD))
    subst heq; exact exec.hNativeD
  obtain ⟨rentD, mD, inputsD, dD, laneAccD, curPageD, modeD, startD, expectedD, sliceD, plD,
    pageD, lenD, updD, planD,
    hRentD, hmD, hLoadD, hDecD, hLaneAccD, hCurPageD, hSelD, hRangeD, hPlan0D, hPrepPageD, hAdjD,
    _, _, hSmallD, hAmtD, hBuildD⟩ :=
    prepFree_deposit_root_exact (vs := [nv]) (nv := nv) (enc := nfToBytesCanonical24)
      (cb := cellBytes) (rb := refBytes) (cl := cellLamports) (pre := s0) (post := exec.s1)
      exec.hProcD exec.hMagicD exec.hMatchD hNatDAll
  cases core.result.Result.Ok.inj (Result.ok_injective (hRentD.symm.trans exec.hRentSysvar))
  cases core.result.Result.Ok.inj (Result.ok_injective (hLoadD.symm.trans exec.hLoadD))
  cases core.result.Result.Ok.inj (Result.ok_injective (hDecD.symm.trans exec.hDecD))
  cases Result.ok_injective (hLaneAccD.symm.trans exec.hLaneAccD)
  cases Result.ok_injective (hCurPageD.symm.trans exec.hCurPageD)
  have hSelEq := core.result.Result.Ok.inj (Result.ok_injective (hSelD.symm.trans exec.hSelD))
  obtain ⟨rfl, hStExp⟩ := Prod.mk.inj hSelEq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hStExp
  cases Result.ok_injective (hRangeD.symm.trans exec.hRangeD)
  cases core.result.Result.Ok.inj (Result.ok_injective (hPlan0D.symm.trans exec.hPlan0D))
  have hPrepEq := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective (hPrepPageD.symm.trans exec.hPrepPageD))).1
  obtain ⟨rfl, hLenUpd⟩ := Prod.mk.inj hPrepEq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hLenUpd
  have hAdjEq := core.result.Result.Ok.inj (Result.ok_injective (hAdjD.symm.trans exec.hAdjD))
  cases pair_forest_w24.DepositTransferPlan24.Native.inj hAdjEq
  have hMasterDEq : mD.key = masterKey := exec.hMasterD mD hmD
  obtain ⟨hLane0, hOwnEq, hAmt1000, hAssetEq, hLeaf0⟩ := exec.hDepositParams
  obtain ⟨hKeyD, hCopyD, hWritesD⟩ := exec.hDepLinks
  obtain ⟨wAs2dRaw⟩ := hBuildD exec.sPagePrep exec.sDepSettled exec.hPagePrepCpi
    hKeyD exec.hDepSysCpi hCopyD hWritesD
  have hStepDEq :
      WholeRootKind24.as2d (ops := poseidon24Ops)
        ⟨exec.dD.lane_id.val, hSmallD⟩ (digest24OfArray exec.dD.owner_key) ⟨exec.inputsD.amount.val, hAmtD⟩
        (exec.inputsD.master.identity.asset_id.val : M24)
        (V2.Funds5.saltDigest exec.dD.lane_id.val exec.inputsD.lane.tree.next_leaf_index.val) =
      WholeRootKind24.as2d (ops := poseidon24Ops)
        0 payout250_owner payout250_deposit_amt payout250_asset payout250_salt := by
    have hL : (⟨exec.dD.lane_id.val, hSmallD⟩ : Fin 8) = 0 := Fin.ext hLane0
    have hA : (⟨exec.inputsD.amount.val, hAmtD⟩ : Fin (2 ^ 30)) = payout250_deposit_amt := Fin.ext hAmt1000
    have hS : V2.Funds5.saltDigest exec.dD.lane_id.val exec.inputsD.lane.tree.next_leaf_index.val = payout250_salt := by
      rw [hLane0, hLeaf0]; rfl
    rw [hL, hOwnEq, hA, hAssetEq, hS]
  have wAs2d : PrepFreeRootWitness24 program_id masterKey [nv] nv nfToBytesCanonical24
      cellBytes refBytes cellLamports rent s0 exec.s1
      (.as2d 0 payout250_owner payout250_deposit_amt payout250_asset payout250_salt) := by
    rw [hMasterDEq, hStepDEq] at wAs2dRaw
    exact wAs2dRaw
  -- 2. Derive `wAs2c` and `Publication` directly via `prepFree_checkpoint_root_exact`
  obtain ⟨rentC, mC, cC, masterC, lanesC, ckC, lenC, bytesC, imgC,
    hRentC, hmC, hcC, hDecMC, hRangeC, hReadC, hKeyBytesC, hDomC, hSeqC, hPdaC, hEncC, hMasterImgC,
    _, hPubC, hBuildC⟩ :=
    prepFree_checkpoint_root_exact (vs := [nv]) (nv := nv) (enc := nfToBytesCanonical24)
      (cb := cellBytes) (rb := refBytes) (cl := cellLamports) (pre := exec.s1) (post := exec.s2)
      payout250_st1 exec.hProcC exec.hMagicC exec.hMatchC sdk.borrowCarried
  cases core.result.Result.Ok.inj (Result.ok_injective (hRentC.symm.trans exec.hRentSysvar))
  cases Result.ok_injective (hmC.symm.trans exec.hmC)
  cases Result.ok_injective (hcC.symm.trans exec.hcC)
  cases core.result.Result.Ok.inj (Result.ok_injective (hDecMC.symm.trans exec.hDecMC))
  cases Result.ok_injective (hRangeC.symm.trans exec.hRangeC)
  have hCkEq : ckC = exec.ckC := by
    have hRS := core.result.Result.Ok.inj (Result.ok_injective (hReadC.symm.trans exec.hReadC))
    obtain ⟨hGR, hLS⟩ := Prod.mk.inj hRS
    have hM := Result.ok_injective (hKeyBytesC.symm.trans exec.hKeyBytesC)
    have hD := hDomC.trans exec.hDomC.symm
    have hSq := hSeqC.trans exec.hSeqC.symm
    obtain ⟨a1, ha1⟩ := hPdaC
    obtain ⟨a2, ha2⟩ := exec.hPdaC
    have hB := (Prod.mk.inj (Result.ok_injective (ha1.symm.trans ha2))).2
    exact checkpoint24_eq hM hD hSq hGR hLS hB
  subst hCkEq
  cases Result.ok_injective (hEncC.symm.trans exec.hEncC)
  have hImgEq : imgC = exec.imgC := by
    obtain ⟨ns1, hns1, him1⟩ := hMasterImgC
    obtain ⟨ns2, hns2, him2⟩ := exec.hMasterImgC
    cases Option.some.inj (hns1.symm.trans hns2)
    exact core.result.Result.Ok.inj (Result.ok_injective (him1.symm.trans him2))
  subst hImgEq
  have hMasterCEq : exec.mC.key = masterKey := exec.hMasterC exec.mC exec.hmC
  obtain ⟨hNextSeq0, hTracksC, hRoundC, hW1C, hW2C⟩ := exec.hCkLinks
  have hPub0 : Publication payout250_st1 0#u64 (Array.to_slice exec.bytesC) := by
    rw [← hNextSeq0]; exact hPubC hTracksC hRoundC
  obtain ⟨wAs2cRaw⟩ := hBuildC exec.sCkCreated exec.sCkMid exec.hCkCpi hW1C hW2C
  have wAs2c : PrepFreeRootWitness24 program_id masterKey [nv] nv nfToBytesCanonical24
      cellBytes refBytes cellLamports rent exec.s1 exec.s2 (.as2c 0#u64) := by
    rw [hMasterCEq, hNextSeq0] at wAs2cRaw
    exact wAs2cRaw
  -- 3. Derive `wAsq2` directly via `prepFree_terminal_root_exact`
  obtain ⟨rentQ, mQ, nQ, reqBytesQ, hintsSliceQ, b0Q, b1Q, b2Q, b3Q, reqQ, masterQ, laneQ,
    nativeQ, wdQ, feeAmtQ, hasFeeQ, layoutQ, wQ, fQ, markerQ, nfQ, nfBytesQ, retBytesQ,
    bytesQ, rootQ, iQ, lenQ,
    hRentQ, hReqLenQ, hmQ, hSliceQ, hHintsQ, hb0Q, hb1Q, hb2Q, hb3Q, hDecQ, hInputsQ,
    hWdQ, hFeeAmtQ, hHasFeeQ, hNatQ, hLayoutQ, hMkQ, hPlanQ, hNfQ, hEncNfQ, hVerCpiQ, hVerRetQ,
    _, _, fitQ, hSmallQ, hBuildQ⟩ :=
    prepFree_terminal_root_exact (vs := [nv]) (nv := nv) (enc := nfToBytesCanonical24)
      (cb := cellBytes) (rb := refBytes) (cl := cellLamports) (pre := exec.s2) (post := exec.s3)
      exec.hProcQ exec.hMagicQ exec.hMatchQ
  cases core.result.Result.Ok.inj (Result.ok_injective (hRentQ.symm.trans exec.hRentSysvar))
  cases Result.ok_injective (hReqLenQ.symm.trans exec.hReqLenQ)
  cases Result.ok_injective (hmQ.symm.trans exec.hmQ)
  cases Result.ok_injective (hSliceQ.symm.trans exec.hSliceQ)
  cases Result.ok_injective (hHintsQ.symm.trans exec.hHintsQ)
  cases Result.ok_injective (hb0Q.symm.trans exec.hb0Q)
  cases Result.ok_injective (hb1Q.symm.trans exec.hb1Q)
  cases Result.ok_injective (hb2Q.symm.trans exec.hb2Q)
  cases Result.ok_injective (hb3Q.symm.trans exec.hb3Q)
  cases core.result.Result.Ok.inj (Result.ok_injective (hDecQ.symm.trans exec.hDecQ))
  have hInEq := core.result.Result.Ok.inj (Result.ok_injective (hInputsQ.symm.trans exec.hInputsQ))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hInEq
  cases Result.ok_injective (hWdQ.symm.trans exec.hWdQ)
  cases Result.ok_injective (hFeeAmtQ.symm.trans exec.hFeeAmtQ)
  cases core.result.Result.Ok.inj (Result.ok_injective (hHasFeeQ.symm.trans exec.hHasFeeQ))
  cases Result.ok_injective (hNatQ.symm.trans exec.hNatQ)
  cases core.result.Result.Ok.inj (Result.ok_injective (hLayoutQ.symm.trans exec.hLayoutQ))
  cases Result.ok_injective (hMkQ.symm.trans exec.hMkQ)
  have hPlEq := core.result.Result.Ok.inj (Result.ok_injective (hPlanQ.symm.trans exec.hPlanQ))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPlEq
  cases Result.ok_injective (hNfQ.symm.trans exec.hNfQ)
  cases Result.ok_injective (hEncNfQ.symm.trans exec.hEncNfQ)
  have hRetEq := terminalVerifierCpiReturn24_unique hVerCpiQ exec.hVerCpiQ
  subst hRetEq
  have hVrEq := core.result.Result.Ok.inj (Result.ok_injective (hVerRetQ.symm.trans exec.hVerRetQ))
  obtain ⟨rfl, hRtIdx⟩ := Prod.mk.inj hVrEq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRtIdx
  have hMasterQEq : exec.mQ.key = masterKey := exec.hMasterQ exec.mQ exec.hmQ
  obtain ⟨hIsNatQ, hOutLane0, hCkSeq0, hPoolPayEqAll, hEncEq, hMkShape, hVaultKeyQ, hDebQ, hWritesQ⟩ :=
    exec.hTermLinks
  have hPoolPayEq : poolPayment exec.reqQ.payment fitQ = payout250_pub := hPoolPayEqAll fitQ
  obtain ⟨wAsq2Raw⟩ := hBuildQ exec.sMarkerPrep exec.sTermSettled hIsNatQ hEncEq
    exec.hMarkerPrepCpi hMkShape hVaultKeyQ hDebQ hWritesQ
  have hStepQEq :
      WholeRootKind24.asq2 (ops := poseidon24Ops)
        ⟨exec.reqQ.output_lane.val, hSmallQ⟩ (poolPayment exec.reqQ.payment fitQ)
        exec.reqQ.checkpoint_sequence (pay_match fitQ).2.2 =
      WholeRootKind24.asq2 (ops := poseidon24Ops) 0 payout250_pub 0#u64 rfl :=
    asq2_kind_eq (Fin.ext hOutLane0) hPoolPayEq hCkSeq0
  have wAsq2 : PrepFreeRootWitness24 program_id masterKey [nv] nv nfToBytesCanonical24
      cellBytes refBytes cellLamports rent exec.s2 exec.s3 (.asq2 0 payout250_pub 0#u64 rfl) := by
    rw [hMasterQEq, hStepQEq] at wAsq2Raw
    exact wAsq2Raw
  -- 4. Derive `ReadPublished` and `ImageTrace` directly from `hPub0` and `exec.hCkHistory`
  obtain ⟨_, cQ, _, _, _, hcQ, _⟩ := terminal_decoders exec.hMatchQ sdk.borrowCarried exec.hInputsQ
  have hImgMem : bytesAt exec.s2 cQ.key ∈ [Array.to_slice exec.bytesC] := by
    rw [exec.hCkHistory cQ hcQ]
    exact List.mem_cons_self
  have hReadQ : ReadPublished [Array.to_slice exec.bytesC] 0#u64 payout250_pub :=
    ⟨program_id, exec.aQ, exec.reqQ, exec.masterQ, exec.laneQ, exec.s2, cellBytes, cellLamports, refBytes, cQ,
      exec.hMatchQ, sdk.borrowCarried, exec.hInputsQ, hcQ, hImgMem, hCkSeq0, fitQ, hPoolPayEq.symm⟩
  -- 5. Assemble the 4 transactions (`tx0`, `tx1`, `tx2` committed; `tx3` rolled back with non-empty `roots`)
  have hPreRefl : ∀ s : PhysicalAccountState24, PreprocessFeePayerOwnerRow24 system s s :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ h => absurd rfl h⟩
  have hRollRefl : ∀ s : PhysicalAccountState24, FailedTransactionRollbackRow24 system s s :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ h => absurd rfl h⟩
  have hNonPoolRefl : AtomPoolOwnerWriteRow24 program_id exec.s3 exec.s3 :=
    fun _ hOwn => ⟨hOwn, rfl, le_rfl⟩
  let tx0 : PrepFreeProcessorTx24 program_id system masterKey [nv] nv nfToBytesCanonical24
      cellBytes refBytes cellLamports rent := {
    pre := s0, entry := s0, tentative := exec.s1, post := exec.s1, committed := true,
    roots := [⟨s0, exec.s1, .as2d 0 payout250_owner payout250_deposit_amt payout250_asset payout250_salt, wAs2d⟩],
    hPreprocess := fun _ => hPreRefl s0, hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩, hRollback := fun h => absurd h (by decide) }
  let tx1 : PrepFreeProcessorTx24 program_id system masterKey [nv] nv nfToBytesCanonical24
      cellBytes refBytes cellLamports rent := {
    pre := exec.s1, entry := exec.s1, tentative := exec.s2, post := exec.s2, committed := true,
    roots := [⟨exec.s1, exec.s2, .as2c 0#u64, wAs2c⟩],
    hPreprocess := fun _ => hPreRefl exec.s1, hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩, hRollback := fun h => absurd h (by decide) }
  let tx2 : PrepFreeProcessorTx24 program_id system masterKey [nv] nv nfToBytesCanonical24
      cellBytes refBytes cellLamports rent := {
    pre := exec.s2, entry := exec.s2, tentative := exec.s3, post := exec.s3, committed := true,
    roots := [⟨exec.s2, exec.s3, .asq2 0 payout250_pub 0#u64 rfl, wAsq2⟩],
    hPreprocess := fun _ => hPreRefl exec.s2, hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩, hRollback := fun h => absurd h (by decide) }
  let tx3 : PrepFreeProcessorTx24 program_id system masterKey [nv] nv nfToBytesCanonical24
      cellBytes refBytes cellLamports rent := {
    pre := exec.s3, entry := exec.s3, tentative := exec.s3, post := exec.s3, committed := false,
    roots := [⟨exec.s3, exec.s3, .neutral, .nonPool hNonPoolRefl⟩],
    hPreprocess := fun h => absurd h (by decide), hCommitAfter := fun h => absurd h (by decide),
    hRootsThread := fun h => absurd h (by decide), hRollback := fun _ => hRollRefl exec.s3 }
  have hImages : ImageTrace (genesisForestSnapshot24 poseidon24Ops) []
      (prepFreeTraceForestSteps [tx0, tx1, tx2, tx3]) := by
    change ImageTrace (genesisForestSnapshot24 poseidon24Ops) []
      [payout250_step0, .checkpoint 0#u64, .terminal 0 payout250_pub 0#u64 rfl]
    exact ⟨Array.to_slice exec.bytesC, hPub0, hReadQ, trivial⟩
  let imgRun : PrepFreeImageRun program_id system masterKey [nv] nv
      cellBytes refBytes cellLamports rent := {
    hNvMem := List.mem_cons_self
    hDistinctVaultKeys := fun nv' hMem hNe => by
      simp only [List.mem_singleton] at hMem; exact absurd hMem hNe
    sInit := s0
    sAfter := exec.s3
    nfToBytes := nfToBytesCanonical24
    hNfToBytesInj := nfToBytesCanonical24_injective
    txs := [tx0, tx1, tx2, tx3]
    hThread := ⟨rfl, rfl, rfl, rfl, rfl⟩
    hVaultInitSafe := payout250_s0_vault_safe program_id system masterKey vaultKey depositorKey laneKeys
    images := hImages }
  -- 6. Derive live replay rejection on `imgRun.sAfter = exec.s3` from `wAsq2`
  have hPure := payout250_valid_forest_trace
  have hRunEvsEq : (prepFreeTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos imgRun).events =
      forestTraceEvents24 poseidon24Ops (genesisForestSnapshot24 poseidon24Ops)
        [payout250_step0, .checkpoint 0#u64, .terminal 0 payout250_pub 0#u64 rfl] := rfl
  have hNoMiss : ¬ MissingSpendWitness24 poseidon24Ops
      (prepFreeTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos imgRun).events
      (fun _ => some payout250_witness) := by
    rw [hRunEvsEq]; exact hPure.2.2.2.2
  have hDet := theoremA5_V2_pin2_deterministic sdk.hPoolNeSys
    (prepFreeTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos imgRun)
    (fun _ => some payout250_witness)
  have hNfList : committedMarkerNullifiers24
      (prepFreeTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos imgRun).markerTxs =
      [nfToBytesCanonical24 payout250_pub.nullifier] := by
    simp [prepFreeTrace_to_pinnedV2PoolRun24, imgRun, committedMarkerNullifiers24,
      committedNullifiersMulti, rootsNullifiers, tx0, tx1, tx2, tx3,
      prepFreeRoot_to_markerRoot, WholeRootKind24.spentNf]
  have hMarkerPost : ∃ (mkKey : solana_pubkey.Pubkey)
      (master_acct : solana_account_info.AccountInfo)
      (mint : Array U8 32#usize) (bump : U8),
      master_acct.key = masterKey ∧
      MarkerOccupied24 program_id exec.s3 mkKey ∧
      (∀ (payer marker' sys : solana_account_info.AccountInfo) (created_len : Option Usize),
        AccountMatchesState24 cellBytes cellLamports exec.s3 marker' →
        marker'.key = mkKey →
        pair_forest_w24.prepare_marker_account_24
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          () program_id master_acct mint bump
          (nfToBytesCanonical24 payout250_pub.nullifier) payer marker' sys rent ≠
          .ok (.Ok created_len, ())) := by
    have hOcc : MarkerOccupied24 program_id exec.s3
        (b1MarkerKey24 program_id masterKey (nfToBytesCanonical24 payout250_pub.nullifier)) := by
      have hSp := hDet.2.1
      rw [hNfList] at hSp
      exact hSp (nfToBytesCanonical24 payout250_pub.nullifier) List.mem_cons_self
    refine ⟨b1MarkerKey24 program_id masterKey (nfToBytesCanonical24 payout250_pub.nullifier),
      exec.mQ, exec.masterQ.identity.asset_mint, exec.masterQ.bump, hMasterQEq, hOcc, ?_⟩
    intro payer marker' sys created_len hMatch' hKey'
    have hOcc' : MarkerOccupied24 program_id exec.s3 marker'.key := hKey' ▸ hOcc
    exact prepare_marker_account_24_rejects_occupied
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      sdk.pubkeyEq sdk.borrowCarried exec.s3 () () program_id exec.mQ
      exec.masterQ.identity.asset_mint exec.masterQ.bump
      (nfToBytesCanonical24 payout250_pub.nullifier) payer marker' sys rent created_len hMatch' hOcc'
  refine ⟨imgRun, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, hNoMiss, ?_, ?_, ?_, hMarkerPost⟩
  · intro tx hMem
    simp only [imgRun, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl <;> simp [tx0, tx1, tx2, tx3]
  · rw [hRunEvsEq]; exact hPure.2.1
  · rw [hRunEvsEq]; exact hPure.2.2.1
  · rw [hRunEvsEq]; exact hPure.2.2.2.1
  · rw [hRunEvsEq, hPure.2.2.1]; omega
  · simp [prepFreeTrace_to_pinnedV2PoolRun24, imgRun, s0, payout250_s0, nv]
  · intro hNoBreak
    have hCons : FundsConservedAndSolvent24
        (prepFreeTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos imgRun)
        (fun _ => some payout250_witness) :=
      hDet.2.2.2.2.2.2 hNoMiss hNoBreak
    refine ⟨hCons, ?_⟩
    have hEqVault := hDet.2.2.2.2.1
    have hInit890 : ((prepFreeTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos imgRun).sInit nv.vaultKey).copied_lamports.val = 890880 := by
      simp [prepFreeTrace_to_pinnedV2PoolRun24, imgRun, s0, payout250_s0, nv]
    rw [hRunEvsEq, hPure.2.1, hPure.2.2.1, hPure.2.2.2.1] at hEqVault
    rw [hInit890] at hEqVault
    dsimp only [nv] at hEqVault
    unfold NATIVE_SOL_UNIT at hEqVault
    omega
  · rw [hNfList]; rfl
  · rw [hNfList]; exact List.nodup_singleton _

/-! ## 6. Live `d9243c1d` `is_native_sol_identity_v1` and `load_deposit_inputs_24` on Initialised `payout250_s0` -/

private abbrev Digest24Arr := Array aspis_core.field.M31 10#usize

/-- Canonical 10-limb `M31` array representing any mathematical `Digest24`. -/
def arrayOfDigest24 (d : Digest24) : Digest24Arr :=
  letI : NeZero P24 := ⟨by unfold P24; decide⟩
  let limb (k : Fin 10) : aspis_core.field.M31 :=
    U32.ofNatCore (d k).val (by have h := ZMod.val_lt (d k); unfold P24 at h; scalar_tac)
  Array.make 10#usize [limb 0, limb 1, limb 2, limb 3, limb 4, limb 5, limb 6, limb 7, limb 8, limb 9]

theorem digest24OfArray_arrayOfDigest24 (d : Digest24) :
    digest24OfArray (arrayOfDigest24 d) = d := by
  have : NeZero P24 := ⟨by unfold P24; decide⟩
  funext i
  unfold digest24OfArray arrayOfDigest24
  fin_cases i <;> simp

theorem arrayOfDigest24_canonical (d : Digest24) :
    ∀ j < 10, ∀ m, (arrayOfDigest24 d).val[j]? = some m → m.val < P24 := by
  have : NeZero P24 := ⟨by unfold P24; decide⟩
  intro j hj m hm
  unfold arrayOfDigest24 at hm
  interval_cases j <;> simp at hm <;> subst hm <;>
    exact ZMod.val_lt (d _)

/-- Canonical 10-limb `M31` array encoding `payout250_owner`. -/
def payout250_owner_arr : Digest24Arr := arrayOfDigest24 payout250_owner

/-- Concrete 64-byte `AS2D` v2 instruction buffer depositing `1000` into lane `0`, leaf `0`
for `payout250_owner_arr`. -/
noncomputable def payout250_ixD : Array U8 64#usize :=
  Classical.choose (deposit24_ix_1000_live payout250_owner_arr (arrayOfDigest24_canonical payout250_owner))

theorem payout250_ixD_spec :
    classifyPoolMagic (Array.to_slice payout250_ixD) = .as2d ∧
    pair_forest_w24.decode_pair_forest_deposit_w24_instruction (Array.to_slice payout250_ixD) =
      .ok (.Ok {
        owner_key := payout250_owner_arr,
        amount := 1000#u32,
        lane_id := 0#u8,
        expected_leaf_index := 0#u64,
        encrypted_note_payload_len := 0#u16 }) :=
  Classical.choose_spec (deposit24_ix_1000_live payout250_owner_arr (arrayOfDigest24_canonical payout250_owner))

private theorem array_ne_u8_refl {N : Usize} (a : Array U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a = .ok false := by
  unfold core.array.equality.PartialEqArray.ne
  rw [array_eq_u8_iff]
  simp

private theorem pubkey_ne_refl_of_row (hEq : PoolPubkeyEqRow) (k : solana_pubkey.Pubkey) :
    core.cmp.impls.PartialEqShared.ne solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey k k = .ok false := by
  obtain ⟨r, hr, hiff⟩ := hEq k k
  have hrT : r = true := hiff.mpr rfl
  subst hrT
  unfold core.cmp.impls.PartialEqShared.ne solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
    core.cmp.PartialEq.ne.default
  dsimp only
  rw [hr, bind_tc_ok]; rfl

private theorem bind_pair_ok {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b :=
  bind_ok (a, b) (fun (x, y) => f x y)

private theorem map_err_ok {T E1 E2 F : Type} (inst : core.ops.function.FnOnce F E1 E2)
    (x : T) (f : F) : core.result.Result.map_err inst (.Ok x) f = .ok (.Ok x) := rfl

private theorem require_program_account_ok (hEq : PoolPubkeyEqRow)
    (ai : solana_account_info.AccountInfo) (program_id : solana_pubkey.Pubkey) (w : Bool)
    (hOwn : ai.owner = program_id) (hExec : ai.executable = false) (hWr : ai.is_writable = w) :
    history.require_program_account ai program_id w = .ok (.Ok ()) := by
  unfold history.require_program_account
  rw [hOwn, pubkey_ne_refl_of_row hEq program_id, bind_ok, hExec, hWr]
  simp

/-- Unconditional live `d9243c1d` evaluation of `vault.is_native_sol_identity_v1` on
`payout250_init_master.identity` directly from V1-adopted `sdk.pubkeyBytes`. -/
theorem payout250_is_native_sol_live
    {program_id system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports) :
    vault.is_native_sol_identity_v1 payout250_init_master.identity = .ok true := by
  obtain ⟨pMint, hpMintNew, hpMintBytes⟩ := sdk.pubkeyBytes.2 payout250_native_mint_bytes
  obtain ⟨pTok, hpTokNew, hpTokBytes⟩ := sdk.pubkeyBytes.2 payout250_native_tok_prog_bytes
  have hMintDef : vault.NATIVE_SOL_ASSET_MINT = .ok pMint := by
    unfold vault.NATIVE_SOL_ASSET_MINT
    exact hpMintNew
  have hTokDef : vault.NATIVE_SOL_TOKEN_PROGRAM_ID = .ok pTok := by
    unfold vault.NATIVE_SOL_TOKEN_PROGRAM_ID
    exact hpTokNew
  unfold vault.is_native_sol_identity_v1 payout250_init_master payout250_init_identity
  dsimp only
  rw [hMintDef, bind_ok, hpMintBytes, bind_ok, array_eq_u8_iff, bind_ok]
  simp only [decide_true, ↓reduceIte]
  rw [hTokDef, bind_ok, hpTokBytes, bind_ok, array_eq_u8_iff]
  simp

/-- **Live `d9243c1d` forward proof of `load_deposit_inputs_24` on initialised `payout250_s0`**:
unfolds frozen `d9243c1d` `pair_forest_w24.load_deposit_inputs_24` forwards on `payout250_s0` and
`payout250_ixD` under `sdk : AdoptedV1SdkRows24` + account metadata + PDA checks +
`compute_deposit_append_w24`, proving live that `payout250_s0`'s 384-byte master and 928-byte
lane 0 decode and pass every guard of `load_deposit_inputs_24`. -/
theorem payout250_load_deposit_inputs_24_live
    {program_id system masterKey vaultKey depositorKey : solana_pubkey.Pubkey}
    {laneKeys : Fin 8 → solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hDist : Payout250GenesisKeysDistinct masterKey vaultKey depositorKey laneKeys)
    (aD : Slice solana_account_info.AccountInfo)
    (mD laneAccD : solana_account_info.AccountInfo)
    (hMatchD : AccountsMatchState24 cellBytes cellLamports
      (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys) aD)
    (hLen3 : 3 ≤ aD.val.length)
    (hmD : Slice.index_usize aD 0#usize = .ok mD)
    (hlD : Slice.index_usize aD 1#usize = .ok laneAccD)
    (hmKey : mD.key = masterKey) (hmExec : mD.executable = false)
    (hmWr : mD.is_writable = false) (hmSig : mD.is_signer = false)
    (hlKey : laneAccD.key = laneKeys 0) (hlExec : laneAccD.executable = false)
    (hlWr : laneAccD.is_writable = true) (hlSig : laneAccD.is_signer = false)
    (hBorrowM : ∃ ref back s,
      AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data mD = .ok (.Ok ref, back) ∧
      AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s)
    (hBorrowL : ∃ ref back s,
      AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data laneAccD = .ok (.Ok ref, back) ∧
      AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s)
    (hMasterBytes : AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok payout250_master_id_bytes)
    (hMasterPda : registry.stored_bump_address_matches
      (Array.to_slice (Array.make 3#usize [
        pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
        Array.to_slice payout250_native_mint_bytes,
        Array.to_slice (Array.make 1#usize [payout250_master_bump])]))
      program_id masterKey = .ok true)
    (hMasterAsRef : ∃ sRef,
      AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref masterKey = .ok sRef ∧
      registry.stored_bump_address_matches
        (Array.to_slice (Array.make 4#usize [
          pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,
          sRef,
          Array.to_slice (Array.make 1#usize [0#u8]),
          Array.to_slice (Array.make 1#usize [(payout250_init_lane 0).bump])]))
        program_id (laneKeys 0) = .ok true)
    (next_seq : U64) (next_root : Digest24Arr) (next_lane_image : Array U8 928#usize)
    (hComp : pair_forest_w24.compute_deposit_append_w24
      masterKey (payout250_init_lane 0) 0#u8 payout250_owner_arr 1000#u32 1#u32 =
      .ok (.Ok (next_seq, next_root, next_lane_image))) :
    pair_forest_w24.load_deposit_inputs_24 program_id aD (Array.to_slice payout250_ixD) =
      .ok (.Ok {
        amount := 1000#u32,
        master := payout250_init_master,
        lane := payout250_init_lane 0,
        next_seq := next_seq,
        next_root := next_root,
        next_lane_image := next_lane_image }) := by
  have hmMatch : AccountMatchesState24 cellBytes cellLamports
      (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys) mD :=
    indexed_match hMatchD hmD
  have hlMatch : AccountMatchesState24 cellBytes cellLamports
      (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys) laneAccD :=
    indexed_match hMatchD hlD
  have hmOwn : mD.owner = program_id := by
    rw [hmMatch.1, hmKey]
    exact payout250_s0_master_owner program_id system masterKey vaultKey depositorKey laneKeys hDist
  have hlOwn : laneAccD.owner = program_id := by
    rw [hlMatch.1, hlKey]
    exact payout250_s0_lane_owner program_id system masterKey vaultKey depositorKey laneKeys hDist 0
  obtain ⟨refM, backM, sM, hTryM, hDerefM⟩ := hBorrowM
  obtain ⟨refL, backL, sL, hTryL, hDerefL⟩ := hBorrowL
  have hsMEq : sM = Array.to_slice payout250_master0_bytes := by
    have h1 := sdk.borrowCarried.2.1 refM sM hDerefM
    have h2 := sdk.borrowCarried.1 mD refM backM hTryM
    rw [h1, h2]
    have h3 : cellBytes mD.data =
        bytesAt (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys) mD.key := by
      apply Slice.ext; simp [bytesAt, hmMatch.2.2]
    rw [h3, hmKey]
    exact payout250_s0_master_bytes program_id system masterKey vaultKey depositorKey laneKeys hDist
  have hsLEq : sL = Array.to_slice (payout250_lane0_bytes 0) := by
    have h1 := sdk.borrowCarried.2.1 refL sL hDerefL
    have h2 := sdk.borrowCarried.1 laneAccD refL backL hTryL
    rw [h1, h2]
    have h3 : cellBytes laneAccD.data =
        bytesAt (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys) laneAccD.key := by
      apply Slice.ext; simp [bytesAt, hlMatch.2.2]
    rw [h3, hlKey]
    exact payout250_s0_lane_bytes program_id system masterKey vaultKey depositorKey laneKeys hDist 0
  obtain ⟨sRef, hAsRef, hLanePda⟩ := hMasterAsRef
  have hPairCap : aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = .ok 1048576#u64 := by
    unfold aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
    have hLt : (20#usize).val < (UScalarTy.U64).numBits := by rw [UScalarTy.U64_numBits_eq]; decide
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hLt, ↓reduceIte]; rfl
  have hNotLt3 : ¬ (Slice.len aD < 3#usize) := by
    have hV : (Slice.len aD).val = aD.val.length := Slice.len_val aD
    scalar_tac
  set ixReq : pair_forest_w24.PairForestDepositW24Request := {
    owner_key := payout250_owner_arr,
    amount := 1000#u32,
    lane_id := 0#u8,
    expected_leaf_index := 0#u64,
    encrypted_note_payload_len := 0#u16 }
  have hDecIx : pair_forest_w24.decode_pair_forest_deposit_w24_instruction (Array.to_slice payout250_ixD) =
      .ok (.Ok ixReq) := payout250_ixD_spec.2
  unfold pair_forest_w24.load_deposit_inputs_24
  rw [hDecIx, bind_ok]
  simp only [try_branch_ok, bind_ok]
  rw [ite_eq_right hNotLt3, hmD, bind_ok, hlD, bind_ok,
      require_program_account_ok sdk.pubkeyEq mD program_id false hmOwn hmExec hmWr, bind_ok]
  simp only [try_branch_ok, bind_ok]
  rw [hmSig, ite_eq_right (by decide), hTryM, bind_pair_ok]
  simp only [hDerefM, bind_ok]
  rw [hsMEq, payout250_master0_encode_decode.2, bind_ok]
  simp only [map_err_ok, try_branch_ok, bind_ok, lift]
  rw [hmKey]
  have hMasterPda' : registry.stored_bump_address_matches
      (Array.to_slice (Array.make 3#usize [
        pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
        Array.to_slice payout250_init_master.identity.asset_mint,
        Array.to_slice (Array.make 1#usize [payout250_init_master.bump])]))
      program_id masterKey = .ok true := hMasterPda
  rw [hMasterPda', bind_ok, ite_eq_left rfl, hMasterBytes, bind_ok]
  have hIdPool : payout250_init_master.identity.pool = payout250_master_id_bytes := rfl
  rw [hIdPool, array_ne_u8_refl, bind_ok, ite_eq_right (by decide),
      require_program_account_ok sdk.pubkeyEq laneAccD program_id true hlOwn hlExec hlWr, bind_ok]
  simp only [try_branch_ok, bind_ok]
  rw [hlSig, ite_eq_right (by decide), hTryL, bind_pair_ok]
  simp only [hDerefL, bind_ok]
  rw [hsLEq, (payout250_lane0_encode_decode 0).2, bind_ok]
  simp only [map_err_ok, try_branch_ok, bind_ok]
  have hLaneIdReq : ixReq.lane_id = 0#u8 := rfl
  have hExpLeafReq : ixReq.expected_leaf_index = 0#u64 := rfl
  have hOwnReq : ixReq.owner_key = payout250_owner_arr := rfl
  have hAmtReq : ixReq.amount = 1000#u32 := rfl
  rw [hLaneIdReq]
  have hMaskNz : (payout250_init_master.initialized_lane_mask &&&
      Std.U8.wrapping_shl 1#u8 (core.convert.num.FromU32U8.from 0#u8)) ≠ 0#u8 := by
    unfold payout250_init_master aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_ALL_LANES_MASK
    decide
  rw [ite_eq_right hMaskNz, hAsRef, bind_ok, hlKey, hLanePda, bind_ok, ite_eq_left rfl]
  have hLaneMaster : (payout250_init_lane 0).master = payout250_master_id_bytes := rfl
  have hLaneId0 : (payout250_init_lane 0).lane_id = 0#u8 := by
    unfold payout250_init_lane; exact UScalar.eq_of_val_eq rfl
  have hLeaf0 : (payout250_init_lane 0).tree.next_leaf_index = 0#u64 := payout250_empty_tree_spec.2.2.1
  rw [hLaneMaster, array_ne_u8_refl, bind_ok, ite_eq_right (by decide),
      hLaneId0, ite_eq_right (by decide), hPairCap, bind_ok, hLeaf0, hExpLeafReq,
      ite_eq_right (by decide), ite_eq_right (by decide)]
  have hAssetId : payout250_init_master.identity.asset_id = 1#u32 := rfl
  rw [hOwnReq, hAmtReq, hAssetId, hComp, bind_ok]
  simp only [try_branch_ok, bind_ok]
  rfl

/-! ## 7. Pure Physical-State Combinators and Concrete 200-Byte Checkpoints `ck0` & `ck1` -/

private def markerImageSlice (nfBytes : Array U8 40#usize) : Slice U8 :=
  Slice.from (markerImage24Bytes nfBytes) (by
    rw [markerImage24Bytes_length]; scalar_tac)

private theorem markerImageSlice_val (nfBytes : Array U8 40#usize) :
    (markerImageSlice nfBytes).val = markerImage24Bytes nfBytes := by
  unfold markerImageSlice
  exact Slice.from_val _ _

/-- Pure physical-state byte splice at `[lo, lo + bytes.length)` on key `k`. -/
noncomputable def stateWrite (s : PhysicalAccountState24) (k : solana_pubkey.Pubkey)
    (lo : Nat) (bytes : Slice U8) : PhysicalAccountState24 :=
  fun x =>
    if x = k then
      if h : (spliceBytes (s k).copied_data.val lo bytes.val).length ≤ Usize.max then
        { s k with copied_data := alloc.vec.Vec.from (spliceBytes (s k).copied_data.val lo bytes.val) h }
      else s k
    else s x

private theorem stateWrite_ne (s : PhysicalAccountState24) (k x : solana_pubkey.Pubkey)
    (lo : Nat) (bytes : Slice U8) (hNe : x ≠ k) :
    stateWrite s k lo bytes x = s x := by
  simp [stateWrite, hNe]

private theorem stateWrite_owner (s : PhysicalAccountState24) (k x : solana_pubkey.Pubkey)
    (lo : Nat) (bytes : Slice U8) :
    (stateWrite s k lo bytes x).copied_owner = (s x).copied_owner := by
  unfold stateWrite
  split_ifs with h <;> simp [h]

private theorem stateWrite_lamports (s : PhysicalAccountState24) (k x : solana_pubkey.Pubkey)
    (lo : Nat) (bytes : Slice U8) :
    (stateWrite s k lo bytes x).copied_lamports = (s x).copied_lamports := by
  unfold stateWrite
  split_ifs with h <;> simp [h]

private theorem stateWrite_data_val (s : PhysicalAccountState24) (k : solana_pubkey.Pubkey)
    (lo : Nat) (bytes : Slice U8)
    (hFit : lo + bytes.val.length ≤ (s k).copied_data.val.length) :
    (stateWrite s k lo bytes k).copied_data.val = spliceBytes (s k).copied_data.val lo bytes.val := by
  have hLen : (spliceBytes (s k).copied_data.val lo bytes.val).length ≤ Usize.max := by
    rw [spliceBytes_length hFit]
    exact (s k).copied_data.property
  unfold stateWrite
  rw [ite_eq_left rfl, dite_eq_left hLen]
  exact alloc.vec.Vec.from_val _ hLen

private theorem stateWrite_len (s : PhysicalAccountState24) (k : solana_pubkey.Pubkey)
    (lo : Nat) (bytes : Slice U8)
    (hFit : lo + bytes.val.length ≤ (s k).copied_data.val.length) :
    (stateWrite s k lo bytes k).copied_data.val.length = (s k).copied_data.val.length := by
  rw [stateWrite_data_val s k lo bytes hFit, spliceBytes_length hFit]

private theorem stateWrite_full_bytes (s : PhysicalAccountState24) (k : solana_pubkey.Pubkey)
    (bytes : Slice U8) (hLen : (s k).copied_data.val.length = bytes.val.length) :
    bytesAt (stateWrite s k 0 bytes) k = bytes := by
  apply Slice.ext
  simp only [bytesAt, Slice.from_val]
  rw [stateWrite_data_val s k 0 bytes (by omega)]
  simp [spliceBytes, hLen]

private theorem into_vec_repeat_len (n : Usize) :
    (alloc.slice.Slice.into_vec (Array.to_slice (Array.repeat n 0#u8))).val.length = n.val := by
  simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice]

private theorem writeAt_stateWrite (s : PhysicalAccountState24) (ai : solana_account_info.AccountInfo)
    (lo hi : Usize) (bytes : Slice U8)
    (hOrd : lo.val ≤ hi.val) (hFit : hi.val ≤ (s ai.key).copied_data.val.length)
    (hLen : hi.val - lo.val = bytes.val.length) :
    WriteAt s (stateWrite s ai.key lo.val bytes) ai lo hi bytes := by
  intro _
  refine ⟨hOrd, hFit, hLen, stateWrite_owner s ai.key ai.key lo.val bytes,
    stateWrite_lamports s ai.key ai.key lo.val bytes,
    stateWrite_data_val s ai.key lo.val bytes (by omega),
    fun x hx => stateWrite_ne s ai.key x lo.val bytes hx⟩

/-- Pure physical-state root-page writer matching `RootPageWrite24`. -/
noncomputable def statePageWrite (s : PhysicalAccountState24) (k : solana_pubkey.Pubkey) :
    pair_forest_w24.RootPageWrite24 → PhysicalAccountState24
  | .OneRootPrefix b => stateWrite s k 0 (Array.to_slice b)
  | .TwoRootPrefix b => stateWrite s k 0 (Array.to_slice b)
  | .AppendOne start b count =>
    stateWrite (stateWrite s k start.val (Array.to_slice b)) k 56 (Array.to_slice count)

private theorem statePageWrite_ne (s : PhysicalAccountState24) (k x : solana_pubkey.Pubkey)
    (w : pair_forest_w24.RootPageWrite24) (hNe : x ≠ k) :
    statePageWrite s k w x = s x := by
  cases w with
  | OneRootPrefix b => exact stateWrite_ne s k x 0 (Array.to_slice b) hNe
  | TwoRootPrefix b => exact stateWrite_ne s k x 0 (Array.to_slice b) hNe
  | AppendOne start b count =>
    rw [statePageWrite, stateWrite_ne _ k x 56 _ hNe, stateWrite_ne s k x start.val _ hNe]

private theorem statePageWrite_lamports (s : PhysicalAccountState24) (k x : solana_pubkey.Pubkey)
    (w : pair_forest_w24.RootPageWrite24) :
    (statePageWrite s k w x).copied_lamports = (s x).copied_lamports := by
  cases w with
  | OneRootPrefix b => exact stateWrite_lamports s k x 0 (Array.to_slice b)
  | TwoRootPrefix b => exact stateWrite_lamports s k x 0 (Array.to_slice b)
  | AppendOne start b count =>
    rw [statePageWrite, stateWrite_lamports, stateWrite_lamports]

private theorem pageSteps_statePageWrite (s : PhysicalAccountState24) (page : solana_account_info.AccountInfo)
    (w : pair_forest_w24.RootPageWrite24)
    (hLen : 144 ≤ (s page.key).copied_data.val.length)
    (hApp : ∀ start b count, w = .AppendOne start b count →
      start.val + 40 ≤ (s page.key).copied_data.val.length ∧ start.val + 40 < 2 ^ 32) :
    PageSteps s (statePageWrite s page.key w) page w := by
  cases w with
  | OneRootPrefix b =>
    exact writeAt_stateWrite s page 0#usize 104#usize (Array.to_slice b)
      (by decide) (by scalar_tac) (by simp [Array.to_slice])
  | TwoRootPrefix b =>
    exact writeAt_stateWrite s page 0#usize 144#usize (Array.to_slice b)
      (by decide) hLen (by simp [Array.to_slice])
  | AppendOne start b count =>
    obtain ⟨hFit, hWrap⟩ := hApp start b count rfl
    have hAdd : (Std.Usize.wrapping_add start 40#usize).val = start.val + 40 :=
      usize_wrapping_add_val start 40#usize hWrap
    refine ⟨stateWrite s page.key start.val (Array.to_slice b), ?_, ?_⟩
    · exact writeAt_stateWrite s page start (Std.Usize.wrapping_add start 40#usize) (Array.to_slice b)
        (by omega) (by omega) (by simp [hAdd, Array.to_slice])
    · have hLenMid : (stateWrite s page.key start.val (Array.to_slice b) page.key).copied_data.val.length =
          (s page.key).copied_data.val.length :=
        stateWrite_len s page.key start.val (Array.to_slice b) (by simp [Array.to_slice]; omega)
      exact writeAt_stateWrite (stateWrite s page.key start.val (Array.to_slice b))
        page 56#usize 58#usize (Array.to_slice count)
        (by decide) (by rw [hLenMid]; scalar_tac) (by simp [Array.to_slice])

/-- Pure physical-state fresh PDA allocation: creates `pdaKey` owned by `program_id` with
`rentLamports` and `sz` zero bytes, funded from `payerKey`. -/
noncomputable def stateAllocPda (s : PhysicalAccountState24)
    (program_id payerKey pdaKey : solana_pubkey.Pubkey)
    (rentLamports : U64) (sz : Usize) : PhysicalAccountState24 :=
  fun x =>
    if x = pdaKey then
      { copied_owner := program_id,
        copied_lamports := rentLamports,
        copied_data := alloc.slice.Slice.into_vec (Array.to_slice (Array.repeat sz 0#u8)) }
    else if x = payerKey then
      { s payerKey with
        copied_lamports := U64.ofNatCore ((s payerKey).copied_lamports.val - rentLamports.val) (by scalar_tac) }
    else s x

private theorem atomPoolOwnerWrite_allocPda (s : PhysicalAccountState24)
    (program_id payerKey pdaKey : solana_pubkey.Pubkey)
    (rentLamports : U64) (sz : Usize)
    (hPdaNotPool : (s pdaKey).copied_owner ≠ program_id)
    (hPayerNotPool : (s payerKey).copied_owner ≠ program_id) :
    AtomPoolOwnerWriteRow24 program_id s (stateAllocPda s program_id payerKey pdaKey rentLamports sz) := by
  intro k hk
  have hNePda : k ≠ pdaKey := fun h => hPdaNotPool (h ▸ hk)
  have hNePayer : k ≠ payerKey := fun h => hPayerNotPool (h ▸ hk)
  simp [stateAllocPda, hNePda, hNePayer, hk]

/-- Pure physical-state lamport transfer from `src` to `dst` (`amt` lamports). -/
noncomputable def stateTransfer (s : PhysicalAccountState24)
    (src dst : solana_pubkey.Pubkey) (amt : U64)
    (hDstFit : (s dst).copied_lamports.val + amt.val ≤ U64.max) : PhysicalAccountState24 :=
  fun x =>
    if x = src then
      { s src with
        copied_lamports := U64.ofNatCore ((s src).copied_lamports.val - amt.val) (by scalar_tac) }
    else if x = dst then
      { s dst with
        copied_lamports := U64.ofNatCore ((s dst).copied_lamports.val + amt.val)
          (by rw [UScalarTy.U64_numBits_eq]; have := U64.max_eq; omega) }
    else s x

private theorem atomPoolOwnerWrite_depositTransfer (s : PhysicalAccountState24)
    (program_id src dst : solana_pubkey.Pubkey) (amt : U64)
    (hDstFit : (s dst).copied_lamports.val + amt.val ≤ U64.max)
    (hSrcNotPool : (s src).copied_owner ≠ program_id) :
    AtomPoolOwnerWriteRow24 program_id s (stateTransfer s src dst amt hDstFit) := by
  intro k hk
  have hNeSrc : k ≠ src := fun h => hSrcNotPool (h ▸ hk)
  by_cases hDst : k = dst
  · subst hDst
    refine ⟨by simp [stateTransfer, hNeSrc, hk], by simp [stateTransfer, hNeSrc], ?_⟩
    simp [stateTransfer, hNeSrc]
  · simp [stateTransfer, hNeSrc, hDst, hk]

private theorem transferEffect_stateTransfer (s : PhysicalAccountState24)
    (src dst : solana_account_info.AccountInfo) (amt : U64)
    (hNe : src.key ≠ dst.key)
    (hSrcLe : amt.val ≤ (s src.key).copied_lamports.val)
    (hDstFit : (s dst.key).copied_lamports.val + amt.val ≤ U64.max) :
    TransferLamportsEffect24 s (stateTransfer s src.key dst.key amt hDstFit) src dst amt := by
  have hDstNeSrc : dst.key ≠ src.key := hNe.symm
  refine ⟨hNe, hSrcLe, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [stateTransfer]
  · simp [stateTransfer]
  · simp [stateTransfer]; omega
  · simp [stateTransfer, hDstNeSrc]
  · simp [stateTransfer, hDstNeSrc]
  · simp [stateTransfer, hDstNeSrc]
  · intro k hks hkd; simp [stateTransfer, hks, hkd]

/-- Concrete checkpoint #0 struct (`sequence = 0`, `lane_sequences = [1, 0, ..., 0]`,
`global_root = arrayOfDigest24 payout250_pub.anchorRoot`). -/
def payout250_ck0 : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24 := {
  master := payout250_master_id_bytes,
  deployment_domain := payout250_dep_domain,
  sequence := 0#u64,
  global_root := arrayOfDigest24 payout250_pub.anchorRoot,
  lane_sequences := Array.make 8#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64],
  bump := 240#u8 }

/-- Concrete checkpoint #1 struct (`sequence = 1`, `lane_sequences = [2, 0, ..., 0]`,
distinct from `payout250_ck0` at sequence offset `72..80`). -/
def payout250_ck1 : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24 := {
  master := payout250_master_id_bytes,
  deployment_domain := payout250_dep_domain,
  sequence := 1#u64,
  global_root := arrayOfDigest24 payout250_pub.anchorRoot,
  lane_sequences := Array.make 8#usize [2#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64],
  bump := 239#u8 }

private theorem payout250_master_id_ne_zero :
    payout250_master_id_bytes ≠ Array.repeat 32#usize 0#u8 := by
  intro h
  have h0 := congrArg (fun x : Array U8 32#usize => x.val[0]?) h
  simp [payout250_master_id_bytes, Array.repeat] at h0

private theorem payout250_dep_domain_ne_zero :
    payout250_dep_domain ≠ Array.repeat 32#usize 0#u8 := by
  intro h
  have h0 := congrArg (fun x : Array U8 32#usize => x.val[0]?) h
  simp [payout250_dep_domain, Array.repeat] at h0

/-- Exact `200`-byte checkpoint #0 image produced by frozen `d9243c1d` `encode_checkpoint_24`. -/
noncomputable def payout250_ck0_bytes : Array U8 200#usize :=
  Classical.choose (checkpoint24_encode_decode_roundtrip payout250_ck0
    payout250_master_id_ne_zero payout250_dep_domain_ne_zero
    (arrayOfDigest24_canonical payout250_pub.anchorRoot))

theorem payout250_ck0_encode_decode :
    pair_forest_w24.encode_checkpoint_24 payout250_ck0 = .ok payout250_ck0_bytes ∧
    aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode (Array.to_slice payout250_ck0_bytes) =
      .ok (.Ok payout250_ck0) :=
  Classical.choose_spec (checkpoint24_encode_decode_roundtrip payout250_ck0
    payout250_master_id_ne_zero payout250_dep_domain_ne_zero
    (arrayOfDigest24_canonical payout250_pub.anchorRoot))

/-- Exact `200`-byte checkpoint #1 image produced by frozen `d9243c1d` `encode_checkpoint_24`. -/
noncomputable def payout250_ck1_bytes : Array U8 200#usize :=
  Classical.choose (checkpoint24_encode_decode_roundtrip payout250_ck1
    payout250_master_id_ne_zero payout250_dep_domain_ne_zero
    (arrayOfDigest24_canonical payout250_pub.anchorRoot))

theorem payout250_ck1_encode_decode :
    pair_forest_w24.encode_checkpoint_24 payout250_ck1 = .ok payout250_ck1_bytes ∧
    aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode (Array.to_slice payout250_ck1_bytes) =
      .ok (.Ok payout250_ck1) :=
  Classical.choose_spec (checkpoint24_encode_decode_roundtrip payout250_ck1
    payout250_master_id_ne_zero payout250_dep_domain_ne_zero
    (arrayOfDigest24_canonical payout250_pub.anchorRoot))

theorem payout250_ck0_ne_ck1 : payout250_ck0_bytes ≠ payout250_ck1_bytes :=
  checkpoint24_encode_ne_of_seq_ne payout250_ck0_encode_decode.2 payout250_ck1_encode_decode.2 (by decide)

/-! ## 8. Full Whole-Structure Inhabitation of `NarrowSdkPayoutExecution24` WITH Two-Checkpoint Extension -/

/-- Convenience projections from an injective 17-key table `keys : Fin 17 → Pubkey`:
`0 = vault`, `1 = master`, `2 = depositor`, `3..10 = lanes 0..7`, `11 = page0`,
`12 = ck0`, `13 = ck1`, `14 = marker`, `15 = recipient`, `16 = fee`. -/
def payout250Lanes (keys : Fin 17 → solana_pubkey.Pubkey) : Fin 8 → solana_pubkey.Pubkey :=
  fun l => keys ⟨3 + l.val, by omega⟩

theorem payout250GenesisKeysDistinct_of_inj
    (keys : Fin 17 → solana_pubkey.Pubkey) (hInj : Function.Injective keys) :
    Payout250GenesisKeysDistinct (keys 1) (keys 0) (keys 2) (payout250Lanes keys) where
  masterNeVault := fun h => absurd (hInj h) (by decide)
  depositorNeVault := fun h => absurd (hInj h) (by decide)
  depositorNeMaster := fun h => absurd (hInj h) (by decide)
  laneNeVault := fun l h => by have := congrArg Fin.val (hInj h); dsimp [payout250Lanes] at this; omega
  laneNeMaster := fun l h => by have := congrArg Fin.val (hInj h); dsimp [payout250Lanes] at this; omega
  laneNeDepositor := fun l h => by have := congrArg Fin.val (hInj h); dsimp [payout250Lanes] at this; omega
  lanesInj := fun a b h => by
    have hv := congrArg Fin.val (hInj h); dsimp [payout250Lanes] at hv
    exact Fin.ext (by omega)

/-- **Unconditional 13-state physical chain for `250 + 37` payout PLUS two-checkpoint extension**
(standard axioms + `solana_pubkey.Pubkey` ONLY; ZERO opaque SDK axioms):
starting from genuinely initialised `payout250_s0` on 17 pairwise-distinct keys, constructs all
13 physical states `s0 → sPagePrep → sDepSettled → s1 → sCkCreated → sCkMid → s2 → sMarkerPrep
→ sTermSettled → s3 → sCk1Created → sCk1Mid → s4` and proves live `d9243c1d` decoding of
`master0`/`lane0..7` in `s0`, `master0` in `s1`, `master1`/`ck0` in `s2`, `master1`/`ck0` +
occupied marker + `713,890,880`-lamport vault in `s3`, and `master2`/`ck0`/`ck1` with
`bytesAt s4 ck0Key ≠ bytesAt s4 ck1Key` in `s4`, together with all 5 `AtomPoolOwnerWriteRow24`
rows, `MarkerShape`, and both per-call `CkCallWriteLinks24` / `CkCallHistory24` pairs. -/
theorem payout250_two_checkpoint_state_chain_unconditional
    (program_id system : solana_pubkey.Pubkey) (hPoolNeSys : program_id ≠ system)
    (keys : Fin 17 → solana_pubkey.Pubkey) (hInj : Function.Injective keys)
    (lane0Dep lane0Term : Array U8 928#usize)
    (nfBytes : Array U8 40#usize)
    (wDep wTerm : pair_forest_w24.RootPageWrite24)
    (cC0 mC0 cC1 mC1 : solana_account_info.AccountInfo)
    (hc0Key : cC0.key = keys 12) (hm0Key : mC0.key = keys 1)
    (hc1Key : cC1.key = keys 13) (hm1Key : mC1.key = keys 1)
    (aQ0 aQ1 : Slice solana_account_info.AccountInfo)
    (haQ0 : ∀ c, Slice.index_usize aQ0 1#usize = .ok c → c.key = keys 12)
    (haQ1 : ∀ c, Slice.index_usize aQ1 1#usize = .ok c → c.key = keys 13) :
    let s0 := payout250_s0 program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys)
    ∃ (sPagePrep sDepSettled s1 sCkCreated sCkMid s2
       sMarkerPrep sTermSettled s3 sCk1Created sCk1Mid s4 : PhysicalAccountState24),
      -- Live `d9243c1d` decoding of genesis `s0`
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 (bytesAt s0 (keys 1)) =
        .ok (.Ok payout250_init_master) ∧
      (∀ l : Fin 8, aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode
        (bytesAt s0 (payout250Lanes keys l)) = .ok (.Ok (payout250_init_lane l))) ∧
      -- All 5 `AtomPoolOwnerWriteRow24` transitions
      AtomPoolOwnerWriteRow24 program_id s0 sPagePrep ∧
      AtomPoolOwnerWriteRow24 program_id sPagePrep sDepSettled ∧
      AtomPoolOwnerWriteRow24 program_id s1 sCkCreated ∧
      AtomPoolOwnerWriteRow24 program_id s2 sMarkerPrep ∧
      AtomPoolOwnerWriteRow24 program_id s3 sCk1Created ∧
      -- Live `d9243c1d` decoding across `s1`, `s2`, `s3`, `s4`
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 (bytesAt s1 (keys 1)) =
        .ok (.Ok payout250_init_master) ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 (bytesAt s2 (keys 1)) =
        .ok (.Ok payout250_master1) ∧
      aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode (bytesAt s2 (keys 12)) =
        .ok (.Ok payout250_ck0) ∧
      MarkerShape program_id (keys 14) sMarkerPrep ∧
      (sTermSettled (keys 0)).copied_lamports = 713890880#u64 ∧
      MarkerOccupied24 program_id s3 (keys 14) ∧
      (s3 (keys 0)).copied_lamports = 713890880#u64 ∧
      -- Simultaneous two-checkpoint state `s4`: both `ck0` and `ck1` live-decode and are distinct
      CkCallWriteLinks24 sCkCreated sCkMid s2 cC0 mC0 payout250_ck0_bytes payout250_master1_bytes ∧
      CkCallHistory24 s2 aQ0 payout250_ck0_bytes ∧
      CkCallWriteLinks24 sCk1Created sCk1Mid s4 cC1 mC1 payout250_ck1_bytes payout250_master2_bytes ∧
      CkCallHistory24 s4 aQ1 payout250_ck1_bytes ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 (bytesAt s4 (keys 1)) =
        .ok (.Ok payout250_master2) ∧
      aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode (bytesAt s4 (keys 12)) =
        .ok (.Ok payout250_ck0) ∧
      aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode (bytesAt s4 (keys 13)) =
        .ok (.Ok payout250_ck1) ∧
      bytesAt s4 (keys 12) ≠ bytesAt s4 (keys 13) := by
  dsimp only
  have hDist := payout250GenesisKeysDistinct_of_inj keys hInj
  have hKNe : ∀ i j : Fin 17, i ≠ j → keys i ≠ keys j := fun i j hij h => hij (hInj h)
  have hLNe : ∀ (l : Fin 8) (j : Fin 17), j.val ≠ 3 + l.val → keys j ≠ payout250Lanes keys l := by
    intro l j hj h; have := congrArg Fin.val (hInj h); dsimp [payout250Lanes] at this; omega
  set s0 := payout250_s0 program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys)
  -- Helper: ownership in `s0` of keys outside `vault, master, lanes 0..7` is `system`
  have hS0Sys : ∀ j : Fin 17, j = 2 ∨ 11 ≤ j.val → (s0 (keys j)).copied_owner = system := by
    intro j hj
    have h0 : keys j ≠ keys 0 := hKNe j 0 (by omega)
    have h1 : keys j ≠ keys 1 := hKNe j 1 (by omega)
    have hL : ∀ l : Fin 8, keys j ≠ payout250Lanes keys l := fun l => hLNe l j (by omega)
    by_cases h2 : j = 2
    · subst h2; exact (payout250_s0_depositor_funded program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys) hDist).1
    · have hNe2 : keys j ≠ keys 2 := hKNe j 2 h2
      simp [s0, payout250_s0, h0, h1, hL, hNe2]
  -- 1. `s0 → sPagePrep → sDepSettled → s1`
  let sPagePrep := stateAllocPda s0 program_id (keys 2) (keys 11) 20000000#u64 2618#usize
  have hDepFit : (sPagePrep (keys 0)).copied_lamports.val + (1000000000#u64).val ≤ U64.max := by
    have hV : (sPagePrep (keys 0)).copied_lamports = 890880#u64 := by
      simp [sPagePrep, stateAllocPda, hKNe 0 11 (by decide), hKNe 0 2 (by decide), s0, payout250_s0]
    rw [hV]; scalar_tac
  let sDepSettled := stateTransfer sPagePrep (keys 2) (keys 0) 1000000000#u64 hDepFit
  let sDepLane := stateWrite sDepSettled (keys 3) 0 (Array.to_slice lane0Dep)
  let s1 := statePageWrite sDepLane (keys 11) wDep
  -- 2. `s1 → sCkCreated → sCkMid → s2`
  let sCkCreated := stateAllocPda s1 program_id (keys 2) (keys 12) 2282880#u64 200#usize
  let sCkMid := stateWrite sCkCreated (keys 12) 0 (Array.to_slice payout250_ck0_bytes)
  let s2 := stateWrite sCkMid (keys 1) 0 (Array.to_slice payout250_master1_bytes)
  -- 3. `s2 → sMarkerPrep → sTermMid → sTermSettled → s3`
  let sMarkerPrep := stateAllocPda s2 program_id (keys 2) (keys 14) 1224960#u64 48#usize
  have hRecFit : (sMarkerPrep (keys 15)).copied_lamports.val + (250000000#u64).val ≤ U64.max := by
    have hR : (sMarkerPrep (keys 15)).copied_lamports = 0#u64 := by
      simp [sMarkerPrep, stateAllocPda, s2, sCkMid, sCkCreated, s1, sDepLane, sDepSettled, sPagePrep,
        stateWrite_ne, statePageWrite_ne, stateTransfer,
        hKNe 15 14 (by decide), hKNe 15 2 (by decide), hKNe 15 1 (by decide), hKNe 15 12 (by decide),
        hKNe 15 11 (by decide), hKNe 15 3 (by decide), hKNe 15 0 (by decide),
        s0, payout250_s0, hLNe _ 15 (by omega)]
    rw [hR]; scalar_tac
  let sTermMid := stateTransfer sMarkerPrep (keys 0) (keys 15) 250000000#u64 hRecFit
  have hFeeFit : (sTermMid (keys 16)).copied_lamports.val + (37000000#u64).val ≤ U64.max := by
    have hF : (sTermMid (keys 16)).copied_lamports = 0#u64 := by
      simp [sTermMid, sMarkerPrep, stateAllocPda, s2, sCkMid, sCkCreated, s1, sDepLane, sDepSettled, sPagePrep,
        stateWrite_ne, statePageWrite_ne, stateTransfer,
        hKNe 16 15 (by decide), hKNe 16 14 (by decide), hKNe 16 2 (by decide), hKNe 16 1 (by decide),
        hKNe 16 12 (by decide), hKNe 16 11 (by decide), hKNe 16 3 (by decide), hKNe 16 0 (by decide),
        s0, payout250_s0, hLNe _ 16 (by omega)]
    rw [hF]; scalar_tac
  let sTermSettled := stateTransfer sTermMid (keys 0) (keys 16) 37000000#u64 hFeeFit
  let sTermLane := stateWrite sTermSettled (keys 3) 0 (Array.to_slice lane0Term)
  let sTermPage := statePageWrite sTermLane (keys 11) wTerm
  let s3 := stateWrite sTermPage (keys 14) 0 (markerImageSlice nfBytes)
  -- 4. `s3 → sCk1Created → sCk1Mid → s4`
  let sCk1Created := stateAllocPda s3 program_id (keys 2) (keys 13) 2282880#u64 200#usize
  let sCk1Mid := stateWrite sCk1Created (keys 13) 0 (Array.to_slice payout250_ck1_bytes)
  let s4 := stateWrite sCk1Mid (keys 1) 0 (Array.to_slice payout250_master2_bytes)
  -- Key preservation facts
  have hPayerOwnS1 : (s1 (keys 2)).copied_owner = system := by
    rw [show s1 (keys 2) = sDepSettled (keys 2) by
          rw [show s1 = statePageWrite sDepLane (keys 11) wDep from rfl,
              statePageWrite_ne _ _ _ _ (hKNe 2 11 (by decide)),
              show sDepLane = stateWrite sDepSettled (keys 3) 0 (Array.to_slice lane0Dep) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 2 3 (by decide))]]
    simp [sDepSettled, stateTransfer, sPagePrep, stateAllocPda, hKNe 2 11 (by decide), hS0Sys 2 (.inl rfl)]
  have hCk0OwnS1 : (s1 (keys 12)).copied_owner = system := by
    rw [show s1 (keys 12) = sDepSettled (keys 12) by
          rw [show s1 = statePageWrite sDepLane (keys 11) wDep from rfl,
              statePageWrite_ne _ _ _ _ (hKNe 12 11 (by decide)),
              show sDepLane = stateWrite sDepSettled (keys 3) 0 (Array.to_slice lane0Dep) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 12 3 (by decide))]]
    simp [sDepSettled, stateTransfer, sPagePrep, stateAllocPda, hKNe 12 2 (by decide), hKNe 12 0 (by decide),
      hKNe 12 11 (by decide), hS0Sys 12 (.inr (by decide))]
  have hPayerOwnS2 : (s2 (keys 2)).copied_owner = system := by
    simp [s2, sCkMid, stateWrite_owner, sCkCreated, stateAllocPda, hKNe 2 12 (by decide), hPayerOwnS1]
  have hMkOwnS2 : (s2 (keys 14)).copied_owner = system := by
    rw [show s2 (keys 14) = s1 (keys 14) by
          simp [s2, sCkMid, sCkCreated, stateWrite_ne, stateAllocPda,
            hKNe 14 1 (by decide), hKNe 14 12 (by decide), hKNe 14 2 (by decide)]]
    rw [show s1 (keys 14) = sDepSettled (keys 14) by
          rw [show s1 = statePageWrite sDepLane (keys 11) wDep from rfl,
              statePageWrite_ne _ _ _ _ (hKNe 14 11 (by decide)),
              show sDepLane = stateWrite sDepSettled (keys 3) 0 (Array.to_slice lane0Dep) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 14 3 (by decide))]]
    simp [sDepSettled, stateTransfer, sPagePrep, stateAllocPda, hKNe 14 2 (by decide), hKNe 14 0 (by decide),
      hKNe 14 11 (by decide), hS0Sys 14 (.inr (by decide))]
  have hPayerOwnS3 : (s3 (keys 2)).copied_owner = system := by
    rw [show s3 (keys 2) = sTermSettled (keys 2) by
          rw [show s3 = stateWrite sTermPage (keys 14) 0 (markerImageSlice nfBytes) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 2 14 (by decide)),
              show sTermPage = statePageWrite sTermLane (keys 11) wTerm from rfl,
              statePageWrite_ne _ _ _ _ (hKNe 2 11 (by decide)),
              show sTermLane = stateWrite sTermSettled (keys 3) 0 (Array.to_slice lane0Term) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 2 3 (by decide))]]
    simp [sTermSettled, sTermMid, stateTransfer, sMarkerPrep, stateAllocPda,
      hKNe 2 0 (by decide), hKNe 2 16 (by decide), hKNe 2 15 (by decide), hKNe 2 14 (by decide), hPayerOwnS2]
  have hCk1OwnS3 : (s3 (keys 13)).copied_owner = system := by
    rw [show s3 (keys 13) = s2 (keys 13) by
          rw [show s3 = stateWrite sTermPage (keys 14) 0 (markerImageSlice nfBytes) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 13 14 (by decide)),
              show sTermPage = statePageWrite sTermLane (keys 11) wTerm from rfl,
              statePageWrite_ne _ _ _ _ (hKNe 13 11 (by decide)),
              show sTermLane = stateWrite sTermSettled (keys 3) 0 (Array.to_slice lane0Term) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 13 3 (by decide))]
          simp [sTermSettled, sTermMid, stateTransfer, sMarkerPrep, stateAllocPda,
            hKNe 13 0 (by decide), hKNe 13 16 (by decide), hKNe 13 15 (by decide),
            hKNe 13 14 (by decide), hKNe 13 2 (by decide)]]
    rw [show s2 (keys 13) = s1 (keys 13) by
          simp [s2, sCkMid, sCkCreated, stateWrite_ne, stateAllocPda,
            hKNe 13 1 (by decide), hKNe 13 12 (by decide), hKNe 13 2 (by decide)]]
    rw [show s1 (keys 13) = sDepSettled (keys 13) by
          rw [show s1 = statePageWrite sDepLane (keys 11) wDep from rfl,
              statePageWrite_ne _ _ _ _ (hKNe 13 11 (by decide)),
              show sDepLane = stateWrite sDepSettled (keys 3) 0 (Array.to_slice lane0Dep) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 13 3 (by decide))]]
    simp [sDepSettled, stateTransfer, sPagePrep, stateAllocPda, hKNe 13 2 (by decide), hKNe 13 0 (by decide),
      hKNe 13 11 (by decide), hS0Sys 13 (.inr (by decide))]
  have hMasterS1 : s1 (keys 1) = s0 (keys 1) := by
    rw [show s1 = statePageWrite sDepLane (keys 11) wDep from rfl,
        statePageWrite_ne _ _ _ _ (hKNe 1 11 (by decide)),
        show sDepLane = stateWrite sDepSettled (keys 3) 0 (Array.to_slice lane0Dep) from rfl,
        stateWrite_ne _ _ _ _ _ (hKNe 1 3 (by decide))]
    simp [sDepSettled, stateTransfer, sPagePrep, stateAllocPda,
      hKNe 1 2 (by decide), hKNe 1 0 (by decide), hKNe 1 11 (by decide)]
  have hMasterBytesS1 : bytesAt s1 (keys 1) = Array.to_slice payout250_master0_bytes := by
    simp only [bytesAt, hMasterS1]
    exact payout250_s0_master_bytes program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys) hDist
  have hMasterLenCkMid : (sCkMid (keys 1)).copied_data.val.length = 384 := by
    have hEq : sCkMid (keys 1) = s1 (keys 1) := by
      simp [sCkMid, stateWrite_ne, sCkCreated, stateAllocPda,
        hKNe 1 12 (by decide), hKNe 1 2 (by decide)]
    rw [hEq, hMasterS1]
    have hB := payout250_s0_master_bytes program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys) hDist
    have hL := congrArg (fun x : Slice U8 => x.val.length) hB
    simpa [bytesAt, Array.to_slice] using hL
  have hCk0BytesS2 : bytesAt s2 (keys 12) = Array.to_slice payout250_ck0_bytes := by
    have hS2 : s2 (keys 12) = sCkMid (keys 12) := stateWrite_ne sCkMid (keys 1) (keys 12) 0 _ (hKNe 12 1 (by decide))
    rw [show bytesAt s2 (keys 12) = bytesAt sCkMid (keys 12) by simp [bytesAt, hS2]]
    exact stateWrite_full_bytes sCkCreated (keys 12) (Array.to_slice payout250_ck0_bytes)
      (by simp only [sCkCreated, stateAllocPda, ↓reduceIte, into_vec_repeat_len]; simp [Array.to_slice])
  have hMasterBytesS2 : bytesAt s2 (keys 1) = Array.to_slice payout250_master1_bytes :=
    stateWrite_full_bytes sCkMid (keys 1) (Array.to_slice payout250_master1_bytes)
      (by rw [hMasterLenCkMid]; simp [Array.to_slice])
  have hMasterS3 : s3 (keys 1) = s2 (keys 1) := by
    rw [show s3 = stateWrite sTermPage (keys 14) 0 (markerImageSlice nfBytes) from rfl,
        stateWrite_ne _ _ _ _ _ (hKNe 1 14 (by decide)),
        show sTermPage = statePageWrite sTermLane (keys 11) wTerm from rfl,
        statePageWrite_ne _ _ _ _ (hKNe 1 11 (by decide)),
        show sTermLane = stateWrite sTermSettled (keys 3) 0 (Array.to_slice lane0Term) from rfl,
        stateWrite_ne _ _ _ _ _ (hKNe 1 3 (by decide))]
    simp [sTermSettled, sTermMid, stateTransfer, sMarkerPrep, stateAllocPda,
      hKNe 1 0 (by decide), hKNe 1 16 (by decide), hKNe 1 15 (by decide),
      hKNe 1 14 (by decide), hKNe 1 2 (by decide)]
  have hCk0S4 : s4 (keys 12) = s2 (keys 12) := by
    rw [show s4 = stateWrite sCk1Mid (keys 1) 0 (Array.to_slice payout250_master2_bytes) from rfl,
        stateWrite_ne _ _ _ _ _ (hKNe 12 1 (by decide)),
        show sCk1Mid = stateWrite sCk1Created (keys 13) 0 (Array.to_slice payout250_ck1_bytes) from rfl,
        stateWrite_ne _ _ _ _ _ (hKNe 12 13 (by decide))]
    have hA : sCk1Created (keys 12) = s3 (keys 12) := by
      simp [sCk1Created, stateAllocPda, hKNe 12 13 (by decide), hKNe 12 2 (by decide)]
    rw [hA,
        show s3 = stateWrite sTermPage (keys 14) 0 (markerImageSlice nfBytes) from rfl,
        stateWrite_ne _ _ _ _ _ (hKNe 12 14 (by decide)),
        show sTermPage = statePageWrite sTermLane (keys 11) wTerm from rfl,
        statePageWrite_ne _ _ _ _ (hKNe 12 11 (by decide)),
        show sTermLane = stateWrite sTermSettled (keys 3) 0 (Array.to_slice lane0Term) from rfl,
        stateWrite_ne _ _ _ _ _ (hKNe 12 3 (by decide))]
    simp [sTermSettled, sTermMid, stateTransfer, sMarkerPrep, stateAllocPda,
      hKNe 12 0 (by decide), hKNe 12 16 (by decide), hKNe 12 15 (by decide),
      hKNe 12 14 (by decide), hKNe 12 2 (by decide)]
  have hCk1BytesS4 : bytesAt s4 (keys 13) = Array.to_slice payout250_ck1_bytes := by
    have hS4 : s4 (keys 13) = sCk1Mid (keys 13) := stateWrite_ne sCk1Mid (keys 1) (keys 13) 0 _ (hKNe 13 1 (by decide))
    rw [show bytesAt s4 (keys 13) = bytesAt sCk1Mid (keys 13) by simp [bytesAt, hS4]]
    exact stateWrite_full_bytes sCk1Created (keys 13) (Array.to_slice payout250_ck1_bytes)
      (by simp only [sCk1Created, stateAllocPda, ↓reduceIte, into_vec_repeat_len]; simp [Array.to_slice])
  have hMasterLenCk1Mid : (sCk1Mid (keys 1)).copied_data.val.length = 384 := by
    have hEq : sCk1Mid (keys 1) = s2 (keys 1) := by
      rw [show sCk1Mid = stateWrite sCk1Created (keys 13) 0 (Array.to_slice payout250_ck1_bytes) from rfl,
          stateWrite_ne _ _ _ _ _ (hKNe 1 13 (by decide))]
      have hA : sCk1Created (keys 1) = s3 (keys 1) := by
        simp [sCk1Created, stateAllocPda, hKNe 1 13 (by decide), hKNe 1 2 (by decide)]
      rw [hA, hMasterS3]
    rw [hEq]
    have hL := congrArg (fun x : Slice U8 => x.val.length) hMasterBytesS2
    simpa [bytesAt, Array.to_slice] using hL
  have hMasterBytesS4 : bytesAt s4 (keys 1) = Array.to_slice payout250_master2_bytes :=
    stateWrite_full_bytes sCk1Mid (keys 1) (Array.to_slice payout250_master2_bytes)
      (by rw [hMasterLenCk1Mid]; simp [Array.to_slice])
  have hVaultS3 : (s3 (keys 0)).copied_lamports = 713890880#u64 := by
    rw [show s3 = stateWrite sTermPage (keys 14) 0 (markerImageSlice nfBytes) from rfl,
        stateWrite_lamports,
        show sTermPage = statePageWrite sTermLane (keys 11) wTerm from rfl,
        statePageWrite_lamports,
        show sTermLane = stateWrite sTermSettled (keys 3) 0 (Array.to_slice lane0Term) from rfl,
        stateWrite_lamports]
    have hV2 : (sMarkerPrep (keys 0)).copied_lamports = 1000890880#u64 := by
      have hV1 : (sDepSettled (keys 0)).copied_lamports = 1000890880#u64 := by
        apply UScalar.eq_of_val_eq
        simp [sDepSettled, stateTransfer, hKNe 0 2 (by decide), sPagePrep, stateAllocPda,
          hKNe 0 11 (by decide), s0, payout250_s0]
      have hEq : (sMarkerPrep (keys 0)).copied_lamports = (sDepSettled (keys 0)).copied_lamports := by
        simp [sMarkerPrep, stateAllocPda, hKNe 0 14 (by decide), hKNe 0 2 (by decide),
          s2, sCkMid, stateWrite_lamports, sCkCreated, hKNe 0 12 (by decide),
          s1, statePageWrite_lamports, sDepLane]
      rw [hEq, hV1]
    apply UScalar.eq_of_val_eq
    simp [sTermSettled, sTermMid, stateTransfer, hV2]
  have hMkOccS3 : MarkerOccupied24 program_id s3 (keys 14) := by
    have hTP : sTermPage (keys 14) = sMarkerPrep (keys 14) := by
      rw [show sTermPage = statePageWrite sTermLane (keys 11) wTerm from rfl,
          statePageWrite_ne _ _ _ _ (hKNe 14 11 (by decide)),
          show sTermLane = stateWrite sTermSettled (keys 3) 0 (Array.to_slice lane0Term) from rfl,
          stateWrite_ne _ _ _ _ _ (hKNe 14 3 (by decide))]
      simp [sTermSettled, sTermMid, stateTransfer, hKNe 14 0 (by decide),
        hKNe 14 16 (by decide), hKNe 14 15 (by decide)]
    have hImgLen : (markerImage24Bytes nfBytes).length = 48 := markerImage24Bytes_length nfBytes
    have hS3Data : (s3 (keys 14)).copied_data.val = markerImage24Bytes nfBytes := by
      have hPreLen : (sTermPage (keys 14)).copied_data.val.length = 48 := by
        rw [hTP]; simp [sMarkerPrep, stateAllocPda, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice]
      have hW := stateWrite_data_val sTermPage (keys 14) 0 (markerImageSlice nfBytes)
        (by rw [hPreLen, markerImageSlice_val, hImgLen])
      rw [show s3 = stateWrite sTermPage (keys 14) 0 (markerImageSlice nfBytes) from rfl, hW,
          markerImageSlice_val]
      simp [spliceBytes, hPreLen, hImgLen]
    refine ⟨?_, ?_, ?_⟩
    · rw [show s3 = stateWrite sTermPage (keys 14) 0 (markerImageSlice nfBytes) from rfl,
          stateWrite_owner, hTP]; simp [sMarkerPrep, stateAllocPda]
    · rw [hS3Data, hImgLen]
    · refine ⟨0, by rw [hS3Data, hImgLen]; decide, ?_⟩
      simp only [hS3Data]
      rw [markerImage24Bytes_first_byte nfBytes]
      decide
  refine ⟨sPagePrep, sDepSettled, s1, sCkCreated, sCkMid, s2,
          sMarkerPrep, sTermSettled, s3, sCk1Created, sCk1Mid, s4,
    payout250_s0_master_decodes program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys) hDist,
    payout250_s0_lanes_decode program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys) hDist,
    atomPoolOwnerWrite_allocPda s0 program_id (keys 2) (keys 11) 20000000#u64 2618#usize
      (by rw [hS0Sys 11 (.inr (by decide))]; exact hPoolNeSys.symm)
      (by rw [hS0Sys 2 (.inl rfl)]; exact hPoolNeSys.symm),
    atomPoolOwnerWrite_depositTransfer sPagePrep program_id (keys 2) (keys 0) 1000000000#u64 hDepFit
      (by simp [sPagePrep, stateAllocPda, hKNe 2 11 (by decide), hS0Sys 2 (.inl rfl), hPoolNeSys.symm]),
    atomPoolOwnerWrite_allocPda s1 program_id (keys 2) (keys 12) 2282880#u64 200#usize
      (by rw [hCk0OwnS1]; exact hPoolNeSys.symm)
      (by rw [hPayerOwnS1]; exact hPoolNeSys.symm),
    atomPoolOwnerWrite_allocPda s2 program_id (keys 2) (keys 14) 1224960#u64 48#usize
      (by rw [hMkOwnS2]; exact hPoolNeSys.symm)
      (by rw [hPayerOwnS2]; exact hPoolNeSys.symm),
    atomPoolOwnerWrite_allocPda s3 program_id (keys 2) (keys 13) 2282880#u64 200#usize
      (by rw [hCk1OwnS3]; exact hPoolNeSys.symm)
      (by rw [hPayerOwnS3]; exact hPoolNeSys.symm),
    by rw [hMasterBytesS1]; exact payout250_master0_encode_decode.2,
    by rw [hMasterBytesS2]; exact payout250_master1_encode_decode.2,
    by rw [hCk0BytesS2]; exact payout250_ck0_encode_decode.2,
    ⟨by simp [sMarkerPrep, stateAllocPda],
     by simp [sMarkerPrep, stateAllocPda, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice]⟩,
    by rw [← hVaultS3]
       rw [show s3 = stateWrite sTermPage (keys 14) 0 (markerImageSlice nfBytes) from rfl, stateWrite_lamports,
           show sTermPage = statePageWrite sTermLane (keys 11) wTerm from rfl, statePageWrite_lamports,
           show sTermLane = stateWrite sTermSettled (keys 3) 0 (Array.to_slice lane0Term) from rfl, stateWrite_lamports],
    hMkOccS3, hVaultS3,
    ⟨by rw [show sCkMid = stateWrite sCkCreated cC0.key 0 (Array.to_slice payout250_ck0_bytes) by rw [hc0Key]]
        exact writeAt_stateWrite sCkCreated cC0 0#usize 200#usize (Array.to_slice payout250_ck0_bytes)
          (by decide) (by rw [hc0Key]; simp [sCkCreated, stateAllocPda, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice])
          (by simp [Array.to_slice]),
     by rw [show s2 = stateWrite sCkMid mC0.key 0 (Array.to_slice payout250_master1_bytes) by rw [hm0Key]]
        exact writeAt_stateWrite sCkMid mC0 0#usize 384#usize (Array.to_slice payout250_master1_bytes)
          (by decide) (by rw [hm0Key, hMasterLenCkMid]; decide) (by simp [Array.to_slice])⟩,
    fun c hc => by rw [haQ0 c hc, hCk0BytesS2],
    ⟨by rw [show sCk1Mid = stateWrite sCk1Created cC1.key 0 (Array.to_slice payout250_ck1_bytes) by rw [hc1Key]]
        exact writeAt_stateWrite sCk1Created cC1 0#usize 200#usize (Array.to_slice payout250_ck1_bytes)
          (by decide) (by rw [hc1Key]; simp [sCk1Created, stateAllocPda, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice])
          (by simp [Array.to_slice]),
     by rw [show s4 = stateWrite sCk1Mid mC1.key 0 (Array.to_slice payout250_master2_bytes) by rw [hm1Key]]
        exact writeAt_stateWrite sCk1Mid mC1 0#usize 384#usize (Array.to_slice payout250_master2_bytes)
          (by decide) (by rw [hm1Key, hMasterLenCk1Mid]; decide) (by simp [Array.to_slice])⟩,
    fun c hc => by rw [haQ1 c hc, hCk1BytesS4],
    by rw [hMasterBytesS4]; exact payout250_master2_encode_decode.2,
    by rw [show bytesAt s4 (keys 12) = bytesAt s2 (keys 12) by simp [bytesAt, hCk0S4], hCk0BytesS2]
       exact payout250_ck0_encode_decode.2,
    by rw [hCk1BytesS4]; exact payout250_ck1_encode_decode.2,
    by rw [show bytesAt s4 (keys 12) = bytesAt s2 (keys 12) by simp [bytesAt, hCk0S4], hCk0BytesS2, hCk1BytesS4]
       intro hEq
       have hVal : payout250_ck0_bytes.val = payout250_ck1_bytes.val := by
         have := congrArg (fun s : Slice U8 => s.val) hEq
         simpa [Array.to_slice] using this
       exact payout250_ck0_ne_ck1 (array_eq_of_val_eq hVal)⟩

/-- **Minimal atomic opaque-SDK outcome bundle (`Payout250OpaqueSdkRuntime`)** for inhabiting
`NarrowSdkPayoutExecution24` on initialised `payout250_s0` together with a two-checkpoint
extension (`ck0` and `ck1`).

Notice what this bundle does **NOT** assume (all constructed or proved live inside
`narrow_sdk_payout_inhabited_with_two_checkpoints`):
- ZERO physical states (`s0`, `sPagePrep`, `sDepSettled`, `s1`, `sCkCreated`, `sCkMid`, `s2`,
  `sMarkerPrep`, `sTermSettled`, `s3`, `sCk1Created`, `sCk1Mid`, `s4` are all constructed);
- ZERO `AtomPoolOwnerWriteRow24`, `WriteAt`, `PageSteps`, `DepositWrites`, `TracksLanes`,
  `CkCallWriteLinks24`, `CkCallHistory24`, `MarkerShape`, `DebitSteps`, or `TerminalWrites`;
- ZERO `load_deposit_inputs_24`, `decode_pair_forest_deposit_w24_instruction`, `classifyPoolMagic`
  for `AS2D`, `is_native_sol_identity_v1`, `decode_pool_v1_pair_forest_master_v1`,
  `encode_checkpoint_24`, `PairForestCheckpoint24.decode`, or `encode_pool_v1_pair_forest_master_v1`
  (all proved live on frozen `d9243c1d`). -/
structure Payout250OpaqueSdkRuntime
    (program_id system : solana_pubkey.Pubkey)
    (keys : Fin 17 → solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes24) (refBytes : PoolRefBytes24) (cellLamports : PoolCellLamports24)
    (rent : solana_rent.Rent) where
  hRentSysvar : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent)
  hMasterBytes : AspisV2Pool.solana_pubkey.Pubkey.to_bytes (keys 1) = .ok payout250_master_id_bytes
  hMasterPda : registry.stored_bump_address_matches
    (Array.to_slice (Array.make 3#usize [
      pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
      Array.to_slice payout250_native_mint_bytes,
      Array.to_slice (Array.make 1#usize [payout250_master_bump])]))
    program_id (keys 1) = .ok true
  hMasterAsRef : ∃ sRef,
    AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (keys 1) = .ok sRef ∧
    registry.stored_bump_address_matches
      (Array.to_slice (Array.make 4#usize [
        pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,
        sRef,
        Array.to_slice (Array.make 1#usize [0#u8]),
        Array.to_slice (Array.make 1#usize [(payout250_init_lane 0).bump])]))
      program_id (keys 3) = .ok true
  -- tx0 (`AS2D`) atomic opaque-SDK outcomes
  aD : Slice solana_account_info.AccountInfo
  mD : solana_account_info.AccountInfo
  laneAccD : solana_account_info.AccountInfo
  curPageD : solana_account_info.AccountInfo
  hMatchD : AccountsMatchState24 cellBytes cellLamports
    (payout250_s0 program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys)) aD
  hLenD : 3 ≤ aD.val.length
  hmD : Slice.index_usize aD 0#usize = .ok mD
  hlD : Slice.index_usize aD 1#usize = .ok laneAccD
  hpD : Slice.index_usize aD 2#usize = .ok curPageD
  hmDFlags : mD.key = keys 1 ∧ mD.executable = false ∧ mD.is_writable = false ∧ mD.is_signer = false
  hlDFlags : laneAccD.key = keys 3 ∧ laneAccD.executable = false ∧ laneAccD.is_writable = true ∧ laneAccD.is_signer = false
  hpDKey : curPageD.key = keys 11
  hBorrowMD : ∃ ref back s,
    AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data mD = .ok (.Ok ref, back) ∧
    AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s
  hBorrowLD : ∃ ref back s,
    AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data laneAccD = .ok (.Ok ref, back) ∧
    AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s
  nextSeqD : U64
  nextRootD : Digest24Arr
  lane0Dep : Array U8 928#usize
  hCompD : pair_forest_w24.compute_deposit_append_w24
    (keys 1) (payout250_init_lane 0) 0#u8 payout250_owner_arr 1000#u32 1#u32 =
    .ok (.Ok (nextSeqD, nextRootD, lane0Dep))
  hLane0DepTrack : ∀ lane,
    aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode (Array.to_slice lane0Dep) = .ok (.Ok lane) →
    digest24OfArray lane.tree.root = payout250_st1.laneRoots 0
  hProcD : processor.process_instruction program_id aD (Array.to_slice payout250_ixD) = .ok (.Ok ())
  modeD : pair_forest_w24.DepositPageMode24
  startD : Usize
  expectedD : Usize
  pageD : Usize
  sliceD : Slice solana_account_info.AccountInfo
  plan0D : pair_forest_w24.DepositTransferPlan24
  lenD : Option Usize
  updD : Option U64
  planD : vault.NativeDepositTransferPlanV1
  wDep : pair_forest_w24.RootPageWrite24
  hSelD : pair_forest_w24.select_deposit_page_mode_24 program_id aD laneAccD curPageD
    (payout250_init_lane 0) nextSeqD true = .ok (.Ok (modeD, startD, expectedD))
  hRangeD : nativeRange aD startD = .ok sliceD
  hPlan0D : pair_forest_w24.plan_deposit_transfer_24 program_id aD
    { amount := 1000#u32, master := payout250_init_master, lane := payout250_init_lane 0,
      next_seq := nextSeqD, next_root := nextRootD, next_lane_image := lane0Dep }
    startD expectedD true rent = .ok (.Ok plan0D)
  hPrepPageD : pair_forest_w24.prepare_deposit_writable_page_24 rt program_id aD laneAccD curPageD
    modeD true startD rent () = .ok (.Ok (pageD, lenD, updD), ())
  hAdjD : pair_forest_w24.adjust_deposit_transfer_plan_24 plan0D updD = .ok (.Ok (.Native planD))
  hVaultSliceD : ∀ v, Slice.index_usize sliceD 1#usize = .ok v → v.key = keys 0
  hPlanDVault : planD.vault = keys 0
  hNativeCopyReadback : ∀ v back src dest,
    vault.exact_native_deposit_transfer_account_infos_v1 sliceD = .ok (.Ok v, back) →
    rt.invoke_copy_two_v1 () planD.instruction (Array.to_slice v) 0#usize 1#usize = .ok (.Ok (src, dest), ()) →
    dest = { copied_owner := program_id, copied_lamports := 1000890880#u64, copied_data := alloc.vec.Vec.new U8 }
  hPageWriteD : ∃ eD,
    pair_forest_w24.deposit_page_write_24 modeD pageD (keys 3) (payout250_init_lane 0).tree.root nextRootD nextSeqD =
      .ok (.Ok (2#usize, wDep, eD))
  hPageWriteDApp : ∀ start b count, wDep = .AppendOne start b count → start.val + 40 ≤ 2618 ∧ start.val + 40 < 2 ^ 32
  -- tx1 (`AS2C #0`) atomic opaque-SDK outcomes
  aC : Slice solana_account_info.AccountInfo
  ixC : Slice U8
  mC : solana_account_info.AccountInfo
  cC : solana_account_info.AccountInfo
  lanesC : Slice solana_account_info.AccountInfo
  hProcC : processor.process_instruction program_id aC ixC = .ok (.Ok ())
  hMagicC : classifyPoolMagic ixC = .as2c
  hmC : Slice.index_usize aC 0#usize = .ok mC
  hcC : Slice.index_usize aC 9#usize = .ok cC
  hmCKey : mC.key = keys 1
  hcCKey : cC.key = keys 12
  hRangeC : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo) aC
    { start := 1#usize, «end» := 9#usize } = .ok lanesC
  hLanesCKeys : ∀ (l : Fin 8) (idx : Usize) (ai : solana_account_info.AccountInfo),
    idx.val = l.val → Slice.index_usize lanesC idx = .ok ai → ai.key = payout250Lanes keys l
  hReadC : pair_forest_w24.read_checkpoint_lanes_w24 program_id (keys 1) payout250_init_master lanesC =
    .ok (.Ok (payout250_ck0.global_root, payout250_ck0.lane_sequences))
  hPdaC : ∃ addrC, pair_forest.pool_v1_pair_forest_checkpoint_address program_id (keys 1) 0#u64 =
    .ok (addrC, payout250_ck0.bump)
  -- tx2 (`ASQ2` 250 + 37) atomic opaque-SDK outcomes
  aQ : Slice solana_account_info.AccountInfo
  ixQ : Slice U8
  hProcQ : processor.process_instruction program_id aQ ixQ = .ok (.Ok ())
  hMagicQ : classifyPoolMagic ixQ = .asq2
  mQ : solana_account_info.AccountInfo
  laneAccQ : solana_account_info.AccountInfo
  pageAccQ : solana_account_info.AccountInfo
  markerQ : solana_account_info.AccountInfo
  nQ : Usize
  reqBytesQ : Slice U8
  hintsSliceQ : Slice U8
  b0Q : U8
  b1Q : U8
  b2Q : U8
  b3Q : U8
  reqQ : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24
  masterQ : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1
  laneQ : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24
  feeAmtQ : U32
  hasFeeQ : Bool
  layoutQ : pair_forest_w24.SpendLayout24
  wPlanQ : vault.NativeWithdrawalTransferPlanV1
  fPlanQ : vault.NativeWithdrawalTransferPlanV1
  nfQ : Digest24Arr
  nfBytesQ : Array U8 40#usize
  retBytesQ : Slice U8
  bytesQ : Array U8 928#usize
  rootQ : Digest24Arr
  iQ : U64
  wTerm : pair_forest_w24.RootPageWrite24
  hReqLenQ : aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES = .ok nQ
  hmQ : Slice.index_usize aQ 0#usize = .ok mQ
  hmQKey : mQ.key = keys 1
  hcQKey : ∀ c, Slice.index_usize aQ 1#usize = .ok c → c.key = keys 12
  hlQ : Slice.index_usize aQ 2#usize = .ok laneAccQ
  hlQKey : laneAccQ.key = keys 3
  hpQ : Slice.index_usize aQ 3#usize = .ok pageAccQ
  hpQKey : pageAccQ.key = keys 11
  hSliceQ : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) ixQ { «end» := nQ } =
    .ok reqBytesQ
  hHintsQ : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) ixQ { start := nQ } =
    .ok hintsSliceQ
  hb0Q : Slice.index_usize hintsSliceQ 0#usize = .ok b0Q
  hb1Q : Slice.index_usize hintsSliceQ 1#usize = .ok b1Q
  hb2Q : Slice.index_usize hintsSliceQ 2#usize = .ok b2Q
  hb3Q : Slice.index_usize hintsSliceQ 3#usize = .ok b3Q
  hDecQ : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode reqBytesQ = .ok (.Ok reqQ)
  hInputsQ : pair_forest_w24.decode_and_validate_inputs_w24 program_id aQ reqQ = .ok (.Ok (masterQ, laneQ))
  hWdQ : pair_forest_w24.is_withdrawal_24 reqQ.payment = .ok true
  hFeeAmtQ : aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount reqQ.payment = .ok feeAmtQ
  hHasFeeQ : pair_forest_w24.validate_terminal_fee_and_hints_w24 true feeAmtQ b2Q b3Q = .ok (.Ok hasFeeQ)
  hNatQ : vault.is_native_sol_identity_v1 masterQ.identity = .ok true
  hLayoutQ : pair_forest_w24.plan_spend_layout_w24 program_id aQ laneQ true hasFeeQ true b0Q b1Q =
    .ok (.Ok layoutQ)
  hMkQ : Slice.index_usize aQ layoutQ.marker_index = .ok markerQ
  hMkQKey : markerQ.key = keys 14
  hPlanQ : pair_forest_w24.plan_custody_transfers_w24 program_id aQ mQ masterQ reqQ layoutQ.token_start
    { vault_authority := b2Q, vault_token_account := b3Q } true rent =
    .ok (.Ok (some (.Native wPlanQ), some (.Native fPlanQ)))
  hWPlanAmt : wPlanQ.amount = 250000000#u64
  hFPlanAmt : fPlanQ.amount = 37000000#u64
  hVaultQ : ∀ v, Slice.index_usize aQ layoutQ.token_start = .ok v → v.key = keys 0
  hRecipQ : ∀ r, Slice.index_usize aQ (Std.Usize.wrapping_add layoutQ.token_start 1#usize) = .ok r → r.key = keys 15
  hFeeQ : ∀ f, Slice.index_usize aQ (Std.Usize.wrapping_add layoutQ.token_start 2#usize) = .ok f → f.key = keys 16
  hNfQ : aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier reqQ.payment = .ok nfQ
  hEncNfQ : aspis_statement.poseidon24.encode_digest24_canonical nfQ = .ok nfBytesQ
  hVerCpiQ : TerminalVerifierCpiReturn24 aQ reqBytesQ layoutQ retBytesQ
  hVerRetQ : pair_forest_w24.verify_return_data_w24 reqQ mQ.key laneQ retBytesQ = .ok (.Ok (bytesQ, rootQ, iQ))
  hTermParams :
    reqQ.output_lane.val = 0 ∧
    reqQ.checkpoint_sequence = 0#u64 ∧
    (∀ fit : PaymentFits reqQ.payment, poolPayment reqQ.payment fit = payout250_pub) ∧
    nfToBytesCanonical24 (digest24OfArray nfQ) = nfBytesQ
  hPageWriteQ : ∃ eQ,
    pair_forest_w24.terminal_page_write_24 layoutQ.page (keys 3) laneQ.tree.root rootQ iQ =
      .ok (.Ok (3#usize, wTerm, eQ))
  hPageWriteQApp : ∀ start b count, wTerm = .AppendOne start b count → start.val + 40 ≤ 2618 ∧ start.val + 40 < 2 ^ 32
  -- Account-slice state matches at constructed `s1` and `s2` (for opaque `AccountInfo` handles `aC`, `aQ`)
  hMatchC :
    let s0 := payout250_s0 program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys)
    let sPagePrep := stateAllocPda s0 program_id (keys 2) (keys 11) 20000000#u64 2618#usize
    ∀ hDepFit,
      let sDepSettled := stateTransfer sPagePrep (keys 2) (keys 0) 1000000000#u64 hDepFit
      let s1 := statePageWrite (stateWrite sDepSettled (keys 3) 0 (Array.to_slice lane0Dep)) (keys 11) wDep
      AccountsMatchState24 cellBytes cellLamports s1 aC
  hMatchQ :
    let s0 := payout250_s0 program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys)
    let sPagePrep := stateAllocPda s0 program_id (keys 2) (keys 11) 20000000#u64 2618#usize
    ∀ hDepFit,
      let sDepSettled := stateTransfer sPagePrep (keys 2) (keys 0) 1000000000#u64 hDepFit
      let s1 := statePageWrite (stateWrite sDepSettled (keys 3) 0 (Array.to_slice lane0Dep)) (keys 11) wDep
      let sCkCreated := stateAllocPda s1 program_id (keys 2) (keys 12) 2282880#u64 200#usize
      let sCkMid := stateWrite sCkCreated (keys 12) 0 (Array.to_slice payout250_ck0_bytes)
      let s2 := stateWrite sCkMid (keys 1) 0 (Array.to_slice payout250_master1_bytes)
      AccountsMatchState24 cellBytes cellLamports s2 aQ
  -- Second checkpoint (`AS2C #1`) account handles on the SAME runtime
  cC1 : solana_account_info.AccountInfo
  mC1 : solana_account_info.AccountInfo
  hcC1Key : cC1.key = keys 13
  hmC1Key : mC1.key = keys 1
  aQ1 : Slice solana_account_info.AccountInfo
  hcQ1Key : ∀ c, Slice.index_usize aQ1 1#usize = .ok c → c.key = keys 13
  hWriteCk1 : ∃ len1,
    pair_forest_w24.write_checkpoint_accounts_24 cC1 mC1 len1 payout250_ck1_bytes payout250_master2_bytes =
      .ok (.Ok ())

/-- **Whole-structure inhabitation of `NarrowSdkPayoutExecution24` on initialised `payout250_s0`
INCLUDING a simultaneous two-checkpoint extension**:
constructs an explicit inhabitant `exec : NarrowSdkPayoutExecution24` on `payout250_s0` (proving
`hLoadD`, `hDecD`, `hMagicD`, `hNativeD`, `hDecMC`, `hEncC`, `hMasterImgC`, `DepositWrites`,
`TracksLanes`, `CkCallWriteLinks24`, `CkCallHistory24`, `MarkerShape`, `DebitSteps`,
`TerminalWrites`, and all `AtomPoolOwnerWriteRow24` transitions live from `rtSdk` and `sdk`)
together with the second-checkpoint extension `(sCk1Created, sCk1Mid, s4)` on the SAME runtime
where BOTH `payout250_ck0` and `payout250_ck1` decode live on frozen `d9243c1d` in `s4` with
`bytesAt s4 (keys 12) ≠ bytesAt s4 (keys 13)`. -/
theorem narrow_sdk_payout_inhabited_with_two_checkpoints
    {program_id system : solana_pubkey.Pubkey}
    {keys : Fin 17 → solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hInj : Function.Injective keys)
    (rtSdk : Payout250OpaqueSdkRuntime program_id system keys cellBytes refBytes cellLamports rent) :
    ∃ (exec : NarrowSdkPayoutExecution24 program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys)
        cellBytes refBytes cellLamports rent)
      (sCk1Created sCk1Mid s4 : PhysicalAccountState24),
      -- Two-checkpoint extension from `exec.s3 → sCk1Created → sCk1Mid → s4`
      AtomPoolOwnerWriteRow24 program_id exec.s3 sCk1Created ∧
      CkCallWriteLinks24 exec.sCkCreated exec.sCkMid exec.s2 exec.cC exec.mC
        payout250_ck0_bytes payout250_master1_bytes ∧
      CkCallHistory24 exec.s2 exec.aQ payout250_ck0_bytes ∧
      CkCallWriteLinks24 sCk1Created sCk1Mid s4 rtSdk.cC1 rtSdk.mC1
        payout250_ck1_bytes payout250_master2_bytes ∧
      CkCallHistory24 s4 rtSdk.aQ1 payout250_ck1_bytes ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 (bytesAt s4 (keys 1)) =
        .ok (.Ok payout250_master2) ∧
      aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode (bytesAt s4 (keys 12)) =
        .ok (.Ok payout250_ck0) ∧
      aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode (bytesAt s4 (keys 13)) =
        .ok (.Ok payout250_ck1) ∧
      bytesAt s4 (keys 12) ≠ bytesAt s4 (keys 13) := by
  have hDist := payout250GenesisKeysDistinct_of_inj keys hInj
  have hKNe : ∀ i j : Fin 17, i ≠ j → keys i ≠ keys j := fun i j hij h => hij (hInj h)
  have hLNe : ∀ (l : Fin 8) (j : Fin 17), j.val ≠ 3 + l.val → keys j ≠ payout250Lanes keys l := by
    intro l j hj h; have := congrArg Fin.val (hInj h); dsimp [payout250Lanes] at this; omega
  set s0 := payout250_s0 program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys)
  have hS0Sys : ∀ j : Fin 17, j = 2 ∨ 11 ≤ j.val → (s0 (keys j)).copied_owner = system := by
    intro j hj
    have h0 : keys j ≠ keys 0 := hKNe j 0 (by omega)
    have h1 : keys j ≠ keys 1 := hKNe j 1 (by omega)
    have hL : ∀ l : Fin 8, keys j ≠ payout250Lanes keys l := fun l => hLNe l j (by omega)
    by_cases h2 : j = 2
    · subst h2; exact (payout250_s0_depositor_funded program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys) hDist).1
    · have hNe2 : keys j ≠ keys 2 := hKNe j 2 h2
      simp [s0, payout250_s0, h0, h1, hL, hNe2]
  -- Construct the exact 13 physical states `s0 → ... → s4`
  let sPagePrep := stateAllocPda s0 program_id (keys 2) (keys 11) 20000000#u64 2618#usize
  have hDepFit : (sPagePrep (keys 0)).copied_lamports.val + (1000000000#u64).val ≤ U64.max := by
    have hV : (sPagePrep (keys 0)).copied_lamports = 890880#u64 := by
      simp [sPagePrep, stateAllocPda, hKNe 0 11 (by decide), hKNe 0 2 (by decide), s0, payout250_s0]
    rw [hV]; scalar_tac
  let sDepSettled := stateTransfer sPagePrep (keys 2) (keys 0) 1000000000#u64 hDepFit
  let sDepLane := stateWrite sDepSettled (keys 3) 0 (Array.to_slice rtSdk.lane0Dep)
  let s1 := statePageWrite sDepLane (keys 11) rtSdk.wDep
  let sCkCreated := stateAllocPda s1 program_id (keys 2) (keys 12) 2282880#u64 200#usize
  let sCkMid := stateWrite sCkCreated (keys 12) 0 (Array.to_slice payout250_ck0_bytes)
  let s2 := stateWrite sCkMid (keys 1) 0 (Array.to_slice payout250_master1_bytes)
  let sMarkerPrep := stateAllocPda s2 program_id (keys 2) (keys 14) 1224960#u64 48#usize
  have hRecFit : (sMarkerPrep (keys 15)).copied_lamports.val + (250000000#u64).val ≤ U64.max := by
    have hR : (sMarkerPrep (keys 15)).copied_lamports = 0#u64 := by
      simp [sMarkerPrep, stateAllocPda, s2, sCkMid, sCkCreated, s1, sDepLane, sDepSettled, sPagePrep,
        stateWrite_ne, statePageWrite_ne, stateTransfer,
        hKNe 15 14 (by decide), hKNe 15 2 (by decide), hKNe 15 1 (by decide), hKNe 15 12 (by decide),
        hKNe 15 11 (by decide), hKNe 15 3 (by decide), hKNe 15 0 (by decide),
        s0, payout250_s0, hLNe _ 15 (by omega)]
    rw [hR]; scalar_tac
  let sTermMid := stateTransfer sMarkerPrep (keys 0) (keys 15) 250000000#u64 hRecFit
  have hFeeFit : (sTermMid (keys 16)).copied_lamports.val + (37000000#u64).val ≤ U64.max := by
    have hF : (sTermMid (keys 16)).copied_lamports = 0#u64 := by
      simp [sTermMid, sMarkerPrep, stateAllocPda, s2, sCkMid, sCkCreated, s1, sDepLane, sDepSettled, sPagePrep,
        stateWrite_ne, statePageWrite_ne, stateTransfer,
        hKNe 16 15 (by decide), hKNe 16 14 (by decide), hKNe 16 2 (by decide), hKNe 16 1 (by decide),
        hKNe 16 12 (by decide), hKNe 16 11 (by decide), hKNe 16 3 (by decide), hKNe 16 0 (by decide),
        s0, payout250_s0, hLNe _ 16 (by omega)]
    rw [hF]; scalar_tac
  let sTermSettled := stateTransfer sTermMid (keys 0) (keys 16) 37000000#u64 hFeeFit
  let sTermLane := stateWrite sTermSettled (keys 3) 0 (Array.to_slice rtSdk.bytesQ)
  let sTermPage := statePageWrite sTermLane (keys 11) rtSdk.wTerm
  let s3 := stateWrite sTermPage (keys 14) 0 (markerImageSlice rtSdk.nfBytesQ)
  let sCk1Created := stateAllocPda s3 program_id (keys 2) (keys 13) 2282880#u64 200#usize
  let sCk1Mid := stateWrite sCk1Created (keys 13) 0 (Array.to_slice payout250_ck1_bytes)
  let s4 := stateWrite sCk1Mid (keys 1) 0 (Array.to_slice payout250_master2_bytes)
  -- Live `load_deposit_inputs_24` on `payout250_s0`
  let inputsD : pair_forest_w24.DepositInputs24 := {
    amount := 1000#u32,
    master := payout250_init_master,
    lane := payout250_init_lane 0,
    next_seq := rtSdk.nextSeqD,
    next_root := rtSdk.nextRootD,
    next_lane_image := rtSdk.lane0Dep }
  have hLoadD : pair_forest_w24.load_deposit_inputs_24 program_id rtSdk.aD (Array.to_slice payout250_ixD) =
      .ok (.Ok inputsD) :=
    payout250_load_deposit_inputs_24_live sdk hDist rtSdk.aD rtSdk.mD rtSdk.laneAccD
      rtSdk.hMatchD rtSdk.hLenD rtSdk.hmD rtSdk.hlD
      rtSdk.hmDFlags.1 rtSdk.hmDFlags.2.1 rtSdk.hmDFlags.2.2.1 rtSdk.hmDFlags.2.2.2
      rtSdk.hlDFlags.1 rtSdk.hlDFlags.2.1 rtSdk.hlDFlags.2.2.1 rtSdk.hlDFlags.2.2.2
      rtSdk.hBorrowMD rtSdk.hBorrowLD rtSdk.hMasterBytes rtSdk.hMasterPda rtSdk.hMasterAsRef
      rtSdk.nextSeqD rtSdk.nextRootD rtSdk.lane0Dep rtSdk.hCompD
  -- Prove `NativeCopy` for `tx0`
  have hNativeCopyD : NativeCopy rtSdk.sliceD rtSdk.planD sDepSettled := by
    intro v back src dest hEx hInv
    rw [rtSdk.hNativeCopyReadback v back src dest hEx hInv, rtSdk.hPlanDVault]
    simp only [sDepSettled, stateTransfer, hKNe 0 2 (by decide), ↓reduceIte, sPagePrep, stateAllocPda,
      hKNe 0 11 (by decide), s0, payout250_s0]
    congr 1
  -- Prove `DepositWrites` for `tx0`
  have hLane0LenDep : (sDepSettled (keys 3)).copied_data.val.length = 928 := by
    have hEq : sDepSettled (keys 3) = s0 (keys 3) := by
      simp [sDepSettled, stateTransfer, sPagePrep, stateAllocPda,
        hKNe 3 2 (by decide), hKNe 3 0 (by decide), hKNe 3 11 (by decide)]
    rw [hEq]
    have hB := payout250_s0_lane_bytes program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys) hDist 0
    have hL := congrArg (fun x : Slice U8 => x.val.length) hB
    simpa [bytesAt, payout250Lanes, Array.to_slice] using hL
  have hPageLenDep : (sDepLane (keys 11)).copied_data.val.length = 2618 := by
    rw [show sDepLane (keys 11) = sDepSettled (keys 11) from stateWrite_ne _ _ _ _ _ (hKNe 11 3 (by decide))]
    simp only [sDepSettled, stateTransfer, hKNe 11 2 (by decide), hKNe 11 0 (by decide), ↓reduceIte,
      sPagePrep, stateAllocPda, into_vec_repeat_len]
    rfl
  have hDepWrites : DepositWrites rtSdk.aD rtSdk.modeD rtSdk.pageD inputsD sDepSettled s1 := by
    intro l page j w hl hPick hPage _ _
    cases Result.ok_injective (rtSdk.hlD.symm.trans hl)
    obtain ⟨e1, hPick1⟩ := hPick
    obtain ⟨eD, hPickD⟩ := rtSdk.hPageWriteD
    have hKey3 : rtSdk.laneAccD.key = keys 3 := rtSdk.hlDFlags.1
    rw [hKey3] at hPick1
    have hEq := core.result.Result.Ok.inj (Result.ok_injective (hPick1.symm.trans hPickD))
    obtain ⟨rfl, hWE⟩ := Prod.mk.inj hEq
    obtain ⟨rfl, _⟩ := Prod.mk.inj hWE
    cases Result.ok_injective (rtSdk.hpD.symm.trans hPage)
    refine ⟨sDepLane, ?_, ?_⟩
    · rw [show sDepLane = stateWrite sDepSettled rtSdk.laneAccD.key 0 (Array.to_slice rtSdk.lane0Dep) by rw [hKey3]]
      exact writeAt_stateWrite sDepSettled rtSdk.laneAccD 0#usize 928#usize (Array.to_slice rtSdk.lane0Dep)
        (by decide) (by rw [hKey3, hLane0LenDep]; decide) (by simp [Array.to_slice])
    · rw [show s1 = statePageWrite sDepLane rtSdk.curPageD.key rtSdk.wDep by rw [rtSdk.hpDKey]]
      exact pageSteps_statePageWrite sDepLane rtSdk.curPageD rtSdk.wDep
        (by rw [rtSdk.hpDKey, hPageLenDep]; omega)
        (fun start b count hA => by
          rw [rtSdk.hpDKey, hPageLenDep]; exact rtSdk.hPageWriteDApp start b count hA)
  -- Prove `TracksLanes` for `tx1`
  have hTracksC : TracksLanes rtSdk.lanesC s1 payout250_st1 := by
    intro i idx ai lane hIdx hAt hDec _
    have hAiKey : ai.key = payout250Lanes keys i := rtSdk.hLanesCKeys i idx ai hIdx hAt
    rw [hAiKey] at hDec
    by_cases hi0 : i = 0
    · subst hi0
      have hB : bytesAt s1 (payout250Lanes keys 0) = Array.to_slice rtSdk.lane0Dep := by
        change bytesAt s1 (keys 3) = Array.to_slice rtSdk.lane0Dep
        have hS1 : s1 (keys 3) = sDepLane (keys 3) := statePageWrite_ne sDepLane (keys 11) (keys 3) rtSdk.wDep (hKNe 3 11 (by decide))
        rw [show bytesAt s1 (keys 3) = bytesAt sDepLane (keys 3) by simp [bytesAt, hS1]]
        exact stateWrite_full_bytes sDepSettled (keys 3) (Array.to_slice rtSdk.lane0Dep)
          (by rw [hLane0LenDep]; simp [Array.to_slice])
      rw [hB] at hDec
      exact rtSdk.hLane0DepTrack lane hDec
    · have hNe3 : payout250Lanes keys i ≠ keys 3 := fun h => hi0 (Fin.ext (by
        have := congrArg Fin.val (hInj h); dsimp [payout250Lanes] at this; omega))
      have hNe11 : payout250Lanes keys i ≠ keys 11 := (hLNe i 11 (by omega)).symm
      have hNe2 : payout250Lanes keys i ≠ keys 2 := (hLNe i 2 (by omega)).symm
      have hNe0 : payout250Lanes keys i ≠ keys 0 := (hLNe i 0 (by omega)).symm
      have hS1Eq : s1 (payout250Lanes keys i) = s0 (payout250Lanes keys i) := by
        rw [show s1 = statePageWrite sDepLane (keys 11) rtSdk.wDep from rfl,
            statePageWrite_ne _ _ _ _ hNe11,
            show sDepLane = stateWrite sDepSettled (keys 3) 0 (Array.to_slice rtSdk.lane0Dep) from rfl,
            stateWrite_ne _ _ _ _ _ hNe3]
        simp [sDepSettled, stateTransfer, sPagePrep, stateAllocPda, hNe2, hNe0, hNe11]
      rw [show bytesAt s1 (payout250Lanes keys i) = bytesAt s0 (payout250Lanes keys i) by simp [bytesAt, hS1Eq]] at hDec
      have hInit := payout250_s0_lanes_decode program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys) hDist i
      cases core.result.Result.Ok.inj (Result.ok_injective (hDec.symm.trans hInit))
      change digest24OfArray payout250_empty_tree.root = payout250_st1.laneRoots i
      rw [payout250_empty_tree_spec.2.2.2.2]
      have hEmpty := pair_empty_roots_24_eq_emptyNode ⟨20, by decide⟩
      rw [hEmpty]
      simp [payout250_st1, payout250_step0, stepForest24, genesisForestSnapshot24, hi0, empty_subtree_20]
  -- Reuse ownership & state-length facts for `s1..s4`
  have hPayerOwnS1 : (s1 (keys 2)).copied_owner = system := by
    rw [show s1 (keys 2) = sDepSettled (keys 2) by
          rw [show s1 = statePageWrite sDepLane (keys 11) rtSdk.wDep from rfl,
              statePageWrite_ne _ _ _ _ (hKNe 2 11 (by decide)),
              show sDepLane = stateWrite sDepSettled (keys 3) 0 (Array.to_slice rtSdk.lane0Dep) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 2 3 (by decide))]]
    simp [sDepSettled, stateTransfer, sPagePrep, stateAllocPda, hKNe 2 11 (by decide), hS0Sys 2 (.inl rfl)]
  have hCk0OwnS1 : (s1 (keys 12)).copied_owner = system := by
    rw [show s1 (keys 12) = sDepSettled (keys 12) by
          rw [show s1 = statePageWrite sDepLane (keys 11) rtSdk.wDep from rfl,
              statePageWrite_ne _ _ _ _ (hKNe 12 11 (by decide)),
              show sDepLane = stateWrite sDepSettled (keys 3) 0 (Array.to_slice rtSdk.lane0Dep) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 12 3 (by decide))]]
    simp [sDepSettled, stateTransfer, sPagePrep, stateAllocPda, hKNe 12 2 (by decide), hKNe 12 0 (by decide),
      hKNe 12 11 (by decide), hS0Sys 12 (.inr (by decide))]
  have hPayerOwnS2 : (s2 (keys 2)).copied_owner = system := by
    simp [s2, sCkMid, stateWrite_owner, sCkCreated, stateAllocPda, hKNe 2 12 (by decide), hPayerOwnS1]
  have hMkOwnS2 : (s2 (keys 14)).copied_owner = system := by
    rw [show s2 (keys 14) = s1 (keys 14) by
          simp [s2, sCkMid, sCkCreated, stateWrite_ne, stateAllocPda,
            hKNe 14 1 (by decide), hKNe 14 12 (by decide), hKNe 14 2 (by decide)]]
    rw [show s1 (keys 14) = sDepSettled (keys 14) by
          rw [show s1 = statePageWrite sDepLane (keys 11) rtSdk.wDep from rfl,
              statePageWrite_ne _ _ _ _ (hKNe 14 11 (by decide)),
              show sDepLane = stateWrite sDepSettled (keys 3) 0 (Array.to_slice rtSdk.lane0Dep) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 14 3 (by decide))]]
    simp [sDepSettled, stateTransfer, sPagePrep, stateAllocPda, hKNe 14 2 (by decide), hKNe 14 0 (by decide),
      hKNe 14 11 (by decide), hS0Sys 14 (.inr (by decide))]
  have hPayerOwnS3 : (s3 (keys 2)).copied_owner = system := by
    rw [show s3 (keys 2) = sTermSettled (keys 2) by
          rw [show s3 = stateWrite sTermPage (keys 14) 0 (markerImageSlice rtSdk.nfBytesQ) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 2 14 (by decide)),
              show sTermPage = statePageWrite sTermLane (keys 11) rtSdk.wTerm from rfl,
              statePageWrite_ne _ _ _ _ (hKNe 2 11 (by decide)),
              show sTermLane = stateWrite sTermSettled (keys 3) 0 (Array.to_slice rtSdk.bytesQ) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 2 3 (by decide))]]
    simp [sTermSettled, sTermMid, stateTransfer, sMarkerPrep, stateAllocPda,
      hKNe 2 0 (by decide), hKNe 2 16 (by decide), hKNe 2 15 (by decide), hKNe 2 14 (by decide), hPayerOwnS2]
  have hCk1OwnS3 : (s3 (keys 13)).copied_owner = system := by
    rw [show s3 (keys 13) = s2 (keys 13) by
          rw [show s3 = stateWrite sTermPage (keys 14) 0 (markerImageSlice rtSdk.nfBytesQ) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 13 14 (by decide)),
              show sTermPage = statePageWrite sTermLane (keys 11) rtSdk.wTerm from rfl,
              statePageWrite_ne _ _ _ _ (hKNe 13 11 (by decide)),
              show sTermLane = stateWrite sTermSettled (keys 3) 0 (Array.to_slice rtSdk.bytesQ) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 13 3 (by decide))]
          simp [sTermSettled, sTermMid, stateTransfer, sMarkerPrep, stateAllocPda,
            hKNe 13 0 (by decide), hKNe 13 16 (by decide), hKNe 13 15 (by decide),
            hKNe 13 14 (by decide), hKNe 13 2 (by decide)]]
    rw [show s2 (keys 13) = s1 (keys 13) by
          simp [s2, sCkMid, sCkCreated, stateWrite_ne, stateAllocPda,
            hKNe 13 1 (by decide), hKNe 13 12 (by decide), hKNe 13 2 (by decide)]]
    rw [show s1 (keys 13) = sDepSettled (keys 13) by
          rw [show s1 = statePageWrite sDepLane (keys 11) rtSdk.wDep from rfl,
              statePageWrite_ne _ _ _ _ (hKNe 13 11 (by decide)),
              show sDepLane = stateWrite sDepSettled (keys 3) 0 (Array.to_slice rtSdk.lane0Dep) from rfl,
              stateWrite_ne _ _ _ _ _ (hKNe 13 3 (by decide))]]
    simp [sDepSettled, stateTransfer, sPagePrep, stateAllocPda, hKNe 13 2 (by decide), hKNe 13 0 (by decide),
      hKNe 13 11 (by decide), hS0Sys 13 (.inr (by decide))]
  have hMasterS1 : s1 (keys 1) = s0 (keys 1) := by
    rw [show s1 = statePageWrite sDepLane (keys 11) rtSdk.wDep from rfl,
        statePageWrite_ne _ _ _ _ (hKNe 1 11 (by decide)),
        show sDepLane = stateWrite sDepSettled (keys 3) 0 (Array.to_slice rtSdk.lane0Dep) from rfl,
        stateWrite_ne _ _ _ _ _ (hKNe 1 3 (by decide))]
    simp [sDepSettled, stateTransfer, sPagePrep, stateAllocPda,
      hKNe 1 2 (by decide), hKNe 1 0 (by decide), hKNe 1 11 (by decide)]
  have hMasterBytesS1 : bytesAt s1 (keys 1) = Array.to_slice payout250_master0_bytes := by
    simp only [bytesAt, hMasterS1]
    exact payout250_s0_master_bytes program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys) hDist
  have hMasterLenCkMid : (sCkMid (keys 1)).copied_data.val.length = 384 := by
    have hEq : sCkMid (keys 1) = s1 (keys 1) := by
      simp [sCkMid, stateWrite_ne, sCkCreated, stateAllocPda, hKNe 1 12 (by decide), hKNe 1 2 (by decide)]
    rw [hEq]
    have hL := congrArg (fun x : Slice U8 => x.val.length) hMasterBytesS1
    simpa [bytesAt, Array.to_slice] using hL
  have hCk0BytesS2 : bytesAt s2 (keys 12) = Array.to_slice payout250_ck0_bytes := by
    have hS2 : s2 (keys 12) = sCkMid (keys 12) := stateWrite_ne sCkMid (keys 1) (keys 12) 0 _ (hKNe 12 1 (by decide))
    rw [show bytesAt s2 (keys 12) = bytesAt sCkMid (keys 12) by simp [bytesAt, hS2]]
    exact stateWrite_full_bytes sCkCreated (keys 12) (Array.to_slice payout250_ck0_bytes)
      (by simp only [sCkCreated, stateAllocPda, ↓reduceIte, into_vec_repeat_len]; simp [Array.to_slice])
  have hMasterBytesS2 : bytesAt s2 (keys 1) = Array.to_slice payout250_master1_bytes :=
    stateWrite_full_bytes sCkMid (keys 1) (Array.to_slice payout250_master1_bytes)
      (by rw [hMasterLenCkMid]; simp [Array.to_slice])
  -- Prove `DebitSteps` for `tx2` (`1,000,890,880 → 750,890,880 → 713,890,880`)
  have hVaultMarkerPrep : (sMarkerPrep (keys 0)).copied_lamports = 1000890880#u64 := by
    have hV1 : (sDepSettled (keys 0)).copied_lamports = 1000890880#u64 := by
      apply UScalar.eq_of_val_eq
      simp [sDepSettled, stateTransfer, hKNe 0 2 (by decide), sPagePrep, stateAllocPda,
        hKNe 0 11 (by decide), s0, payout250_s0]
    have hEq : (sMarkerPrep (keys 0)).copied_lamports = (sDepSettled (keys 0)).copied_lamports := by
      simp [sMarkerPrep, stateAllocPda, hKNe 0 14 (by decide), hKNe 0 2 (by decide),
        s2, sCkMid, stateWrite_lamports, sCkCreated, hKNe 0 12 (by decide),
        s1, statePageWrite_lamports, sDepLane]
    rw [hEq, hV1]
  have hDebitQ : DebitSteps rtSdk.aQ rtSdk.layoutQ.token_start true
      (some (.Native rtSdk.wPlanQ)) (some (.Native rtSdk.fPlanQ)) sMarkerPrep sTermSettled := by
    refine ⟨sTermMid, ?_, ?_⟩
    · intro src dst hSrc hDst _
      have hsK : src.key = keys 0 := rtSdk.hVaultQ src hSrc
      have hdK : dst.key = keys 15 := rtSdk.hRecipQ dst hDst
      rw [rtSdk.hWPlanAmt]
      have hFit : (sMarkerPrep dst.key).copied_lamports.val + (250000000#u64).val ≤ U64.max := by
        rw [hdK]; exact hRecFit
      have hEq : sTermMid = stateTransfer sMarkerPrep src.key dst.key 250000000#u64 hFit := by
        funext x; simp only [sTermMid, stateTransfer, hsK, hdK]
      rw [hEq]
      exact transferEffect_stateTransfer sMarkerPrep src dst 250000000#u64
        (by rw [hsK, hdK]; exact hKNe 0 15 (by decide))
        (by rw [hsK, hVaultMarkerPrep]; decide)
        hFit
    · simp only [↓reduceIte]
      intro src dst hSrc hDst _
      have hsK : src.key = keys 0 := rtSdk.hVaultQ src hSrc
      have hdK : dst.key = keys 16 := rtSdk.hFeeQ dst hDst
      rw [rtSdk.hFPlanAmt]
      have hVaultMid : (sTermMid (keys 0)).copied_lamports = 750890880#u64 := by
        apply UScalar.eq_of_val_eq; simp [sTermMid, stateTransfer, hVaultMarkerPrep]
      have hFit : (sTermMid dst.key).copied_lamports.val + (37000000#u64).val ≤ U64.max := by
        rw [hdK]; exact hFeeFit
      have hEq : sTermSettled = stateTransfer sTermMid src.key dst.key 37000000#u64 hFit := by
        funext x; simp only [sTermSettled, stateTransfer, hsK, hdK]
      rw [hEq]
      exact transferEffect_stateTransfer sTermMid src dst 37000000#u64
        (by rw [hsK, hdK]; exact hKNe 0 16 (by decide))
        (by rw [hsK, hVaultMid]; decide)
        hFit
  -- Prove `TerminalWrites` for `tx2`
  have hLane0LenTerm : (sTermSettled (keys 3)).copied_data.val.length = 928 := by
    have hEq : sTermSettled (keys 3) = sDepLane (keys 3) := by
      have h1 : sTermSettled (keys 3) = s2 (keys 3) := by
        simp [sTermSettled, sTermMid, stateTransfer, sMarkerPrep, stateAllocPda,
          hKNe 3 0 (by decide), hKNe 3 16 (by decide), hKNe 3 15 (by decide),
          hKNe 3 14 (by decide), hKNe 3 2 (by decide)]
      have h2 : s2 (keys 3) = s1 (keys 3) := by
        simp [s2, sCkMid, stateWrite_ne, sCkCreated, stateAllocPda,
          hKNe 3 1 (by decide), hKNe 3 12 (by decide), hKNe 3 2 (by decide)]
      rw [h1, h2, show s1 = statePageWrite sDepLane (keys 11) rtSdk.wDep from rfl,
          statePageWrite_ne _ _ _ _ (hKNe 3 11 (by decide))]
    rw [hEq]
    exact (stateWrite_len sDepSettled (keys 3) 0 (Array.to_slice rtSdk.lane0Dep)
      (by rw [hLane0LenDep]; simp [Array.to_slice])).trans hLane0LenDep
  have hPageLenTerm : (sTermLane (keys 11)).copied_data.val.length = 2618 := by
    have hEq : sTermLane (keys 11) = s1 (keys 11) := by
      rw [show sTermLane = stateWrite sTermSettled (keys 3) 0 (Array.to_slice rtSdk.bytesQ) from rfl,
          stateWrite_ne _ _ _ _ _ (hKNe 11 3 (by decide))]
      simp [sTermSettled, sTermMid, stateTransfer, sMarkerPrep, stateAllocPda,
        s2, sCkMid, stateWrite_ne, sCkCreated,
        hKNe 11 0 (by decide), hKNe 11 16 (by decide), hKNe 11 15 (by decide),
        hKNe 11 14 (by decide), hKNe 11 2 (by decide), hKNe 11 1 (by decide), hKNe 11 12 (by decide)]
    rw [hEq, show s1 = statePageWrite sDepLane (keys 11) rtSdk.wDep from rfl]
    cases hw : rtSdk.wDep with
    | OneRootPrefix b =>
      exact (stateWrite_len sDepLane (keys 11) 0 (Array.to_slice b) (by rw [hPageLenDep]; simp [Array.to_slice])).trans hPageLenDep
    | TwoRootPrefix b =>
      exact (stateWrite_len sDepLane (keys 11) 0 (Array.to_slice b) (by rw [hPageLenDep]; simp [Array.to_slice])).trans hPageLenDep
    | AppendOne start b count =>
      obtain ⟨hFit, _⟩ := rtSdk.hPageWriteDApp start b count hw
      have hMid := stateWrite_len sDepLane (keys 11) start.val (Array.to_slice b) (by rw [hPageLenDep]; simp [Array.to_slice]; omega)
      exact (stateWrite_len (stateWrite sDepLane (keys 11) start.val (Array.to_slice b)) (keys 11) 56 (Array.to_slice count)
        (by rw [hMid, hPageLenDep]; simp [Array.to_slice])).trans (hMid.trans hPageLenDep)
  have hMkLenTermPage : (sTermPage (keys 14)).copied_data.val.length = 48 := by
    have hEq : sTermPage (keys 14) = sMarkerPrep (keys 14) := by
      rw [show sTermPage = statePageWrite sTermLane (keys 11) rtSdk.wTerm from rfl,
          statePageWrite_ne _ _ _ _ (hKNe 14 11 (by decide)),
          show sTermLane = stateWrite sTermSettled (keys 3) 0 (Array.to_slice rtSdk.bytesQ) from rfl,
          stateWrite_ne _ _ _ _ _ (hKNe 14 3 (by decide))]
      simp [sTermSettled, sTermMid, stateTransfer, hKNe 14 0 (by decide),
        hKNe 14 16 (by decide), hKNe 14 15 (by decide)]
    rw [hEq]
    simp [sMarkerPrep, stateAllocPda, into_vec_repeat_len]
  have hTermWritesQ : TerminalWrites rtSdk.aQ rtSdk.layoutQ.marker_index rtSdk.bytesQ rtSdk.nfBytesQ
      rtSdk.layoutQ.page rtSdk.laneQ.tree.root rtSdk.rootQ rtSdk.iQ sTermSettled s3 := by
    intro l page marker j w b hl hPick hPage hMk hbVal _ _ _
    cases Result.ok_injective (rtSdk.hlQ.symm.trans hl)
    cases Result.ok_injective (rtSdk.hMkQ.symm.trans hMk)
    obtain ⟨e1, hPick1⟩ := hPick
    obtain ⟨eQ, hPickQ⟩ := rtSdk.hPageWriteQ
    rw [rtSdk.hlQKey] at hPick1
    have hEq := core.result.Result.Ok.inj (Result.ok_injective (hPick1.symm.trans hPickQ))
    obtain ⟨rfl, hWE⟩ := Prod.mk.inj hEq
    obtain ⟨rfl, _⟩ := Prod.mk.inj hWE
    cases Result.ok_injective (rtSdk.hpQ.symm.trans hPage)
    have hbEq : b = markerImageSlice rtSdk.nfBytesQ := by
      apply Slice.ext; rw [hbVal, markerImageSlice_val]
    subst hbEq
    refine ⟨sTermLane, sTermPage, ?_, ?_, ?_⟩
    · rw [show sTermLane = stateWrite sTermSettled rtSdk.laneAccQ.key 0 (Array.to_slice rtSdk.bytesQ) by rw [rtSdk.hlQKey]]
      exact writeAt_stateWrite sTermSettled rtSdk.laneAccQ 0#usize 928#usize (Array.to_slice rtSdk.bytesQ)
        (by decide) (by rw [rtSdk.hlQKey, hLane0LenTerm]; decide) (by simp [Array.to_slice])
    · rw [show sTermPage = statePageWrite sTermLane rtSdk.pageAccQ.key rtSdk.wTerm by rw [rtSdk.hpQKey]]
      exact pageSteps_statePageWrite sTermLane rtSdk.pageAccQ rtSdk.wTerm
        (by rw [rtSdk.hpQKey, hPageLenTerm]; omega)
        (fun start b count hA => by rw [rtSdk.hpQKey, hPageLenTerm]; exact rtSdk.hPageWriteQApp start b count hA)
    · rw [show s3 = stateWrite sTermPage rtSdk.markerQ.key 0 (markerImageSlice rtSdk.nfBytesQ) by rw [rtSdk.hMkQKey]]
      exact writeAt_stateWrite sTermPage rtSdk.markerQ 0#usize 48#usize (markerImageSlice rtSdk.nfBytesQ)
        (by decide) (by rw [rtSdk.hMkQKey, hMkLenTermPage]; decide)
        (by rw [markerImageSlice_val, markerImage24Bytes_length]; rfl)
  -- Assemble `CkCallWriteLinks24` for `ck0` and `ck1`
  have hCk0Links : CkCallWriteLinks24 sCkCreated sCkMid s2 rtSdk.cC rtSdk.mC
      payout250_ck0_bytes payout250_master1_bytes :=
    ⟨by rw [show sCkMid = stateWrite sCkCreated rtSdk.cC.key 0 (Array.to_slice payout250_ck0_bytes) by rw [rtSdk.hcCKey]]
        exact writeAt_stateWrite sCkCreated rtSdk.cC 0#usize 200#usize (Array.to_slice payout250_ck0_bytes)
          (by decide) (by rw [rtSdk.hcCKey]; simp [sCkCreated, stateAllocPda, into_vec_repeat_len])
          (by simp [Array.to_slice]),
     by rw [show s2 = stateWrite sCkMid rtSdk.mC.key 0 (Array.to_slice payout250_master1_bytes) by rw [rtSdk.hmCKey]]
        exact writeAt_stateWrite sCkMid rtSdk.mC 0#usize 384#usize (Array.to_slice payout250_master1_bytes)
          (by decide) (by rw [rtSdk.hmCKey, hMasterLenCkMid]; decide) (by simp [Array.to_slice])⟩
  have hCk0Hist : CkCallHistory24 s2 rtSdk.aQ payout250_ck0_bytes :=
    fun c hc => by rw [rtSdk.hcQKey c hc, hCk0BytesS2]
  have hMasterS3 : s3 (keys 1) = s2 (keys 1) := by
    rw [show s3 = stateWrite sTermPage (keys 14) 0 (markerImageSlice rtSdk.nfBytesQ) from rfl,
        stateWrite_ne _ _ _ _ _ (hKNe 1 14 (by decide)),
        show sTermPage = statePageWrite sTermLane (keys 11) rtSdk.wTerm from rfl,
        statePageWrite_ne _ _ _ _ (hKNe 1 11 (by decide)),
        show sTermLane = stateWrite sTermSettled (keys 3) 0 (Array.to_slice rtSdk.bytesQ) from rfl,
        stateWrite_ne _ _ _ _ _ (hKNe 1 3 (by decide))]
    simp [sTermSettled, sTermMid, stateTransfer, sMarkerPrep, stateAllocPda,
      hKNe 1 0 (by decide), hKNe 1 16 (by decide), hKNe 1 15 (by decide),
      hKNe 1 14 (by decide), hKNe 1 2 (by decide)]
  have hMasterLenCk1Mid : (sCk1Mid (keys 1)).copied_data.val.length = 384 := by
    have hEq : sCk1Mid (keys 1) = s2 (keys 1) := by
      rw [show sCk1Mid = stateWrite sCk1Created (keys 13) 0 (Array.to_slice payout250_ck1_bytes) from rfl,
          stateWrite_ne _ _ _ _ _ (hKNe 1 13 (by decide))]
      have hA : sCk1Created (keys 1) = s3 (keys 1) := by
        simp [sCk1Created, stateAllocPda, hKNe 1 13 (by decide), hKNe 1 2 (by decide)]
      rw [hA, hMasterS3]
    rw [hEq]
    have hL := congrArg (fun x : Slice U8 => x.val.length) hMasterBytesS2
    simpa [bytesAt, Array.to_slice] using hL
  have hCk0S4 : s4 (keys 12) = s2 (keys 12) := by
    rw [show s4 = stateWrite sCk1Mid (keys 1) 0 (Array.to_slice payout250_master2_bytes) from rfl,
        stateWrite_ne _ _ _ _ _ (hKNe 12 1 (by decide)),
        show sCk1Mid = stateWrite sCk1Created (keys 13) 0 (Array.to_slice payout250_ck1_bytes) from rfl,
        stateWrite_ne _ _ _ _ _ (hKNe 12 13 (by decide))]
    have hA : sCk1Created (keys 12) = s3 (keys 12) := by
      simp [sCk1Created, stateAllocPda, hKNe 12 13 (by decide), hKNe 12 2 (by decide)]
    rw [hA,
        show s3 = stateWrite sTermPage (keys 14) 0 (markerImageSlice rtSdk.nfBytesQ) from rfl,
        stateWrite_ne _ _ _ _ _ (hKNe 12 14 (by decide)),
        show sTermPage = statePageWrite sTermLane (keys 11) rtSdk.wTerm from rfl,
        statePageWrite_ne _ _ _ _ (hKNe 12 11 (by decide)),
        show sTermLane = stateWrite sTermSettled (keys 3) 0 (Array.to_slice rtSdk.bytesQ) from rfl,
        stateWrite_ne _ _ _ _ _ (hKNe 12 3 (by decide))]
    simp [sTermSettled, sTermMid, stateTransfer, sMarkerPrep, stateAllocPda,
      hKNe 12 0 (by decide), hKNe 12 16 (by decide), hKNe 12 15 (by decide),
      hKNe 12 14 (by decide), hKNe 12 2 (by decide)]
  have hCk1BytesS4 : bytesAt s4 (keys 13) = Array.to_slice payout250_ck1_bytes := by
    have hS4 : s4 (keys 13) = sCk1Mid (keys 13) := stateWrite_ne sCk1Mid (keys 1) (keys 13) 0 _ (hKNe 13 1 (by decide))
    rw [show bytesAt s4 (keys 13) = bytesAt sCk1Mid (keys 13) by simp [bytesAt, hS4]]
    exact stateWrite_full_bytes sCk1Created (keys 13) (Array.to_slice payout250_ck1_bytes)
      (by simp only [sCk1Created, stateAllocPda, ↓reduceIte, into_vec_repeat_len]; simp [Array.to_slice])
  have hMasterBytesS4 : bytesAt s4 (keys 1) = Array.to_slice payout250_master2_bytes :=
    stateWrite_full_bytes sCk1Mid (keys 1) (Array.to_slice payout250_master2_bytes)
      (by rw [hMasterLenCk1Mid]; simp [Array.to_slice])
  -- Assemble the full inhabitant `exec : NarrowSdkPayoutExecution24`
  let exec : NarrowSdkPayoutExecution24 program_id system (keys 1) (keys 0) (keys 2) (payout250Lanes keys)
      cellBytes refBytes cellLamports rent := {
    hKeysDist := hDist
    hRentSysvar := rtSdk.hRentSysvar
    s1 := s1, s2 := s2, s3 := s3
    aD := rtSdk.aD, ixD := Array.to_slice payout250_ixD
    hProcD := rtSdk.hProcD
    hMagicD := payout250_ixD_spec.1
    hMatchD := rtSdk.hMatchD
    hMasterD := fun m hm => by cases Result.ok_injective (rtSdk.hmD.symm.trans hm); exact rtSdk.hmDFlags.1
    inputsD := inputsD
    dD := { owner_key := payout250_owner_arr, amount := 1000#u32, lane_id := 0#u8,
            expected_leaf_index := 0#u64, encrypted_note_payload_len := 0#u16 }
    laneAccD := rtSdk.laneAccD, curPageD := rtSdk.curPageD
    modeD := rtSdk.modeD, startD := rtSdk.startD, expectedD := rtSdk.expectedD
    sliceD := rtSdk.sliceD, plan0D := rtSdk.plan0D, pageD := rtSdk.pageD
    lenD := rtSdk.lenD, updD := rtSdk.updD, planD := rtSdk.planD
    hLoadD := hLoadD
    hDecD := payout250_ixD_spec.2
    hLaneAccD := rtSdk.hlD
    hCurPageD := rtSdk.hpD
    hNativeD := payout250_is_native_sol_live sdk
    hSelD := rtSdk.hSelD
    hRangeD := rtSdk.hRangeD
    hPlan0D := rtSdk.hPlan0D
    hPrepPageD := rtSdk.hPrepPageD
    hAdjD := rtSdk.hAdjD
    hDepositParams := ⟨rfl, digest24OfArray_arrayOfDigest24 payout250_owner, rfl, rfl,
      congrArg UScalar.val payout250_empty_tree_spec.2.2.1⟩
    sPagePrep := sPagePrep, sDepSettled := sDepSettled
    hPagePrepCpi := atomPoolOwnerWrite_allocPda s0 program_id (keys 2) (keys 11) 20000000#u64 2618#usize
      (by rw [hS0Sys 11 (.inr (by decide))]; exact sdk.hPoolNeSys.symm)
      (by rw [hS0Sys 2 (.inl rfl)]; exact sdk.hPoolNeSys.symm)
    hDepSysCpi := atomPoolOwnerWrite_depositTransfer sPagePrep program_id (keys 2) (keys 0) 1000000000#u64 hDepFit
      (by simp [sPagePrep, stateAllocPda, hKNe 2 11 (by decide), hS0Sys 2 (.inl rfl), sdk.hPoolNeSys.symm])
    hDepLinks := ⟨rtSdk.hVaultSliceD, hNativeCopyD, hDepWrites⟩
    aC := rtSdk.aC, ixC := rtSdk.ixC
    hProcC := rtSdk.hProcC, hMagicC := rtSdk.hMagicC
    hMatchC := rtSdk.hMatchC hDepFit
    hMasterC := fun m hm => by cases Result.ok_injective (rtSdk.hmC.symm.trans hm); exact rtSdk.hmCKey
    mC := rtSdk.mC, cC := rtSdk.cC
    masterC := payout250_init_master, lanesC := rtSdk.lanesC
    ckC := payout250_ck0, bytesC := payout250_ck0_bytes, imgC := payout250_master1_bytes
    hmC := rtSdk.hmC, hcC := rtSdk.hcC
    hDecMC := by rw [rtSdk.hmCKey, hMasterBytesS1]; exact payout250_master0_encode_decode.2
    hRangeC := rtSdk.hRangeC
    hReadC := by rw [rtSdk.hmCKey]; exact rtSdk.hReadC
    hKeyBytesC := by rw [rtSdk.hmCKey]; exact rtSdk.hMasterBytes
    hDomC := rfl, hSeqC := rfl
    hPdaC := by rw [rtSdk.hmCKey]; exact rtSdk.hPdaC
    hEncC := payout250_ck0_encode_decode.1
    hMasterImgC := ⟨1#u64, by decide, payout250_master1_encode_decode.1⟩
    sCkCreated := sCkCreated, sCkMid := sCkMid
    hCkCpi := atomPoolOwnerWrite_allocPda s1 program_id (keys 2) (keys 12) 2282880#u64 200#usize
      (by rw [hCk0OwnS1]; exact sdk.hPoolNeSys.symm)
      (by rw [hPayerOwnS1]; exact sdk.hPoolNeSys.symm)
    hCkLinks := ⟨rfl, hTracksC, payout250_ck0_encode_decode.2, hCk0Links⟩
    aQ := rtSdk.aQ, ixQ := rtSdk.ixQ
    hProcQ := rtSdk.hProcQ, hMagicQ := rtSdk.hMagicQ
    hMatchQ := rtSdk.hMatchQ hDepFit
    hMasterQ := fun m hm => by cases Result.ok_injective (rtSdk.hmQ.symm.trans hm); exact rtSdk.hmQKey
    sMarkerPrep := sMarkerPrep, sTermSettled := sTermSettled
    hMarkerPrepCpi := atomPoolOwnerWrite_allocPda s2 program_id (keys 2) (keys 14) 1224960#u64 48#usize
      (by rw [hMkOwnS2]; exact sdk.hPoolNeSys.symm)
      (by rw [hPayerOwnS2]; exact sdk.hPoolNeSys.symm)
    hCkHistory := hCk0Hist
    mQ := rtSdk.mQ, nQ := rtSdk.nQ, reqBytesQ := rtSdk.reqBytesQ, hintsSliceQ := rtSdk.hintsSliceQ
    b0Q := rtSdk.b0Q, b1Q := rtSdk.b1Q, b2Q := rtSdk.b2Q, b3Q := rtSdk.b3Q
    reqQ := rtSdk.reqQ, masterQ := rtSdk.masterQ, laneQ := rtSdk.laneQ
    nativeQ := true, wdQ := true, feeAmtQ := rtSdk.feeAmtQ, hasFeeQ := rtSdk.hasFeeQ
    layoutQ := rtSdk.layoutQ
    wQ := some (.Native rtSdk.wPlanQ), fQ := some (.Native rtSdk.fPlanQ)
    markerQ := rtSdk.markerQ, nfQ := rtSdk.nfQ, nfBytesQ := rtSdk.nfBytesQ
    retBytesQ := rtSdk.retBytesQ, bytesQ := rtSdk.bytesQ, rootQ := rtSdk.rootQ, iQ := rtSdk.iQ
    hReqLenQ := rtSdk.hReqLenQ, hmQ := rtSdk.hmQ, hSliceQ := rtSdk.hSliceQ, hHintsQ := rtSdk.hHintsQ
    hb0Q := rtSdk.hb0Q, hb1Q := rtSdk.hb1Q, hb2Q := rtSdk.hb2Q, hb3Q := rtSdk.hb3Q
    hDecQ := rtSdk.hDecQ, hInputsQ := rtSdk.hInputsQ, hWdQ := rtSdk.hWdQ
    hFeeAmtQ := rtSdk.hFeeAmtQ, hHasFeeQ := rtSdk.hHasFeeQ, hNatQ := rtSdk.hNatQ
    hLayoutQ := rtSdk.hLayoutQ, hMkQ := rtSdk.hMkQ, hPlanQ := rtSdk.hPlanQ
    hNfQ := rtSdk.hNfQ, hEncNfQ := rtSdk.hEncNfQ, hVerCpiQ := rtSdk.hVerCpiQ, hVerRetQ := rtSdk.hVerRetQ
    hTermLinks := ⟨rfl, rtSdk.hTermParams.1, rtSdk.hTermParams.2.1, rtSdk.hTermParams.2.2.1,
      rtSdk.hTermParams.2.2.2,
      ⟨by rw [rtSdk.hMkQKey]; simp [sMarkerPrep, stateAllocPda],
       by rw [rtSdk.hMkQKey]; simp [sMarkerPrep, stateAllocPda, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice]⟩,
      rtSdk.hVaultQ, hDebitQ, hTermWritesQ⟩ }
  refine ⟨exec, sCk1Created, sCk1Mid, s4,
    atomPoolOwnerWrite_allocPda s3 program_id (keys 2) (keys 13) 2282880#u64 200#usize
      (by rw [hCk1OwnS3]; exact sdk.hPoolNeSys.symm)
      (by rw [hPayerOwnS3]; exact sdk.hPoolNeSys.symm),
    hCk0Links, hCk0Hist,
    ⟨by rw [show sCk1Mid = stateWrite sCk1Created rtSdk.cC1.key 0 (Array.to_slice payout250_ck1_bytes) by rw [rtSdk.hcC1Key]]
        exact writeAt_stateWrite sCk1Created rtSdk.cC1 0#usize 200#usize (Array.to_slice payout250_ck1_bytes)
          (by decide) (by rw [rtSdk.hcC1Key]; simp [sCk1Created, stateAllocPda, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice])
          (by simp [Array.to_slice]),
     by rw [show s4 = stateWrite sCk1Mid rtSdk.mC1.key 0 (Array.to_slice payout250_master2_bytes) by rw [rtSdk.hmC1Key]]
        exact writeAt_stateWrite sCk1Mid rtSdk.mC1 0#usize 384#usize (Array.to_slice payout250_master2_bytes)
          (by decide) (by rw [rtSdk.hmC1Key, hMasterLenCk1Mid]; decide) (by simp [Array.to_slice])⟩,
    fun c hc => by rw [rtSdk.hcQ1Key c hc, hCk1BytesS4],
    by rw [hMasterBytesS4]; exact payout250_master2_encode_decode.2,
    by rw [show bytesAt s4 (keys 12) = bytesAt s2 (keys 12) by simp [bytesAt, hCk0S4], hCk0BytesS2]
       exact payout250_ck0_encode_decode.2,
    by rw [hCk1BytesS4]; exact payout250_ck1_encode_decode.2,
    by rw [show bytesAt s4 (keys 12) = bytesAt s2 (keys 12) by simp [bytesAt, hCk0S4], hCk0BytesS2, hCk1BytesS4]
       intro hEq
       have hVal : payout250_ck0_bytes.val = payout250_ck1_bytes.val := by
         have := congrArg (fun s : Slice U8 => s.val) hEq
         simpa [Array.to_slice] using this
       exact payout250_ck0_ne_ck1 (array_eq_of_val_eq hVal)⟩

/-- **Non-vacuous populated `250 + 37` SOL payout theorem with simultaneous two-checkpoint extension**:
constructs `exec : NarrowSdkPayoutExecution24` on genuinely initialised `payout250_s0` via
`narrow_sdk_payout_inhabited_with_two_checkpoints`, feeds it directly into
`pin3_populated_prepFreeImageRun_250_37`, and delivers the full 4-transaction `PrepFreeImageRun`
(`1000 / 250 / 37`, `890,880 → 713,890,880` vault floor, non-empty `tx3.roots`, live `d9243c1d`
nullifier-marker replay rejection) together with the live two-checkpoint extension `(ck0, ck1)`
in `s4`. -/
theorem pin3_populated_payout_nonvacuous_with_two_checkpoints
    {program_id system : solana_pubkey.Pubkey}
    {keys : Fin 17 → solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent 890880)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (hInj : Function.Injective keys)
    (rtSdk : Payout250OpaqueSdkRuntime program_id system keys cellBytes refBytes cellLamports rent) :
    let nv : NativeVaultSpec24 := ⟨keys 0, 890880, by decide⟩
    ∃ (imgRun : PrepFreeImageRun program_id system (keys 1) [nv] nv
        cellBytes refBytes cellLamports rent)
      (sCk1Created sCk1Mid s4 : PhysicalAccountState24),
      let run := prepFreeTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos imgRun
      imgRun.txs.length = 4 ∧
      (∀ tx ∈ imgRun.txs, 0 < tx.roots.length) ∧
      totalDeposited24 run.events = 1000 ∧
      totalWithdrawn24 run.events = 250 ∧
      totalFees24 run.events = 37 ∧
      0 < totalWithdrawn24 run.events ∧
      (run.sInit nv.vaultKey).copied_lamports.val = 890880 ∧
      ¬ MissingSpendWitness24 poseidon24Ops run.events (fun _ => some payout250_witness) ∧
      (¬ SeqPoseidon2Break24 poseidon24Ops run.events (fun _ => some payout250_witness) →
        FundsConservedAndSolvent24 run (fun _ => some payout250_witness) ∧
        713890880 ≤ (run.sAfter nv.vaultKey).copied_lamports.val) ∧
      (committedMarkerNullifiers24 run.markerTxs).length = 1 ∧
      (committedMarkerNullifiers24 run.markerTxs).Nodup ∧
      (∃ (mkKey : solana_pubkey.Pubkey)
         (master_acct : solana_account_info.AccountInfo)
         (mint : Array U8 32#usize) (bump : U8),
        master_acct.key = keys 1 ∧
        MarkerOccupied24 program_id imgRun.sAfter mkKey ∧
        (∀ (payer marker' sys : solana_account_info.AccountInfo) (created_len : Option Usize),
          AccountMatchesState24 cellBytes cellLamports imgRun.sAfter marker' →
          marker'.key = mkKey →
          pair_forest_w24.prepare_marker_account_24
            processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
            () program_id master_acct mint bump
            (nfToBytesCanonical24 payout250_pub.nullifier) payer marker' sys rent ≠
            .ok (.Ok created_len, ()))) ∧
      -- Live two-checkpoint extension on the same runtime
      AtomPoolOwnerWriteRow24 program_id imgRun.sAfter sCk1Created ∧
      CkCallWriteLinks24 sCk1Created sCk1Mid s4 rtSdk.cC1 rtSdk.mC1
        payout250_ck1_bytes payout250_master2_bytes ∧
      CkCallHistory24 s4 rtSdk.aQ1 payout250_ck1_bytes ∧
      aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode (bytesAt s4 (keys 12)) =
        .ok (.Ok payout250_ck0) ∧
      aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode (bytesAt s4 (keys 13)) =
        .ok (.Ok payout250_ck1) ∧
      bytesAt s4 (keys 12) ≠ bytesAt s4 (keys 13) := by
  dsimp only
  obtain ⟨exec, sCk1Created, sCk1Mid, s4, hCk1Cpi, _, _, hCk1Links, hCk1Hist, _, hDec0, hDec1, hNeCk⟩ :=
    narrow_sdk_payout_inhabited_with_two_checkpoints sdk hInj rtSdk
  obtain ⟨imgRun, hSAfterEq, hLen4, hNonEmpty, hDep, hWd, hFee, hWdPos, hInitV, hNoMiss, hCons,
    hNfLen, hNfNd, hReplayRej⟩ :=
    pin3_populated_prepFreeImageRun_250_37 sdk hRentRow hRentZeroPos exec
  refine ⟨imgRun, sCk1Created, sCk1Mid, s4, hLen4, hNonEmpty, hDep, hWd, hFee, hWdPos, hInitV,
    hNoMiss, hCons, hNfLen, hNfNd, hReplayRej, ?_, hCk1Links, hCk1Hist, hDec0, hDec1, hNeCk⟩
  rw [hSAfterEq]
  exact hCk1Cpi

#print axioms pin3_payout_base_units_live
#print axioms pin3_prepFreeImageRun_nonvacuous_Q_ge_1
#print axioms payout250_spend_relation_proved
#print axioms payout250_valid_forest_trace
#print axioms pin3_populated_prepFreeImageRun_250_37
#print axioms payout250_is_native_sol_live
#print axioms payout250_load_deposit_inputs_24_live
#print axioms payout250_ck0_encode_decode
#print axioms payout250_ck1_encode_decode
#print axioms payout250_ck0_ne_ck1
#print axioms payout250_two_checkpoint_state_chain_unconditional
#print axioms narrow_sdk_payout_inhabited_with_two_checkpoints
#print axioms pin3_populated_payout_nonvacuous_with_two_checkpoints

end V2.Funds5P.PayoutWitness
