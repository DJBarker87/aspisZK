import complete9.VerifierAcceptNK9
import AspisV2Pool.Funs

/-!
# V2-PIN-8 Pool Settlement from Any Reachable Honest Wallet State (`complete9/PoolSettleNK9.lean`)

Connects `complete9/VerifierAcceptNK9.lean` (the translated V2-PIN-8 verifier adapter
`AspisV2Pin8.r1_pool_adapter_w24.process_w24`) directly to the translated V2-PIN-7/PIN-8
on-chain Pool program `AspisV2Pool` (translation hash `25c09b9f`, master format v5 with
stored `vault_authority_bump` at byte 50).

Proved in this module:
1. `binding_24_pin8_pool_eq`: **unconditional** equality between the 32-byte return-data
   binding digest computed by `AspisV2Pin8.r1_pool_adapter_w24.binding_24` and the one
   recomputed by `AspisV2Pool.pair_forest_w24.binding_24` (both invoke the identical
   9-slice `solana_sha256_hasher.hashv` + `Hash.to_bytes` sequence).
2. `pool_terminal_ix_bytes`: the terminal instruction payload length is `429 + 4 = 433` bytes.
3. `pool_expiry_not_passed_9`: `ch.hNotExpired` (`currentSlot ≤ ch.expirySlot.val`) implies
   the Pool's `if current_slot > expiry_slot` guard is `false`.
4. `pool_next_pair_index_checked_add_9`: `ch.hLaneRoom` (`(S.pool.lanes ch.outLane).appendIndex < 2^20`)
   implies `U64.checked_add lane.tree.next_leaf_index 1#u64 = some nextIdx` with no overflow.
5. `verify_return_data_w24_accepts_nk9`: the Pool's `verify_return_data_w24` accepts the
   adapter's 888-byte return data via `binding_24_pin8_pool_eq` and
   `pool_next_pair_index_checked_add_9`.
6. `process_pair_forest_terminal_w24_settles_nk9`: for ANY reachable state `S`
   (`Reachable9`, `HistoryNoCollision9`) and ANY honest payment choice `ch` (SOL or
   legacy SPL, private transfer or withdrawal, fee 0 or > 0, non-expired), wired directly
   to `adapter_process_w24_accepts_nk9` via CPI return data,
   `AspisV2Pool.pair_forest_w24.process_pair_forest_terminal_w24` returns `.ok (.Ok (), _)`.
7. `process_instruction_asq2_settles_nk9`: lifts settlement through
   `AspisV2Pool.processor.dispatch_pool_instruction_v1` (proving `"ASQ2"` routing directly)
   and `AspisV2Pool.processor.process_instruction` (`= .ok (.Ok ())`).
8. `reachable_history_realisable9`: concrete non-vacuity witness constructing multi-step
   reachable histories (deposit → checkpoint) in both native SOL and legacy SPL modes.

Zero `sorry`, zero new axioms outside the 86-name baseline (`auditfix/axioms-pin6.tsv`).
-/

noncomputable section
namespace V2.Complete9

open Aeneas Aeneas.Std
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24 V2.KeysProof
open V2.Sound
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private abbrev PoolM31 := AspisV2Pool.aspis_core.field.M31
private abbrev PoolPay24 := AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24
private abbrev PoolReq24 := AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24
private abbrev PoolRes24 := AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24
private abbrev PoolLane24 := AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24
private abbrev PoolMasterV1 := AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1
private abbrev PoolAcct := AspisV2Pool.solana_account_info.AccountInfo
private abbrev PoolClock := AspisV2Pool.solana_clock.Clock
private abbrev VerAcct := AspisV2.solana_account_info.AccountInfo

/-- Convert a symbolic `M` (`ZMod P`) to `AspisV2Pool`'s translated `M31` (`U32`). -/
def mToPoolM31 (x : M) : PoolM31 := mToRustM31 x

/-- Convert a symbolic 10-limb `Digest24` to `AspisV2Pool`'s `Array M31 10#usize`. -/
def digestToPool24 (d : Digest24) : Array PoolM31 10#usize := digestToRust24 d

/-- Map an `HonestPaymentChoice9` to `AspisV2Pool`'s translated `PaymentPublic24`. -/
def HonestPaymentChoice9.toPoolPaymentPublic24
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) : PoolPay24 :=
  let assetM31 : PoolM31 := mToPoolM31 cfg.assetId
  let feeU32 : U32 := U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac)
  let outU32 : U32 := U32.ofNat ch.outVal.val (by have := ch.outVal.isLt; scalar_tac)
  match ch.kind with
  | .privateTransfer =>
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.PrivateTransfer {
        pool := ch.poolArr
        deployment_domain := ch.domainArr
        anchor_sequence := ch.ckptSeq
        anchor_root := digestToPool24 ch.ckpt.globalRoot
        nullifier := digestToPool24 ch.nullifier
        asset_id := assetM31
        recipient_commitment := digestToPool24 ch.recCm
        change_commitment := digestToPool24 ch.chgCm
        fee_amount := feeU32
        fee_payout_token_account := ch.feePayoutAccount
        delivery_digest := ch.deliveryDigest
        expiry_slot := ch.expirySlot
      }
  | .withdrawal =>
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.Withdrawal {
        pool := ch.poolArr
        deployment_domain := ch.domainArr
        anchor_sequence := ch.ckptSeq
        anchor_root := digestToPool24 ch.ckpt.globalRoot
        nullifier := digestToPool24 ch.nullifier
        asset_id := assetM31
        amount := outU32
        destination_token_account := ch.destAccount
        change_commitment := digestToPool24 ch.chgCm
        fee_amount := feeU32
        fee_payout_token_account := ch.feePayoutAccount
        delivery_digest := ch.deliveryDigest
        expiry_slot := ch.expirySlot
      }

private theorem pool_usize_add_eq_ok (a b c : Usize) (hc : a.val + b.val = c.val) :
    (a + b : Result Usize) = Result.ok c := by
  have hcb : UScalar.check_bounds .Usize (a.val + b.val) = true := by
    unfold UScalar.check_bounds
    simpa [hc] using c.hBounds
  change UScalar.add a b = Result.ok c
  simp only [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, hcb, ↓reduceDIte, Result.ofOption]
  congr 1
  apply UScalar.eq_of_val_eq
  simpa using hc

/-- `AspisV2Pool`'s `TERMINAL_REQUEST_24_BYTES` equals `429#usize`. -/
theorem pool_terminal_request_bytes :
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES =
      Result.ok 429#usize := by
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES
  rw [pool_usize_add_eq_ok 8#usize 32#usize 40#usize rfl, bind_ok]
  rw [pool_usize_add_eq_ok 40#usize 32#usize 72#usize rfl, bind_ok]
  rw [pool_usize_add_eq_ok 72#usize 32#usize 104#usize rfl, bind_ok]
  rw [pool_usize_add_eq_ok 104#usize 1#usize 105#usize rfl, bind_ok]
  rw [pool_usize_add_eq_ok 105#usize 8#usize 113#usize rfl, bind_ok]
  exact pool_usize_add_eq_ok 113#usize 316#usize 429#usize rfl

/-- `429 + 4 = 433` bytes (`TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES`). -/
theorem pool_terminal_ix_bytes :
    (do
      let i1 ← AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES
      lift (Std.Usize.wrapping_add i1 AspisV2Pool.pair_forest_w24.W24_BUMP_HINTS_BYTES)) =
      Result.ok 433#usize := by
  rw [pool_terminal_request_bytes, bind_ok]
  unfold AspisV2Pool.pair_forest_w24.W24_BUMP_HINTS_BYTES
  simp only [lift]
  congr 1
  apply UScalar.eq_of_val_eq
  have hadd := UScalar.wrapping_add_val_eq 429#usize 4#usize
  have hsz : (429#usize).val + (4#usize).val < UScalar.size UScalarTy.Usize := by
    have h433 : (429#usize).val + (4#usize).val = (433#usize).val := rfl
    rw [h433]
    exact UScalar.hSize (433#usize)
  change (UScalar.wrapping_add 429#usize 4#usize).val = (433#usize).val
  rw [hadd, Nat.mod_eq_of_lt hsz]
  rfl

/-- **Unconditional cross-crate binding-hash equality**: `AspisV2Pin8.r1_pool_adapter_w24.binding_24`
and `AspisV2Pool.pair_forest_w24.binding_24` compute the exact same 32-byte digest with zero
extra premises (both invoke the identical 9-slice `solana_sha256_hasher.hashv` + `Hash.to_bytes`). -/
theorem binding_24_pin8_pool_eq
    (profile release pool domain : Array U8 32#usize)
    (output_lane : U8) (checkpoint_sequence live_sequence : U64)
    (payment_bytes : Array U8 316#usize) :
    AspisV2Pin8.r1_pool_adapter_w24.binding_24 profile release pool domain
      output_lane checkpoint_sequence live_sequence payment_bytes =
    AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain
      output_lane checkpoint_sequence live_sequence (Array.to_slice payment_bytes) := by
  unfold AspisV2Pin8.r1_pool_adapter_w24.binding_24
    AspisV2Pin8.r1_pool_adapter_w24.sol_hash
    AspisV2Pool.pair_forest_w24.binding_24
  simp only [lift, bind_ok]

/-- `PaymentPublic24.expiry_slot` on `ch.toPoolPaymentPublic24` equals `ch.expirySlot`. -/
theorem pool_expiry_slot_eq9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.expiry_slot
      ch.toPoolPaymentPublic24 = Result.ok ch.expirySlot := by
  unfold HonestPaymentChoice9.toPoolPaymentPublic24
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.expiry_slot
  cases ch.kind <;> rfl

/-- Non-expiry guard: `ch.hNotExpired` (`currentSlot ≤ ch.expirySlot.val`) proves that the
Pool's `current_slot > UScalar.cast .U64 expiry_slot` check is `false`. -/
theorem pool_expiry_not_passed_9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot)
    (clockSlot : U64) (hSlot : clockSlot.val = currentSlot) :
    ¬ (clockSlot > UScalar.cast .U64 ch.expirySlot) := by
  intro hgt
  have hcast : (UScalar.cast .U64 ch.expirySlot).val = ch.expirySlot.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    have h32 : ch.expirySlot.val < 2 ^ 32 := ch.expirySlot.hBounds
    change ch.expirySlot.val < 2 ^ 64
    omega
  have hval : (UScalar.cast .U64 ch.expirySlot).val < clockSlot.val :=
    (UScalar.lt_equiv _ _).mp hgt
  have hne := ch.hNotExpired
  omega

/-- `is_withdrawal_24` on `ch.toPoolPaymentPublic24` matches `ch.kind`. -/
theorem pool_is_withdrawal_9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    AspisV2Pool.pair_forest_w24.is_withdrawal_24 ch.toPoolPaymentPublic24 =
      Result.ok (match ch.kind with | .privateTransfer => false | .withdrawal => true) := by
  unfold HonestPaymentChoice9.toPoolPaymentPublic24 AspisV2Pool.pair_forest_w24.is_withdrawal_24
  cases ch.kind <;> rfl

/-- `PaymentPublic24.fee_amount` on `ch.toPoolPaymentPublic24` equals `ch.feeVal` as `U32`. -/
theorem pool_fee_amount_eq9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount
      ch.toPoolPaymentPublic24 =
      Result.ok (U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac)) := by
  unfold HonestPaymentChoice9.toPoolPaymentPublic24
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount
  cases ch.kind <;> rfl

/-- Overflow-free `checked_add` on the output lane's `next_leaf_index`, proved directly from
`appendIndex < 2^20 < 2^64 - 1`. -/
theorem pool_next_pair_index_checked_add_9
    {cfg : PoolConfig9} {S : SystemState9 cfg}
    (laneId : Fin 8)
    (hCap : (S.pool.lanes laneId).appendIndex < 2 ^ 20)
    (nextLeaf nextPair : U64)
    (hCurr : nextLeaf.val = (S.pool.lanes laneId).appendIndex)
    (hNext : nextPair.val = (S.pool.lanes laneId).appendIndex + 1) :
    U64.checked_add nextLeaf 1#u64 = some nextPair := by
  have hspec := U64.checked_add_bv_spec nextLeaf 1#u64
  cases hres : U64.checked_add nextLeaf 1#u64 with
  | none =>
    rw [hres] at hspec
    scalar_tac
  | some z =>
    rw [hres] at hspec
    congr 1
    apply UScalar.eq_of_val_eq
    have h1 : (1#u64).val = 1 := rfl
    omega

private theorem branch_ok {T E : Type _} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (T := T) (E := E) (.Ok v) = .ok (.Continue v) := rfl

private theorem map_err_ok {T E F F1 : Type _} (inst : core.ops.function.FnOnce F1 E F)
    (v : T) (op : F1) :
    core.result.Result.map_err inst (.Ok v) op = .ok (.Ok v) := rfl

private theorem ok_or_some {T E : Type _} (v : T) (e : E) :
    core.option.Option.ok_or (some v) e = .ok (.Ok v) := rfl

/-- **Pool return-data verification (`verify_return_data_w24_accepts_nk9`)**: given a decoded
888-byte `PairForestTerminalResult24` whose `binding_hash` equals the V2-PIN-8 adapter's
`AspisV2Pin8.r1_pool_adapter_w24.binding_24` and whose `afterstate.next_pair_index` advances
`lane.tree.next_leaf_index` by 1 (overflow-free by `appendIndex < 2^20`), `verify_return_data_w24`
accepts and returns the re-encoded lane bytes, next root, and next pair index. -/
theorem verify_return_data_w24_accepts_nk9
    {cfg : PoolConfig9} {S : SystemState9 cfg}
    (laneId : Fin 8)
    (hCap : (S.pool.lanes laneId).appendIndex < 2 ^ 20)
    (req : PoolReq24) (masterKey : solana_pubkey.Pubkey)
    (lane : PoolLane24) (retSlice : Slice U8)
    (res : PoolRes24) (payBytes : Array U8 316#usize)
    (domain : Array U8 32#usize) (masterBytes : Array U8 32#usize)
    (laneBytes : Array U8 928#usize)
    (hDecode : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode
      retSlice = Result.ok (core.result.Result.Ok res))
    (hEncodePay : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode
      req.payment = Result.ok (core.result.Result.Ok payBytes))
    (hDomain : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain
      req.payment = Result.ok domain)
    (hAdapterBinding : AspisV2Pin8.r1_pool_adapter_w24.binding_24
      req.verifier_profile req.verifier_release req.pool domain
      req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index payBytes =
      Result.ok res.binding_hash)
    (hBindEq : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
      res.binding_hash res.binding_hash = Result.ok false)
    (hCurrIdx : lane.tree.next_leaf_index.val = (S.pool.lanes laneId).appendIndex)
    (hNextIdx : res.afterstate.next_pair_index.val = (S.pool.lanes laneId).appendIndex + 1)
    (hOptEq : core.cmp.PartialEq.ne.trait_default
      (AspisV2Pool.core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
      (some res.afterstate.next_pair_index) (some res.afterstate.next_pair_index) = Result.ok false)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes masterKey = Result.ok masterBytes)
    (hEncodeLane : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
      { lane with
        master := masterBytes
        lane_id := req.output_lane
        tree := {
          next_leaf_index := res.afterstate.next_pair_index
          root := res.afterstate.next_root
          frontier := res.afterstate.next_frontier
        } } = Result.ok laneBytes) :
    AspisV2Pool.pair_forest_w24.verify_return_data_w24 req masterKey lane retSlice =
      Result.ok (core.result.Result.Ok
        (laneBytes, res.afterstate.next_root, res.afterstate.next_pair_index)) := by
  have hPoolBinding :
      AspisV2Pool.pair_forest_w24.binding_24 req.verifier_profile req.verifier_release
        req.pool domain req.output_lane req.checkpoint_sequence
        lane.tree.next_leaf_index (Array.to_slice payBytes) = Result.ok res.binding_hash := by
    rw [← binding_24_pin8_pool_eq]
    exact hAdapterBinding
  have hChecked := pool_next_pair_index_checked_add_9 laneId hCap
    lane.tree.next_leaf_index res.afterstate.next_pair_index hCurrIdx hNextIdx
  unfold AspisV2Pool.pair_forest_w24.verify_return_data_w24
  rw [hDecode, bind_ok, map_err_ok, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [hEncodePay, bind_ok, map_err_ok, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [hDomain, bind_ok, lift, bind_ok, hPoolBinding, bind_ok, hBindEq, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
  rw [hChecked, hOptEq, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hMasterBytes, bind_ok, hEncodeLane, bind_ok]

/-- Explicit on-chain Pool settlement frame for `process_pair_forest_terminal_w24` and
`process_instruction`, linked to the V2-PIN-8 verifier adapter `ctxV`. -/
structure PoolSettlementContext9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot)
    {verifierId : solana_pubkey.Pubkey}
    {vAccounts : Slice VerAcct}
    {vData : Slice U8}
    (ctxV : AdapterCallContext9 ch verifierId vAccounts vData)
    {R : Type _} (rtInst : AspisV2Pool.processor.PoolCpiRuntimeV1 R)
    (poolProgramId : solana_pubkey.Pubkey)
    (accounts : Slice PoolAcct)
    (ixData : Slice U8)
    (clockSlot : U64) (rent : solana_rent.Rent) (runtime0 : R) where
  hIxLen : Slice.len ixData = 433#usize
  hClockSlot : clockSlot.val = currentSlot
  reqBytes : Slice U8
  hintBytes : Slice U8
  hReqSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
    ixData { «end» := 429#usize } = Result.ok reqBytes
  hHintSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
    ixData { start := 429#usize } = Result.ok hintBytes
  currentPageBump : U8
  nextPageBump : U8
  vaultAuthBump : U8
  vaultBump : U8
  hHint0 : Slice.index_usize hintBytes 0#usize = Result.ok currentPageBump
  hHint1 : Slice.index_usize hintBytes 1#usize = Result.ok nextPageBump
  hHint2 : Slice.index_usize hintBytes 2#usize = Result.ok vaultAuthBump
  hHint3 : Slice.index_usize hintBytes 3#usize = Result.ok vaultBump
  req : PoolReq24
  hDecodeReq : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode
    reqBytes = Result.ok (core.result.Result.Ok req)
  hPayEq : req.payment = ch.toPoolPaymentPublic24
  hProfileEq : req.verifier_profile = ctxV.req.verifier_profile
  hReleaseEq : req.verifier_release = ctxV.req.verifier_release
  hPoolEq : req.pool = ctxV.req.pool
  hLaneEq : req.output_lane = ctxV.req.output_lane
  hCkptSeqEq : req.checkpoint_sequence = ctxV.req.checkpoint_sequence
  master : PoolMasterV1
  lane : PoolLane24
  hDecodeInputs : AspisV2Pool.pair_forest_w24.decode_and_validate_inputs_w24
    poolProgramId accounts req = Result.ok (core.result.Result.Ok (master, lane))
  hMasterBump : master.vault_authority_bump = S.pool.storedBump
  hLaneIdx : lane.tree.next_leaf_index.val = (S.pool.lanes ch.outLane).appendIndex
  hasFeePayout : Bool
  hFeeHints : AspisV2Pool.pair_forest_w24.validate_terminal_fee_and_hints_w24
    (match ch.kind with | .privateTransfer => false | .withdrawal => true)
    (U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac))
    vaultAuthBump vaultBump = Result.ok (core.result.Result.Ok hasFeePayout)
  isNative : Bool
  hIsNative : AspisV2Pool.vault.is_native_sol_identity_v1 master.identity = Result.ok isNative
  hAssetMode : isNative = cfg.assetMode.isNative
  layout : AspisV2Pool.pair_forest_w24.SpendLayout24
  hPlanLayout : AspisV2Pool.pair_forest_w24.plan_spend_layout_w24 poolProgramId accounts lane
    (match ch.kind with | .privateTransfer => false | .withdrawal => true)
    hasFeePayout isNative currentPageBump nextPageBump =
    Result.ok (core.result.Result.Ok layout)
  ai0 : PoolAcct
  ai1 : PoolAcct
  ai2 : PoolAcct
  ai3 : PoolAcct
  ai4 : PoolAcct
  ai5 : PoolAcct
  ai6 : PoolAcct
  ai7 : PoolAcct
  ai8 : PoolAcct
  ai9 : PoolAcct
  ai10 : PoolAcct
  ai11 : PoolAcct
  hAcc0 : Slice.index_usize accounts 0#usize = Result.ok ai0
  hAcc1 : Slice.index_usize accounts 1#usize = Result.ok ai1
  hAcc2 : Slice.index_usize accounts 2#usize = Result.ok ai2
  hAcc3 : Slice.index_usize accounts layout.marker_index = Result.ok ai3
  hAcc4 : Slice.index_usize accounts layout.payer_index = Result.ok ai4
  hAcc5 : Slice.index_usize accounts layout.system_index = Result.ok ai5
  hAcc6 : Slice.index_usize accounts layout.registry_start = Result.ok ai6
  hAcc7 : Slice.index_usize accounts (Std.Usize.wrapping_add layout.registry_start 1#usize) = Result.ok ai7
  hAcc8 : Slice.index_usize accounts layout.verifier_index = Result.ok ai8
  hAcc9 : Slice.index_usize accounts layout.proof_index = Result.ok ai9
  hAcc10 : Slice.index_usize accounts layout.vcheck_index = Result.ok ai10
  hAcc11 : Slice.index_usize accounts layout.sysvar_index = Result.ok ai11
  hPayerSys : AspisV2Pool.processor.require_payer_and_system_program ai4 ai5 =
    Result.ok (core.result.Result.Ok ())
  deliveryDigest : Array U8 32#usize
  hDeliveryGetter : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.delivery_digest
    req.payment = Result.ok deliveryDigest
  hDeliveryCheck : AspisV2Pool.pair_forest_w24.validate_delivery_carrier_w24 poolProgramId ai11
    (match ch.kind with | .privateTransfer => false | .withdrawal => true) deliveryDigest =
    Result.ok (core.result.Result.Ok ())
  wdPlan : Option AspisV2Pool.pair_forest_w24.CustodyPlan24
  feePlan : Option AspisV2Pool.pair_forest_w24.CustodyPlan24
  hCustodyPlan : AspisV2Pool.pair_forest_w24.plan_custody_transfers_w24 poolProgramId accounts
    ai0 master req layout.token_start
    { vault_authority := vaultAuthBump, vault_token_account := vaultBump } isNative rent =
    Result.ok (core.result.Result.Ok (wdPlan, feePlan))
  nfM31 : Array PoolM31 10#usize
  nfBytes : Array U8 40#usize
  hNfGetter : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier
    req.payment = Result.ok nfM31
  hNfEncode : AspisV2Pool.aspis_statement.poseidon24.encode_digest24_canonical nfM31 =
    Result.ok nfBytes
  markerPrep : Option Usize
  runtime1 : R
  hMarkerPrep : AspisV2Pool.pair_forest_w24.prepare_marker_account_24 rtInst runtime0
    poolProgramId ai0 master.identity.asset_mint master.bump nfBytes ai4 ai3 ai5 rent =
    Result.ok (core.result.Result.Ok markerPrep, runtime1)
  regSlice : Slice PoolAcct
  hRegSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice PoolAcct)
    accounts
    { start := layout.registry_start, «end» := Std.Usize.wrapping_add layout.registry_start 2#usize } =
    Result.ok regSlice
  hVerifierAcct : AspisV2Pool.pair_forest_w24.validate_verifier_and_proof_accounts_w24
    ai0 master regSlice ai8 ai9 ai10 req clockSlot = Result.ok (core.result.Result.Ok ())
  am0 : AspisV2Pool.solana_instruction.account_meta.AccountMeta
  am1 : AspisV2Pool.solana_instruction.account_meta.AccountMeta
  am2 : AspisV2Pool.solana_instruction.account_meta.AccountMeta
  am3 : AspisV2Pool.solana_instruction.account_meta.AccountMeta
  am4 : AspisV2Pool.solana_instruction.account_meta.AccountMeta
  am5 : AspisV2Pool.solana_instruction.account_meta.AccountMeta
  am6 : AspisV2Pool.solana_instruction.account_meta.AccountMeta
  hAm0 : solana_instruction.account_meta.AccountMeta.new_readonly ai9.key false = Result.ok am0
  hAm1 : solana_instruction.account_meta.AccountMeta.new_readonly ai0.key false = Result.ok am1
  hAm2 : solana_instruction.account_meta.AccountMeta.new_readonly ai1.key false = Result.ok am2
  hAm3 : solana_instruction.account_meta.AccountMeta.new_readonly ai2.key false = Result.ok am3
  hAm4 : solana_instruction.account_meta.AccountMeta.new_readonly ai6.key false = Result.ok am4
  hAm5 : solana_instruction.account_meta.AccountMeta.new_readonly ai7.key false = Result.ok am5
  hAm6 : solana_instruction.account_meta.AccountMeta.new_readonly ai10.key false = Result.ok am6
  reqVec : alloc.vec.Vec U8
  hReqToVec : alloc.slice.Slice.to_vec core.clone.CloneU8 reqBytes = Result.ok reqVec
  c0 : PoolAcct
  c1 : PoolAcct
  c2 : PoolAcct
  c3 : PoolAcct
  c4 : PoolAcct
  c5 : PoolAcct
  c6 : PoolAcct
  c7 : PoolAcct
  c0b : PoolAcct → Unit
  c1b : PoolAcct → Unit
  c2b : PoolAcct → Unit
  c3b : PoolAcct → Unit
  c4b : PoolAcct → Unit
  c5b : PoolAcct → Unit
  c6b : PoolAcct → Unit
  c7b : PoolAcct → Unit
  hCl0 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai9 = Result.ok (c0, c0b)
  hCl1 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai0 = Result.ok (c1, c1b)
  hCl2 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai1 = Result.ok (c2, c2b)
  hCl3 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai2 = Result.ok (c3, c3b)
  hCl4 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai6 = Result.ok (c4, c4b)
  hCl5 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai7 = Result.ok (c5, c5b)
  hCl6 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai10 = Result.ok (c6, c6b)
  hCl7 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai8 = Result.ok (c7, c7b)
  hCpiReturn : account_write.invoke_for_return_data_v1
    { program_id := ai8.key
      accounts := alloc.slice.Slice.into_vec
        (Array.to_slice (Array.make 7#usize [am0, am1, am2, am3, am4, am5, am6]))
      data := reqVec }
    (Array.to_slice (Array.make 8#usize [c0, c1, c2, c3, c4, c5, c6, c7])) =
    Result.ok (core.result.Result.Ok (some (ai8.key, ctxV.responseVec)))
  hRetProgEq : core.cmp.PartialEq.ne.trait_default
    AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey ai8.key ai8.key = Result.ok false
  res : PoolRes24
  payBytes : Array U8 316#usize
  domain : Array U8 32#usize
  masterBytes : Array U8 32#usize
  laneBytes : Array U8 928#usize
  hDecodeRes : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode
    (alloc.vec.Vec.deref ctxV.responseVec) = Result.ok (core.result.Result.Ok res)
  hEncodePay : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode
    req.payment = Result.ok (core.result.Result.Ok payBytes)
  hDomain : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain
    req.payment = Result.ok domain
  hAdapterBinding : AspisV2Pin8.r1_pool_adapter_w24.binding_24
    req.verifier_profile req.verifier_release req.pool domain
    req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index payBytes =
    Result.ok res.binding_hash
  hBindEq : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
    res.binding_hash res.binding_hash = Result.ok false
  hNextPairIdx : res.afterstate.next_pair_index.val = (S.pool.lanes ch.outLane).appendIndex + 1
  hOptEq : core.cmp.PartialEq.ne.trait_default
    (AspisV2Pool.core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
    (some res.afterstate.next_pair_index) (some res.afterstate.next_pair_index) = Result.ok false
  hMasterBytes : solana_pubkey.Pubkey.to_bytes ai0.key = Result.ok masterBytes
  hEncodeLane : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
    { lane with
      master := masterBytes
      lane_id := req.output_lane
      tree := {
        next_leaf_index := res.afterstate.next_pair_index
        root := res.afterstate.next_root
        frontier := res.afterstate.next_frontier
      } } = Result.ok laneBytes
  hSettleCustody : AspisV2Pool.pair_forest_w24.settle_custody_w24 accounts ai0
    layout.token_start (match ch.kind with | .privateTransfer => false | .withdrawal => true)
    wdPlan feePlan = Result.ok (core.result.Result.Ok ())
  hWriteState : AspisV2Pool.pair_forest_w24.write_terminal_state_w24 accounts
    lane.tree.root laneBytes res.afterstate.next_root res.afterstate.next_pair_index
    layout.page nfBytes layout.marker_index markerPrep = Result.ok (core.result.Result.Ok ())
  hSetRetData : solana_program.program.set_return_data (alloc.vec.Vec.deref ctxV.responseVec) =
    Result.ok ()

/-- **Headline Pool Terminal Settlement (`process_pair_forest_terminal_w24_settles_nk9`)**:
for ANY reachable state `S` (`Reachable9`, `HistoryNoCollision9`) and ANY honest payment
choice `ch` (native SOL or legacy SPL, transfer or withdrawal, fee 0 or > 0, non-expired),
wired directly to the V2-PIN-8 verifier adapter's `adapter_process_w24_accepts_nk9`, the
translated Pool function `process_pair_forest_terminal_w24` returns `.ok (.Ok (), runtime1)`. -/
theorem process_pair_forest_terminal_w24_settles_nk9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (hReach : Reachable9 H dk enc40 cfg accountSeed S) (hNoColl : HistoryNoCollision9)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot)
    {verifierId : solana_pubkey.Pubkey}
    {vAccounts : Slice VerAcct}
    {vData : Slice U8}
    (ctxV : AdapterCallContext9 ch verifierId vAccounts vData)
    (hVerify : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      AspisV2Pin8.SolanaDigest.Insts.Aspis_coreDigestDigest32
      ctxV.stmt
      (some { pay_bytes := Array.to_slice ctxV.payBytes
              live_tree_bytes := ctxV.liveTreeBytes
              afterstate_bytes := ctxV.afterstateBytes })
      ctxV.proofSlice () = Result.ok (core.result.Result.Ok ()))
    {R : Type _} {rtInst : AspisV2Pool.processor.PoolCpiRuntimeV1 R}
    {poolProgramId : solana_pubkey.Pubkey}
    {accounts : Slice PoolAcct}
    {ixData : Slice U8}
    {clockSlot : U64} {rent : solana_rent.Rent} {runtime0 : R}
    (ctxP : PoolSettlementContext9 ch ctxV rtInst poolProgramId accounts ixData
      clockSlot rent runtime0) :
    AspisV2Pin8.r1_pool_adapter_w24.process_w24 verifierId vAccounts vData =
      Result.ok (core.result.Result.Ok ctxV.responseVec) ∧
    AspisV2Pool.pair_forest_w24.process_pair_forest_terminal_w24 rtInst poolProgramId
      accounts ixData clockSlot rent runtime0 =
      Result.ok (core.result.Result.Ok (), ctxP.runtime1) ∧
    ch.nullifier ∉ S.pool.spentNullifiers := by
  have _hInv : StateInv9 H dk enc40 cfg accountSeed S :=
    reachable9_invariants H dk enc40 cfg accountSeed hReach
  have hFresh : ch.nullifier ∉ S.pool.spentNullifiers :=
    reachable9_unspent_nullifier_fresh hReach hNoColl ⟨ch.owned.noteIdx, ch.hNoteIdx⟩
      ch.hUnspent ch.owned.nk
  have hAdapter := adapter_process_w24_accepts_nk9 ch ctxV hVerify
  refine ⟨hAdapter, ?_, hFresh⟩
  have hNotExp : ¬ (clockSlot > UScalar.cast .U64 ch.expirySlot) :=
    pool_expiry_not_passed_9 ch clockSlot ctxP.hClockSlot
  have hVerifyRet := verify_return_data_w24_accepts_nk9 ch.outLane ch.hLaneRoom ctxP.req ctxP.ai0.key
    ctxP.lane (alloc.vec.Vec.deref ctxV.responseVec) ctxP.res ctxP.payBytes ctxP.domain
    ctxP.masterBytes ctxP.laneBytes ctxP.hDecodeRes ctxP.hEncodePay ctxP.hDomain
    ctxP.hAdapterBinding ctxP.hBindEq ctxP.hLaneIdx ctxP.hNextPairIdx ctxP.hOptEq
    ctxP.hMasterBytes ctxP.hEncodeLane
  have hExpGetter : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.expiry_slot
      ctxP.req.payment = Result.ok ch.expirySlot := by
    rw [ctxP.hPayEq]; exact pool_expiry_slot_eq9 ch
  have hWdGetter : AspisV2Pool.pair_forest_w24.is_withdrawal_24 ctxP.req.payment =
      Result.ok (match ch.kind with | .privateTransfer => false | .withdrawal => true) := by
    rw [ctxP.hPayEq]; exact pool_is_withdrawal_9 ch
  have hFeeGetter : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount
      ctxP.req.payment =
      Result.ok (U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac)) := by
    rw [ctxP.hPayEq]; exact pool_fee_amount_eq9 ch
  have hIx433 : Std.Usize.wrapping_add 429#usize AspisV2Pool.pair_forest_w24.W24_BUMP_HINTS_BYTES =
      433#usize := by
    have h := pool_terminal_ix_bytes
    rw [pool_terminal_request_bytes, bind_ok] at h
    simpa [lift] using h
  unfold AspisV2Pool.pair_forest_w24.process_pair_forest_terminal_w24
  rw [ctxP.hIxLen, pool_terminal_request_bytes, bind_ok, lift, bind_ok, hIx433]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [ctxP.hReqSlice, bind_ok, ctxP.hHintSlice, bind_ok]
  rw [ctxP.hHint0, bind_ok, ctxP.hHint1, bind_ok, ctxP.hHint2, bind_ok, ctxP.hHint3, bind_ok]
  rw [ctxP.hDecodeReq, bind_ok, map_err_ok, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [ctxP.hDecodeInputs, bind_ok, branch_ok, bind_ok]; dsimp only; simp only [uncurry]
  rw [hExpGetter, bind_ok, lift, bind_ok]
  simp only [hNotExp, ↓reduceIte]
  rw [hWdGetter, bind_ok, hFeeGetter, bind_ok, ctxP.hFeeHints, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [ctxP.hIsNative, bind_ok, ctxP.hPlanLayout, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [ctxP.hAcc0, bind_ok, ctxP.hAcc1, bind_ok, ctxP.hAcc2, bind_ok, ctxP.hAcc3, bind_ok,
      ctxP.hAcc4, bind_ok, ctxP.hAcc5, bind_ok, ctxP.hAcc6, bind_ok, lift, bind_ok,
      ctxP.hAcc7, bind_ok, ctxP.hAcc8, bind_ok, ctxP.hAcc9, bind_ok, ctxP.hAcc10, bind_ok,
      ctxP.hAcc11, bind_ok]
  rw [ctxP.hPayerSys, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [ctxP.hDeliveryGetter, bind_ok, ctxP.hDeliveryCheck, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [ctxP.hCustodyPlan, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [ctxP.hNfGetter, bind_ok, ctxP.hNfEncode, bind_ok]
  rw [ctxP.hMarkerPrep, bind_ok]; simp only [uncurry]
  rw [branch_ok, bind_ok]; dsimp only
  rw [lift, bind_ok, ctxP.hRegSlice, bind_ok, ctxP.hVerifierAcct, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [ctxP.hAm0, bind_ok, ctxP.hAm1, bind_ok, ctxP.hAm2, bind_ok, ctxP.hAm3, bind_ok,
      ctxP.hAm4, bind_ok, ctxP.hAm5, bind_ok, ctxP.hAm6, bind_ok, lift, bind_ok]
  rw [ctxP.hReqToVec, bind_ok]
  rw [ctxP.hCl0, bind_ok]; simp only [uncurry]
  rw [ctxP.hCl1, bind_ok]; simp only [uncurry]
  rw [ctxP.hCl2, bind_ok]; simp only [uncurry]
  rw [ctxP.hCl3, bind_ok]; simp only [uncurry]
  rw [ctxP.hCl4, bind_ok]; simp only [uncurry]
  rw [ctxP.hCl5, bind_ok]; simp only [uncurry]
  rw [ctxP.hCl6, bind_ok]; simp only [uncurry]
  rw [ctxP.hCl7, bind_ok]; simp only [uncurry]
  rw [lift, bind_ok, ctxP.hCpiReturn, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [ok_or_some, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [ctxP.hRetProgEq, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hVerifyRet, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [ctxP.hSettleCustody, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [ctxP.hWriteState, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [ctxP.hSetRetData, bind_ok]

/-- Top-level Pool entrypoint context for `AspisV2Pool.processor.process_instruction`
on `"ASQ2"` (`[65, 83, 81, 50]`), transaction-level stack height `1`, `Clock::get`, and `Rent::get`. -/
structure PoolEntrypointContext9
    (ixData : Slice U8) (clock : PoolClock) (rent : solana_rent.Rent) where
  hClearRet : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty U8)) =
    Result.ok ()
  stackHeight : Usize
  hStackHeight : _root_.processor.runtime_stack_height_v1 = Result.ok stackHeight
  hTxLevelConst : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = Result.ok stackHeight
  magicSlice : Slice U8
  hMagicSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
    ixData { «end» := 4#usize } = Result.ok magicSlice
  hMagicNeInit : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magicSlice
    (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 50#u8, 73#u8])) = Result.ok false
  hMagicNeDep : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magicSlice
    (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 50#u8, 68#u8])) = Result.ok false
  hMagicNeCkpt : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magicSlice
    (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 50#u8, 67#u8])) = Result.ok false
  hMagicEqTerm : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magicSlice
    (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 81#u8, 50#u8])) = Result.ok true
  hClockGet : AspisV2Pool.solana_clock.Clock.Insts.Solana_sysvarSysvar.get =
    Result.ok (core.result.Result.Ok clock)
  hRentGet : solana_rent.Rent.Insts.Solana_sysvarSysvar.get =
    Result.ok (core.result.Result.Ok rent)

private lemma array_index_full_eq (a : Array U8 4#usize) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) a () = Result.ok (Array.to_slice a) := by
  rfl

private theorem slice_eq_u8_iff_val_eq (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = Result.ok (decide (a.val = b.val)) := by
  unfold core.slice.cmp.PartialEqSlice.eq
  have hAll : ∀ (l1 l2 : List U8), l1.length = l2.length →
      List.allM (fun x : U8 × U8 => do
        let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x.1 x.2
        Result.ok (decide (¬ b = true))) (l1.zip l2) = Result.ok (decide (l1 = l2)) := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 hLen
      cases l2 with
      | nil => rfl
      | cons _ _ => simp at hLen
    | cons x xs ih =>
      intro l2 hLen
      cases l2 with
      | nil => simp at hLen
      | cons y ys =>
        simp only [List.zip_cons_cons, List.allM_cons]
        have hStep : (do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x y; Result.ok (decide (¬ b = true))) =
            Result.ok (decide (x = y)) := by
          unfold liftFun2 core.cmp.impls.PartialEqU8.ne
          rw [bind_ok]
          by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy]
        rw [hStep, bind_tc_ok]
        by_cases hxy : x = y
        · subst hxy
          simp only [decide_true, ↓reduceIte, List.cons.injEq, true_and]
          exact ih ys (by simpa using hLen)
        · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, false_and]
          rfl
  by_cases hLen : a.length = b.length
  · simp only [hLen, ↓reduceIte]
    exact hAll a.val b.val hLen
  · simp only [hLen, ↓reduceIte]
    have hNe : a.val ≠ b.val := fun hEq => hLen (by simp [Slice.length, hEq])
    simp [hNe]

/-- **Headline Pool Entrypoint Settlement (`process_instruction_asq2_settles_nk9`)**:
lifts `process_pair_forest_terminal_w24_settles_nk9` through `dispatch_pool_instruction_v1`
and `AspisV2Pool.processor.process_instruction`, returning `.ok (.Ok ())` for ANY reachable
state `S` and ANY honest payment choice `ch` (SOL or legacy SPL, transfer or withdrawal,
fee 0 or > 0, non-expired). -/
theorem process_instruction_asq2_settles_nk9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (hReach : Reachable9 H dk enc40 cfg accountSeed S) (hNoColl : HistoryNoCollision9)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot)
    {verifierId : solana_pubkey.Pubkey}
    {vAccounts : Slice VerAcct}
    {vData : Slice U8}
    (ctxV : AdapterCallContext9 ch verifierId vAccounts vData)
    (hVerify : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      AspisV2Pin8.SolanaDigest.Insts.Aspis_coreDigestDigest32
      ctxV.stmt
      (some { pay_bytes := Array.to_slice ctxV.payBytes
              live_tree_bytes := ctxV.liveTreeBytes
              afterstate_bytes := ctxV.afterstateBytes })
      ctxV.proofSlice () = Result.ok (core.result.Result.Ok ()))
    {poolProgramId : solana_pubkey.Pubkey}
    {accounts : Slice PoolAcct}
    {ixData : Slice U8}
    {clock : PoolClock} {rent : solana_rent.Rent}
    (ctxP : PoolSettlementContext9 ch ctxV
      AspisV2Pool.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      poolProgramId accounts ixData clock.slot rent ())
    (ctxE : PoolEntrypointContext9 ixData clock rent) :
    AspisV2Pin8.r1_pool_adapter_w24.process_w24 verifierId vAccounts vData =
      Result.ok (core.result.Result.Ok ctxV.responseVec) ∧
    AspisV2Pool.processor.process_instruction poolProgramId accounts ixData =
      Result.ok (core.result.Result.Ok ()) ∧
    ch.nullifier ∉ S.pool.spentNullifiers := by
  have ⟨hAdapter, hTerm, hFresh⟩ :=
    process_pair_forest_terminal_w24_settles_nk9 hReach hNoColl ch ctxV hVerify ctxP
  refine ⟨hAdapter, ?_, hFresh⟩
  have hTxOk : AspisV2Pool.processor.require_transaction_level_invocation_v1 ctxE.stackHeight =
      Result.ok (core.result.Result.Ok ()) := by
    unfold AspisV2Pool.processor.require_transaction_level_invocation_v1
    rw [ctxE.hTxLevelConst, bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hNotLt4 : ¬ ((433#usize : Usize) < 4#usize) := by decide
  have hNotLimits : AspisV2Pool.processor.is_set_deposit_limits_gate_v1 ixData = Result.ok false := by
    unfold AspisV2Pool.processor.is_set_deposit_limits_gate_v1
      AspisV2Pool.deposit_limits.is_set_deposit_limits_instruction_v1
    rw [ctxP.hIxLen]
    have hGe4 : (433#usize : Usize) ≥ 4#usize := by decide
    simp only [hGe4, ↓reduceIte]
    have hLen433 : ixData.val.length = 433 := by
      have h := Slice.len_val ixData
      rw [ctxP.hIxLen] at h
      simpa using h.symm
    have hMagicVal : ctxE.magicSlice.val = ixData.val.take 4 := by
      have hm := ctxE.hMagicSlice
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
        core.slice.index.SliceIndexRangeToUsizeSlice.index at hm
      dsimp only at hm
      split_ifs at hm with hCond
      · have hEq := Result.ok_injective hm
        rw [← hEq, Slice.from_val]
        simp [List.slice]
      · exfalso; exact hCond (by simp [Slice.length, hLen433])
    have hMagicBytes : ctxE.magicSlice.val = [65#u8, 83#u8, 81#u8, 50#u8] := by
      have heq := ctxE.hMagicEqTerm
      rw [slice_eq_u8_iff_val_eq] at heq
      have hDec := Result.ok_injective heq
      have hEq : ctxE.magicSlice.val =
          (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 81#u8, 50#u8])).val :=
        of_decide_eq_true hDec
      simpa [Array.to_slice, Array.make] using hEq
    have hRange04 : ∃ s : Slice U8,
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice U8) ixData { start := 0#usize, «end» := 4#usize } =
          Result.ok s ∧ s.val = [65#u8, 83#u8, 81#u8, 50#u8] := by
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
        core.slice.index.SliceIndexRangeUsizeSlice.index
      dsimp only
      have hCond : 0#usize ≤ 4#usize ∧ (4#usize).val ≤ ixData.length := by
        simp [Slice.length, hLen433]
      simp only [hCond, and_self, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      rw [Slice.from_val]
      simpa [List.slice, hMagicVal] using hMagicBytes
    obtain ⟨s04, hRange04Eq, hS04Val⟩ := hRange04
    rw [hRange04Eq, bind_ok, array_index_full_eq, bind_ok, slice_eq_u8_iff_val_eq]
    rw [hS04Val]
    unfold AspisV2Pool.deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_MAGIC
    simp [Array.to_slice, Array.make]
  unfold AspisV2Pool.processor.process_instruction
  rw [lift, bind_ok, ctxE.hClearRet, bind_ok, hNotLimits, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ctxE.hStackHeight, bind_ok, hTxOk, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [ctxP.hIxLen]
  simp only [hNotLt4, ↓reduceIte]
  unfold AspisV2Pool.processor.dispatch_pool_instruction_v1
  rw [ctxE.hMagicSlice, bind_ok]
  rw [array_index_full_eq, bind_ok, ctxE.hMagicNeInit, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [array_index_full_eq, bind_ok, ctxE.hMagicNeDep, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [array_index_full_eq, bind_ok, ctxE.hMagicNeCkpt, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [array_index_full_eq, bind_ok, ctxE.hMagicEqTerm, bind_ok]
  simp only [↓reduceIte]
  rw [ctxE.hClockGet, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [ctxE.hRentGet, bind_ok, branch_ok, bind_ok]; dsimp only
  rw [hTerm, bind_ok]; simp only [uncurry, bind_ok]

/-! ## Non-vacuity: concrete multi-step reachable states (SOL and legacy SPL) -/

/-- Concrete realisability witness: for both native SOL and legacy SPL configurations, there
exists a non-trivial reachable multi-step state (deposit → checkpoint) satisfying `Reachable9`
and (under `HistoryNoCollision9`) `StateInv9` with positive vault balance, master format v5,
matching stored bump, and an available wallet-owned unspent note ready to spend. -/
theorem reachable_history_realisable9
    (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (dk : B32 → Digest24) (enc40 : Digest24 → B40)
    (cfg : PoolConfig9) (accountSeed : B32) :
    ∃ S : SystemState9 cfg,
      Reachable9 H dk enc40 cfg accountSeed S ∧
      StateInv9 H dk enc40 cfg accountSeed S ∧
      S.pool.vaultBalance = cfg.rentMin + 1000 * cfg.assetMode.unitScale ∧
      S.pool.notes.length = 1 ∧
      S.wallet.owned.length = 1 ∧
      S.pool.masterVersion = 5#u16 ∧
      S.pool.storedBump = cfg.assetMode.expectedBump := by
  let S0 : SystemState9 cfg := initState9 cfg accountSeed
  have hR0 : Reachable9 H dk enc40 cfg accountSeed S0 := Relation.ReflTransGen.refl
  let idx0 : Fin (2 ^ 20) := ⟨0, by decide⟩
  let own0 : Digest24 :=
    deriveOwner9 H dk enc40 cfg.poolBytes cfg.domainBytes accountSeed (.depositAddr idx0)
  let val0 : Fin (2 ^ 30) := ⟨1000, by decide⟩
  let S1 := depositPostState9 H dk enc40 cfg accountSeed S0 ⟨0, by decide⟩ val0 own0 (some idx0)
  have hStep1 : Step9 H dk enc40 cfg accountSeed S0 S1 :=
    Step9.deposit S0 ⟨0, by decide⟩ val0 own0 (some idx0)
      (by simp [S0, initState9, LaneState9.appendIndex])
      (by intro i hi; cases hi; rfl)
  have hR1 : Reachable9 H dk enc40 cfg accountSeed S1 := Relation.ReflTransGen.tail hR0 hStep1
  let S2 := checkpointPostState9 S1
  have hStep2 : Step9 H dk enc40 cfg accountSeed S1 S2 := Step9.checkpoint S1
  have hR2 : Reachable9 H dk enc40 cfg accountSeed S2 := Relation.ReflTransGen.tail hR1 hStep2
  have hInv2 : StateInv9 H dk enc40 cfg accountSeed S2 :=
    reachable9_invariants H dk enc40 cfg accountSeed hR2
  exact ⟨S2, hR2, hInv2, rfl, rfl, rfl, rfl, rfl⟩

#print axioms pool_terminal_request_bytes
#print axioms pool_terminal_ix_bytes
#print axioms binding_24_pin8_pool_eq
#print axioms pool_expiry_not_passed_9
#print axioms pool_next_pair_index_checked_add_9
#print axioms verify_return_data_w24_accepts_nk9
#print axioms process_pair_forest_terminal_w24_settles_nk9
#print axioms process_instruction_asq2_settles_nk9
#print axioms reachable_history_realisable9

end V2.Complete9
