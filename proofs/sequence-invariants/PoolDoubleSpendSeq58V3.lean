import PoolDoubleSpendPreserve58
import AspisWithdrawTagFlag26

/-!
Third pass (`gm-dsinv3`) on the double-spend sequence induction for `Transactions13`
under `TxClassFee58`.

TARGET LINE: release on main 61abe449c8f
(selection build/proofs/selection/SELECTION-RELEASE-20261208.tsv, 9,881 modules,
one environment); the Pool program's translation AspisX2 as selected there;
custody lane ("fund-v3"); adopted rows on main + `CandidateRuntimePoolOwnerWrite`
(adopted 8 Dec ~21:04 UTC / 21:10 UTC); NO other new runtime row added.

Goals discharged / refined in this module:
- (a) `deposit49_txPaymentNullifier_none`: PROVES `txPaymentNullifier pool t = none`
  for all 5 deposit constructors of `Tx49` (`NonTerminalPoolTx58.deposit49`) directly
  from the emitted decoders (deposit byte 5 is `0#u8`, whereas terminal
  `transition_kind` rejects `0#u8`). For `NonTerminalPoolTx58.checkpoint`,
  `txPaymentNullifier pool t = none` CANNOT follow from `TxClass58.checkpoint`
  because `TxClass58.checkpoint` constrains only `ix.program_id = pool` and
  `ForeignOnly43 pool token body` without identifying the Pool handler, and a real
  zero-fee private transfer satisfies `TxClass58.checkpoint` while having
  `txPaymentNullifier pool t = some n`. Thus `hNonTerminalPoolNoNullifier` narrows
  strictly to `hCheckpointNoNullifier`.
- (b) `markerKey pool master n` is CONCRETELY DEFINED from the Pool's marker-address
  derivation (`encode_digest_canonical` → `pool_v1_pair_forest_nullifier_marker_address`,
  i.e. `hashv` → `pack_pool_v1_pair_forest_marker_seed_v1` → `from_utf8` →
  `Pubkey.create_with_seed`). `withdrawal_marker_key_eq` and
  `withdrawalFee_marker_key_eq` PROVE `markerKey pool (a 0).key n = (a 4).key`
  (key equality only; no injectivity assumed or proved). The remaining binding
  premise is purely `hSingleMaster` (`(a 0).key = master`, because `TxClassFee58`
  indexes by vault token account `key = (a 12).key`, not master `(a 0).key`).
- (c) `committed_nullifier_verifier_link` uses `verifier_nullifier_eq_pool_nullifier`
  (`PoolDoubleSpendSeq58V2.lean:296`) to link every listed nullifier in
  `committedNullifiers` to the verifier's `decoded.nullifier` for the same
  388-byte request bytes (under the named codec-bridge premise `hCodecBridge`,
  proved on `archive wip/e2e` as `E2ERequestCodecBridge.pool_encode_verifier_decode_eq`,
  not on `main 61abe449c8f`).
- (d) Uses `AspisSequenceInvariants.PoolPreserve58.pool_sequence_no_double_spend_fee58_v3`
  (`PoolDoubleSpendPreserve58.lean:2058`), where `hPoolPreserve` is DISCHARGED.
- (e) `hTerminalFaithful` (`RuntimeFaithful31`), `hDepositFaithful` (`FaithfulLogs6`),
  and `hCheckpointSource` (`CheckpointPoolSource58`) remain named UNADOPTED open
  premises. `CandidateRuntimePoolOwnerWrite` (`hForeignPoolFrame` / `ownerRow`) IS
  adopted (data, owner, and lamports non-decrease).
-/

set_option autoImplicit false
noncomputable section

namespace AspisSequenceInvariants.PoolSeq58V3

open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.State AspisRefine.State.RawMarker8 AspisRefine.State.MarkerFold33
open AspisRefine.State.Log5 AspisRefine.State.Runtime6
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix10 AspisRefine.BorrowFix18
open AspisRefine.BorrowFix24 AspisRefine.BorrowFix41 AspisRefine.BorrowFix43
open AspisRefine.BorrowFix44 AspisRefine.BorrowFix49 AspisRefine.BorrowFix51
open AspisRefine.BorrowFix58 AspisRefine.Fee27 AspisRefine.FeeL1
open AspisRefine.TagFlag26
open AspisRefine.Pool.VaultCons
open AspisSequenceInvariants AspisSequenceInvariants.PoolSeq58
open AspisSequenceInvariants.PoolSeq58V2 AspisSequenceInvariants.PoolPreserve58

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Goal (a): `deposit49_txPaymentNullifier_none` -/

/-- Helper: `from_residual` never produces `.ok (.Ok _)`. -/
private theorem from_residual_ne_ok {T E F : Type}
    (inst : core.convert.From F E) (err : E) (v : T) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst
      (core.result.Result.Err err) ≠ .ok (.Ok v) := by
  intro h
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective h

/-- Helper: `Slice.index_usize s 5#usize = .ok v ↔ s.val[5]? = some v`. -/
private theorem slice_index_usize_5_iff (s : Slice U8) (v : U8) :
    Slice.index_usize s 5#usize = .ok v ↔ s.val[5]? = some v := by
  simp only [Slice.index_usize]
  cases h : s[(5#usize)]? with
  | none =>
    have h' : s.val[5]? = none := h
    simp [h']
  | some x =>
    have h' : s.val[5]? = some x := h
    simp [h', Result.ok.injEq]

/-- A successful `decode_deposit_instruction_with_magic_v1` requires byte 5 to be `0#u8`. -/
theorem deposit_instruction_byte5_zero
    (bytes : Slice U8) (magic : Array U8 4#usize) (req : deposit.DepositRequestV1)
    (h : deposit_transport.decode_deposit_instruction_with_magic_v1 bytes magic = .ok (.Ok req)) :
    Slice.index_usize bytes 5#usize = .ok 0#u8 := by
  unfold deposit_transport.decode_deposit_instruction_with_magic_v1 at h
  by_cases h1 : Slice.len bytes < deposit_transport.POOL_V1_DEPOSIT_INSTRUCTION_HEADER_BYTES
  · simp only [h1, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨i2, _, h⟩ := bind_ok_inv _ _ _ h
    by_cases h2 : Slice.len bytes > i2
    · simp only [h2, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨s, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨s1, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
      by_cases h3 : b = true
      · simp only [h3, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
      · simp only [h3, ↓reduceIte] at h
        obtain ⟨i3, _, h⟩ := bind_ok_inv _ _ _ h
        by_cases h4 : (i3 != deposit_transport.POOL_V1_DEPOSIT_INSTRUCTION_VERSION) = true
        · simp only [h4, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
        · simp only [h4, ↓reduceIte] at h
          obtain ⟨i4, hi4, h⟩ := bind_ok_inv _ _ _ h
          by_cases h5 : (i4 != 0#u8) = true
          · simp only [h5, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
          · have hEq : i4 = 0#u8 := by
              by_contra hne
              exact h5 (by simp [bne_iff_ne, hne])
            rw [hEq] at hi4
            exact hi4

/-- A successful `process_pair_forest_deposit_with_runtime_v1` requires byte 5 of
`instruction_data` to be `0#u8`. -/
theorem process_deposit_byte5_zero {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (rt rtOut : R)
    (h : pair_forest.process_pair_forest_deposit_with_runtime_v1 inst pool accounts data rent rt =
      .ok (.Ok (), rtOut)) :
    Slice.index_usize data 5#usize = .ok 0#u8 := by
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1 at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e => simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h
  | Ok inputs =>
    unfold pair_forest.load_deposit_inputs_v1 at hr
    obtain ⟨r0, hr0, hr⟩ := bind_ok_inv _ _ _ hr
    cases r0 with
    | Err e =>
      obtain ⟨r1, hr1, hr⟩ := bind_ok_inv _ _ _ hr
      unfold core.result.Result.map_err at hr1
      obtain ⟨pe, _, hr1⟩ := bind_ok_inv _ _ _ hr1
      cases Result.ok_injective hr1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hr
      exact absurd hr (from_residual_ne_ok _ _ _)
    | Ok drv =>
      unfold pair_forest.decode_pair_forest_deposit_instruction_v1 at hr0
      exact deposit_instruction_byte5_zero data
        pair_forest.POOL_V1_PAIR_FOREST_DEPOSIT_INSTRUCTION_MAGIC drv hr0

/-- `transition_kind 0#u8` always returns `Err InvalidTransitionKind`. -/
private theorem transition_kind_zero :
    aspis_statement.pool_v1.pair_forest_terminal.transition_kind 0#u8 =
      .ok (.Err .InvalidTransitionKind) := by
  unfold aspis_statement.pool_v1.pair_forest_terminal.transition_kind
  simp only [Std.U8.wrapping_add, UScalar.cast, lift, bind_ok]
  split
  · exfalso; revert ‹_›; decide
  · split
    · exfalso; revert ‹_›; decide
    · rfl

/-- `decode_pool_v1_pair_forest_terminal_request_v1` rejects any slice whose byte 5 is `0#u8`. -/
theorem terminal_decode_byte5_ne_zero
    (bytes : Slice U8)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (h : aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      bytes = .ok (.Ok req)) :
    Slice.index_usize bytes 5#usize ≠ .ok 0#u8 := by
  intro h5
  unfold aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 at h
  obtain ⟨i1, _, h⟩ := bind_ok_inv _ _ _ h
  by_cases h1 : (Slice.len bytes != i1) = true
  · simp only [h1, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨s, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s1, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
    by_cases h2 : b = true
    · simp only [h2, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨i2, _, h⟩ := bind_ok_inv _ _ _ h
      by_cases h3 : (i2 != aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION) = true
      · simp only [h3, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
      · simp only [h3, ↓reduceIte] at h
        rw [h5, bind_ok, transition_kind_zero, bind_ok] at h
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        exact absurd h (from_residual_ne_ok _ _ _)

/-- If byte 5 of `data` is `0#u8`, `load_terminal_inputs_v1` cannot succeed. -/
theorem load_terminal_inputs_ne_of_byte5_zero
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (h5 : Slice.index_usize data 5#usize = .ok 0#u8)
    (inputs : pair_forest.TerminalInputsV1) :
    pair_forest.load_terminal_inputs_v1 pool accounts data ≠ .ok (.Ok inputs) := by
  intro hLoad
  unfold pair_forest.load_terminal_inputs_v1 at hLoad
  obtain ⟨r, hr, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
    exact absurd hLoad (from_residual_ne_ok _ _ _)
  | Ok p =>
    rcases p with ⟨reqBytes, hints⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
    obtain ⟨r1, hr1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
      exact absurd hLoad (from_residual_ne_ok _ _ _)
    | Ok req =>
      have hDec := box_request26 reqBytes req hr1
      have hPre := split_prefix26 data reqBytes hints hr
      have hInBounds : 5 < reqBytes.val.length := by
        unfold aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 at hDec
        obtain ⟨i1, _, hDec⟩ := bind_ok_inv _ _ _ hDec
        by_cases h1 : (Slice.len reqBytes != i1) = true
        · simp only [h1, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hDec
        · simp only [h1, ↓reduceIte] at hDec
          obtain ⟨s, _, hDec⟩ := bind_ok_inv _ _ _ hDec
          obtain ⟨s1, _, hDec⟩ := bind_ok_inv _ _ _ hDec
          obtain ⟨b, _, hDec⟩ := bind_ok_inv _ _ _ hDec
          by_cases h2 : b = true
          · simp only [h2, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hDec
          · simp only [h2, ↓reduceIte] at hDec
            obtain ⟨i2, _, hDec⟩ := bind_ok_inv _ _ _ hDec
            by_cases h3 : (i2 != aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION) = true
            · simp only [h3, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hDec
            · simp only [h3, ↓reduceIte] at hDec
              obtain ⟨i3, hi3, _⟩ := bind_ok_inv _ _ _ hDec
              have hget := (slice_index_usize_5_iff reqBytes i3).mp hi3
              exact (List.getElem?_eq_some_iff.mp hget).1
      have hData5 : data.val[5]? = some 0#u8 := (slice_index_usize_5_iff data 0#u8).mp h5
      have hReq5 : Slice.index_usize reqBytes 5#usize = .ok 0#u8 :=
        (slice_index_usize_5_iff reqBytes 0#u8).mpr (by rw [hPre, List.getElem?_take_of_lt hInBounds, hData5])
      exact terminal_decode_byte5_ne_zero reqBytes req hDec hReq5

/-- Helper: if `t` has a sole root call whose instruction data has byte 5 equal
to `0#u8`, then `txPaymentNullifier pool t = none`. -/
private theorem txPaymentNullifier_none_of_sole_call_byte5_zero
    {pool token system : solana_pubkey.Pubkey}
    {root : Execution21} {entryIx : solana_instruction.Instruction}
    {accounts : Slice solana_account_info.AccountInfo}
    {data : Slice U8} {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (hData : entryIx.data.slice = data)
    (hReach : AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx accounts root)
    (facts : TxFacts41 pool token system root t rss)
    (h5 : Slice.index_usize data 5#usize = .ok 0#u8) :
    txPaymentNullifier pool t = none := by
  obtain ⟨_, sg, b0, a0, s0, body0, hRoot⟩ := hReach
  have hInst : t.1.instructions = [.call entryIx accounts sg b0 a0 s0 body0] := by
    rw [facts.rootEnumeration, facts.soleRoot, hRoot]
  unfold txPaymentNullifier
  rw [hInst]
  dsimp only
  by_cases hProg : entryIx.program_id = pool
  · simp only [hProg, ↓reduceIte]
    have hNo : ¬ ∃ (inputs : pair_forest.TerminalInputsV1) (n : Array U32 8#usize),
        pair_forest.load_terminal_inputs_v1 pool accounts entryIx.data.slice = .ok (.Ok inputs) ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputs.request.public = .ok n := by
      rintro ⟨inputs, _, hLoad, _⟩
      rw [hData] at hLoad
      exact load_terminal_inputs_ne_of_byte5_zero pool accounts data h5 inputs hLoad
    simp only [hNo, ↓reduceDIte]
  · simp only [hProg, ↓reduceIte]

/-- Goal (a) DISCHARGED for `NonTerminalPoolTx58.deposit49`: every deposit
constructor of `Tx49` has `txPaymentNullifier pool t = none`. -/
theorem deposit49_txPaymentNullifier_none
    {pool token : solana_pubkey.Pubkey}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (x : Tx49 pool token t rss) (hDep : tx49IsDeposit x) :
    txPaymentNullifier pool t = none := by
  cases x with
  | existingSamePage a data rent rt rtOut cells lam root entryIx depth top n sys ant _ facts =>
    rcases ant with ⟨_, hData, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hReach, _, _, _, _, _, hProc⟩
    exact txPaymentNullifier_none_of_sole_call_byte5_zero hData hReach facts
      (process_deposit_byte5_zero solana pool _ data rent rt rtOut hProc)
  | genesisProgramOwned sys a data rent rt rtOut cells lam root entryIx depth top ant _ facts =>
    rcases ant.1 with ⟨_, hData, _, _, _, _, _, _, _, _, _, _, _, _, _, hReach, _, _, _, _, _, hProc⟩
    exact txPaymentNullifier_none_of_sole_call_byte5_zero hData hReach facts
      (process_deposit_byte5_zero solana pool _ data rent rt rtOut hProc)
  | rolloverProgramOwned sys a data rent rt rtOut cells lam root entryIx depth top ant _ facts =>
    rcases ant.1 with ⟨_, hData, _, _, _, _, _, _, _, _, _, _, _, _, _, hReach, _, _, _, _, _, hProc⟩
    exact txPaymentNullifier_none_of_sole_call_byte5_zero hData hReach facts
      (process_deposit_byte5_zero solana pool _ data rent rt rtOut hProc)
  | genesisSystemCreated sys a data rent rt rtOut cells lam root entryIx depth top _ ant _ _ facts =>
    rcases ant.1 with ⟨_, hData, _, _, _, _, _, _, _, _, _, _, _, _, _, hReach, _, _, _, _, _, hProc⟩
    exact txPaymentNullifier_none_of_sole_call_byte5_zero hData hReach facts
      (process_deposit_byte5_zero solana pool _ data rent rt rtOut hProc)
  | rolloverSystemCreated sys a data rent rt rtOut cells lam root entryIx depth top _ ant _ _ facts =>
    rcases ant.1 with ⟨_, hData, _, _, _, _, _, _, _, _, _, _, _, _, _, hReach, _, _, _, _, _, hProc⟩
    exact txPaymentNullifier_none_of_sole_call_byte5_zero hData hReach facts
      (process_deposit_byte5_zero solana pool _ data rent rt rtOut hProc)
  | withdrawal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hDep

/-! ## 2. Goal (b): Concrete `markerKey` Derivation & Equality Proof -/

/-- The Pool's exact marker-address derivation: encode `n` via
`encode_digest_canonical`, then run `pool_v1_pair_forest_nullifier_marker_address`
(which hashes `(DOMAIN, master, enc)`, packs the digest with
`pack_pool_v1_pair_forest_marker_seed_v1`, converts via `from_utf8`, and calls
`Pubkey.create_with_seed master seedStr pool`). -/
def deriveMarkerAddressResult (pool master : solana_pubkey.Pubkey)
    (n : Array U32 8#usize) :
    Result (core.result.Result (solana_pubkey.Pubkey × Array U8 32#usize)
      solana_program_error.ProgramError) := do
  let enc ← aspis_statement.atomic_statement.encode_digest_canonical n
  nullifier.pool_v1_pair_forest_nullifier_marker_address pool master enc

/-- Concrete `markerKey` defined from the Pool's `create_with_seed` +
`pack_pool_v1_pair_forest_marker_seed_v1` derivation (totalized with fallback
`pool`; on every valid withdrawal it evaluates to the exact derived key `(a 4).key`).
Key equality only — no injectivity is assumed or proved. -/
def markerKey (pool master : solana_pubkey.Pubkey) (n : Array U32 8#usize) :
    solana_pubkey.Pubkey :=
  if h : ∃ (addr : solana_pubkey.Pubkey) (seed : Array U8 32#usize),
      deriveMarkerAddressResult pool master n = .ok (.Ok (addr, seed)) then
    Classical.choose h
  else
    pool

private theorem markerKey_eq_of_derive
    {pool master addr : solana_pubkey.Pubkey} {n : Array U32 8#usize} {seed : Array U8 32#usize}
    (h : deriveMarkerAddressResult pool master n = .ok (.Ok (addr, seed))) :
    markerKey pool master n = addr := by
  unfold markerKey
  have hex : ∃ (addr' : solana_pubkey.Pubkey) (seed' : Array U8 32#usize),
      deriveMarkerAddressResult pool master n = .ok (.Ok (addr', seed')) := ⟨addr, seed, h⟩
  simp only [hex, ↓reduceDIte]
  obtain ⟨seed', hSpec⟩ := Classical.choose_spec hex
  have hPair := core.result.Result.Ok.inj (Result.ok_injective (hSpec.symm.trans h))
  exact congrArg Prod.fst hPair

/-- A successful `plan_pair_forest_nullifier_marker_consumption_v1` checks
`account.key = expected_address` where `expected_address` is the output of
`deriveMarkerAddressResult program master payload.nullifier`. -/
theorem planner_marker_key_eq
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program master : solana_pubkey.Pubkey)
    (account : solana_account_info.AccountInfo)
    (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (planned : nullifier.PlannedPairForestNullifierMarkerV1)
    (hMaster : solana_pubkey.Pubkey.new_from_array payload.pool = .ok master)
    (h : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program account payload =
      .ok (.Ok planned)) :
    ∃ seed, deriveMarkerAddressResult program master payload.nullifier =
      .ok (.Ok (account.key, seed)) := by
  unfold nullifier.plan_pair_forest_nullifier_marker_consumption_v1 at h
  obtain ⟨r, _, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv _ _ _ h
    unfold core.result.Result.map_err at hr1
    obtain ⟨pe, _, hr1⟩ := bind_ok_inv _ _ _ hr1
    cases Result.ok_injective hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact absurd h (from_residual_ne_ok _ _ _)
  | Ok image =>
    simp only [core.result.Result.map_err, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch] at h
    rw [hMaster, bind_ok] at h
    obtain ⟨enc, hEnc, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r2, hr2, h⟩ := bind_ok_inv _ _ _ h
    cases r2 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      exact absurd h (from_residual_ne_ok _ _ _)
    | Ok pair =>
      rcases pair with ⟨expected, seed⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
      unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
      have hNe : core.cmp.PartialEq.ne.trait_default
          solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey account.key expected =
          .ok (!decide (account.key = expected)) := by
        simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, eqRow]
      have hbEq : b = !decide (account.key = expected) := Result.ok_injective (hb.symm.trans hNe)
      subst hbEq
      by_cases hEq : account.key = expected
      · refine ⟨seed, ?_⟩
        unfold deriveMarkerAddressResult
        change Aeneas.Std.bind
          (aspis_statement.atomic_statement.encode_digest_canonical payload.nullifier)
          (fun enc' => nullifier.pool_v1_pair_forest_nullifier_marker_address program master enc') = _
        have hEnc' : aspis_statement.atomic_statement.encode_digest_canonical payload.nullifier =
            .ok enc := hEnc
        rw [hEnc', bind_ok, hr2, hEq]
      · simp only [hEq, decide_false, Bool.not_false, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        simp only [Result.ok.injEq, reduceCtorEq] at h

/-- Preparation derives the marker key from `(accounts[0]).key` and the request
nullifier, and authenticates `(accounts[layout.marker_index]).key` against it. -/
theorem preparation_marker_key_eq {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (fixed : Fixed10)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout, ready, plan, feePlan, created), runtimeOut)) :
    ∃ (masterAcc markerAcc : solana_account_info.AccountInfo) (n : Array U32 8#usize)
      (seed : Array U8 32#usize),
      Slice.index_usize accounts 0#usize = .ok masterAcc ∧
      Slice.index_usize accounts layout.marker_index = .ok markerAcc ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok n ∧
      deriveMarkerAddressResult program masterAcc.key n = .ok (.Ok (markerAcc.key, seed)) ∧
      markerKey program masterAcc.key n = markerAcc.key := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  simp only [core.convert.FromSame, bind_ok] at h
  layout_steps h
  all_goals
    first
    | (have hp := Result.ok_injective h
       have he := core.result.Result.Ok.inj (congrArg Prod.fst hp)
       cases he
       have hMasterNew := fixed.2.1.1 _ _ (by assumption)
       obtain ⟨seed, hDerive⟩ :=
         planner_marker_key_eq fixed.1 program _ _ _ _ hMasterNew (by assumption)
       exact ⟨_, _, _, seed, by assumption, by assumption, by assumption, hDerive,
         markerKey_eq_of_derive hDerive⟩)
    | (simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
        core.convert.FromSame,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
       obtain ⟨h1, -⟩ := h
       have hb := ‹Aeneas.Std.bind _ (fun v => Result.ok (core.result.Result.Err v)) = _›
       rw [h1] at hb
       obtain ⟨_, _, hb⟩ := bind_ok_inv _ _ _ hb
       exact nomatch (Result.ok_injective hb))

private theorem entry18_index0 (a : Fin 18 → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by
  simp [Entry18, Slice.index_usize, Slice.from_val]

private theorem entry19_index0 (a : Fin 19 → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry19 a) 0#usize = .ok (a 0) := by
  simp [Entry19, Slice.index_usize, Slice.from_val]

private theorem entry18_index4_v3 (a : Fin 18 → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry18 a) 4#usize = .ok (a 4) := by
  simp [Entry18, Slice.index_usize, Slice.from_val]

private theorem entry19_index4_v3 (a : Fin 19 → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry19 a) 4#usize = .ok (a 4) := by
  simp [Entry19, Slice.index_usize, Slice.from_val]

/-- Goal (b) DERIVED for `Tx49.withdrawal`: `markerKey pool (a 0).key n = (a 4).key`. -/
theorem withdrawal_marker_key_eq
    {pool token system : solana_pubkey.Pubkey}
    {a : Fin 18 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports}
    {root : Execution21} {entryIx : solana_instruction.Instruction}
    {depth top : Usize} {m : Nat}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    {n : Array U32 8#usize}
    (ant : WithdrawAntecedent18w pool token a data slot rent
      runtime runtimeOut cells lamports root entryIx depth top m)
    (facts : TxFacts41 pool token system root t rss)
    (hNull : txPaymentNullifier pool t = some n) :
    markerKey pool (a 0).key n = (a 4).key := by
  obtain ⟨inputsS, header, markerS, planS, verifiedS, dispatchS, appendS, _, _, _, hSrc, _⟩ :=
    source24w ant
  obtain ⟨masterAcc, markerAcc, n', _, hIdx0, hIdx4, hNull', _, hKeyEq⟩ :=
    preparation_marker_key_eq solana ant.1 pool (Entry18 a) inputsS rent runtime _
      (Layout18 header) markerS _ _ _ hSrc.2.1
  have hMasterEq : masterAcc = a 0 :=
    Result.ok_injective (hIdx0.symm.trans (entry18_index0 a))
  have hMarkerEq : markerAcc = a 4 :=
    Result.ok_injective (hIdx4.symm.trans (entry18_index4_v3 a))
  obtain ⟨inputsW, payloadW, hLoadW, hNullW, hTxNull⟩ :=
    withdrawal_txPaymentNullifier_eq ant facts
  have hInputsEq : inputsW = inputsS :=
    core.result.Result.Ok.inj (Result.ok_injective (hLoadW.symm.trans hSrc.1))
  subst hInputsEq
  have hNEq1 : payloadW.nullifier = n' :=
    Result.ok_injective (hNullW.symm.trans hNull')
  have hNEq2 : payloadW.nullifier = n :=
    Option.some.inj (hTxNull.symm.trans hNull)
  rw [← hNEq2, hNEq1, ← hMasterEq, ← hMarkerEq]
  exact hKeyEq

/-- Goal (b) DERIVED for `TxFee49.withdrawalFee`: `markerKey pool (a 0).key n = (a 4).key`. -/
theorem withdrawalFee_marker_key_eq
    {pool token system : solana_pubkey.Pubkey}
    {a : Fin 19 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports}
    {root : Execution21} {entryIx : solana_instruction.Instruction}
    {depth top : Usize} {m : Nat}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    {n : Array U32 8#usize}
    (ant : FeeAntecedent19w pool token a data slot rent
      runtime runtimeOut cells lamports root entryIx depth top m)
    (facts : TxFacts41 pool token system root t rss)
    (hNull : txPaymentNullifier pool t = some n) :
    markerKey pool (a 0).key n = (a 4).key := by
  obtain ⟨inputsS, header, markerS, planS, fplanS, verifiedS, dispatchS, appendS, _, _, _, _, hSrc, _⟩ :=
    source19w ant
  obtain ⟨masterAcc, markerAcc, n', _, hIdx0, hIdx4, hNull', _, hKeyEq⟩ :=
    preparation_marker_key_eq solana ant.1 pool (Entry19 a) inputsS rent runtime _
      (Layout19 header) markerS _ _ _ hSrc.2.1
  have hMasterEq : masterAcc = a 0 :=
    Result.ok_injective (hIdx0.symm.trans (entry19_index0 a))
  have hMarkerEq : markerAcc = a 4 :=
    Result.ok_injective (hIdx4.symm.trans (entry19_index4_v3 a))
  obtain ⟨inputsW, payloadW, hLoadW, hNullW, hTxNull⟩ :=
    withdrawalFee_txPaymentNullifier_eq ant facts
  have hInputsEq : inputsW = inputsS :=
    core.result.Result.Ok.inj (Result.ok_injective (hLoadW.symm.trans hSrc.1))
  subst hInputsEq
  have hNEq1 : payloadW.nullifier = n' :=
    Result.ok_injective (hNullW.symm.trans hNull')
  have hNEq2 : payloadW.nullifier = n :=
    Option.some.inj (hTxNull.symm.trans hNull)
  rw [← hNEq2, hNEq1, ← hMasterEq, ← hMarkerEq]
  exact hKeyEq

/-! ## 3. Goal (c): Verifier Nullifier Link for Every Listed Nullifier -/

private theorem mem_committedNullifiers_exists
    {Step N : Type} (committed : Step → Bool) (nullifier : Step → Option N)
    {xs : List Step} {n : N}
    (h : n ∈ committedNullifiers committed nullifier xs) :
    ∃ t ∈ xs, committed t = true ∧ nullifier t = some n := by
  induction xs with
  | nil => simp [committedNullifiers] at h
  | cons x rest ih =>
    unfold committedNullifiers at h
    cases hc : committed x with
    | false =>
      simp only [hc] at h
      obtain ⟨t, ht, hcomm, hnull⟩ := ih h
      exact ⟨t, List.mem_cons_of_mem x ht, hcomm, hnull⟩
    | true =>
      simp only [hc] at h
      cases hn : nullifier x with
      | none =>
        simp only [hn] at h
        obtain ⟨t, ht, hcomm, hnull⟩ := ih h
        exact ⟨t, List.mem_cons_of_mem x ht, hcomm, hnull⟩
      | some m =>
        simp only [hn, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | htail
        · exact ⟨x, List.mem_cons_self .., hc, hn⟩
        · obtain ⟨t, ht, hcomm, hnull⟩ := ih htail
          exact ⟨t, List.mem_cons_of_mem x ht, hcomm, hnull⟩

/-- Cross-program request codec agreement: encoding a Pool (`AspisX2`) request
and decoding those exact 388 bytes in the verifier (`AspisX1`) recovers the same
request (proved on `archive wip/e2e` as `E2ERequestCodecBridge.pool_encode_verifier_decode_eq`,
not merged into `main 61abe449c8f`). -/
def PoolVerifierCodecBridge : Prop :=
  ∀ (r : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (b : Array U8 388#usize) (s : Slice U8)
    (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1),
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 r =
      .ok (.Ok b) →
    s.val = b.val →
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 s =
      .ok (.Ok rv) →
    AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1 rv = r

abbrev NullifierWords := Array U32 8#usize

private theorem nullifier_eq_match
    (p : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (n : NullifierWords) :
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier p = .ok n →
    (match p with | .PrivateTransfer q => q.nullifier | .Withdrawal q => q.nullifier) = n := by
  cases p <;> intro h <;> exact Result.ok_injective h

/-- Goal (c): every nullifier listed in `committedNullifiers` comes from a
committed Pool root call whose `load_terminal_inputs_v1` request `inputs.request`
has the exact same nullifier as the verifier's decoded request `rv` for the same
388-byte request encoding (via `verifier_nullifier_eq_pool_nullifier`). -/
theorem committed_nullifier_verifier_link
    (pool : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (hCodecBridge : PoolVerifierCodecBridge)
    (n : NullifierWords)
    (hn : n ∈ committedNullifiers (fun t : ObservedTransaction13 => t.1.committed)
      (txPaymentNullifier pool) ts) :
    ∃ t ∈ ts, t.1.committed = true ∧
      ∃ ix infos sg b a s body, ∃ inputs : pair_forest.TerminalInputsV1,
        t.1.instructions = [.call ix infos sg b a s body] ∧
        ix.program_id = pool ∧
        pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
        ∀ (reqBytes : Array U8 388#usize) (sReq : Slice U8)
          (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1),
          AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
            inputs.request = .ok (.Ok reqBytes) →
          sReq.val = reqBytes.val →
          AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
            sReq = .ok (.Ok rv) →
          (match rv.«public» with
           | .PrivateTransfer p => p.nullifier
           | .Withdrawal p => p.nullifier) = n := by
  obtain ⟨t, ht, hComm, hNull⟩ :=
    mem_committedNullifiers_exists (fun t : ObservedTransaction13 => t.1.committed)
      (txPaymentNullifier pool) hn
  refine ⟨t, ht, hComm, ?_⟩
  unfold txPaymentNullifier at hNull
  cases hInst : t.1.instructions with
  | nil => rw [hInst] at hNull; cases hNull
  | cons e rest =>
    cases rest with
    | cons _ _ => rw [hInst] at hNull; simp at hNull
    | nil =>
      cases e with
      | atom _ _ => rw [hInst] at hNull; cases hNull
      | seq _ _ => rw [hInst] at hNull; cases hNull
      | call ix infos sg b a s body =>
        rw [hInst] at hNull
        dsimp only at hNull
        split at hNull
        · rename_i hProg
          split at hNull
          · rename_i hex
            have hChosen : Classical.choose (Classical.choose_spec hex) = n :=
              Option.some.inj hNull
            have hSpec := Classical.choose_spec (Classical.choose_spec hex)
            rw [hChosen] at hSpec
            refine ⟨ix, infos, sg, b, a, s, body, Classical.choose hex, rfl, hProg, hSpec.1, ?_⟩
            intro reqBytes sReq rv hEnc hs hDec
            have hLink := verifier_nullifier_eq_pool_nullifier
              (Classical.choose hex).request reqBytes sReq rv hEnc hs hDec
              (hCodecBridge _ reqBytes sReq rv hEnc hs hDec)
            exact hLink.trans (nullifier_eq_match _ _ hSpec.2)
          · cases hNull
        · cases hNull

/-! ## 4. Headline v3 Corollary -/

/-- **Third-pass headline corollary (`pool_sequence_no_double_spend_fee58_v3`)**:
Builds on `PoolDoubleSpendPreserve58.pool_sequence_no_double_spend_fee58_v3`
(where `hPoolPreserve` is DISCHARGED) and additionally:
- defines `markerKey pool master` concretely from `encode_digest_canonical` +
  `pool_v1_pair_forest_nullifier_marker_address` (`pack_pool_v1_pair_forest_marker_seed_v1`
  + `Pubkey.create_with_seed`), discharging `hWithdrawalMarkerKey` (key equality
  only; no injectivity assumed or proved) down to `hSingleMaster` (`(a 0).key = master`);
- discharges `NonTerminalPoolTx58.deposit49` in `hNonTerminalPoolNoNullifier` via
  `deposit49_txPaymentNullifier_none`, narrowing it to `hCheckpointNoNullifier`
  (since `TxClass58.checkpoint` does not identify the Pool handler and admits
  zero-fee private transfers);
- states the verifier-nullifier agreement link for every listed nullifier via
  `verifier_nullifier_eq_pool_nullifier`.

`hTerminalFaithful` (`RuntimeFaithful31`), `hDepositFaithful` (`FaithfulLogs6`),
and `hCheckpointSource` (`CheckpointPoolSource58`) are UNADOPTED open premises.
`CandidateRuntimePoolOwnerWrite` (`hForeignPoolFrame` / `ownerRow`) IS adopted. -/
theorem pool_sequence_no_double_spend_fee58_v3
    (pool master token key system : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (ts : List ObservedTransaction13)
    (observations : Observations1)
    (before after : PhysicalAccountState)
    (hThread : Transactions13 ts before after)
    (hClasses : List.Forall₂ (TxClassFee58 pool token key initial) ts observations)
    -- 1. Deployment identities:
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    -- 2. Single-master pool scoping (`TxClassFee58` pins vault `key = (a 12).key`, not master `(a 0).key`):
    (hSingleMaster :
      (∀ (a : Fin 18 → solana_account_info.AccountInfo) data slot rent rt rtOut cells lam root ix d top m sys t rss,
        WithdrawAntecedent18w pool token a data slot rent rt rtOut cells lam root ix d top m →
        TxFacts41 pool token sys root t rss →
        (a 0).key = master) ∧
      (∀ (a : Fin 19 → solana_account_info.AccountInfo) data slot rent rt rtOut cells lam root ix d top m sys t rss,
        FeeAntecedent19w pool token a data slot rent rt rtOut cells lam root ix d top m →
        TxFacts41 pool token sys root t rss →
        (a 0).key = master))
    -- 3. Narrowed checkpoint scoping (`deposit49` PROVED; `TxClass58.checkpoint` does not exclude zero-fee private transfers):
    (hCheckpointNoNullifier : ∀ t (_rss : List (List Receipt1)),
      (∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ix.program_id = pool ∧ ForeignOnly43 pool token body) →
      txPaymentNullifier pool t = none)
    -- 4. Cross-program request codec agreement (proved on `archive wip/e2e`, not on `main 61abe449c8f`):
    (hCodecBridge : PoolVerifierCodecBridge)
    -- 5. S2 ADOPTED Solana runtime row (`CandidateRuntimePoolOwnerWrite`, adopted 8 Dec 2026):
    (hForeignPoolFrame : ∀ t rss,
      CommittedForeignTx58 pool token key initial t rss → ∀ k,
      OccupiedMarker pool t.1.entry k → OccupiedMarker pool t.1.tentative k)
    -- 6. Inherited adopted runtime / SDK rows:
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 writePost)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (ownerRow : PoolCpiOwnerWriteRow pool unsigned signed verifier)
    -- 7. Named UNADOPTED faithfulness proposals (open premises, scoped to reached roots):
    (hTerminalFaithful : TerminalFaithfulTxFee58 pool token unsigned signed verifier writePost lamportPost)
    (hDepositFaithful : DepositFaithfulTx49 pool token unsigned signed verifier writePost)
    (hCheckpointSource : ∀ t (_rss : List (List Receipt1)),
      t.1.committed = true →
      (∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ix.program_id = pool ∧ ForeignOnly43 pool token body) →
      CheckpointPoolSource58 pool token unsigned signed verifier writePost lamportPost t) :
    (committedNullifiers (fun t : ObservedTransaction13 => t.1.committed)
      (txPaymentNullifier pool) ts).Nodup ∧
    SpentOccupied (Occupied pool) (markerKey pool master)
      (committedNullifiers (fun t : ObservedTransaction13 => t.1.committed)
        (txPaymentNullifier pool) ts) after ∧
    (∀ n ∈ committedNullifiers (fun t : ObservedTransaction13 => t.1.committed)
        (txPaymentNullifier pool) ts,
      ∃ t ∈ ts, t.1.committed = true ∧
        ∃ ix infos sg b a s body, ∃ inputs : pair_forest.TerminalInputsV1,
          t.1.instructions = [.call ix infos sg b a s body] ∧
          ix.program_id = pool ∧
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
          ∀ (reqBytes : Array U8 388#usize) (sReq : Slice U8)
            (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1),
            AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
              inputs.request = .ok (.Ok reqBytes) →
            sReq.val = reqBytes.val →
            AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
              sReq = .ok (.Ok rv) →
            (match rv.«public» with
             | .PrivateTransfer p => p.nullifier
             | .Withdrawal p => p.nullifier) = n) := by
  have hMain := AspisSequenceInvariants.PoolPreserve58.pool_sequence_no_double_spend_fee58_v3
    pool token key system initial (markerKey pool master) ts observations before after
    hThread hClasses systemId hPoolNeSys
    (by
      intro t rss n hNull
      refine ⟨?_, ?_⟩
      · intro a data slot rent rt rtOut cells lam root ix d top m sys ant facts
        have hM := hSingleMaster.1 a data slot rent rt rtOut cells lam root ix d top m sys t rss ant facts
        rw [← hM]
        exact (withdrawal_marker_key_eq ant facts hNull).symm
      · intro a data slot rent rt rtOut cells lam root ix d top m sys ant facts
        have hM := hSingleMaster.2 a data slot rent rt rtOut cells lam root ix d top m sys t rss ant facts
        rw [← hM]
        exact (withdrawalFee_marker_key_eq ant facts hNull).symm)
    (by
      intro t rss hNT
      cases hNT with
      | deposit49 x hDep => exact deposit49_txPaymentNullifier_none x hDep
      | checkpoint hBodies => exact hCheckpointNoNullifier t rss hBodies)
    hForeignPoolFrame
    eqRow clone metas builders createExecute createBoundary unsigned signed
    createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
    VerifierAccepts response verifier verifierBoundary verifierFrame execute boundary frame
    writePost writeBoundary writeFrame lamportPost lamportBoundary ownerRow
    hTerminalFaithful hDepositFaithful hCheckpointSource
  exact ⟨hMain.1, hMain.2, committed_nullifier_verifier_link pool ts hCodecBridge⟩

#print axioms deposit49_txPaymentNullifier_none
#print axioms withdrawal_marker_key_eq
#print axioms withdrawalFee_marker_key_eq
#print axioms committed_nullifier_verifier_link
#print axioms pool_sequence_no_double_spend_fee58_v3

end AspisSequenceInvariants.PoolSeq58V3
end
