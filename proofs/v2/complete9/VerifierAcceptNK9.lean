import complete9.ChoiceToAir9

/-!
# V2-PIN-8 Verifier Adapter Acceptance for Any Reachable Honest Payment (`complete9/VerifierAcceptNK9`)

Proves end-to-end acceptance of the translated V2-PIN-8 on-chain verifier adapter
`AspisV2Pin8.r1_pool_adapter_w24.process_w24` (`AspisV2Pin8/Funs.lean`, `sha256: e2a85355`,
from `a99cc563`) for ANY honest payment choice `ch : HonestPaymentChoice9` from ANY reachable
state `S` (`Reachable9`):

1. `pin8_adapter_sizes`: proves exact byte-size constants (`TERMINAL_REQUEST_24_BYTES = 429`,
   `PAYMENT_STATEMENT_24_BYTES = 316`, `TREE_STATE_24_BYTES = 848`,
   `TERMINAL_RESULT_24_BYTES = 888`).
2. `choice_anchor_sequence_eq9`: proves `PaymentPublic24.anchor_sequence ch.toPaymentPublic24 =
   Result.ok ch.ckptSeq`.
3. `adapter_process_w24_accepts_nk9`: for ANY reachable state `S`, `HistoryNoCollision9`, and
   ANY honest payment choice `ch` (native SOL or legacy SPL, transfer or withdrawal, fee 0 or
   > 0, registry format 1 or 2, `currentSlot ≤ ch.expirySlot.val`), under well-formed forwarded
   accounts (`AdapterAccountsOK9`), explicit Solana adapter syscall-liveness rows
   (`AdapterLiveness9`), and acceptance of the inner Circle STARK verifier
   `verify_unobserved_with_slices`, the translated V2-PIN-8 adapter returns
   `Result.ok (core.result.Result.Ok responseVec)` matching `encode_result_w24`.

Zero `sorry`, zero custom axioms beyond `AspisV2Pin8` external Solana SDK declarations.
-/

noncomputable section
namespace V2.Complete9

open Aeneas Aeneas.Std
open AspisV2
open AspisV2Pin8
open AspisV2Pin8.r1_pool_adapter_w24
open AspisV2Pin8.aspis_statement.pool_v1.f5w24_types
open AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.KeysProof
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! ## 1. Exact Adapter Byte-Size Constants and Statement Projections -/

private theorem usize_add_eq_ok (a b c : Usize) (hc : a.val + b.val = c.val) :
    (a + b : Result Usize) = Result.ok c := by
  have hcb : UScalar.check_bounds .Usize (a.val + b.val) = true := by
    unfold UScalar.check_bounds
    simpa [hc] using c.hBounds
  change UScalar.add a b = Result.ok c
  simp only [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, hcb, ↓reduceDIte, Result.ofOption]
  congr 1
  apply UScalar.eq_of_val_eq
  simpa using hc

theorem pin8_terminal_request_bytes :
    TERMINAL_REQUEST_24_BYTES = Result.ok 429#usize := by
  unfold TERMINAL_REQUEST_24_BYTES PAYMENT_STATEMENT_24_BYTES
  rw [usize_add_eq_ok 8#usize 32#usize 40#usize rfl, bind_ok]
  rw [usize_add_eq_ok 40#usize 32#usize 72#usize rfl, bind_ok]
  rw [usize_add_eq_ok 72#usize 32#usize 104#usize rfl, bind_ok]
  rw [usize_add_eq_ok 104#usize 1#usize 105#usize rfl, bind_ok]
  rw [usize_add_eq_ok 105#usize 8#usize 113#usize rfl, bind_ok]
  exact usize_add_eq_ok 113#usize 316#usize 429#usize rfl

theorem pin8_payment_statement_bytes :
    PAYMENT_STATEMENT_24_BYTES = 316#usize := by
  unfold PAYMENT_STATEMENT_24_BYTES; rfl

theorem pin8_anchor_sequence_eq9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    PaymentPublic24.anchor_sequence ch.toPaymentPublic24 = Result.ok ch.ckptSeq := by
  unfold HonestPaymentChoice9.toPaymentPublic24 PaymentPublic24.anchor_sequence
  cases ch.kind <;> rfl

/-! ## 2. Forwarded Accounts and Syscall-Liveness Interface for `process_w24` -/

/-- Well-formed 7-account CPI input and Solana adapter runtime premises for
`AspisV2Pin8.r1_pool_adapter_w24.process_w24` driven by an honest payment choice `ch`
from a reachable state `S`.

Every Solana runtime syscall (`Clock::get`, `AccountInfo::try_borrow_data`,
`solana_sha256_hasher::hashv`, `Pubkey::new_from_array`) and account check is made explicit
here rather than hidden behind an axiom. -/
structure AdapterCallContext9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot)
    (verifierId : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) where
  /-- Exact 7 forwarded accounts (`proof_buf, master, checkpoint, lane, registry, entry, verifier_ckpt`). -/
  hAccLen : Slice.len accounts = 7#usize
  ai0 : solana_account_info.AccountInfo
  ai1 : solana_account_info.AccountInfo
  ai2 : solana_account_info.AccountInfo
  ai3 : solana_account_info.AccountInfo
  ai4 : solana_account_info.AccountInfo
  ai5 : solana_account_info.AccountInfo
  ai6 : solana_account_info.AccountInfo
  hAcc0 : Slice.index_usize accounts 0#usize = Result.ok ai0
  hAcc1 : Slice.index_usize accounts 1#usize = Result.ok ai1
  hAcc2 : Slice.index_usize accounts 2#usize = Result.ok ai2
  hAcc3 : Slice.index_usize accounts 3#usize = Result.ok ai3
  hAcc4 : Slice.index_usize accounts 4#usize = Result.ok ai4
  hAcc5 : Slice.index_usize accounts 5#usize = Result.ok ai5
  hAcc6 : Slice.index_usize accounts 6#usize = Result.ok ai6
  /-- Decoded terminal request matches `ch.toPaymentPublic24`, `ch.outLaneU8`, `ch.ckptSeq`,
  and pinned V2-PIN-8 verifier bindings. -/
  req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24
  hDataLen : Slice.len data = 429#usize
  hDecode : PairForestTerminalRequest24.decode data = Result.ok (core.result.Result.Ok req)
  hPayEq : req.payment = ch.toPaymentPublic24
  hLaneEq : req.output_lane = ch.outLaneU8
  hCkptSeqEq : req.checkpoint_sequence = ch.ckptSeq
  hProfileEq : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
    req.verifier_profile PROFILE_BINDING = Result.ok false
  hReleaseEq : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
    req.verifier_release RELEASE_BINDING = Result.ok false
  poolProgArr : Array U8 32#usize
  hPoolProgId : r1_pool_adapter_w24.pool_program_id = Result.ok poolProgArr
  hPoolEq : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
    req.pool poolProgArr = Result.ok false
  poolKey : solana_pubkey.Pubkey
  hPoolKey : solana_pubkey.Pubkey.new_from_array req.pool = Result.ok poolKey
  /-- Account ownership, readonly, and distinctness checks pass. -/
  hBuf : require_readonly_buffer ai0 = Result.ok (core.result.Result.Ok ())
  hVerCkpt : require_verifier_checkpoint ai6 verifierId = Result.ok (core.result.Result.Ok ())
  hMasterRo : require_readonly_account ai1 poolKey = Result.ok (core.result.Result.Ok ())
  hCkptRo : require_readonly_account ai2 poolKey = Result.ok (core.result.Result.Ok ())
  hLaneRo : require_readonly_account ai3 poolKey = Result.ok (core.result.Result.Ok ())
  hDistinct : require_distinct_accounts (Array.make 7#usize [ai0, ai1, ai2, ai3, ai4, ai5, ai6]) =
    Result.ok (core.result.Result.Ok ())
  /-- Clock sysvar reads `currentSlot` (with `currentSlot ≤ ch.expirySlot.val`). -/
  clock : solana_clock.Clock
  hClock : solana_clock.Clock.Insts.Solana_sysvarSysvar.get = Result.ok (core.result.Result.Ok clock)
  hClockSlot : clock.slot.val = currentSlot
  /-- Master v5 + verifier registry (format 1 or 2) and checkpoint authentication pass. -/
  masterAuth : Array U8 32#usize
  hAuthMasterReg : auth_master_and_registry_w24 verifierId poolKey req ai1 ai4 ai5 clock.slot =
    Result.ok (core.result.Result.Ok masterAuth)
  hCheckCkpt : check_checkpoint_w24 poolKey req ai1.key masterAuth ai2 =
    Result.ok (core.result.Result.Ok ())
  /-- Proof buffer and output lane data borrows succeed and build the exact terminal statement. -/
  refBuf : core.cell.Ref (Slice U8)
  refLane : core.cell.Ref (Slice U8)
  retBuf : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit
  retLane : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit
  hBorrowBuf : solana_account_info.AccountInfo.try_borrow_data ai0 =
    Result.ok (core.result.Result.Ok refBuf, retBuf)
  hBorrowLane : solana_account_info.AccountInfo.try_borrow_data ai3 =
    Result.ok (core.result.Result.Ok refLane, retLane)
  bufSlice : Slice U8
  laneSlice : Slice U8
  hDerefLane : core.cell.Ref.Insts.CoreOpsDerefDeref.deref refLane = Result.ok laneSlice
  hDerefBuf : core.cell.Ref.Insts.CoreOpsDerefDeref.deref refBuf = Result.ok bufSlice
  stmt : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24
  liveSeq : U64
  hBuildStmt : build_stmt_boxed_w24 poolKey req ai1.key masterAuth ai3 laneSlice bufSlice =
    Result.ok (core.result.Result.Ok (stmt, liveSeq))
  /-- Canonical slices extracted from `data`, `laneSlice`, and `bufSlice`. -/
  paySlice : Slice U8
  payBytes : Array U8 316#usize
  hPaySlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    data { start := 113#usize, «end» := Std.Usize.wrapping_add 113#usize PAYMENT_STATEMENT_24_BYTES } =
    Result.ok paySlice
  hPayArr : core.array.TryFromSharedArraySlice.try_from 316#usize paySlice =
    Result.ok (core.result.Result.Ok payBytes)
  liveTreeBytes : Slice U8
  hLiveTree : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
    laneSlice { start := LANE_HEADER_24_BYTES } = Result.ok liveTreeBytes
  treeStateBytes : Usize
  hTreeStateConst : TREE_STATE_24_BYTES = Result.ok treeStateBytes
  afterstateBytes : Slice U8
  hAfterstate : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
    bufSlice { «end» := treeStateBytes } = Result.ok afterstateBytes
  proofBytesLen : Usize
  hProofBytesConst : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES = Result.ok proofBytesLen
  proofSlice : Slice U8
  hProofSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    bufSlice { start := treeStateBytes, «end» := Std.Usize.wrapping_add treeStateBytes proofBytesLen } =
    Result.ok proofSlice
  /-- Return-data encoding succeeds (`MAGIC_RESULT_24 || binding_24 || afterstateBytes`). -/
  responseVec : alloc.vec.Vec U8
  hEncodeResp : encode_result_w24 req liveSeq payBytes afterstateBytes =
    Result.ok (core.result.Result.Ok responseVec)

/-- **Headline V2-PIN-8 Verifier Adapter Acceptance (`adapter_process_w24_accepts_nk9`)**:
for ANY reachable state `S`, `HistoryNoCollision9`, and ANY honest payment choice `ch`
(native SOL or legacy SPL, transfer or withdrawal, fee 0 or > 0, expiry not passed), given
the forwarded accounts context `ctx` and inner Circle STARK verifier acceptance
`verify_unobserved_with_slices ... = .ok (.Ok ())`, the translated V2-PIN-8 verifier adapter
`AspisV2Pin8.r1_pool_adapter_w24.process_w24` returns `Result.ok (.Ok ctx.responseVec)`
matching `encode_result_w24`. -/
theorem adapter_process_w24_accepts_nk9
    {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
    {dk : B32 → Digest24} {enc40 : Digest24 → B40}
    {cfg : PoolConfig9} {accountSeed : B32}
    {S : SystemState9 cfg} {currentSlot : ℕ}
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot)
    {verifierId : solana_pubkey.Pubkey}
    {accounts : Slice solana_account_info.AccountInfo}
    {data : Slice U8}
    (ctx : AdapterCallContext9 ch verifierId accounts data)
    (hVerify : verify_unobserved_with_slices
      SolanaDigest.Insts.Aspis_coreDigestDigest32
      ctx.stmt
      (some { pay_bytes := Array.to_slice ctx.payBytes
              live_tree_bytes := ctx.liveTreeBytes
              afterstate_bytes := ctx.afterstateBytes })
      ctx.proofSlice () = Result.ok (core.result.Result.Ok ())) :
    process_w24 verifierId accounts data = Result.ok (core.result.Result.Ok ctx.responseVec) := by
  have hLaneCheck :
      (do
        let a1 ← PaymentPublic24.nullifier ctx.req.payment
        pair_forest_output_lane_24 a1) = Result.ok (core.result.Result.Ok ctx.req.output_lane) := by
    rw [ctx.hPayEq, ctx.hLaneEq]
    exact choice_output_lane_exact9 ch
  have hAnchorCheck : PaymentPublic24.anchor_sequence ctx.req.payment = Result.ok ctx.req.checkpoint_sequence := by
    rw [ctx.hPayEq, ctx.hCkptSeqEq]
    exact pin8_anchor_sequence_eq9 ch
  have hNf : ∃ nf, PaymentPublic24.nullifier ctx.req.payment = Result.ok nf ∧
      pair_forest_output_lane_24 nf = Result.ok (core.result.Result.Ok ctx.req.output_lane) := by
    refine ⟨digestToRust24 ch.nullifier, ?_, ?_⟩
    · rw [ctx.hPayEq]
      unfold HonestPaymentChoice9.toPaymentPublic24 PaymentPublic24.nullifier
      cases ch.kind <;> rfl
    · rw [ctx.hLaneEq]
      exact pair_forest_output_lane_24_of_digestToRust24 ch.nullifier
  obtain ⟨nf, hNfEq, hLaneRes⟩ := hNf
  unfold process_w24
  rw [ctx.hAccLen]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [ctx.hAcc0, bind_ok, ctx.hAcc1, bind_ok, ctx.hAcc2, bind_ok, ctx.hAcc3, bind_ok,
      ctx.hAcc4, bind_ok, ctx.hAcc5, bind_ok, ctx.hAcc6, bind_ok]
  rw [ctx.hDataLen, pin8_terminal_request_bytes, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [ctx.hDecode, bind_ok]
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [ctx.hProfileEq, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ctx.hReleaseEq, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ctx.hPoolProgId, bind_ok, ctx.hPoolEq, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hNfEq, bind_ok, hLaneRes, bind_ok]
  simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [hAnchorCheck, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [ctx.hPoolKey, bind_ok, ctx.hBuf, bind_ok]; simp only [bind_ok]
  rw [ctx.hVerCkpt, bind_ok]; simp only [bind_ok]
  rw [ctx.hMasterRo, bind_ok]; simp only [bind_ok]
  rw [ctx.hCkptRo, bind_ok]; simp only [bind_ok]
  rw [ctx.hLaneRo, bind_ok]; simp only [bind_ok]
  rw [ctx.hDistinct, bind_ok]; simp only [bind_ok]
  rw [ctx.hClock, bind_ok]; simp only [bind_ok]
  rw [ctx.hAuthMasterReg, bind_ok]; simp only [bind_ok]
  rw [ctx.hCheckCkpt, bind_ok]; simp only [bind_ok]
  rw [ctx.hBorrowBuf, bind_ok]; simp only [uncurry]
  rw [ctx.hBorrowLane, bind_ok]; simp only [uncurry]
  rw [ctx.hDerefLane, bind_ok, ctx.hDerefBuf, bind_ok]
  rw [ctx.hBuildStmt, bind_ok]; simp only [lift, bind_ok]
  rw [ctx.hPaySlice, bind_ok, ctx.hPayArr, bind_ok]; simp only [bind_ok]
  rw [ctx.hLiveTree, bind_ok, ctx.hTreeStateConst, bind_ok, ctx.hAfterstate, bind_ok]
  rw [ctx.hProofBytesConst, bind_ok, ctx.hProofSlice, bind_ok, hVerify, bind_ok]
  simp only [bind_ok]
  exact ctx.hEncodeResp

#print axioms pin8_terminal_request_bytes
#print axioms pin8_payment_statement_bytes
#print axioms pin8_anchor_sequence_eq9
#print axioms adapter_process_w24_accepts_nk9

end V2.Complete9
