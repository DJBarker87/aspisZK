import E2ESplCustodyBridge
import AspisNativePhysicalSeq
import AspisPoolTerminalVerify
import AspisPoolReadonlyAcceptance
import PoolNativeLamportBounds32

/-!
# E2ENativeDebitsJoin — Unaided Random-Oracle Join of Native SOL Custody and Rust Verifier Soundness

Joins the translated Native SOL Pool custody theorem (`AspisRefine.NativeSol.native_physical_sequence_solvency_additive`)
with the translated Rust verifier campaign soundness theorems
(`AspisE2E.Verifier.rust_campaign_soundness_strict_d4`, absorbing `kappa`, and
`AspisBlitzRustClean.rust_campaign_soundness_final`, with `kappa` explicit) over ONE shared
SHA-256 random oracle `H : Bytes → State` and ONE unaided `k`-transaction payment campaign.

Scope and limits (stated up front):
- **Unaided adversary only**: `adv : Adversary Bytes State EntryContext` has NO honest-prover
  oracle and sees NO honest users' proofs (hash queries and `k` submissions only). Honest-user
  proof redirect is the redirect game's job (F2), not unaided soundness.
- **Class hypothesis explicit**: carries `NativeCampaignAligned` (`OracleNativeTxClass`, embedding
  into `NativeObservedTxClass`) as an explicit hypothesis. Against an arbitrary-transaction
  attacker, class exhaustiveness (`M-F1-9`) is NOT proved.
- **What IS and IS NOT concluded**: concludes that the vault's lamports are conserved against the
  recorded deposits and debits, and except with the stated probability every debit is backed by an
  accepted proof whose public statement names that payout and by a valid extracted spend witness
  for that statement. It does NOT conclude "funds are safe", "no theft", or "no double spend":
  without M-F1-5 (nullifier uniqueness across transactions) and M-F1-6 (anchor root membership in
  the Pool's own trees), the same note can back two debits, and a debit can be proved against a
  root that was never the Pool's.
- **Request codec discharged on Pool-encoder image**: uses `E2ERequestCodecBridge.pool_encode_verifier_decode_eq`
  (ZERO contract hypotheses, 3 standard axioms only; ZERO `Codecs.RequestCodecAgreement` and
  ZERO `poolSliceArrayNe`).
- **Carried-cell lamports contract (ds-inv repair)**: NO hypothesis quantifies a single-snapshot
  contract over all states, roots, or arbitrary `AccountInfo` values. Replaces `NativeObservedTxClass`'s
  single-snapshot `hBeforeSync` (which was inconsistent across two transactions at different vault
  balances, proved in `old_hBeforeSync_inconsistent_two_balances`) with ONE global
  `PoolLamportsCarried cellLamports` paired with per-transaction `EntryLamportsBefore cellLamports accounts t.1.before`
  (matching the adopted `PoolBorrowCarried` + `EntryData`/`EntryLamports` pattern).

Key design point (avoiding vacuity):
- In `AspisX2`, `pair_forest.process_pair_forest_terminal_with_host_v1` is ALREADY parameterized by
  `hostInst : pair_forest.PairForestTerminalHostV1 HHost`, and `invoke_pair_forest_terminal_with_runtime_v1`
  is ALREADY parameterized by `PairForestVerifierRuntimeV1 R`.
- We construct the concrete per-oracle verifier runtime `oracleVerifierRuntime dc lc H` and terminal host
  `oracleTerminalHost dc lc H`: it runs the LITERAL translated Pool dispatch code
  (`plan_pair_forest_terminal_dispatch_v1` + `invoke_pair_forest_terminal_with_runtime_v1`) and substitutes ONLY
  the Solana CPI syscall `invoke_for_return_data_v1` by the translated `AspisX1` verifier
  `AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H))` under that same oracle `H`.
- At the real SHA-256 function `H_real` (under `RuntimeSha256Value.digest H_real`), `oracleVerifier_eq_stage2_owned_at_Hreal`
  proves that this verifier call IS literally `AspisX1.r1_pool_adapter.owned.stage2_owned`.

Main theorems proved:
1. `oracleVerifier_eq_stage2_owned_at_Hreal`: fidelity of `oracleVerifierRuntime` to deployed `stage2_owned` at `H_real`.
2. `oracleTerminalHost_extracts_entry` & `stage2_entry_ok_rustVerdict_true`: every successful
   `process_pair_forest_terminal_with_host_v1 ... (oracleTerminalHost dc lc H)` invokes `Stage2.entry ... (dig H)`
   on the exact Pool-encoded request bytes, forcing `rustVerdict H c = true` for EVERY `H` under only `ContractAny`.
3. `transfer_witness_matches_emitted` & `oracle_call_request_matches_pool`: exact witness-to-Pool-request
   matching for ALL three Native SOL debiting kinds (`nativeWithdraw`, `nativeTransferFee`, `nativeWithdrawFee`),
   with ZERO contract hypotheses on the codec bridge.
4. `old_hBeforeSync_inconsistent_two_balances` & `carried_lamports_changing_balance_consistent`:
   proves that the old single-snapshot `hBeforeSync` is inconsistent across two balances whereas
   `PoolLamportsCarried + EntryLamportsBefore` is consistent across changing vault balances.
5. `native_debits_backed_unaided`: absorbed bound `((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100` (for all `Q : ℕ`, `1 ≤ k`).
6. `native_debits_backed_unaided_with_kappa`: unabsorbed bound
   `((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111)`.
7. Explicit statement of `SplHostParametricity`: the missing refactoring lemma needed to lift SPL token custody
   (`TxClassFee58` / `sequence_solvency_fee58`) into the multi-`H` random-oracle campaign without vacuity.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.NativeJoin

open Aeneas Aeneas.Std
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisRefine.Pool AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisRefine.Extension
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody

attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean R0C.V3.hitsChain3 GenericNoHit.hitFrom
  LiteralClassifier.bad AspisAcceptance.bad AspisR33.exp AspisR33.transcriptR33

/-! ## 1. Concrete Per-Oracle Verifier Runtime & Terminal Host -/

/-- Concrete `PairForestVerifierRuntimeV1` parameterized by SHA-256 random oracle `H : Bytes → State`.
Takes the Pool's CPI instruction `(ix, infos)`, snapshots the 7 read-only verifier accounts via
`paymentOwnedEntry (paymentCpiEntry dc lc infos)`, and executes the translated `AspisX1` verifier
`Stage2.entry (Stage2.finish (Stage2.dig H))` under that exact oracle `H`. -/
def oracleVerifierRuntime (dc : DataCells) (lc : LamportCells) (H : Bytes → State) :
    AspisX2.pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit where
  invoke_for_return_data_v1 := fun self ix infos => do
    let p ← paymentOwnedEntry (paymentCpiEntry dc lc infos)
    let r ← AspisRefine.Stage2.entry
      (AspisRefine.Stage2.finish (AspisRefine.dig H))
      ix.program_id p.1 ix.data.slice p.2
    match r with
    | .Ok bytes =>
      let vec ← alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice bytes)
      .ok (.Ok (some (ix.program_id, vec)), self)
    | .Err _ =>
      .ok (.Err AspisX2.solana_program_error.ProgramError.InvalidInstructionData, self)

/-- Concrete `PairForestTerminalHostV1` parameterized by SHA-256 random oracle `H : Bytes → State`.
Runs the LITERAL translated Pool dispatch code (`plan_pair_forest_terminal_dispatch_v1` and
`invoke_pair_forest_terminal_with_runtime_v1`) with `oracleVerifierRuntime dc lc H`.

Fixing the Pool's terminal host to `oracleTerminalHost dc lc H` IS the cross-program-invocation
(CPI) boundary assumption `M-F1-1` (that the Pool's `invoke` runs the deployed verifier program
on the bytes the Pool sent), not a proved fact. -/
def oracleTerminalHost (dc : DataCells) (lc : LamportCells) (H : Bytes → State) :
    AspisX2.pair_forest.PairForestTerminalHostV1 Unit where
  verify := fun self pool_program master checkpoint lane policy registry_accounts
      verifier_program proof verifier_checkpoint request current_slot => do
    let r ← AspisX2.pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program
      proof verifier_checkpoint request current_slot
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue plan =>
      let (r1, _) ← AspisX2.pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
        (oracleVerifierRuntime dc lc H)
        plan proof master checkpoint lane registry_accounts verifier_program
        verifier_checkpoint ()
      .ok (r1, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1
        (core.convert.FromSame AspisX2.solana_program_error.ProgramError) residual
      .ok (e, self)
  set_return_data := fun self _ => .ok self

/-- Single-world fidelity: at any `H_real` satisfying `RuntimeSha256Value.digest H_real`,
the verifier called by `oracleVerifierRuntime` is literally the deployed `AspisX1.r1_pool_adapter.owned.stage2_owned`. -/
theorem oracleVerifier_eq_stage2_owned_at_Hreal
    (H_real : Bytes → State) (hReal : AspisContracts.RuntimeSha256Value.digest H_real)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount)
    (data : Slice U8)
    (slot : core.result.Result U64 AspisX1.solana_program_error.ProgramError) :
    AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H_real))
      program_id accounts data slot =
    AspisX1.r1_pool_adapter.owned.stage2_owned program_id accounts data slot := by
  rw [← AspisRefine.solana_instance_eq H_real hReal]
  exact AspisRefine.Stage2.entry_emitted program_id accounts data slot

/-! ## 2. Extracting Verifier Acceptance & `rustVerdict H c = true` from Pool Execution -/

/-- Exact stage decomposition of `process_pair_forest_terminal_with_host_v1` retaining the
`verify_terminal_v1` call (unlike `terminal_entrypoint_stages`, which discards `hVer`). -/
theorem terminal_entrypoint_verify_call
    {R HHost : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (hostInst : AspisX2.pair_forest.PairForestTerminalHostV1 HHost)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : HHost)
    (hEntry : AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
      inst hostInst program_id accounts instruction_data current_slot rent runtime host =
      .ok (.Ok (), runtimeOut, hostOut)) :
    ∃ (inputs : AspisX2.pair_forest.TerminalInputsV1)
      (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
      (verified : AspisX2.pair_forest.TerminalVerifiedV1)
      (host1 : HHost),
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
      AspisX2.pair_forest.verify_terminal_v1 hostInst program_id accounts inputs layout current_slot host =
        .ok (.Ok verified, host1) := by
  unfold AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1 at hEntry
  obtain ⟨rLoad, hLoad, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
  cases rLoad with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective hEntry)).1
  | Ok inputs =>
    obtain ⟨⟨rPrep, runtime1⟩, _, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
    cases rPrep with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hEntry)).1
    | Ok prepared =>
      rcases prepared with ⟨layout, ready_marker, wplan, fplan, created_len⟩
      obtain ⟨⟨rVer, host1⟩, hVer, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
      cases rVer with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective hEntry)).1
      | Ok verified =>
        exact ⟨inputs, layout, verified, host1, hLoad, hVer⟩

/-- Exact verifier-context relation for a Pool terminal execution running `oracleTerminalHost dc lc H`:
`c` is the exact verifier `EntryContext` invoked by `oracleTerminalHost dc lc H` on the exact
Pool-encoded `requestBytes` of `inputs.request`. -/
def OracleTerminalVerifierCall
    (H : Bytes → State)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (c : EntryContext) : Prop :=
  ∃ (inputs : AspisX2.pair_forest.TerminalInputsV1)
    (requestBytes : Array U8 388#usize)
    (bytes : ResultBytes),
    AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
      inputs.request = .ok (.Ok requestBytes) ∧
    c.data.val = requestBytes.val ∧
    AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H))
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok bytes)

/-- Every successful `process_pair_forest_terminal_with_host_v1` using `oracleTerminalHost dc lc H`
produces a concrete `EntryContext` `c` satisfying `OracleTerminalVerifierCall`. -/
theorem oracleTerminalHost_extracts_entry
    {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : Unit)
    (hEntry : AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
      inst (oracleTerminalHost dc lc H) program_id accounts instruction_data current_slot rent runtime host =
      .ok (.Ok (), runtimeOut, hostOut)) :
    ∃ c : EntryContext, OracleTerminalVerifierCall H program_id accounts instruction_data c := by
  obtain ⟨inputs, layout, verified, host1, hLoad, hVer⟩ :=
    terminal_entrypoint_verify_call inst (oracleTerminalHost dc lc H)
      program_id accounts instruction_data current_slot rent runtime runtimeOut host hostOut hEntry
  obtain ⟨_, master, checkpoint, lane, registry, verifier, proof, verifierCheckpoint,
      authenticated, _, _, _, hHost, _, _⟩ :=
    AspisRefine.Pool.verify_terminal_calls (oracleTerminalHost dc lc H)
      program_id accounts inputs layout current_slot host host1 verified hVer
  dsimp only [oracleTerminalHost] at hHost
  obtain ⟨rPlan, hPlan, hHost⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hHost
  cases rPlan with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at hHost
  | Ok plan =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hHost
    obtain ⟨⟨rInv, _⟩, hInv, hHost⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hHost
    have hInvEq : rInv = .Ok authenticated := congrArg Prod.fst (Result.ok_injective hHost)
    rw [hInvEq] at hInv
    obtain ⟨requestBytes, hEnc, hCopy⟩ :=
      AspisRefine.Pool.plan_encodes_request program_id master checkpoint lane
        inputs.master.verifier_policy registry verifier proof verifierCheckpoint
        inputs.request current_slot plan hPlan
    have hBytesVal : plan.request_bytes.slice.val = requestBytes.val := by
      have hc := congrArg Slice.val (AspisRefine.Pool.byte_vector_copy _ _ hCopy)
      simpa only [Array.to_slice, Slice.from_val] using hc
    obtain ⟨metas, infos, retProg, retData, nextRt, hCall, _⟩ :=
      AspisRefine.Pool.runtime_acceptance_call (oracleVerifierRuntime dc lc H)
        plan proof master checkpoint lane registry verifier verifierCheckpoint () () authenticated hInv
    dsimp only [oracleVerifierRuntime] at hCall
    obtain ⟨p, hp, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
    obtain ⟨rStage, hStage, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
    cases rStage with
    | Err _ =>
      simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hCall
    | Ok bytes =>
      refine ⟨⟨plan.selected_verifier, p.1, plan.request_bytes.slice, p.2⟩,
        inputs, requestBytes, bytes, hLoad, hEnc, hBytesVal, hStage⟩

/-- For EVERY oracle `H : Bytes → State` (ZERO `RuntimeSha256Value.digest H` assumption!),
under ONLY `ContractAny`, any successful `Stage2.entry (Stage2.finish (Stage2.dig H))`
implies `rustVerdict H c = true`, `callerFilter c = false`, and `EntryImage c (callerImage d c)`. -/
theorem stage2_entry_ok_rustVerdict_true
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Bytes → State) (c : EntryContext) (bytes : ResultBytes)
    (hStage : AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H))
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok bytes)) :
    rustVerdict H c = true ∧
    callerFilter c = false ∧
    EntryImage c (callerImage d c) := by
  let X := (AspisRows40.Protocol.protocol D).extract
  have hObs : ∃ o, observed (dig H) c = .ok (.Ok o) :=
    (observed_acceptance_iff (dig H) c).mpr ⟨bytes, hStage⟩
  have hAcc : ∃ input, RustAccepts c H input :=
    (entry_covered_oca_six D X
      (fun pub proof H => Messages.hsem_with_library_digest
        D X pub proof H
        (fun sp _ lambda chi cl cc =>
          SemBFact_evaluate_with_selectors sp lambda chi cl cc))
      ContractAny c H).mp hObs
  have hVerdict : rustVerdict H c = true := by
    unfold rustVerdict
    exact decide_eq_true hAcc
  have hFilt : callerFilter c = false := by
    cases hS : callerFilter c with
    | false => rfl
    | true =>
      have hf := callerFilter_verdict_false c hS H
      rw [hVerdict] at hf
      cases hf
  exact ⟨hVerdict, hFilt, callerImage_spec d c hFilt⟩

/-! ## 3. Witness-to-Emitted-Public Matching for Private Transfers & All Three Native Debiting Kinds -/

/-- Full witness match against the verifier's own `AspisX1` private-transfer public struct. -/
def TransferWitnessMatchesVerifierPublic
    (p_v : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (w : Wspend) : Prop :=
  Rspend decoded w ∧
  decoded.fee_amount.val = p_v.fee_amount.val ∧
  w.inputValue.val = w.outputValue.val + w.changeValue.val + p_v.fee_amount.val ∧
  w.inputValue.val < 2 ^ 30 ∧ w.outputValue.val < 2 ^ 30 ∧ w.changeValue.val < 2 ^ 30 ∧
  R0P.nullifierHash w.sk w.salt = absDigest p_v.nullifier ∧
  R0P.merkleRoot (R0P.noteCommitment (R0P.ownerKey w.sk) (w.inputValue.val : AspisV8R15.ExactTowerBase.M31Exact)
    (absM31 p_v.asset_id) w.salt) w.path = absDigest p_v.anchor_root ∧
  changeCommitment decoded w = absDigest p_v.change_commitment ∧
  recipientCommitment decoded w = absDigest p_v.recipient_commitment

/-- Every extracted valid spend witness `w : Wspend` for an emitted `.Transfer p t` matches
`p`'s exact relayer fee (`ℕ`), integer conservation (all `< 2^30`), nullifier, anchor root,
asset id, change commitment, AND recipient commitment. -/
theorem transfer_witness_matches_emitted
    (p : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition) (mpub : ModelPublic)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (w : Wspend)
    (hpub : absPublic (.Transfer p t) = .ok (some mpub))
    (hd : SemanticPublicWire.parsePublic mpub.pubBytes = some decoded)
    (hr : Rspend decoded w) :
    TransferWitnessMatchesVerifierPublic p decoded w := by
  have hdec := emitted_transfer_decoded_eq p t mpub decoded hpub hd
  have hvar : decoded.variant = .privateTransfer := by rw [hdec]; rfl
  have hrec : decoded.recipient = some (absDigest p.recipient_commitment) := by rw [hdec]; rfl
  have hfee_eq : decoded.fee_amount.val = p.fee_amount.val := by rw [hdec]; rfl
  have hnull_eq : decoded.nullifier = absDigest p.nullifier := by rw [hdec]; rfl
  have hanc_eq : decoded.anchor = absDigest p.anchor_root := by rw [hdec]; rfl
  have hass_eq : decoded.assetId = absM31 p.asset_id := by rw [hdec]; rfl
  have hchg_eq : decoded.change = absDigest p.change_commitment := by rw [hdec]; rfl
  have hvout := hr.2.2.2.2.1
  unfold variantOutput at hvout
  rw [hvar, hrec] at hvout
  have hrec_w : recipientCommitment decoded w = absDigest p.recipient_commitment :=
    (Option.some.inj hvout).symm
  have hbounds := SpendRelation.integer_bounds decoded w hr
  have hnull_w : R0P.nullifierHash w.sk w.salt = absDigest p.nullifier := by
    rw [← hnull_eq, ← hr.2.1.nullifier]
  have hmem_w : R0P.merkleRoot (R0P.noteCommitment (R0P.ownerKey w.sk)
      (w.inputValue.val : AspisV8R15.ExactTowerBase.M31Exact) (absM31 p.asset_id) w.salt) w.path =
      absDigest p.anchor_root := by
    rw [← hanc_eq, ← hass_eq, ← hr.2.1.membership]
  have hchg_w : changeCommitment decoded w = absDigest p.change_commitment := by
    rw [← hchg_eq, ← hr.2.2.2.1]
  refine ⟨hr, hfee_eq, ?_, hbounds.1, hbounds.2.1, hbounds.2.2.1, hnull_w, hmem_w, hchg_w, hrec_w⟩
  rw [← hfee_eq]
  exact hbounds.2.2.2

/-- Unconditional verifier-side witness binding from `Stage2.entry` acceptance (ZERO `RequestCodecAgreement`):
binds an extracted `Rspend decoded w` witness to the verifier's own decoded `req_v` (for both
`.Withdrawal` and `.PrivateTransfer`). -/
theorem stage2_entry_verifier_witness
    (H : Bytes → State) (c : EntryContext) (input : Input) (bytes : ResultBytes)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend)
    (hStage : AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H))
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok bytes))
    (himg : EntryImage c input)
    (hd : SemanticPublicWire.parsePublic input.statement.pubBytes = some decoded)
    (hr : Rspend decoded w) :
    ∃ req_v : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1,
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
        c.data = .ok (.Ok req_v) ∧
      (∀ p_v, req_v.public = .Withdrawal p_v → WithdrawalWitnessMatchesVerifierPublic p_v decoded w) ∧
      (∀ p_v, req_v.public = .PrivateTransfer p_v → TransferWitnessMatchesVerifierPublic p_v decoded w) := by
  obtain ⟨s, pub_v, proof, hci, _⟩ :=
    entry_caller_inputs (finish (dig H)) c.program_id c.accounts c.data c.current_slot bytes hStage
  obtain ⟨validated, hval_v, hs_eq, hpub_v⟩ := callerInputs_validate_eq c s pub_v proof hci
  subst hs_eq
  obtain ⟨req_v, auth, scanned, _, hdec_v, _, hrecon, _⟩ :=
    AspisRefine.Adapter.validate_asq8_success c.program_id c.accounts c.data c.current_slot validated hval_v
  have hstmt_eq :=
    AspisRefine.Adapter.reconstruct_asq8_statement_success req_v auth scanned.candidate_afterstate
      validated.statement hrecon
  obtain ⟨s', pub', proof', hci', hinput_img⟩ := himg
  have heq_ci : (s', pub', proof') = (validated.statement, pub_v, proof) :=
    core.result.Result.Ok.inj (Result.ok_injective (hci'.symm.trans hci))
  have hpub'_eq : pub' = pub_v := (Prod.mk.inj (Prod.mk.inj heq_ci).2).1
  rw [hpub'_eq] at hinput_img
  obtain ⟨mpub, _, habs, _, _, hstmt_mpub, _⟩ := hinput_img
  rw [hstmt_mpub] at hd
  refine ⟨req_v, hdec_v, ?_, ?_⟩
  · intro p_v hreq_pub
    have hst : validated.statement =
        AspisRefine.Adapter.reconstructedStatement req_v auth scanned.candidate_afterstate := hstmt_eq
    unfold AspisRefine.Adapter.reconstructedStatement at hst
    rw [hreq_pub] at hst
    have hpub_eq : pub_v = .Withdrawal p_v
        (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition := by
      rw [hst] at hpub_v
      simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hpub_v
      exact (Result.ok_injective hpub_v).symm
    rw [hpub_eq] at habs
    have hm := withdrawal_witness_matches_emitted p_v
      (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition
      mpub decoded w habs hd hr
    exact ⟨hr, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩
  · intro p_v hreq_pub
    have hst : validated.statement =
        AspisRefine.Adapter.reconstructedStatement req_v auth scanned.candidate_afterstate := hstmt_eq
    unfold AspisRefine.Adapter.reconstructedStatement at hst
    rw [hreq_pub] at hst
    have hpub_eq : pub_v = .Transfer p_v
        (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition := by
      rw [hst] at hpub_v
      simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hpub_v
      exact (Result.ok_injective hpub_v).symm
    rw [hpub_eq] at habs
    exact transfer_witness_matches_emitted p_v
      (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition
      mpub decoded w habs hd hr

/-- Cross-program request identification via `E2ERequestCodecBridge.pool_encode_verifier_decode_eq`:
ZERO contract hypotheses (ZERO `RequestCodecAgreement`, ZERO `sliceArrayNe`, ZERO `poolSliceArrayNe`;
3 standard axioms only). -/
theorem oracle_call_request_matches_pool
    (inputs : AspisX2.pair_forest.TerminalInputsV1)
    (requestBytes : Array U8 388#usize)
    (c : EntryContext)
    (req_v : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (hEnc : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
      inputs.request = .ok (.Ok requestBytes))
    (hDataVal : c.data.val = requestBytes.val)
    (hDecV : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      c.data = .ok (.Ok req_v)) :
    AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1 req_v = inputs.request :=
  AspisE2E.CodecBridge.pool_encode_verifier_decode_eq inputs.request requestBytes c.data
    req_v hEnc hDataVal hDecV

/-! ## 4. Carried-Cell Lamports Contract (ds-inv Repair) & Unified Native SOL Campaign -/

/-- Carried-cell lamports read contract (parallel to adopted `PoolBorrowCarried` for data):
`AccountInfo.impl.lamports acc` reads `acc`'s OWN carried `Rc (RefCell U64)` cell via
`cellLamports`, with NO physical state parameter and NO global snapshot over all accounts. -/
def PoolLamportsCarried (cellLamports : AspisX2.PoolCellLamports) : Prop :=
  ∀ (acc : AspisX2.solana_account_info.AccountInfo) (lam : U64),
    AspisX2.solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
    lam = cellLamports acc.lamports

/-- Equivalence between `AspisE2E.NativeJoin.PoolLamportsCarried` and the adopted constant
`AspisSequenceInvariants.NativeBounds32.PoolLamportsCarried` (identical body). -/
theorem poolLamportsCarried_iff_nativeBounds32 (cellLamports : AspisX2.PoolCellLamports) :
    PoolLamportsCarried cellLamports ↔
      AspisSequenceInvariants.NativeBounds32.PoolLamportsCarried cellLamports :=
  Iff.rfl

theorem poolLamportsCarried_eq_nativeBounds32 (cellLamports : AspisX2.PoolCellLamports) :
    PoolLamportsCarried cellLamports =
      AspisSequenceInvariants.NativeBounds32.PoolLamportsCarried cellLamports :=
  rfl

/-- Per-transaction entry-lamports binding (parallel to adopted `AspisContracts.EntryLamports`):
every `AccountInfo` passed in THIS transaction's `accounts` slice carries `before acc.key`'s
lamports in its `Rc (RefCell U64)` cell. -/
def EntryLamportsBefore (cellLamports : AspisX2.PoolCellLamports)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (before : AspisX2.PhysicalAccountState) : Prop :=
  ∀ i acc, Slice.index_usize accounts i = .ok acc →
    cellLamports acc.lamports = (before acc.key).copied_lamports

/-- Proof of why the old single-snapshot `hBeforeSync` (copied from `NativeObservedTxClass`)
was broken across changing vault balances (the exact defect caught in `REVIEW-gm-rvdsinv4.md`):
if `acc1` succeeds with `impl.lamports acc1 = .ok b1`, then NO two states `before1`, `before2`
with `(before1 acc1.key).copied_lamports = b1` and `(before2 acc1.key).copied_lamports = b2 ≠ b1`
can both satisfy the old universal `hBeforeSync`. -/
theorem old_hBeforeSync_inconsistent_two_balances
    (acc1 : AspisX2.solana_account_info.AccountInfo)
    (b1 b2 : U64) (hne : b1 ≠ b2)
    (hLam1 : AspisX2.solana_account_info.AccountInfo.impl.lamports acc1 = .ok b1)
    (before1 before2 : AspisX2.PhysicalAccountState)
    (_hb1 : (before1 acc1.key).copied_lamports = b1)
    (hb2 : (before2 acc1.key).copied_lamports = b2) :
    ¬ ((∀ (acc : AspisX2.solana_account_info.AccountInfo) (lam : U64),
          AspisX2.solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
          (before1 acc.key).copied_lamports = lam) ∧
       (∀ (acc : AspisX2.solana_account_info.AccountInfo) (lam : U64),
          AspisX2.solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
          (before2 acc.key).copied_lamports = lam)) := by
  intro ⟨_, hSync2⟩
  have hEq : (before2 acc1.key).copied_lamports = b1 := hSync2 acc1 b1 hLam1
  rw [hb2] at hEq
  exact hne hEq.symm

/-- Contrast: under ONE global `PoolLamportsCarried cellLamports`, two transactions at DIFFERENT
balances `b1 ≠ b2` on the same `vaultKey` (with `acc1.key = acc2.key = vaultKey` carrying distinct
cells `acc1.lamports`, `acc2.lamports`) are jointly consistent with per-transaction
`EntryLamportsBefore`. -/
theorem carried_lamports_changing_balance_consistent
    (cellLamports : AspisX2.PoolCellLamports)
    (acc1 acc2 : AspisX2.solana_account_info.AccountInfo)
    (b1 b2 : U64) (hne : b1 ≠ b2)
    (_hKey : acc1.key = acc2.key)
    (hC1 : cellLamports acc1.lamports = b1)
    (hC2 : cellLamports acc2.lamports = b2)
    (emptyVec : alloc.vec.Vec U8) (owner : solana_pubkey.Pubkey) :
    ∃ (before1 before2 : AspisX2.PhysicalAccountState),
      (before1 acc1.key).copied_lamports ≠ (before2 acc1.key).copied_lamports ∧
      EntryLamportsBefore cellLamports (Array.to_slice (Array.make 1#usize [acc1])) before1 ∧
      EntryLamportsBefore cellLamports (Array.to_slice (Array.make 1#usize [acc2])) before2 := by
  let s1 : AspisX2.PhysicalAccountState := fun _ =>
    { copied_owner := owner, copied_lamports := b1, copied_data := emptyVec }
  let s2 : AspisX2.PhysicalAccountState := fun _ =>
    { copied_owner := owner, copied_lamports := b2, copied_data := emptyVec }
  refine ⟨s1, s2, hne, ?_, ?_⟩
  · intro i acc hi
    unfold Slice.index_usize at hi
    cases hget : (Array.to_slice (Array.make 1#usize [acc1]))[i]? with
    | none => rw [hget] at hi; simp at hi
    | some a =>
      rw [hget] at hi
      have ha : a = acc := Result.ok_injective hi
      subst ha
      have hlist : ([acc1] : List AspisX2.solana_account_info.AccountInfo)[i.val]? = some a := hget
      cases List.mem_singleton.mp (List.mem_of_getElem? hlist)
      exact hC1
  · intro i acc hi
    unfold Slice.index_usize at hi
    cases hget : (Array.to_slice (Array.make 1#usize [acc2]))[i]? with
    | none => rw [hget] at hi; simp at hi
    | some a =>
      rw [hget] at hi
      have ha : a = acc := Result.ok_injective hi
      subst ha
      have hlist : ([acc2] : List AspisX2.solana_account_info.AccountInfo)[i.val]? = some a := hget
      cases List.mem_singleton.mp (List.mem_of_getElem? hlist)
      exact hC2

/-- Stage decomposition of `process_pair_forest_terminal_with_host_v1` retaining the exact
`prepare_terminal_marker_v1` return value (so `layout`, `wplan`, `fplan` are pinned uniquely). -/
theorem terminal_entrypoint_stages_with_prep
    {R H : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (hostInst : AspisX2.pair_forest.PairForestTerminalHostV1 H)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (hEntry : AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
      inst hostInst program_id accounts instruction_data current_slot rent runtime host =
      .ok (.Ok (), runtimeOut, hostOut)) :
    ∃ (inputs : AspisX2.pair_forest.TerminalInputsV1)
      (master_account : AspisX2.solana_account_info.AccountInfo)
      (is_native : Bool)
      (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
      (ready_marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
      (wplan fplan : Option AspisX2.pair_forest.TerminalWithdrawalPlanV1)
      (created_len : Option Usize)
      (runtime1 runtime2 : R),
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
      AspisX2.pair_forest.prepare_terminal_marker_v1 inst program_id accounts inputs rent runtime =
        .ok (.Ok (layout, ready_marker, wplan, fplan, created_len), runtime1) ∧
      Slice.index_usize accounts 0#usize = .ok master_account ∧
      AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      AspisX2.pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints is_native rent = .ok (.Ok wplan) ∧
      AspisX2.pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
        inputs.has_fee is_native wplan rent = .ok (.Ok fplan) ∧
      AspisX2.pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master_account
        layout.token_start wplan = .ok (.Ok (), runtime2) ∧
      (match fplan with
        | none => runtime2 = runtimeOut
        | some fp =>
          AspisX2.pair_forest.settle_terminal_fee_v1 inst runtime2 accounts master_account
            layout.token_start inputs.withdrawal fp = .ok (.Ok (), runtimeOut)) := by
  unfold AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1 at hEntry
  obtain ⟨rLoad, hLoad, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
  cases rLoad with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective hEntry)).1
  | Ok inputs =>
    obtain ⟨⟨rPrep, runtime1⟩, hPrep, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
    cases rPrep with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hEntry)).1
    | Ok prepared =>
      rcases prepared with ⟨layout, ready_marker, wplan, fplan, created_len⟩
      obtain ⟨master_account, is_native, hMaster0, hNat, hWPlan, hFPlan⟩ :=
        prepare_terminal_marker_plans_spec inst program_id accounts inputs rent runtime runtime1
          layout ready_marker wplan fplan created_len hPrep
      obtain ⟨⟨rVer, host1⟩, _, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
      cases rVer with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective hEntry)).1
      | Ok verified =>
        obtain ⟨ai, hMaster1, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
        have hAiEq : ai = master_account := Result.ok_injective (hMaster1.symm.trans hMaster0)
        subst hAiEq
        obtain ⟨⟨rSetW, runtime2⟩, hSetW, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
        cases rSetW with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective hEntry)).1
        | Ok u =>
          cases u
          cases fplan with
          | none =>
            obtain ⟨_, _, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
            obtain ⟨rWr, _, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
            cases rWr with
            | Err _ => cases (Prod.mk.inj (Result.ok_injective hEntry)).1
            | Ok _ =>
              obtain ⟨_, _, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
              obtain ⟨_, _, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
              have hRt : runtime2 = runtimeOut := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hEntry)).2).1
              exact ⟨inputs, ai, is_native, layout, ready_marker, wplan, none, created_len,
                runtime1, runtime2, hLoad, hPrep, hMaster0, hNat, hWPlan, hFPlan, hSetW, hRt⟩
          | some fp =>
            obtain ⟨⟨rSetF, runtime3⟩, hSetF, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
            obtain ⟨cfF, hCfF, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
            cases rSetF with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCfF
              have := Result.ok_injective hCfF; subst this
              obtain ⟨rRes, hRes, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
              simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, core.convert.FromSame.from] at hRes
              obtain ⟨_, _, hRes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRes
              have := Result.ok_injective hRes; subst this
              cases (Prod.mk.inj (Result.ok_injective hEntry)).1
            | Ok uF =>
              cases uF
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCfF
              have := Result.ok_injective hCfF; subst this
              obtain ⟨_, _, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
              obtain ⟨rWr, _, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
              cases rWr with
              | Err _ => cases (Prod.mk.inj (Result.ok_injective hEntry)).1
              | Ok _ =>
                obtain ⟨_, _, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
                obtain ⟨_, _, hEntry⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEntry
                have hRt : runtime3 = runtimeOut := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hEntry)).2).1
                subst hRt
                exact ⟨inputs, ai, is_native, layout, ready_marker, wplan, some fp, created_len,
                  runtime1, runtime2, hLoad, hPrep, hMaster0, hNat, hWPlan, hFPlan, hSetW, hSetF⟩

/-- Carried-cell Layer-1 entrypoint for native-SOL withdrawal (no fee), replacing `hBeforeSync`
with `PoolLamportsCarried cellLamports` + `EntryLamportsBefore cellLamports accounts before`,
and retaining `prepare_terminal_marker_v1` so `layout` and `wplan` are uniquely pinned. -/
theorem native_withdraw_entrypoint_layer1_carried
    {R H : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (hostInst : AspisX2.pair_forest.PairForestTerminalHostV1 H)
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
    (cellLamports : AspisX2.PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (post : TransferLamportsPostState) (before : AspisX2.PhysicalAccountState) (rentMin : Nat)
    (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
    (hRentEq : ∃ rU64 : U64, AspisX2.solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
    (hEntryLamports : EntryLamportsBefore cellLamports accounts before)
    (hEntry : AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
      inst hostInst program_id accounts instruction_data current_slot rent runtime host =
      .ok (.Ok (), runtimeOut, hostOut))
    (hNative : ∀ inputs,
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
      AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hKind : ∀ inputs,
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
      (∃ pub, inputs.request.public = .Withdrawal pub) ∧ inputs.has_fee = false) :
    ∃ (inputs : AspisX2.pair_forest.TerminalInputsV1)
      (master_account vault_account dest_account : AspisX2.solana_account_info.AccountInfo)
      (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
      (ready_marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
      (created_len : Option Usize) (runtime1 : R)
      (pub : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
      (wplan : AspisX2.vault.NativeWithdrawalTransferPlanV1),
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
      AspisX2.pair_forest.prepare_terminal_marker_v1 inst program_id accounts inputs rent runtime =
        .ok (.Ok (layout, ready_marker, some (.Native wplan), none, created_len), runtime1) ∧
      inputs.request.public = .Withdrawal pub ∧
      Slice.index_usize accounts 0#usize = .ok master_account ∧
      Slice.index_usize accounts layout.token_start = .ok vault_account ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account ∧
      let after := post vault_account dest_account wplan.amount before
      0 < pub.amount.val ∧
      wplan.amount.val = pub.amount.val * NATIVE_SOL_UNIT ∧
      vault_account.key ≠ dest_account.key ∧
      (after vault_account.key).copied_lamports.val + pub.amount.val * NATIVE_SOL_UNIT =
        (before vault_account.key).copied_lamports.val ∧
      (after dest_account.key).copied_lamports.val =
        (before dest_account.key).copied_lamports.val + pub.amount.val * NATIVE_SOL_UNIT ∧
      (after vault_account.key).copied_owner = (before vault_account.key).copied_owner ∧
      (after vault_account.key).copied_data = (before vault_account.key).copied_data ∧
      (∀ k, k ≠ vault_account.key → k ≠ dest_account.key → after k = before k) ∧
      rentMin ≤ (after vault_account.key).copied_lamports.val ∧
      (∀ (outstanding : Nat),
        pub.amount.val ≤ outstanding →
        NativeVaultSolvency program_id rentMin outstanding (before vault_account.key) →
        NativeVaultSolvency program_id rentMin (outstanding - pub.amount.val) (after vault_account.key)) := by
  obtain ⟨inputs, master_account, is_native, layout, ready_marker, wplan, fplan, created_len,
    runtime1, runtime2, hLoad, hPrep, hMaster0, hNat, hWPlan, hFPlan, hSetW, _⟩ :=
    terminal_entrypoint_stages_with_prep inst hostInst program_id accounts instruction_data current_slot
      rent runtime runtimeOut host hostOut hEntry
  have hNatTrue : is_native = true := Result.ok_injective (hNat.symm.trans (hNative inputs hLoad))
  subst hNatTrue
  obtain ⟨⟨pub, hPub⟩, hNoFee⟩ := hKind inputs hLoad
  obtain ⟨vault_account, dest_account, destination, vbhv, wp, hWpEq, hVIdx, hDIdx, _, _, hPlanW⟩ :=
    plan_terminal_withdrawal_native_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints rent wplan pub hPub hWPlan
  subst hWpEq
  rw [hNoFee] at hFPlan
  have hFpNone : fplan = none :=
    plan_terminal_fee_after_no_fee_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints inputs.withdrawal true (some (.Native wp))
      fplan rent hFPlan
  subst hFpNone
  have hSpec := plan_native_withdrawal_spec pkNe pkEq program_id master_account.key
    inputs.master.identity vault_account dest_account destination pub.amount (some vbhv) rent wp hPlanW
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVBefore, hDBefore, _⟩ := hSpec
  have hVB : (before vault_account.key).copied_lamports = wp.vault_before := by
    rw [← hEntryLamports _ _ hVIdx, ← hLamportsCarried vault_account wp.vault_before hVBefore]
  have hDB : (before dest_account.key).copied_lamports = wp.destination_before := by
    rw [← hEntryLamports _ _ hDIdx, ← hLamportsCarried dest_account wp.destination_before hDBefore]
  have hL1 := native_withdraw_layer1 inst pkNe pkEq program_id master_account.key
    inputs.master.identity accounts master_account vault_account dest_account layout.token_start
    destination pub.amount (some vbhv) rent runtime1 runtime2 wp post before rentMin
    hRow hRentEq hVIdx hDIdx hPlanW hSetW hVB hDB
  exact ⟨inputs, master_account, vault_account, dest_account, layout, ready_marker, created_len,
    runtime1, pub, wp, hLoad, hPrep, hPub, hMaster0, hVIdx, hDIdx, hL1⟩

/-- Carried-cell Layer-1 entrypoint for native-SOL private transfer with fee. -/
theorem native_transfer_fee_entrypoint_layer1_carried
    {R H : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (hostInst : AspisX2.pair_forest.PairForestTerminalHostV1 H)
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
    (cellLamports : AspisX2.PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (post : TransferLamportsPostState) (before : AspisX2.PhysicalAccountState) (rentMin : Nat)
    (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
    (hRentEq : ∃ rU64 : U64, AspisX2.solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
    (hEntryLamports : EntryLamportsBefore cellLamports accounts before)
    (hEntry : AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
      inst hostInst program_id accounts instruction_data current_slot rent runtime host =
      .ok (.Ok (), runtimeOut, hostOut))
    (hNative : ∀ inputs,
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
      AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hKind : ∀ inputs,
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
      (∃ pub, inputs.request.public = .PrivateTransfer pub) ∧
      inputs.withdrawal = false ∧ inputs.has_fee = true) :
    ∃ (inputs : AspisX2.pair_forest.TerminalInputsV1)
      (master_account vault_account payout_account : AspisX2.solana_account_info.AccountInfo)
      (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
      (ready_marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
      (created_len : Option Usize) (runtime1 : R)
      (pub : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
      (fplan : AspisX2.vault.NativeWithdrawalTransferPlanV1),
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
      AspisX2.pair_forest.prepare_terminal_marker_v1 inst program_id accounts inputs rent runtime =
        .ok (.Ok (layout, ready_marker, none, some (.Native fplan), created_len), runtime1) ∧
      inputs.request.public = .PrivateTransfer pub ∧
      Slice.index_usize accounts 0#usize = .ok master_account ∧
      Slice.index_usize accounts layout.token_start = .ok vault_account ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok payout_account ∧
      let after := post vault_account payout_account fplan.amount before
      0 < pub.fee_amount.val ∧
      fplan.amount.val = pub.fee_amount.val * NATIVE_SOL_UNIT ∧
      vault_account.key ≠ payout_account.key ∧
      (after vault_account.key).copied_lamports.val + pub.fee_amount.val * NATIVE_SOL_UNIT =
        (before vault_account.key).copied_lamports.val ∧
      (after payout_account.key).copied_lamports.val =
        (before payout_account.key).copied_lamports.val + pub.fee_amount.val * NATIVE_SOL_UNIT ∧
      (after vault_account.key).copied_owner = (before vault_account.key).copied_owner ∧
      (after vault_account.key).copied_data = (before vault_account.key).copied_data ∧
      rentMin ≤ (after vault_account.key).copied_lamports.val ∧
      (∀ (outstanding : Nat),
        pub.fee_amount.val ≤ outstanding →
        NativeVaultSolvency program_id rentMin outstanding (before vault_account.key) →
        NativeVaultSolvency program_id rentMin (outstanding - pub.fee_amount.val) (after vault_account.key)) := by
  obtain ⟨inputs, master_account, is_native, layout, ready_marker, wplan, fplan, created_len,
    runtime1, runtime2, hLoad, hPrep, hMaster0, hNat, hWPlan, hFPlan, _, hSetF⟩ :=
    terminal_entrypoint_stages_with_prep inst hostInst program_id accounts instruction_data current_slot
      rent runtime runtimeOut host hostOut hEntry
  have hNatTrue : is_native = true := Result.ok_injective (hNat.symm.trans (hNative inputs hLoad))
  subst hNatTrue
  obtain ⟨⟨pub, hPub⟩, hNotW, hHasFee⟩ := hKind inputs hLoad
  have hWpNone : wplan = none :=
    plan_terminal_withdrawal_private_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints true rent wplan pub hPub hWPlan
  subst hWpNone
  rw [hNotW, hHasFee] at hFPlan
  obtain ⟨fp, hFpEq, hFeePlan⟩ :=
    plan_terminal_fee_after_none_native_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints false fplan rent hFPlan
  subst hFpEq
  rw [hNotW] at hSetF
  obtain ⟨feeAmt, payoutBytes, vault_account, payout_account, payout, vbhv, fp', hFpEq',
    hTermFee, hVIdx, hPIdx, _, _, hPlanF⟩ :=
    plan_terminal_fee_native_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints false rent (.Native fp) hFeePlan
  cases hFpEq'
  have hFeeAmtEq : feeAmt = pub.fee_amount := by
    unfold AspisX2.pair_forest.terminal_fee_v1 at hTermFee
    rw [hPub] at hTermFee
    exact (Prod.mk.inj (Result.ok_injective hTermFee)).1.symm
  subst hFeeAmtEq
  have hSpec := plan_native_withdrawal_spec pkNe pkEq program_id master_account.key
    inputs.master.identity vault_account payout_account payout pub.fee_amount (some vbhv) rent fp hPlanF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVBefore, hPBefore, _⟩ := hSpec
  have hVB : (before vault_account.key).copied_lamports = fp.vault_before := by
    rw [← hEntryLamports _ _ hVIdx, ← hLamportsCarried vault_account fp.vault_before hVBefore]
  have hPB : (before payout_account.key).copied_lamports = fp.destination_before := by
    rw [← hEntryLamports _ _ hPIdx, ← hLamportsCarried payout_account fp.destination_before hPBefore]
  have hL1 := native_transfer_fee_layer1 inst pkNe pkEq program_id master_account.key
    inputs.master.identity accounts master_account vault_account payout_account layout.token_start
    payout pub.fee_amount (some vbhv) rent runtime2 runtimeOut fp post before rentMin
    hRow hRentEq hVIdx hPIdx hPlanF hSetF hVB hPB
  exact ⟨inputs, master_account, vault_account, payout_account, layout, ready_marker, created_len,
    runtime1, pub, fp, hLoad, hPrep, hPub, hMaster0, hVIdx, hPIdx, hL1⟩

/-- Carried-cell Layer-1 entrypoint for native-SOL withdrawal with fee. -/
theorem native_withdraw_fee_entrypoint_layer1_carried
    {R H : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (hostInst : AspisX2.pair_forest.PairForestTerminalHostV1 H)
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
    (cellLamports : AspisX2.PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (post : TransferLamportsPostState) (before : AspisX2.PhysicalAccountState) (rentMin : Nat)
    (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
    (hRentEq : ∃ rU64 : U64, AspisX2.solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
    (hEntryLamports : EntryLamportsBefore cellLamports accounts before)
    (hEntry : AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
      inst hostInst program_id accounts instruction_data current_slot rent runtime host =
      .ok (.Ok (), runtimeOut, hostOut))
    (hNative : ∀ inputs,
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
      AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hKind : ∀ inputs,
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
      (∃ pub, inputs.request.public = .Withdrawal pub) ∧
      inputs.withdrawal = true ∧ inputs.has_fee = true) :
    ∃ (inputs : AspisX2.pair_forest.TerminalInputsV1)
      (master_account vault_account dest_account payout_account : AspisX2.solana_account_info.AccountInfo)
      (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
      (ready_marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
      (created_len : Option Usize) (runtime1 : R)
      (pub : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
      (wplan rawFee fplan : AspisX2.vault.NativeWithdrawalTransferPlanV1),
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
      AspisX2.pair_forest.prepare_terminal_marker_v1 inst program_id accounts inputs rent runtime =
        .ok (.Ok (layout, ready_marker, some (.Native wplan), some (.Native fplan), created_len), runtime1) ∧
      inputs.request.public = .Withdrawal pub ∧
      Slice.index_usize accounts 0#usize = .ok master_account ∧
      Slice.index_usize accounts layout.token_start = .ok vault_account ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 2#usize) = .ok payout_account ∧
      ((dest_account.key = payout_account.key →
          (before payout_account.key).copied_lamports.val + wplan.amount.val + fplan.amount.val < 2 ^ 64) →
        let mid := post vault_account dest_account wplan.amount before
        let after := post vault_account payout_account fplan.amount mid
        0 < pub.amount.val ∧ 0 < pub.fee_amount.val ∧
        wplan.amount.val = pub.amount.val * NATIVE_SOL_UNIT ∧
        fplan.amount.val = pub.fee_amount.val * NATIVE_SOL_UNIT ∧
        (after vault_account.key).copied_lamports.val + (pub.amount.val + pub.fee_amount.val) * NATIVE_SOL_UNIT =
          (before vault_account.key).copied_lamports.val ∧
        (after vault_account.key).copied_owner = (before vault_account.key).copied_owner ∧
        (after vault_account.key).copied_data = (before vault_account.key).copied_data ∧
        rentMin ≤ (after vault_account.key).copied_lamports.val ∧
        (∀ (outstanding : Nat),
          pub.amount.val + pub.fee_amount.val ≤ outstanding →
          NativeVaultSolvency program_id rentMin outstanding (before vault_account.key) →
          NativeVaultSolvency program_id rentMin
            (outstanding - (pub.amount.val + pub.fee_amount.val)) (after vault_account.key))) := by
  obtain ⟨inputs, master_account, is_native, layout, ready_marker, wplan, fplan, created_len,
    runtime1, runtime2, hLoad, hPrep, hMaster0, hNat, hWPlan, hFPlan, hSetW, hSetF⟩ :=
    terminal_entrypoint_stages_with_prep inst hostInst program_id accounts instruction_data current_slot
      rent runtime runtimeOut host hostOut hEntry
  have hNatTrue : is_native = true := Result.ok_injective (hNat.symm.trans (hNative inputs hLoad))
  subst hNatTrue
  obtain ⟨⟨pub, hPub⟩, hIsW, hHasFee⟩ := hKind inputs hLoad
  obtain ⟨vault_account, dest_account, destination, vbhvW, wp, hWpEq, hVIdx, hDIdx, _, hVbhvW, hPlanW⟩ :=
    plan_terminal_withdrawal_native_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints rent wplan pub hPub hWPlan
  subst hWpEq
  rw [hIsW, hHasFee] at hFPlan
  obtain ⟨rawFee, fp, hFpEq, hRawFeeLink⟩ :=
    plan_terminal_fee_after_some_native_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints wp fplan rent hFPlan
  subst hFpEq
  rw [hIsW] at hSetF
  obtain ⟨feeAmt, payoutBytes, vault_account', payout_account, payout, vbhvF, rawFee', hRawEq',
    hTermFee, hVIdx', hPIdx, _, hVbhvF, hPlanRawF⟩ :=
    plan_terminal_fee_native_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints true rent (.Native rawFee) hRawFeeLink
  cases hRawEq'
  have hVaEq : vault_account' = vault_account := Result.ok_injective (hVIdx'.symm.trans hVIdx)
  rw [hVaEq] at hPlanRawF
  have hVbEq : vbhvF = vbhvW := Result.ok_injective (hVbhvF.symm.trans hVbhvW)
  rw [hVbEq] at hPlanRawF
  have hFeeAmtEq : feeAmt = pub.fee_amount := by
    unfold AspisX2.pair_forest.terminal_fee_v1 at hTermFee
    rw [hPub] at hTermFee
    exact (Prod.mk.inj (Result.ok_injective hTermFee)).1.symm
  rw [hFeeAmtEq] at hPlanRawF
  have hSpecW := plan_native_withdrawal_spec pkNe pkEq program_id master_account.key
    inputs.master.identity vault_account dest_account destination pub.amount (some vbhvW) rent wp hPlanW
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hWVBefore, hWDBefore, _⟩ := hSpecW
  have hSpecF := plan_native_withdrawal_spec pkNe pkEq program_id master_account.key
    inputs.master.identity vault_account payout_account payout pub.fee_amount (some vbhvW) rent rawFee hPlanRawF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFPBefore, _⟩ := hSpecF
  have hWVB : (before vault_account.key).copied_lamports = wp.vault_before := by
    rw [← hEntryLamports _ _ hVIdx, ← hLamportsCarried vault_account wp.vault_before hWVBefore]
  have hWDB : (before dest_account.key).copied_lamports = wp.destination_before := by
    rw [← hEntryLamports _ _ hDIdx, ← hLamportsCarried dest_account wp.destination_before hWDBefore]
  have hFPB : (before payout_account.key).copied_lamports = rawFee.destination_before := by
    rw [← hEntryLamports _ _ hPIdx, ← hLamportsCarried payout_account rawFee.destination_before hFPBefore]
  refine ⟨inputs, master_account, vault_account, dest_account, payout_account, layout, ready_marker,
    created_len, runtime1, pub, wp, rawFee, fp, hLoad, hPrep, hPub, hMaster0, hVIdx, hDIdx, hPIdx, ?_⟩
  intro hAliasNoOverflow
  exact native_withdraw_fee_layer1 inst pkNe pkEq program_id master_account.key
    inputs.master.identity accounts master_account vault_account dest_account payout_account
    inputs.master inputs.request layout.token_start destination payout pub.amount pub.fee_amount
    (some vbhvW) inputs.hints rent runtime1 runtime2 runtimeOut wp rawFee fp post before rentMin
    hRow hRentEq hVIdx hDIdx hPIdx hPlanW hPlanRawF hFPlan hRawFeeLink hSetW hSetF
    hWVB hWDB hFPB hAliasNoOverflow

/-- Physical observed-transaction classification for a Native SOL Pool campaign under a fixed
SHA-256 random oracle `H : Bytes → State`, using the adopted carried-cell lamports pattern
(`EntryLamportsBefore cellLamports accounts t.1.before`, NO single-snapshot global quantifier
over all `AccountInfo` values), linking every vault-debiting transaction directly to
`oracleTerminalHost dc lc H` and to the submitted campaign verifier context `c : EntryContext`.

Fixing the terminal host to `oracleTerminalHost dc lc H` IS the cross-program-invocation (CPI)
boundary assumption `M-F1-1` (that the Pool's `invoke` runs the deployed verifier program on the
bytes the Pool sent), not a proved fact.

All 7 physical classes are represented:
- `nativeDeposit`, `outsideDonation`, `nonVaultTx`, `failedTx`: `wit = 0`;
- `nativeWithdraw`, `nativeTransferFee`, `nativeWithdrawFee`: run `process_pair_forest_terminal_with_host_v1`
  with `hostInst := oracleTerminalHost dc lc H`, satisfy `EntryLamportsBefore cellLamports accounts t.1.before`,
  AND satisfy `OracleTerminalVerifierCall H ... c`. -/
inductive OracleNativeTxClass
    (dc : DataCells) (lc : LamportCells) (cellLamports : AspisX2.PoolCellLamports)
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (dep wit : Nat) (c : EntryContext) : Prop where
  | nativeDeposit
      {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
      (pkNe : PubkeyNeContract) (vecEmpty : VecIsEmptyContract)
      (accounts : Slice AspisX2.solana_account_info.AccountInfo)
      (instruction_data : Slice U8) (rent : AspisX2.solana_rent.Rent)
      (runtime runtimeOut : R)
      (hCommitted : t.1.committed = true)
      (hEntry : AspisX2.pair_forest.process_pair_forest_deposit_with_runtime_v1
        inst program_id accounts instruction_data rent runtime = .ok (.Ok (), runtimeOut))
      (hNative : ∀ inputs,
        AspisX2.pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hDep : ∀ inputs,
        AspisX2.pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        dep = inputs.amount.val)
      (hWit : wit = 0)
      (hPhysical : ∀ (master : AspisX2.solana_account_info.AccountInfo)
          (plan1 : AspisX2.vault.NativeDepositTransferPlanV1) (runtime1 : R)
          (source_after vault_after : AspisX2.account_write.AccountCopyV1)
          (infos : Array AspisX2.solana_account_info.AccountInfo 3#usize) (bump : U8),
        Slice.index_usize accounts AspisX2.pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok master →
        AspisX2.vault.pool_v1_native_vault_address program_id master.key = .ok (plan1.vault, bump) →
        inst.invoke_copy_two_v1 runtime1 plan1.instruction (Array.to_slice infos) 0#usize 1#usize =
          .ok (.Ok (source_after, vault_after), runtimeOut) →
        plan1.vault = vaultKey ∧
        (t.1.before vaultKey).copied_lamports = plan1.vault_before ∧
        t.1.after vaultKey = vault_after) :
      OracleNativeTxClass dc lc cellLamports H program_id vaultKey rentMin t dep wit c
  | nativeWithdraw
      {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
      (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
      (accounts : Slice AspisX2.solana_account_info.AccountInfo)
      (instruction_data : Slice U8) (current_slot : U64) (rent : AspisX2.solana_rent.Rent)
      (runtime runtimeOut : R) (host hostOut : Unit)
      (post : TransferLamportsPostState)
      (hCommitted : t.1.committed = true)
      (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
      (hRentEq : ∃ rU64 : U64, AspisX2.solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
      (hEntryLamports : EntryLamportsBefore cellLamports accounts t.1.before)
      (hEntry : AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
        inst (oracleTerminalHost dc lc H) program_id accounts instruction_data current_slot rent runtime host =
        .ok (.Ok (), runtimeOut, hostOut))
      (hCall : OracleTerminalVerifierCall H program_id accounts instruction_data c)
      (hNative : ∀ inputs,
        AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hKind : ∀ inputs,
        AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        (∃ pub, inputs.request.public = .Withdrawal pub) ∧ inputs.has_fee = false)
      (hDep : dep = 0)
      (hWit : ∀ inputs pub,
        AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        inputs.request.public = .Withdrawal pub →
        wit = pub.amount.val)
      (hAfter : ∀ (inputs : AspisX2.pair_forest.TerminalInputsV1)
          (vault_account dest_account : AspisX2.solana_account_info.AccountInfo)
          (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
          (ready_marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
          (created_len : Option Usize) (runtime1 : R)
          (wplan : AspisX2.vault.NativeWithdrawalTransferPlanV1),
        AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        AspisX2.pair_forest.prepare_terminal_marker_v1 inst program_id accounts inputs rent runtime =
          .ok (.Ok (layout, ready_marker, some (.Native wplan), none, created_len), runtime1) →
        Slice.index_usize accounts layout.token_start = .ok vault_account →
        Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account →
        wplan.amount.val = wit * NATIVE_SOL_UNIT →
        vault_account.key = vaultKey ∧
        t.1.after = post vault_account dest_account wplan.amount t.1.before) :
      OracleNativeTxClass dc lc cellLamports H program_id vaultKey rentMin t dep wit c
  | nativeTransferFee
      {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
      (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
      (accounts : Slice AspisX2.solana_account_info.AccountInfo)
      (instruction_data : Slice U8) (current_slot : U64) (rent : AspisX2.solana_rent.Rent)
      (runtime runtimeOut : R) (host hostOut : Unit)
      (post : TransferLamportsPostState)
      (hCommitted : t.1.committed = true)
      (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
      (hRentEq : ∃ rU64 : U64, AspisX2.solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
      (hEntryLamports : EntryLamportsBefore cellLamports accounts t.1.before)
      (hEntry : AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
        inst (oracleTerminalHost dc lc H) program_id accounts instruction_data current_slot rent runtime host =
        .ok (.Ok (), runtimeOut, hostOut))
      (hCall : OracleTerminalVerifierCall H program_id accounts instruction_data c)
      (hNative : ∀ inputs,
        AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hKind : ∀ inputs,
        AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        (∃ pub, inputs.request.public = .PrivateTransfer pub) ∧
        inputs.withdrawal = false ∧ inputs.has_fee = true)
      (hDep : dep = 0)
      (hWit : ∀ inputs pub,
        AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        inputs.request.public = .PrivateTransfer pub →
        wit = pub.fee_amount.val)
      (hAfter : ∀ (inputs : AspisX2.pair_forest.TerminalInputsV1)
          (vault_account payout_account : AspisX2.solana_account_info.AccountInfo)
          (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
          (ready_marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
          (created_len : Option Usize) (runtime1 : R)
          (fplan : AspisX2.vault.NativeWithdrawalTransferPlanV1),
        AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        AspisX2.pair_forest.prepare_terminal_marker_v1 inst program_id accounts inputs rent runtime =
          .ok (.Ok (layout, ready_marker, none, some (.Native fplan), created_len), runtime1) →
        Slice.index_usize accounts layout.token_start = .ok vault_account →
        Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok payout_account →
        fplan.amount.val = wit * NATIVE_SOL_UNIT →
        vault_account.key = vaultKey ∧
        t.1.after = post vault_account payout_account fplan.amount t.1.before) :
      OracleNativeTxClass dc lc cellLamports H program_id vaultKey rentMin t dep wit c
  | nativeWithdrawFee
      {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
      (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
      (accounts : Slice AspisX2.solana_account_info.AccountInfo)
      (instruction_data : Slice U8) (current_slot : U64) (rent : AspisX2.solana_rent.Rent)
      (runtime runtimeOut : R) (host hostOut : Unit)
      (post : TransferLamportsPostState)
      (hCommitted : t.1.committed = true)
      (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
      (hRentEq : ∃ rU64 : U64, AspisX2.solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
      (hEntryLamports : EntryLamportsBefore cellLamports accounts t.1.before)
      (hEntry : AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
        inst (oracleTerminalHost dc lc H) program_id accounts instruction_data current_slot rent runtime host =
        .ok (.Ok (), runtimeOut, hostOut))
      (hCall : OracleTerminalVerifierCall H program_id accounts instruction_data c)
      (hNative : ∀ inputs,
        AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hKind : ∀ inputs,
        AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        (∃ pub, inputs.request.public = .Withdrawal pub) ∧
        inputs.withdrawal = true ∧ inputs.has_fee = true)
      (hDep : dep = 0)
      (hWit : ∀ inputs pub,
        AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        inputs.request.public = .Withdrawal pub →
        wit = pub.amount.val + pub.fee_amount.val)
      (hAfter : ∀ (inputs : AspisX2.pair_forest.TerminalInputsV1)
          (vault_account dest_account payout_account : AspisX2.solana_account_info.AccountInfo)
          (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
          (ready_marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
          (created_len : Option Usize) (runtime1 : R)
          (pub : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
          (wplan fplan : AspisX2.vault.NativeWithdrawalTransferPlanV1),
        AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        AspisX2.pair_forest.prepare_terminal_marker_v1 inst program_id accounts inputs rent runtime =
          .ok (.Ok (layout, ready_marker, some (.Native wplan), some (.Native fplan), created_len), runtime1) →
        Slice.index_usize accounts layout.token_start = .ok vault_account →
        Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account →
        Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 2#usize) = .ok payout_account →
        (dest_account.key = payout_account.key →
          (t.1.before payout_account.key).copied_lamports.val + wplan.amount.val + fplan.amount.val < 2 ^ 64) ∧
        vault_account.key = vaultKey ∧
        t.1.after = post vault_account payout_account fplan.amount
          (post vault_account dest_account wplan.amount t.1.before)) :
      OracleNativeTxClass dc lc cellLamports H program_id vaultKey rentMin t dep wit c
  | outsideDonation
      (hCommitted : t.1.committed = true)
      (hNoPool : txNoCallTo program_id t.1)
      (hRule : AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2
        program_id vaultKey t.1.committed (txNoCallTo program_id t.1) t.1.before t.1.after)
      (hDep : dep = 0)
      (hWit : wit = 0) :
      OracleNativeTxClass dc lc cellLamports H program_id vaultKey rentMin t dep wit c
  | nonVaultTx
      (hCommitted : t.1.committed = true)
      (hUnchanged : t.1.after vaultKey = t.1.before vaultKey)
      (hDep : dep = 0)
      (hWit : wit = 0) :
      OracleNativeTxClass dc lc cellLamports H program_id vaultKey rentMin t dep wit c
  | failedTx
      (hAborted : t.1.committed = false)
      (hRollback : t.1.rolledBack vaultKey = t.1.before vaultKey)
      (hDep : dep = 0)
      (hWit : wit = 0) :
      OracleNativeTxClass dc lc cellLamports H program_id vaultKey rentMin t dep wit c

/-- Carried-cell additive Layer-2 step over `OracleNativeTxClass`. -/
theorem oracle_native_layer2_additive_step
    {dc : DataCells} {lc : LamportCells} {cellLamports : AspisX2.PoolCellLamports}
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    {H : Bytes → State} {program_id vaultKey : solana_pubkey.Pubkey} {rentMin dep wit : Nat}
    {t : ObservedTransaction13} {c : EntryContext}
    (hRentPos : 0 < rentMin)
    (hCls : OracleNativeTxClass dc lc cellLamports H program_id vaultKey rentMin t dep wit c)
    (hShape : NativeVaultShape program_id (t.1.before vaultKey))
    (hRent : rentMin ≤ (t.1.before vaultKey).copied_lamports.val) :
    NativeVaultShape program_id (t.1.after vaultKey) ∧
    rentMin ≤ (t.1.after vaultKey).copied_lamports.val ∧
    (t.1.before vaultKey).copied_lamports.val + dep * NATIVE_SOL_UNIT ≤
      (t.1.after vaultKey).copied_lamports.val + wit * NATIVE_SOL_UNIT := by
  cases hCls with
  | nativeDeposit inst pkNe vecEmpty accounts instruction_data rent runtime runtimeOut
      _ hEntry hNative hDep hWit hPhysical =>
    obtain ⟨inputs, master, plan1, runtime1, source_after, vault_after, infos, bump, _,
      hLoad, hMaster, hAddr, _, _, _, _, hCpi, _, hVAdd, _, hSolv⟩ :=
      native_deposit_entrypoint_layer1 inst pkNe vecEmpty program_id accounts instruction_data
        rent runtime runtimeOut hEntry hNative
    obtain ⟨_, hBeforeV, hAfterV⟩ :=
      hPhysical master plan1 runtime1 source_after vault_after infos bump hMaster hAddr hCpi
    have hDepEq := hDep inputs hLoad
    have hInv0 : NativeVaultSolvency program_id rentMin 0 (t.1.before vaultKey) :=
      native_vault_init_solvent program_id rentMin (t.1.before vaultKey) hShape hRent
    have hInv1 := hSolv rentMin 0 (t.1.before vaultKey) hBeforeV hInv0
    rw [hDepEq, hWit, hAfterV]
    refine ⟨hInv1.1, by have := hInv1.2; omega, ?_⟩
    rw [hBeforeV, Nat.zero_mul, Nat.add_zero]
    omega
  | nativeWithdraw inst pkNe pkEq accounts instruction_data current_slot rent
      runtime runtimeOut host hostOut post _ hRow hRentEq hEntryLamports hEntry _ hNative hKind
      hDep hWit hAfter =>
    obtain ⟨inputs, master_account, vault_account, dest_account, layout, ready_marker, created_len,
      runtime1, pub, wplan, hLoad, hPrep, hPub, _, hVIdx, hDIdx, _, hWAmt, _, hDeb, _, hOwn, hData,
      _, hRentAfter, _⟩ :=
      native_withdraw_entrypoint_layer1_carried inst (oracleTerminalHost dc lc H) pkNe pkEq
        cellLamports hLamportsCarried program_id accounts instruction_data current_slot rent
        runtime runtimeOut host hostOut post t.1.before rentMin hRow hRentEq hEntryLamports
        hEntry hNative hKind
    have hWitEq := hWit inputs pub hLoad hPub
    have hWAmtWit : wplan.amount.val = wit * NATIVE_SOL_UNIT := by rw [hWitEq]; exact hWAmt
    obtain ⟨hVK, hAfterEq⟩ := hAfter inputs vault_account dest_account layout ready_marker
      created_len runtime1 wplan hLoad hPrep hVIdx hDIdx hWAmtWit
    rw [hDep, hWitEq, hAfterEq, ← hVK]
    rw [← hVK] at hShape
    refine ⟨⟨hOwn.trans hShape.1, by rw [hData]; exact hShape.2⟩, hRentAfter, ?_⟩
    rw [Nat.zero_mul, Nat.add_zero]
    omega
  | nativeTransferFee inst pkNe pkEq accounts instruction_data current_slot rent
      runtime runtimeOut host hostOut post _ hRow hRentEq hEntryLamports hEntry _ hNative hKind
      hDep hWit hAfter =>
    obtain ⟨inputs, master_account, vault_account, payout_account, layout, ready_marker, created_len,
      runtime1, pub, fplan, hLoad, hPrep, hPub, _, hVIdx, hPIdx, _, hFAmt, _, hDeb, _, hOwn, hData,
      hRentAfter, _⟩ :=
      native_transfer_fee_entrypoint_layer1_carried inst (oracleTerminalHost dc lc H) pkNe pkEq
        cellLamports hLamportsCarried program_id accounts instruction_data current_slot rent
        runtime runtimeOut host hostOut post t.1.before rentMin hRow hRentEq hEntryLamports
        hEntry hNative hKind
    have hWitEq := hWit inputs pub hLoad hPub
    have hFAmtWit : fplan.amount.val = wit * NATIVE_SOL_UNIT := by rw [hWitEq]; exact hFAmt
    obtain ⟨hVK, hAfterEq⟩ := hAfter inputs vault_account payout_account layout ready_marker
      created_len runtime1 fplan hLoad hPrep hVIdx hPIdx hFAmtWit
    rw [hDep, hWitEq, hAfterEq, ← hVK]
    rw [← hVK] at hShape
    refine ⟨⟨hOwn.trans hShape.1, by rw [hData]; exact hShape.2⟩, hRentAfter, ?_⟩
    rw [Nat.zero_mul, Nat.add_zero]
    omega
  | nativeWithdrawFee inst pkNe pkEq accounts instruction_data current_slot rent
      runtime runtimeOut host hostOut post _ hRow hRentEq hEntryLamports hEntry _ hNative hKind
      hDep hWit hAfter =>
    obtain ⟨inputs, master_account, vault_account, dest_account, payout_account, layout, ready_marker,
      created_len, runtime1, pub, wplan, rawFee, fplan, hLoad, hPrep, hPub, _, hVIdx, hDIdx, hPIdx,
      hBody⟩ :=
      native_withdraw_fee_entrypoint_layer1_carried inst (oracleTerminalHost dc lc H) pkNe pkEq
        cellLamports hLamportsCarried program_id accounts instruction_data current_slot rent
        runtime runtimeOut host hostOut post t.1.before rentMin hRow hRentEq hEntryLamports
        hEntry hNative hKind
    have hWitEq := hWit inputs pub hLoad hPub
    obtain ⟨hAlias, hVK, hAfterEq⟩ :=
      hAfter inputs vault_account dest_account payout_account layout ready_marker created_len runtime1
        pub wplan fplan hLoad hPrep hVIdx hDIdx hPIdx
    obtain ⟨_, _, _, _, hDeb, hOwn, hData, hRentAfter, _⟩ := hBody hAlias
    rw [hDep, hWitEq, hAfterEq, ← hVK]
    rw [← hVK] at hShape
    refine ⟨⟨hOwn.trans hShape.1, by rw [hData]; exact hShape.2⟩, hRentAfter, ?_⟩
    rw [Nat.zero_mul, Nat.add_zero]
    omega
  | outsideDonation hCommitted hNoPool hRule hDep hWit =>
    have hPos : 0 < (t.1.before vaultKey).copied_lamports.val := by omega
    obtain ⟨hOwnAfter, hDataAfter, hLamLe⟩ := hRule hCommitted hNoPool hShape.1 hShape.2 hPos
    rw [hDep, hWit, Nat.zero_mul, Nat.add_zero]
    exact ⟨⟨hOwnAfter, hDataAfter⟩, Nat.le_trans hRent hLamLe, hLamLe⟩
  | nonVaultTx _ hUnchanged hDep hWit =>
    rw [hDep, hWit, hUnchanged, Nat.zero_mul, Nat.add_zero]
    exact ⟨hShape, hRent, Nat.le_refl _⟩
  | failedTx hAborted hRollback hDep hWit =>
    have hAfterEq : t.1.after vaultKey = t.1.before vaultKey := by
      unfold AspisRefine.Payment.Transaction21.after
      rw [hAborted]
      exact hRollback
    rw [hDep, hWit, hAfterEq, Nat.zero_mul, Nat.add_zero]
    exact ⟨hShape, hRent, Nat.le_refl _⟩

/-- Concrete witness returned by the soundness extractor on a Rust-feedback campaign
submission `r` with extractor coins `coins`. -/
def extractedWitness (D : LiteralByteProtocol.Decoder) (d : Input)
    (r : Submission Bytes State EntryContext Bool)
    (coins : GSConcreteByteDecoderBank.RawCoins) : Option Wspend :=
  AspisRR.RoundKS83.extractWords (view (rustRunView d r)).2.1.1
    (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d r))) coins

private theorem not_rustFails_extracts_concrete
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (runs : List (Submission Bytes State EntryContext Bool))
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hno : ¬ AspisBlitzRustEmb.rustFails D d runs coins)
    (r : Submission Bytes State EntryContext Bool) (hr : r ∈ runs) (hacc : r.reply = true) :
    ∃ (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend),
      extractedWitness D d r coins = some w ∧
      SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes = some decoded ∧
      Rspend decoded w := by
  have hnot : ¬ AspisRR.RoundKSC2.nodeFails D (rustRunView d r) coins := fun hf =>
    hno ⟨r, hr, hf⟩
  unfold AspisRR.RoundKSC2.nodeFails at hnot
  have hview_acc : (view (rustRunView d r)).2.2 = true := hacc
  unfold extractedWitness
  cases hex : AspisRR.RoundKS83.extractWords (view (rustRunView d r)).2.1.1
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d r))) coins with
  | none => exact absurd ⟨hview_acc, hex⟩ hnot
  | some w =>
    obtain ⟨decoded, hdec, hrsp⟩ := AspisE2E.Verifier.extractWords_some_valid _ _ coins w hex
    exact ⟨decoded, w, rfl, hdec, hrsp⟩

/-- Every vault-debiting step (`wit > 0`) in a Native SOL sequence is backed by the concrete
witness `w : Wspend` output by `extractedWitness D d r coins` (`SpendRelation.Rspend decoded w`),
whose decoded amount and/or relayer fee EXACTLY equal the Pool's debited note units `wit` (so vault
lamport debit `wit * 10^6` matches `w`), with exact Poseidon2 nullifier, anchor membership, integer
conservation, and output/change commitment matches against the verifier's decoded request (and,
under `RequestCodecAgreement`, against the Pool's own `inputs.request`). -/
def NativeDebitBackedByWitness
    (D : LiteralByteProtocol.Decoder) (d : Input) (wit : Nat)
    (r : Submission Bytes State EntryContext Bool)
    (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  wit = 0 ∨
  ∃ (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend)
    (req_v : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1),
    extractedWitness D d r coins = some w ∧
    SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes = some decoded ∧
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      r.context.data = .ok (.Ok req_v) ∧
    ( (∃ p_v, req_v.public = .Withdrawal p_v ∧
        WithdrawalWitnessMatchesVerifierPublic p_v decoded w ∧
        (wit = w.outputValue.val ∨ wit = w.outputValue.val + decoded.fee_amount.val)) ∨
      (∃ p_v, req_v.public = .PrivateTransfer p_v ∧
        TransferWitnessMatchesVerifierPublic p_v decoded w ∧
        wit = decoded.fee_amount.val) )

/-- Verifier-side witness backing WITHOUT `RequestCodecAgreement`: every vault-debiting step
(`wit > 0`) extracts a valid `SpendRelation.Rspend decoded w` witness via `extractedWitness D d r coins`
matching the verifier's own decoded `req_v` on the Pool-encoded request bytes `r.context.data`. -/
def NativeDebitBackedVerifierSide
    (D : LiteralByteProtocol.Decoder) (d : Input) (wit : Nat)
    (r : Submission Bytes State EntryContext Bool)
    (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  wit = 0 ∨
  ∃ (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend)
    (req_v : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1),
    extractedWitness D d r coins = some w ∧
    SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes = some decoded ∧
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      r.context.data = .ok (.Ok req_v) ∧
    ( (∃ p_v, req_v.public = .Withdrawal p_v ∧ WithdrawalWitnessMatchesVerifierPublic p_v decoded w) ∨
      (∃ p_v, req_v.public = .PrivateTransfer p_v ∧ TransferWitnessMatchesVerifierPublic p_v decoded w) )

/-- Alignment of a physical Native SOL transaction sequence `(ts, deltas)` with the Rust-feedback
campaign run list `runs` under oracle `H`.

**Field-by-field breakdown of what `NativeCampaignAligned` assumes**:
1. **Experiment modelling choice (`ts.length = deltas.length`, `List.Forall₂` indexing, and single-oracle `H` alignment)**:
   the condition that the `i`-th vault-touching transaction's verifier call IS the adversary's `i`-th
   campaign submission `runs[i]`, evaluated under ONE shared random oracle `H` for the whole
   transaction sequence, is a **modelling choice of the experiment** (not proved by an upstream
   theorem).
2. **Class membership (`OracleNativeTxClass` at every index `i`)**: assumes every transaction in
   `ts` falls into one of the 7 analysed classes (`nativeDeposit`, `nativeWithdraw`,
   `nativeTransferFee`, `nativeWithdrawFee`, `outsideDonation`, `nonVaultTx`, `failedTx`),
   embedding into the release custody class `AspisRefine.NativeSol.NativeObservedTxClass` via
   `OracleNativeTxClass.toNativeObservedTxClass`.
   - **Exhaustiveness gap (`M-F1-9`)**: an attacker submitting a committed transaction outside these
     7 classes (or violating a constructor's premises) falsifies `NativeCampaignAligned`. No release
     theorem proves that every committed Solana transaction touching the vault lies in these classes.
3. **Runtime facts inside the class constructors**:
   - **Pool → Verifier CPI (`oracleTerminalHost dc lc H` in `hEntry` and `hCall`)**: fixing the
     terminal host to `oracleTerminalHost dc lc H` IS the cross-program-invocation (CPI) boundary
     assumption `M-F1-1` (that the Pool's `invoke` runs the deployed verifier program `AspisX1` on
     the exact Pool-encoded request bytes and snapshotted 7 accounts), not a proved fact.
     At `H_real`, `oracleVerifier_eq_stage2_owned_at_Hreal` proves equality with `AspisX1`'s
     `stage2_owned` (under `RuntimeSha256Value.digest H_real`), and `oracleTerminalHost_extracts_entry`
     derives `∃ c, OracleTerminalVerifierCall ... c` from `hEntry`; identifying that `c` with the
     adversary's `i`-th campaign submission `r.context` under the same single oracle `H` (`hCall`) is
     the experiment modelling choice in (1) above.
   - **Lamport/account boundary rows**: `AccountWriteBoundary.transferLamportsPoolFnV2` (`hRow`),
     `SolanaRuntime.nativeVaultOutsideRuleV2` (`hRule`), plus per-transaction carried-cell
     lamports binding `EntryLamportsBefore cellLamports accounts t.1.before` (paired with ONE
     global `PoolLamportsCarried cellLamports` at theorem top level — avoiding the single-snapshot
     `hBeforeSync` contradiction proved in `old_hBeforeSync_inconsistent_two_balances`), post-state
     binding (`hAfter`, `hPhysical`, `hRollback`), and rent minimum (`hRentEq`).
4. **Code & SDK premises inside the class constructors**:
   - `hEntry` (translated `AspisX2` deposit/terminal entrypoint returned `.ok (.Ok ())`), `hNative`,
     `hKind`, `hDep`, `hWit`, `hCommitted`/`hAborted`, `hNoPool`, `hUnchanged`, and SDK rows
     `PubkeyNeContract`, `PubkeyEqContract`, `VecIsEmptyContract`. Carried directly from
     `NativeObservedTxClass` (no release theorem discharges them for arbitrary adversarial txs). -/
def NativeCampaignAligned
    (dc : DataCells) (lc : LamportCells) (cellLamports : AspisX2.PoolCellLamports)
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (ts : List ObservedTransaction13) (deltas : List (Nat × Nat))
    (runs : List (Submission Bytes State EntryContext Bool)) : Prop :=
  ts.length = deltas.length ∧
  List.Forall₂ (fun td r =>
    OracleNativeTxClass dc lc cellLamports H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
    (ts.zip deltas) runs

/-- Carried-cell deterministic additive sequence solvency over `NativeCampaignAligned`
(replaces `native_physical_sequence_solvency_additive` without `NativeObservedTxClass`'s
single-snapshot `hBeforeSync`). -/
theorem oracle_native_sequence_solvency_additive
    {dc : DataCells} {lc : LamportCells} {cellLamports : AspisX2.PoolCellLamports}
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    {H : Bytes → State} {program_id vaultKey : solana_pubkey.Pubkey} {rentMin : Nat}
    {ts : List ObservedTransaction13} {deltas : List (Nat × Nat)}
    {runs : List (Submission Bytes State EntryContext Bool)}
    {before after : AspisX2.PhysicalAccountState}
    (hRentPos : 0 < rentMin)
    (hInitShape : NativeVaultShape program_id (before vaultKey))
    (hInitRent : rentMin ≤ (before vaultKey).copied_lamports.val)
    (hThread : Transactions13 ts before after)
    (hAlign : NativeCampaignAligned dc lc cellLamports H program_id vaultKey rentMin ts deltas runs) :
    NativeVaultShape program_id (after vaultKey) ∧
    rentMin ≤ (after vaultKey).copied_lamports.val ∧
    NativeAdditiveSolvencyConclusion vaultKey deltas before after := by
  obtain ⟨hlen, hall⟩ := hAlign
  induction ts generalizing deltas runs before with
  | nil =>
    cases deltas with
    | nil =>
      rcases hThread with rfl
      simp only [NativeAdditiveSolvencyConclusion, sumDeposited, sumWithdrawn, Nat.add_zero, Nat.zero_mul]
      exact ⟨hInitShape, hInitRent, Nat.le_refl _⟩
    | cons _ _ => simp at hlen
  | cons t ts ih =>
    cases deltas with
    | nil => simp at hlen
    | cons dw deltas =>
      cases runs with
      | nil => cases hall
      | cons r runs =>
        cases hall with
        | cons hHead hTail =>
          rcases dw with ⟨d, w⟩
          rcases hThread with ⟨rfl, hRestThread⟩
          obtain ⟨hMidShape, hMidRent, hStepCons⟩ :=
            oracle_native_layer2_additive_step hLamportsCarried hRentPos hHead hInitShape hInitRent
          dsimp only at hMidShape hMidRent hStepCons
          obtain ⟨hEndShape, hEndRent, hEndCons⟩ :=
            ih hMidShape hMidRent hRestThread (by simpa using hlen) hTail
          refine ⟨hEndShape, hEndRent, ?_⟩
          simp only [NativeAdditiveSolvencyConclusion, sumDeposited, sumWithdrawn, Nat.add_mul] at hEndCons ⊢
          omega

private theorem shadow_reply_eq
    (V : EntryContext → Program Bytes State Bool) (R : EntryContext → Bool)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State)
    (n : Nat) (own full : Log Bytes State) (hist : List (EntryContext × Bool))
    (r : Submission Bytes State EntryContext Bool)
    (hr : r ∈ shadow V R adv H n own full hist) :
    r.reply = R r.context := by
  induction n generalizing own full hist with
  | zero => cases hr
  | succ n ih =>
    unfold shadow at hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | htail
    · rfl
    · exact ih _ _ _ htail

/-- Per-step bridge: on any `(H, coins)` avoiding `rustFails`, EVERY step `(t, (dep, wit), r)`
of an `OracleNativeTxClass` sequence satisfies `NativeDebitBackedByWitness` (exact Pool-debit
matching via `E2ERequestCodecBridge.pool_encode_verifier_decode_eq` — ZERO `RequestCodecAgreement`,
ZERO `poolSliceArrayNe`). -/
theorem oracle_step_backed_of_not_rustFails
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (dc : DataCells) (lc : LamportCells) (cellLamports : AspisX2.PoolCellLamports)
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (dep wit : Nat)
    (runs : List (Submission Bytes State EntryContext Bool))
    (r : Submission Bytes State EntryContext Bool)
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hrMem : r ∈ runs)
    (hrRep : r.reply = rustVerdict H r.context)
    (hno : ¬ AspisBlitzRustEmb.rustFails D d runs coins)
    (hCls : OracleNativeTxClass dc lc cellLamports H program_id vaultKey rentMin t dep wit r.context) :
    NativeDebitBackedByWitness D d wit r coins := by
  cases hCls with
  | nativeDeposit _ _ _ _ _ _ _ _ _ _ _ _ hWit _ =>
    exact Or.inl hWit
  | outsideDonation _ _ _ _ hWit =>
    exact Or.inl hWit
  | nonVaultTx _ _ _ hWit =>
    exact Or.inl hWit
  | failedTx _ _ _ hWit =>
    exact Or.inl hWit
  | nativeWithdraw inst pkNe pkEq accounts instruction_data current_slot rent runtime runtimeOut
      host hostOut post _ _ _ _ _ hCall _ hKind _ hWit _ =>
    obtain ⟨inputs, requestBytes, bytes, hLoad, hEnc, hDataVal, hStage⟩ := hCall
    obtain ⟨hVerdict, _, hImg⟩ :=
      stage2_entry_ok_rustVerdict_true D d ContractAny H r.context bytes hStage
    have hAcc : r.reply = true := hrRep.trans hVerdict
    obtain ⟨decoded, w, hExt, hParse, hRspend⟩ := not_rustFails_extracts_concrete D d runs coins hno r hrMem hAcc
    obtain ⟨req_v, hDecV, hWithMatch, _⟩ :=
      stage2_entry_verifier_witness H r.context (callerImage d r.context) bytes decoded w
        hStage hImg hParse hRspend
    have hReqMap := oracle_call_request_matches_pool inputs requestBytes r.context req_v
      hEnc hDataVal hDecV
    obtain ⟨⟨pub_pool, hPubPool⟩, _⟩ := hKind inputs hLoad
    have hWitEq := hWit inputs pub_pool hLoad hPubPool
    have hPubMap :
        AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1 req_v.public =
          .Withdrawal pub_pool := by
      have := congrArg AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1.public hReqMap
      simpa [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1, hPubPool] using this
    cases hrv : req_v.public with
    | PrivateTransfer _ =>
      rw [hrv] at hPubMap
      simp [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hPubMap
    | Withdrawal p_v =>
      rw [hrv] at hPubMap
      simp only [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hPubMap
      have hp_eq : AspisRefine.Payment.Codecs.poolPoolV1WithdrawalPublicV1 p_v = pub_pool := by
        cases hPubMap; rfl
      have hm := hWithMatch p_v hrv
      have hamt : p_v.amount = pub_pool.amount := by rw [← hp_eq]; rfl
      refine Or.inr ⟨decoded, w, req_v, hExt, hParse, hDecV, Or.inl ⟨p_v, hrv, hm, Or.inl ?_⟩⟩
      rw [hWitEq, ← hamt]
      exact hm.2.1.symm
  | nativeTransferFee inst pkNe pkEq accounts instruction_data current_slot rent runtime runtimeOut
      host hostOut post _ _ _ _ _ hCall _ hKind _ hWit _ =>
    obtain ⟨inputs, requestBytes, bytes, hLoad, hEnc, hDataVal, hStage⟩ := hCall
    obtain ⟨hVerdict, _, hImg⟩ :=
      stage2_entry_ok_rustVerdict_true D d ContractAny H r.context bytes hStage
    have hAcc : r.reply = true := hrRep.trans hVerdict
    obtain ⟨decoded, w, hExt, hParse, hRspend⟩ := not_rustFails_extracts_concrete D d runs coins hno r hrMem hAcc
    obtain ⟨req_v, hDecV, _, hTrMatch⟩ :=
      stage2_entry_verifier_witness H r.context (callerImage d r.context) bytes decoded w
        hStage hImg hParse hRspend
    have hReqMap := oracle_call_request_matches_pool inputs requestBytes r.context req_v
      hEnc hDataVal hDecV
    obtain ⟨⟨pub_pool, hPubPool⟩, _, _⟩ := hKind inputs hLoad
    have hWitEq := hWit inputs pub_pool hLoad hPubPool
    have hPubMap :
        AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1 req_v.public =
          .PrivateTransfer pub_pool := by
      have := congrArg AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1.public hReqMap
      simpa [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1, hPubPool] using this
    cases hrv : req_v.public with
    | Withdrawal _ =>
      rw [hrv] at hPubMap
      simp [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hPubMap
    | PrivateTransfer p_v =>
      rw [hrv] at hPubMap
      simp only [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hPubMap
      have hp_eq : AspisRefine.Payment.Codecs.poolPoolV1PrivateTransferPublicV1 p_v = pub_pool := by
        cases hPubMap; rfl
      have hm := hTrMatch p_v hrv
      have hfee : p_v.fee_amount = pub_pool.fee_amount := by rw [← hp_eq]; rfl
      refine Or.inr ⟨decoded, w, req_v, hExt, hParse, hDecV, Or.inr ⟨p_v, hrv, hm, ?_⟩⟩
      rw [hWitEq, ← hfee]
      exact hm.2.1.symm
  | nativeWithdrawFee inst pkNe pkEq accounts instruction_data current_slot rent runtime runtimeOut
      host hostOut post _ _ _ _ _ hCall _ hKind _ hWit _ =>
    obtain ⟨inputs, requestBytes, bytes, hLoad, hEnc, hDataVal, hStage⟩ := hCall
    obtain ⟨hVerdict, _, hImg⟩ :=
      stage2_entry_ok_rustVerdict_true D d ContractAny H r.context bytes hStage
    have hAcc : r.reply = true := hrRep.trans hVerdict
    obtain ⟨decoded, w, hExt, hParse, hRspend⟩ := not_rustFails_extracts_concrete D d runs coins hno r hrMem hAcc
    obtain ⟨req_v, hDecV, hWithMatch, _⟩ :=
      stage2_entry_verifier_witness H r.context (callerImage d r.context) bytes decoded w
        hStage hImg hParse hRspend
    have hReqMap := oracle_call_request_matches_pool inputs requestBytes r.context req_v
      hEnc hDataVal hDecV
    obtain ⟨⟨pub_pool, hPubPool⟩, _, _⟩ := hKind inputs hLoad
    have hWitEq := hWit inputs pub_pool hLoad hPubPool
    have hPubMap :
        AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1 req_v.public =
          .Withdrawal pub_pool := by
      have := congrArg AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1.public hReqMap
      simpa [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1, hPubPool] using this
    cases hrv : req_v.public with
    | PrivateTransfer _ =>
      rw [hrv] at hPubMap
      simp [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hPubMap
    | Withdrawal p_v =>
      rw [hrv] at hPubMap
      simp only [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hPubMap
      have hp_eq : AspisRefine.Payment.Codecs.poolPoolV1WithdrawalPublicV1 p_v = pub_pool := by
        cases hPubMap; rfl
      have hm := hWithMatch p_v hrv
      have hamt : p_v.amount = pub_pool.amount := by rw [← hp_eq]; rfl
      have hfee : p_v.fee_amount = pub_pool.fee_amount := by rw [← hp_eq]; rfl
      refine Or.inr ⟨decoded, w, req_v, hExt, hParse, hDecV, Or.inl ⟨p_v, hrv, hm, Or.inr ?_⟩⟩
      rw [hWitEq, ← hamt, ← hfee, hm.2.1, hm.2.2.1]

/-- Verifier-side per-step bridge WITHOUT `RequestCodecAgreement` and WITHOUT `poolSliceArrayNe`. -/
theorem oracle_step_backed_verifier_side
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (dc : DataCells) (lc : LamportCells) (cellLamports : AspisX2.PoolCellLamports)
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (dep wit : Nat)
    (runs : List (Submission Bytes State EntryContext Bool))
    (r : Submission Bytes State EntryContext Bool)
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hrMem : r ∈ runs)
    (hrRep : r.reply = rustVerdict H r.context)
    (hno : ¬ AspisBlitzRustEmb.rustFails D d runs coins)
    (hCls : OracleNativeTxClass dc lc cellLamports H program_id vaultKey rentMin t dep wit r.context) :
    NativeDebitBackedVerifierSide D d wit r coins := by
  cases hCls with
  | nativeDeposit _ _ _ _ _ _ _ _ _ _ _ _ hWit _ => exact Or.inl hWit
  | outsideDonation _ _ _ _ hWit => exact Or.inl hWit
  | nonVaultTx _ _ _ hWit => exact Or.inl hWit
  | failedTx _ _ _ hWit => exact Or.inl hWit
  | nativeWithdraw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCall _ _ _ _ _ =>
    obtain ⟨_, _, bytes, _, _, _, hStage⟩ := hCall
    obtain ⟨hVerdict, _, hImg⟩ :=
      stage2_entry_ok_rustVerdict_true D d ContractAny H r.context bytes hStage
    obtain ⟨decoded, w, hExt, hParse, hRspend⟩ :=
      not_rustFails_extracts_concrete D d runs coins hno r hrMem (hrRep.trans hVerdict)
    obtain ⟨req_v, hDecV, hW, hT⟩ :=
      stage2_entry_verifier_witness H r.context (callerImage d r.context) bytes decoded w
        hStage hImg hParse hRspend
    cases hrv : req_v.public with
    | Withdrawal p_v => exact Or.inr ⟨decoded, w, req_v, hExt, hParse, hDecV, Or.inl ⟨p_v, hrv, hW p_v hrv⟩⟩
    | PrivateTransfer p_v => exact Or.inr ⟨decoded, w, req_v, hExt, hParse, hDecV, Or.inr ⟨p_v, hrv, hT p_v hrv⟩⟩
  | nativeTransferFee _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCall _ _ _ _ _ =>
    obtain ⟨_, _, bytes, _, _, _, hStage⟩ := hCall
    obtain ⟨hVerdict, _, hImg⟩ :=
      stage2_entry_ok_rustVerdict_true D d ContractAny H r.context bytes hStage
    obtain ⟨decoded, w, hExt, hParse, hRspend⟩ :=
      not_rustFails_extracts_concrete D d runs coins hno r hrMem (hrRep.trans hVerdict)
    obtain ⟨req_v, hDecV, hW, hT⟩ :=
      stage2_entry_verifier_witness H r.context (callerImage d r.context) bytes decoded w
        hStage hImg hParse hRspend
    cases hrv : req_v.public with
    | Withdrawal p_v => exact Or.inr ⟨decoded, w, req_v, hExt, hParse, hDecV, Or.inl ⟨p_v, hrv, hW p_v hrv⟩⟩
    | PrivateTransfer p_v => exact Or.inr ⟨decoded, w, req_v, hExt, hParse, hDecV, Or.inr ⟨p_v, hrv, hT p_v hrv⟩⟩
  | nativeWithdrawFee _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCall _ _ _ _ _ =>
    obtain ⟨_, _, bytes, _, _, _, hStage⟩ := hCall
    obtain ⟨hVerdict, _, hImg⟩ :=
      stage2_entry_ok_rustVerdict_true D d ContractAny H r.context bytes hStage
    obtain ⟨decoded, w, hExt, hParse, hRspend⟩ :=
      not_rustFails_extracts_concrete D d runs coins hno r hrMem (hrRep.trans hVerdict)
    obtain ⟨req_v, hDecV, hW, hT⟩ :=
      stage2_entry_verifier_witness H r.context (callerImage d r.context) bytes decoded w
        hStage hImg hParse hRspend
    cases hrv : req_v.public with
    | Withdrawal p_v => exact Or.inr ⟨decoded, w, req_v, hExt, hParse, hDecV, Or.inl ⟨p_v, hrv, hW p_v hrv⟩⟩
    | PrivateTransfer p_v => exact Or.inr ⟨decoded, w, req_v, hExt, hParse, hDecV, Or.inr ⟨p_v, hrv, hT p_v hrv⟩⟩

/-! ## 5. Combined Failure Event & Unaided Native-SOL Debits-Backed Theorems -/

/-- The Rust-feedback campaign run list at oracle `H` (identical to `AspisBlitzRustFinal.rustCampaignMass`). -/
def campaignRuns (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (H : Bytes → State) :
    List (Submission Bytes State EntryContext Bool) :=
  shadow (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) (rustVerdict H) adv H k [] [] []

/-- Failure event at `(H, coins)` for an unaided Native SOL campaign under `NativeCampaignAligned`:
EITHER physical Native SOL lamport conservation fails (`NativeVaultShape`, rent floor `rentMin`, or
additive lamport conservation `before + deposits * 10^6 ≤ after + debits * 10^6`),
OR SOME transaction in the `k`-transaction campaign debits vault lamports without an accepted proof
whose public statement names that payout and a matching extracted valid spend witness `w : Wspend`
(`NativeDebitBackedByWitness`). -/
def e2eNativeDebitsBad
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (deltas : (Bytes → State) → List (Nat × Nat))
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ¬ ( NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H) ∧
      List.Forall₂ (fun dw r => NativeDebitBackedByWitness D d dw.2 r coins)
        (deltas H) (campaignRuns D d adv k H) )

/-- Exact failure probability mass over the uniform SHA-256 random oracle on `embDomainF`
(extended by `g`) and the extractor coins `RawCoins`. -/
def e2eNativeDebitsFailureMass
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (deltas : (Bytes → State) → List (Nat × Nat))
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (g : Bytes → State) : ℚ :=
  mean (fun h : {q // q ∈ embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k} → State =>
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      indicator (e2eNativeDebitsBad D d program_id vaultKey rentMin adv k deltas before after
        (extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g) coins)))

theorem forall₂_backed_of_aligned
    {P : Nat → Submission Bytes State EntryContext Bool → Prop}
    {dc : DataCells} {lc : LamportCells} {cellLamports : AspisX2.PoolCellLamports}
    {H : Bytes → State}
    {program_id vaultKey : solana_pubkey.Pubkey} {rentMin : Nat}
    {ts : List ObservedTransaction13} {deltas : List (Nat × Nat)}
    {runs : List (Submission Bytes State EntryContext Bool)}
    (hAlign : NativeCampaignAligned dc lc cellLamports H program_id vaultKey rentMin ts deltas runs)
    (hStep : ∀ t dep wit r, r ∈ runs →
      OracleNativeTxClass dc lc cellLamports H program_id vaultKey rentMin t dep wit r.context → P wit r) :
    List.Forall₂ (fun dw r => P dw.2 r) deltas runs := by
  obtain ⟨hlen, hall⟩ := hAlign
  have hgo : ∀ (ts' : List ObservedTransaction13) (deltas' : List (Nat × Nat))
      (runs' : List (Submission Bytes State EntryContext Bool)),
      ts'.length = deltas'.length →
      (∀ r ∈ runs', r ∈ runs) →
      List.Forall₂ (fun td r =>
        OracleNativeTxClass dc lc cellLamports H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
        (ts'.zip deltas') runs' →
      List.Forall₂ (fun dw r => P dw.2 r) deltas' runs' := by
    intro ts'
    induction ts' with
    | nil =>
      intro deltas' runs' hlen' _ hall'
      cases deltas' with
      | nil =>
        cases hall'
        exact .nil
      | cons _ _ => simp at hlen'
    | cons t ts' ih =>
      intro deltas' runs' hlen' hsub hall'
      cases deltas' with
      | nil => simp at hlen'
      | cons dw deltas' =>
        cases runs' with
        | nil => cases hall'
        | cons r runs' =>
          cases hall' with
          | cons hhead htail =>
            exact .cons
              (hStep t dw.1 dw.2 r (hsub r (List.mem_cons_self ..)) hhead)
              (ih deltas' runs' (by simpa using hlen')
                (fun r' hr' => hsub r' (List.mem_cons_of_mem _ hr')) htail)
  exact hgo ts deltas runs hlen (fun _ hr => hr) hall

theorem native_debits_failure_le_rustCampaignMass
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (dc : DataCells) (lc : LamportCells) (cellLamports : AspisX2.PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (deltas : (Bytes → State) → List (Nat × Nat))
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, NativeCampaignAligned dc lc cellLamports H program_id vaultKey rentMin
      (ts H) (deltas H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    (∀ H,
      NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
    e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
      AspisBlitzRustFinal.rustCampaignMass D d adv k g := by
  have hDet : ∀ H,
      NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H) := fun H =>
    oracle_native_sequence_solvency_additive hLamportsCarried hRentPos
      (hInitShape H) (hInitRent H) (hThread H) (hAligned H)
  refine ⟨hDet, ?_⟩
  unfold e2eNativeDebitsFailureMass AspisBlitzRustFinal.rustCampaignMass rustCampaignMassF
  refine mean_mono fun h => mean_mono fun coins => ?_
  set H := extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g
  have hImp : e2eNativeDebitsBad D d program_id vaultKey rentMin adv k deltas before after H coins →
      AspisBlitzRustEmb.rustFails D d (campaignRuns D d adv k H) coins := by
    intro hBad
    by_contra hNo
    apply hBad
    obtain ⟨hShape, hRent, hAdd⟩ := hDet H
    refine ⟨hShape, hRent, hAdd, ?_⟩
    exact forall₂_backed_of_aligned (hAligned H) fun t dep wit r hrMem hCls =>
      oracle_step_backed_of_not_rustFails D d ContractAny dc lc cellLamports H
        program_id vaultKey rentMin t dep wit
        (campaignRuns D d adv k H) r coins hrMem
        (shadow_reply_eq _ _ adv H k [] [] [] r hrMem) hNo hCls
  unfold indicator
  split_ifs with h1 h2
  · exact le_refl 1
  · exact absurd (hImp h1) h2
  · exact zero_le_one
  · exact le_refl 0

/-- For a campaign of `k` transactions by an adversary that sees no honest proofs, in which every
transaction that touches the vault is in one of the analysed classes and is aligned with the
verifier campaign as `NativeCampaignAligned` states: the vault's lamports are conserved against
the recorded deposits and debits, and except with probability at most
`((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100` (for every `Q : ℕ` with `ownReads ≤ Q`, excluding verifier
reads, and every `1 ≤ k`, absorbing `kappa (Q + 1111 * k)` via `rust_campaign_soundness_strict_d4`),
every debit is backed by an accepted proof whose public statement names that payout and by a valid
spend witness extracted for that statement.

**Explicit scope limits (what this theorem does NOT prove)**:
- **Unaided adversary only**: `adv : Adversary Bytes State EntryContext` has no honest-prover
  oracle and sees no honest users' proofs (redirect of honest proofs is F2, not unaided soundness).
- **Class hypothesis explicit**: assumes `∀ H, NativeCampaignAligned ...` (including that every
  transaction falls in one of the 7 `OracleNativeTxClass` classes; exhaustiveness `M-F1-9` is open).
- **NOT "funds are safe", "no theft", or "no double spend"**: without M-F1-5 (nullifier uniqueness
  across transactions) and M-F1-6 (anchor root membership in the Pool's own trees), the same note
  can back two debits, and a debit can be proved against a root that was never the Pool's.

Explicit hypotheses:
- The two remaining verifier contract hypotheses (`ContractAny`, `ContractReserve`) on `main` (`f8885630f3c`);
- ONE global carried-cell lamports contract `PoolLamportsCarried cellLamports` (paired with per-tx
  `EntryLamportsBefore` inside `OracleNativeTxClass`; NO single-snapshot quantifier over all states/accounts);
- Adversary budget `(Q, k)` (`1 ≤ k`, `ownReads ≤ Q` excluding verifier reads);
- Initialized Native SOL vault (`0 < rentMin`, `NativeVaultShape`, `rentMin ≤ lamports`),
  `Transactions13`, and `NativeCampaignAligned`.
(Cross-program Pool-encoder to Verifier-decoder request agreement is discharged internally via
`E2ERequestCodecBridge.pool_encode_verifier_decode_eq` with ZERO contract hypotheses.) -/
theorem native_debits_backed_unaided
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells) (cellLamports : AspisX2.PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (deltas : (Bytes → State) → List (Nat × Nat))
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, NativeCampaignAligned dc lc cellLamports H program_id vaultKey rentMin
      (ts H) (deltas H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    (∀ H,
      NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
    e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
  obtain ⟨hDet, hLe⟩ := native_debits_failure_le_rustCampaignMass D d ContractAny
    dc lc cellLamports hLamportsCarried program_id vaultKey rentMin hRentPos adv k
    ts deltas before after hInitShape hInitRent hThread hAligned g
  exact ⟨hDet, le_trans hLe
    (rust_campaign_soundness_strict_d4 D d ContractAny ContractReserve adv k Q hk budget g)⟩

/-- Unabsorbed-bound form of `native_debits_backed_unaided`: identical hypotheses and event,
quoting the bound directly from `AspisBlitzRustClean.rust_campaign_soundness_final` WITH the
explicit collision term `BinCombinedMerkleCollision.kappa (Q + k * 1111)`. -/
theorem native_debits_backed_unaided_with_kappa
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells) (cellLamports : AspisX2.PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (deltas : (Bytes → State) → List (Nat × Nat))
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, NativeCampaignAligned dc lc cellLamports H program_id vaultKey rentMin
      (ts H) (deltas H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    (∀ H,
      NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
    e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
  obtain ⟨hDet, hLe⟩ := native_debits_failure_le_rustCampaignMass D d ContractAny
    dc lc cellLamports hLamportsCarried program_id vaultKey rentMin hRentPos adv k
    ts deltas before after hInitShape hInitRent hThread hAligned g
  exact ⟨hDet, le_trans hLe
    (AspisBlitzRustClean.rust_campaign_soundness_final D d ContractAny ContractReserve adv k Q hk budget g)⟩

/-! ## 6. Explicit Statement of the Missing SPL Multi-Oracle Refactoring Lemma -/

/-- **EXPLICIT MISSING LEMMA (`SplHostParametricity`)**:
In the pin of 9 December 2026 (`f8885630f3c`), SPL token custody (`WithdrawAntecedent18`,
`FeeAntecedent19`, `TxClassFee58`, `sequence_solvency_fee58`) hardcodes
`pair_forest.process_pair_forest_terminal_v1` (which fixes `SolanaPairForestTerminalHostV1` → single
non-`H`-indexed opaque constant `invoke_for_return_data_v1`), whereas Native SOL custody already uses
the parametric `pair_forest.process_pair_forest_terminal_with_host_v1`.

Consequently, SPL custody is bridged per-transaction AND sequence-wide in a fixed world `H_real`
(`spl_sequence_debits_backed_single_world` in `E2ESplCustodyBridge.lean`), while lifting SPL into
the multi-`H` random-oracle campaign without an unsatisfiable `∀ H, RuntimeSha256Value.digest H`
assumption requires refactoring `WithdrawAntecedent18` / `FeeAntecedent19` / `TxClassFee58` to take
a parametric `hostInst : pair_forest.PairForestTerminalHostV1 HHost` (instantiated at
`oracleTerminalHost dc lc H`), preserving `Layer1Conclusion25` / `FeeLayer1Conclusion30` /
`SolvencyConclusion4`. We state this exact missing refactoring property here rather than faking it
with a vacuous hypothesis. -/
def SplHostParametricity : Prop :=
  ∀ (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → AspisX2.solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : AspisX2.processor.SolanaPoolCpiRuntimeV1),
    AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
      AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      (oracleTerminalHost dc lc H) pool (AspisRefine.BorrowFix18.Entry18 a) data slot rent runtime () =
      .ok (.Ok (), runtimeOut, ()) →
    ∃ c : EntryContext,
      OracleTerminalVerifierCall H pool (AspisRefine.BorrowFix18.Entry18 a) data c

/-- Notice that the verifier-call half of `SplHostParametricity` ALREADY HOLDS unconditionally
(proved in 1 line from `oracleTerminalHost_extracts_entry`!); what remains is only generalizing
`WithdrawAntecedent18`/`FeeAntecedent19`/`TxClassFee58` in `AspisWithdrawLayer1Statement18.lean`
and `AspisFeeSeq58.lean` from `process_pair_forest_terminal_v1` to `process_pair_forest_terminal_with_host_v1`. -/
theorem spl_host_parametricity_verifier_half : SplHostParametricity := by
  intro dc lc H pool a data slot rent runtime runtimeOut hEntry
  exact oracleTerminalHost_extracts_entry
    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    dc lc H pool (AspisRefine.BorrowFix18.Entry18 a) data slot rent runtime runtimeOut () () hEntry

#check @oracleVerifier_eq_stage2_owned_at_Hreal
#check @oracleTerminalHost_extracts_entry
#check @stage2_entry_ok_rustVerdict_true
#check @transfer_witness_matches_emitted
#check @native_debits_backed_unaided
#check @native_debits_backed_unaided_with_kappa
#check @spl_host_parametricity_verifier_half

end AspisE2E.NativeJoin
end
