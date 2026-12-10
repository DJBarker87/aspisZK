import AspisFeeSeq58
import AspisWithdrawLayer1Statement25
import AspisFeeL1Statement30
import AspisFeeL1Admission30
import AspisWithdrawAdmission24
import AspisWithdrawReturn24
import AspisWithdrawSource24
import AspisFeeL1Source30
import AspisWithdrawLayer2Plug18
import AspisKeepTree47

/-!
# E2ESplHostParametric — Pool-Side (`AspisX2`-Only) Host-Parametric SPL Terminal Chain

Refactors the SPL withdrawal (18-account `WithdrawAntecedent18wH`) and SPL fee-withdrawal
(19-account `FeeAntecedent19wH`) chains, together with the full SPL transaction class
`TxClassFeeWithHost58`, from the hardcoded production host `SolanaPairForestTerminalHostV1`
(`process_pair_forest_terminal_v1`) to an arbitrary verifier runtime
`vRt : AspisX2.pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit` via
`hostOfVerifierRuntime vRt : AspisX2.pair_forest.PairForestTerminalHostV1 Unit` and
`process_pair_forest_terminal_with_host_v1`.

**HVZK-pin compatibility (Pool-side isolation)**:
- Imports **ZERO `AspisX1` modules** (100% `AspisX2` / Pool-side only). Since `AspisX2` is
  byte-identical on the HVZK pin (`codex/hvzk-pin-20261209`), every definition and theorem in
  this file is invariant under the HVZK verifier change.
- At `vRt := oracleVerifierRuntime dc lc H`, `hostOfVerifierRuntime vRt` is **definitionally
  equal (`rfl`)** to `AspisE2E.NativeJoin.oracleTerminalHost dc lc H`.

**Quantifier audit**:
- `SourceSites18H` / `SourceSites19H` pin every forward-run record (`inputs`, `header`, `marker`,
  `plan`, [`fplan`,] `verified`, `dispatch`, `append`) by deterministic function equalities
  (uniqueness formally proved in `source_sites_unique_with_host18` and
  `source_sites_unique_with_host19`).
- `AtSuccessfulSites18H` / `AtSuccessfulSites19H` guard every quantifier by `SourceSites18H` /
  `SourceSites19H`, and every runtime row (`WriteAt10`, `readonlyAccountsAt18`,
  `unpassedAccountsAt18`, `copyTwoDataAt`, `amountEffectAt`, `domainKeptAt30`, `EntryData`,
  `EntryLamports`, `EntryOwner`, `PoolBorrowCarried`, `ReadMetadata10`) is occurrence-indexed
  or carried-cell — ZERO unconstrained `∀` over layouts, accounts, amounts, or snapshots.

Main theorems proved (zero `sorry`, zero `native_decide`, zero new axioms):
1. `verifier_return_with_runtime`: parametric `dispatch.selected_verifier = (a 9).key` and
   verifier return-data extraction for ANY `vRt : PairForestVerifierRuntimeV1 Unit`.
2. `withdraw_layer1_with_host25`, `withdraw_layer2_with_host18`, `withdraw_step_with_host58`:
   full parametric Layer-1, Layer-2, and sequence-step proofs for 18-account SPL withdrawals.
3. `withdraw_fee_layer1_with_host30`, `withdraw_fee_layer2_with_host30`, `fee_step_with_host58`:
   full parametric Layer-1, Layer-2, and sequence-step proofs for 19-account SPL fee withdrawals.
4. `sequence_solvency_with_host58`: deterministic SPL physical vault conservation
   (`SolvencyConclusion4`) for any sequence in `TxClassFeeWithHost58 vRt`.
5. `txClass_with_host_debit_or_terminal`: every transaction in `TxClassFeeWithHost58 vRt`
   either has zero SPL vault debits (`debits16 = 0`) OR is a successful
   `process_pair_forest_terminal_with_host_v1 solana (hostOfVerifierRuntime vRt)` call whose
   exact debit equals `pub_pool.amount * unit` (or `pub_pool.amount * unit + pub_pool.fee_amount * funit`)
   and is strictly positive.
6. `spl_host_parametricity_pool_half`: closes the Pool-side half of `SplHostParametricity`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.SplHost

open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.BorrowFix25
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
open AspisRefine.BorrowFix47 AspisRefine.BorrowFix48 AspisRefine.BorrowFix49
open AspisRefine.BorrowFix50 AspisRefine.BorrowFix51 AspisRefine.BorrowFix58
open AspisRefine.Fee27 AspisRefine.Fee28 AspisRefine.FeeL1
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16 AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Sequence13

attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Parametric Terminal Host Built from Any `PairForestVerifierRuntimeV1 Unit` -/

/-- Builds a `PairForestTerminalHostV1 Unit` from any `vRt : PairForestVerifierRuntimeV1 Unit`
by running the literal translated Pool dispatch (`plan_pair_forest_terminal_dispatch_v1` +
`invoke_pair_forest_terminal_with_runtime_v1 vRt`).

At `vRt := oracleVerifierRuntime dc lc H`, this is **definitionally equal (`rfl`)** to
`AspisE2E.NativeJoin.oracleTerminalHost dc lc H`. -/
def hostOfVerifierRuntime
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit) :
    pair_forest.PairForestTerminalHostV1 Unit where
  verify := fun self pool_program master checkpoint lane policy registry_accounts
      verifier_program proof verifier_checkpoint request current_slot => do
    let r ← pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program
      proof verifier_checkpoint request current_slot
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue plan =>
      let (r1, _) ← pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
        vRt plan proof master checkpoint lane registry_accounts verifier_program
        verifier_checkpoint ()
      .ok (r1, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        pair_forest_dispatch.AuthenticatedPairForestResultV1
        (core.convert.FromSame solana_program_error.ProgramError) residual
      .ok (e, self)
  set_return_data := fun self _ => .ok self

/-- Parametric host dispatch inversion: any successful `hostOfVerifierRuntime vRt |>.verify`
extracts `dispatch` (`plan_pair_forest_terminal_dispatch_v1`) and
`invoke_pair_forest_terminal_with_runtime_v1 vRt dispatch ... = .ok (.Ok auth, ())`. -/
theorem host_dispatch_with_runtime
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (slot : U64) (auth : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (success : (hostOfVerifierRuntime vRt).verify
      () pool (a 0) (a 1) (a 2) inputs.master.verifier_policy (Registry18 a) (a 9) (a 10)
      (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok auth, ())) :
    ∃ dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1,
      pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
        inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a)
        inputs.request slot = .ok (.Ok dispatch) ∧
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 vRt dispatch
        (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
        .ok (.Ok auth, ()) := by
  dsimp only [hostOfVerifierRuntime] at success
  obtain ⟨rPlan, hPlan, success⟩ := bind_ok_inv _ _ _ success
  cases rPlan with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at success
  | Ok dispatch =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at success
    obtain ⟨⟨r1, u⟩, hInv, hDone⟩ := bind_ok_inv _ _ _ success
    cases u
    have hr1 : r1 = .Ok auth := congrArg Prod.fst (Result.ok_injective hDone)
    rw [hr1] at hInv
    exact ⟨dispatch, hPlan, hInv⟩

/-- Parametric verifier return-data inversion for ANY `vRt : PairForestVerifierRuntimeV1 Unit`:
proves `dispatch.selected_verifier = (a 9).key`, `reported = dispatch.selected_verifier`,
`vRt.invoke_for_return_data_v1 () (VerifierInstruction18 a dispatch) (VerifierInfos18 a) = .ok (.Ok (some (reported, returnedBytes)), ())`,
and exact boxed-slice / result decoding. -/
theorem verifier_return_with_runtime
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (a : Fin 18 → solana_account_info.AccountInfo)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (auth : pair_forest_dispatch.AuthenticatedPairForestResultV1) (fixed : Fixed10)
    (clones : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (success : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 vRt dispatch
      (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () = .ok (.Ok auth, ())) :
    ∃ reported returnedBytes,
      dispatch.selected_verifier = (a 9).key ∧ reported = dispatch.selected_verifier ∧
      vRt.invoke_for_return_data_v1 () (VerifierInstruction18 a dispatch) (VerifierInfos18 a) =
        .ok (.Ok (some (reported, returnedBytes)), ()) ∧
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global returnedBytes = .ok auth.exact_bytes ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
        returnedBytes.deref = .ok (.Ok auth.value) := by
  have registryLength : Slice.len (Registry18 a) = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [Registry18, Slice.len_val]
  have registry0 : Slice.index_usize (Registry18 a) 0#usize = .ok (a 7) := by simp [Registry18, Slice.index_usize]
  have registry1 : Slice.index_usize (Registry18 a) 1#usize = .ok (a 8) := by simp [Registry18, Slice.index_usize]
  have checkpoint0 : Slice.index_usize (VerifierCheckpoint18 a) 0#usize = .ok (a 16) := by
    simp [VerifierCheckpoint18, Slice.index_usize]
  have metaRow := fixed.2.2.1
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metaRow
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 at success
  simp only [registryLength, registry0, registry1, checkpoint0, Slice.from_val,
    show (2#usize != 2#usize) = false from rfl, Bool.false_eq_true, ite_false,
    metaRow.2, lift, bind_ok, Array.to_slice, Array.make_val] at success
  accepted_steps24 success
  all_goals
    source_clones24 clones
    accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    rw [← same]
    refine ⟨_, _, selected_program24 (a 9) _ fixed.1 (by assumption),
      ne_false16 fixed.1 (by first | assumption | exact ne_ok_false24 _ _ _ (by assumption) (by assumption)),
      ?_, by assumption, ?_⟩
    · simpa only [VerifierInstruction18, VerifierInfos18, alloc.slice.Slice.into_vec,
        Array.to_slice, Array.make_val, Subsingleton.elim (α := Unit) _ ()] using (by assumption)
    · eapply mapped_source_ok10 <;> assumption

/-! ## 2. Parametric 18-Account SPL Withdrawal Chain (`WithdrawAntecedent18H`, `WithdrawAntecedent18wH`) -/

/-- Host-parametric `SourceSites18`: replaces `SolanaPairForestTerminalHostV1` with
`hostOfVerifierRuntime vRt`. Every record is uniquely pinned by deterministic forward-run equalities. -/
def SourceSites18H
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1) : Prop :=
  pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs) ∧
  pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
    .ok (.Ok (Layout18 header, marker, some (.Spl plan), none, none), runtime) ∧
  marker.preparation = .PopulateProgramOwnedZeroed ∧
  pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
    inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a)
    inputs.request slot = .ok (.Ok dispatch) ∧
  pair_forest.verify_terminal_v1 (hostOfVerifierRuntime vRt)
    pool (Entry18 a) inputs (Layout18 header) slot () = .ok (.Ok verified, ()) ∧
  pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize (some (.Spl plan)) =
    .ok (.Ok (), runtimeOut) ∧
  history.root_page_append_one_v1 header verified.authenticated.value.verified_afterstate.next_root = .ok append

/-- Quantifier audit certificate: every record in `SourceSites18H` is uniquely determined by
the deterministic forward run on `(vRt, pool, a, data, slot, rent, runtime, runtimeOut)`. -/
theorem source_sites_unique_with_host18
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    {inputs1 inputs2 : pair_forest.TerminalInputsV1}
    {header1 header2 : history.RootPageHeaderV1}
    {marker1 marker2 : nullifier.PlannedPairForestNullifierMarkerV1}
    {plan1 plan2 : vault.LegacyWithdrawalTransferPlanV1}
    {verified1 verified2 : pair_forest.TerminalVerifiedV1}
    {dispatch1 dispatch2 : pair_forest_dispatch.PlannedPairForestDispatchV1}
    {append1 append2 : history.RootPageAppendOneV1}
    (h1 : SourceSites18H vRt pool a data slot rent runtime runtimeOut
      inputs1 header1 marker1 plan1 verified1 dispatch1 append1)
    (h2 : SourceSites18H vRt pool a data slot rent runtime runtimeOut
      inputs2 header2 marker2 plan2 verified2 dispatch2 append2) :
    inputs1 = inputs2 ∧ header1 = header2 ∧ marker1 = marker2 ∧ plan1 = plan2 ∧
    verified1 = verified2 ∧ dispatch1 = dispatch2 ∧ append1 = append2 := by
  have hi : inputs1 = inputs2 := core.result.Result.Ok.inj (Result.ok_injective (h1.1.symm.trans h2.1))
  subst hi
  have hp := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (h1.2.1.symm.trans h2.2.1)))
  have hLay : Layout18 header1 = Layout18 header2 := congrArg Prod.fst hp
  have hh : header1 = header2 := by
    have := congrArg pair_forest.PairForestSpendLayoutV1.page hLay
    simpa [Layout18] using this
  subst hh
  have hm : marker1 = marker2 := congrArg (fun x => x.2.1) hp
  subst hm
  have hpl : plan1 = plan2 :=
    pair_forest.TerminalWithdrawalPlanV1.Spl.inj (Option.some.inj (congrArg (fun x => x.2.2.1) hp))
  subst hpl
  have hd : dispatch1 = dispatch2 :=
    core.result.Result.Ok.inj (Result.ok_injective (h1.2.2.2.1.symm.trans h2.2.2.2.1))
  subst hd
  have hv : verified1 = verified2 :=
    core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (h1.2.2.2.2.1.symm.trans h2.2.2.2.2.1)))
  subst hv
  have ha : append1 = append2 := Result.ok_injective (h1.2.2.2.2.2.2.symm.trans h2.2.2.2.2.2.2)
  subst ha
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Host-parametric `AtSuccessfulSites18`: every universally quantified record is guarded by
`SourceSites18H`, which uniquely pins it to the forward run (`source_sites_unique_with_host18`). -/
def AtSuccessfulSites18H
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (root : Execution21) : Prop :=
  ∀ inputs header marker plan verified dispatch append,
    SourceSites18H vRt pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append →
    ∃ (b v c w1 w2 w3 w4 : PhysicalAccountState) (tokenBody : Execution21)
      (entryIx : solana_instruction.Instruction) (masterBytes : Array U8 32#usize),
      entryIx.program_id = pool ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      root = .call entryIx (Entry18 a) [] b w4 true
        (Body18 (VerifierInstruction18 a dispatch) plan.instruction a [(a 14).key]
          b v c w1 w2 w3 w4 tokenBody) ∧
      (let verifier := Execution21.call (VerifierInstruction18 a dispatch) (VerifierInfos18 a)
          [] b v true (.atom b v)
       AspisContracts.RuntimeCpi.readonlyAccountsAt18 [verifier] 0
         (VerifierInstruction18 a dispatch) (VerifierInfos18 a) verifier) ∧
      (let child := Execution21.call plan.instruction (Settlement18 a) [(a 14).key] v c true tokenBody
       AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0 plan.instruction (Settlement18 a) child ∧
       AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt
         (fun _ ix infos seeds i j => account_write.invoke_signed_copy_two_v1 ix infos seeds i j)
         [child] 0 plan.instruction (Settlement18 a) (SignedSeeds18 masterBytes plan.authority_bump)
         0#usize 2#usize child ∧
       AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0 plan.instruction (Settlement18 a) child) ∧
      WriteAt10 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) c w1 ∧
      WriteAt10 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 w2 ∧
      WriteAt10 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 w3 ∧
      WriteAt10 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) w3 w4

/-- Host-parametric full 18-account SPL withdrawal antecedent (`process_pair_forest_terminal_with_host_v1`). -/
def WithdrawAntecedent18H
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat) : Prop :=
  Fixed10 ∧ entryIx.data.slice = data ∧ data.val[5]? = some (2#u8) ∧
  pool ≠ token ∧ (a 9).key ≠ pool ∧ (a 9).key ≠ token ∧
  Function.Injective (fun i => (a i).key) ∧
  (a 2).owner = pool ∧ (a 3).owner = pool ∧ (a 4).owner = pool ∧
  SamePageEntry10 root.pre (a 2).key n ∧
  (root.pre (a 4).key).copied_data.deref.val = List.replicate 208 (0#u8) ∧
  NonNative3 token (root.pre (a 12).key) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (Entry18 a) root ∧
  AspisContracts.EntryLamports lamports (Entry18 a) root ∧
  AspisContracts.EntryOwner (Entry18 a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (Entry18 a) ∧
  AtSuccessfulSites18H vRt pool token a data slot rent runtime runtimeOut root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (Entry18 a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
    [root] 0 entryIx (Entry18 a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_terminal_with_host_v1 solana (hostOfVerifierRuntime vRt)
    pool (Entry18 a) data slot rent runtime () = .ok (.Ok (), runtimeOut, ())

/-- Host-parametric weak 18-account SPL withdrawal antecedent (replaces `NonNative3` with
`NonNativeShape48 ∧ Live11`, matching `WithdrawAntecedent18w`). -/
def WithdrawAntecedent18wH
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat) : Prop :=
  Fixed10 ∧ entryIx.data.slice = data ∧ data.val[5]? = some (2#u8) ∧
  pool ≠ token ∧ (a 9).key ≠ pool ∧ (a 9).key ≠ token ∧
  Function.Injective (fun i => (a i).key) ∧
  (a 2).owner = pool ∧ (a 3).owner = pool ∧ (a 4).owner = pool ∧
  SamePageEntry10 root.pre (a 2).key n ∧
  (root.pre (a 4).key).copied_data.deref.val = List.replicate 208 (0#u8) ∧
  (NonNativeShape48 token (root.pre (a 12).key) ∧ Live11 (root.pre (a 12).key)) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (Entry18 a) root ∧
  AspisContracts.EntryLamports lamports (Entry18 a) root ∧
  AspisContracts.EntryOwner (Entry18 a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (Entry18 a) ∧
  AtSuccessfulSites18H vRt pool token a data slot rent runtime runtimeOut root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (Entry18 a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
    [root] 0 entryIx (Entry18 a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_terminal_with_host_v1 solana (hostOfVerifierRuntime vRt)
    pool (Entry18 a) data slot rent runtime () = .ok (.Ok (), runtimeOut, ())

/-- Host-parametric verifier conclusion (matching `VerifierConclusion25`, with `vRt` instead of
hardcoded `invoke_for_return_data_v1`). -/
def VerifierConclusion25H
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (a : Fin 18 → solana_account_info.AccountInfo)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (reported : solana_pubkey.Pubkey)
    (returnedBytes : alloc.vec.Vec U8) (program : Array U8 32#usize) : Prop :=
  dispatch.selected_verifier = (a 9).key ∧
  solana_pubkey.Pubkey.to_bytes dispatch.selected_verifier = .ok program ∧
  reported = dispatch.selected_verifier ∧
  vRt.invoke_for_return_data_v1 () (VerifierInstruction18 a dispatch) (VerifierInfos18 a) =
    .ok (.Ok (some (reported, returnedBytes)), ()) ∧
  (VerifierInstruction18 a dispatch).program_id = dispatch.selected_verifier ∧
  (VerifierInstruction18 a dispatch).data = dispatch.request_bytes ∧
  (VerifierInstruction18 a dispatch).accounts.val =
    [⟨(a 10).key, false, false⟩, ⟨(a 0).key, false, false⟩, ⟨(a 1).key, false, false⟩,
      ⟨(a 2).key, false, false⟩, ⟨(a 7).key, false, false⟩, ⟨(a 8).key, false, false⟩,
      ⟨(a 16).key, false, false⟩]

/-- Host-parametric Layer-1 conclusion for 18-account SPL withdrawal (matching `Layer1Conclusion25`). -/
def Layer1Conclusion25H
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) (root : Execution21) (depth : Usize) : Prop :=
  LocalPhysical10 pool token (a 12).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (masterBytes : Array U8 32#usize),
    SourceSites18H vRt pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
    inputs.request.public = .Withdrawal pub ∧
    plan.instruction.program_id = token ∧ plan.vault = (a 12).key ∧ plan.mint = (a 11).key ∧
    plan.destination = (a 13).key ∧ plan.authority = (a 14).key ∧
    (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧
      plan.amount.val = pub.amount.val * unit.val) ∧ 0 < plan.amount.val ∧
    TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    instructionOp3 (plan.instruction, [pool]) = some (.transfer (a 12).key (a 13).key plan.amount.val) ∧
    scopedReceipts16 token [] root = [(plan.instruction, [pool])] ∧
    solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
    solana_pubkey.Pubkey.create_program_address
      (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
    solana_pubkey.Pubkey.create_program_address
      (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
    ∃ (reported : solana_pubkey.Pubkey) (returnedBytes : alloc.vec.Vec U8) (program : Array U8 32#usize),
      RegisteredProgram25 inputs.master.verifier_policy a program ∧
      VerifierConclusion25H vRt a dispatch reported returnedBytes program ∧
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global returnedBytes = .ok verified.authenticated.exact_bytes ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
        returnedBytes.deref = .ok (.Ok verified.authenticated.value)

theorem handler_stages_with_host18
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.process_pair_forest_terminal_with_host_v1 solana (hostOfVerifierRuntime vRt)
      pool (Entry18 a) data slot rent runtime () = .ok (.Ok (), runtimeOut, ())) :
    ∃ inputs layout marker withdrawal feePlan created runtime1 runtime2 verified,
      pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
        .ok (.Ok (layout, marker, withdrawal, feePlan, created), runtime1) ∧
      pair_forest.verify_terminal_v1 (hostOfVerifierRuntime vRt)
        pool (Entry18 a) inputs layout slot () = .ok (.Ok verified, ()) ∧
      pair_forest.settle_terminal_withdrawal_v1 solana runtime1 (Entry18 a) (a 0) layout.token_start withdrawal =
        .ok (.Ok (), runtime2) ∧
      (match feePlan with
       | none => runtime2 = runtimeOut
       | some p => pair_forest.settle_terminal_fee_v1 solana runtime2 (Entry18 a) (a 0) layout.token_start
           inputs.withdrawal p = .ok (.Ok (), runtimeOut)) ∧
      pair_forest.write_terminal_accounts_v1 (Entry18 a) layout inputs.lane verified marker.encoded_marker created =
        .ok (.Ok ()) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18, Slice.index_usize]
  obtain ⟨inputs, layout, marker, withdrawal, feePlan, created, runtime1, runtime2, host1, verified,
    master, markerImage, loaded, prepared, verifiedOk, masterAt, settled, fee, encoded, writes⟩ :=
    AspisRefine.Pool.terminal_fee_stage solana (hostOfVerifierRuntime vRt)
      pool (Entry18 a) data slot rent runtime runtimeOut () () success
  have hm : master = a 0 := Result.ok_injective (masterAt.symm.trans at0)
  subst hm
  cases host1
  have enc : marker.encoded_marker = markerImage := by
    have h := encoded
    simp only [nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker] at h
    exact Result.ok_injective h
  rw [← enc] at writes
  exact ⟨inputs, layout, marker, withdrawal, feePlan, created, runtime1, runtime2, verified,
    loaded, prepared, verifiedOk, settled, fee, writes⟩

theorem verify_dispatch_with_host18
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (header : history.RootPageHeaderV1) (slot : U64) (verified : pair_forest.TerminalVerifiedV1)
    (success : pair_forest.verify_terminal_v1 (hostOfVerifierRuntime vRt)
      pool (Entry18 a) inputs (Layout18 header) slot () = .ok (.Ok verified, ())) :
    ∃ dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1,
      pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
        inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a)
        inputs.request slot = .ok (.Ok dispatch) ∧
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 vRt dispatch
        (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
        .ok (.Ok verified.authenticated, ()) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18, Slice.index_usize]
  have at1 : Slice.index_usize (Entry18 a) 1#usize = .ok (a 1) := by simp [Entry18, Slice.index_usize]
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18, Slice.index_usize]
  have at9 : Slice.index_usize (Entry18 a) 9#usize = .ok (a 9) := by simp [Entry18, Slice.index_usize]
  have at10 : Slice.index_usize (Entry18 a) 10#usize = .ok (a 10) := by simp [Entry18, Slice.index_usize]
  have w7 : Usize.wrapping_add (7#usize) (2#usize) = 9#usize := usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize := usize_add_eq _ _ _ (by decide)
  unfold pair_forest.verify_terminal_v1 at success
  simp only [Layout18, at0, at1, at2, at9, at10, w7, w16,
    (verifier_ranges24 a).1, (verifier_ranges24 a).2, lift, bind_ok] at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    rw [← same]
    apply host_dispatch_with_runtime vRt
    first | assumption | simpa only [Subsingleton.elim (α := Unit) _ ()] using (by assumption)

private theorem source_with_host18_core
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    {pool : solana_pubkey.Pubkey} {a : Fin 18 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {root : Execution21} {n : Nat}
    (fixed : Fixed10) (tag : data.val[5]? = some (2#u8))
    (markerOwner : (a 4).owner = pool)
    (samePage : SamePageEntry10 root.pre (a 2).key n)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entryData : AspisContracts.EntryData cells (Entry18 a) root)
    (handler : pair_forest.process_pair_forest_terminal_with_host_v1 solana (hostOfVerifierRuntime vRt)
      pool (Entry18 a) data slot rent runtime () = .ok (.Ok (), runtimeOut, ())) :
    ∃ inputs header marker plan verified dispatch append pub masterBytes destination,
      SourceSites18H vRt pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
      inputs.request.public = .Withdrawal pub ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool (a 0).key inputs.master.identity
        (Token18 a) destination pub.amount
        (some ⟨inputs.hints.vault_authority, inputs.hints.vault_token_account⟩) = .ok (.Ok plan) ∧
      pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 header) inputs.lane verified marker.encoded_marker none = .ok (.Ok ()) ∧
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 vRt dispatch
        (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
        .ok (.Ok verified.authenticated, ()) := by
  obtain ⟨inputs, layout, marker, withdrawal, feePlan, created, runtime1, runtime2, verified,
    loaded, prepared, verifiedOk, settled, feeSettled, writes⟩ :=
    handler_stages_with_host18 vRt pool a data slot rent runtime runtimeOut handler
  obtain ⟨is_native, hnat, layoutOk⟩ :=
    prepare_layout24 pool a inputs layout marker withdrawal feePlan created rent runtime runtime1 prepared
  have counter := (loaded_counter24 pool a data inputs cells root carried entryData loaded).trans samePage.2.1
  have flag := AspisRefine.TagFlag26.load_tag_withdrawal26 pool a data inputs tag loaded
  obtain ⟨header, layoutEq, noFee, natEq, _⟩ :=
    layout_same_page24 pool a inputs.lane inputs.withdrawal inputs.has_fee is_native flag
      inputs.hints layout n counter samePage.2.2.1 samePage.2.2.2.1 samePage.2.2.2.2 layoutOk
  subst layout; subst natEq
  obtain ⟨preparation, createdEq, feeNone, masterBytes, keyBytes, planned⟩ :=
    prepare_selected24 pool a inputs header marker withdrawal feePlan created rent runtime runtime1
      fixed.1 markerOwner noFee hnat layoutOk prepared
  subst created; subst feeNone
  have runtimeOutEq : runtime2 = runtimeOut := feeSettled
  subst runtimeOutEq
  obtain ⟨pub, publicEq⟩ := loaded_withdrawal24 pool a data inputs flag loaded
  obtain ⟨plan, destination, planEq, _, identityPlan⟩ :=
    terminal_plan24 pool a inputs pub rent withdrawal publicEq planned
  subst withdrawal
  have runtimeEq : runtime1 = runtime := Subsingleton.elim _ _
  subst runtime1
  obtain ⟨dispatch, dispatchOk, invoked⟩ := verify_dispatch_with_host18 vRt pool a inputs header slot verified verifiedOk
  obtain ⟨append, appended⟩ := write_append24 a inputs header marker verified writes
  exact ⟨inputs, header, marker, plan, verified, dispatch, append, pub, masterBytes, destination,
    ⟨loaded, prepared, preparation, dispatchOk, verifiedOk, settled, appended⟩,
    publicEq, keyBytes, identityPlan, writes, invoked⟩

theorem source_values_with_host18_core
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    {pool token : solana_pubkey.Pubkey} {a : Fin 18 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {root : Execution21} {n : Nat}
    (fixed : Fixed10) (tag : data.val[5]? = some (2#u8))
    (unique : Function.Injective (fun i => (a i).key))
    (markerOwner : (a 4).owner = pool)
    (samePage : SamePageEntry10 root.pre (a 2).key n)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entryData : AspisContracts.EntryData cells (Entry18 a) root)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (handler : pair_forest.process_pair_forest_terminal_with_host_v1 solana (hostOfVerifierRuntime vRt)
      pool (Entry18 a) data slot rent runtime () = .ok (.Ok (), runtimeOut, ())) :
    ∃ inputs header marker plan verified dispatch append pub masterBytes,
      SourceSites18H vRt pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
      inputs.request.public = .Withdrawal pub ∧ TokenValues24 token a pub plan ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      solana_pubkey.Pubkey.create_program_address (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
      solana_pubkey.Pubkey.create_program_address (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
      pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 header) inputs.lane verified marker.encoded_marker none = .ok (.Ok ()) ∧
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 vRt dispatch
        (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
        .ok (.Ok verified.authenticated, ()) := by
  obtain ⟨inputs, header, marker, plan, verified, dispatch, append, pub, masterBytes, destination,
    source, publicEq, keyBytes, identityPlan, writes, invoked⟩ :=
    source_with_host18_core vRt fixed tag markerOwner samePage carried entryData handler
  obtain ⟨vaultAmount, destinationAmount, decimals, bump, checked, positive, empty, expected, authOk, vaultOk⟩ :=
    identity_checked24 pool a inputs.master.identity destination pub.amount
      ⟨inputs.hints.vault_authority, inputs.hints.vault_token_account⟩ plan fixed unique identityPlan
  obtain ⟨program, vaultEq, mint, dest, auth, amount, bumpEq, built⟩ :=
    checked_fields24 token _ _ _ _ pub.amount vaultAmount destinationAmount decimals bump plan fixed tokenId checked
  have authorityCreate := authority_source24 pool a _ empty expected bump fixed masterBytes keyBytes authOk
  rw [← bumpEq] at authorityCreate
  have vaultCreate := vault_source24 pool a _ fixed masterBytes keyBytes vaultOk
  refine ⟨inputs, header, marker, plan, verified, dispatch, append, pub, masterBytes, source, publicEq,
    ⟨program, vaultEq, mint, dest, auth, amount, ?_, built, transfer_operation24 _ _ _ _ _ _ _ _ [] built⟩,
    keyBytes, authorityCreate, vaultCreate, writes, invoked⟩
  obtain ⟨unit, hunit, hval⟩ := amount
  rw [hval]; exact Nat.mul_pos positive (value_unit_pos _ _ hunit)

theorem full_of_weak_with_host18
    {vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit}
    {pool token : solana_pubkey.Pubkey} {a : Fin 18 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}
    {exec : Exec6} {writes : Writes6}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (trace : Raw6 writes exec root)
    (h : WithdrawAntecedent18wH vRt pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n) :
    WithdrawAntecedent18H vRt pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n := by
  rcases h with ⟨fixed, dataEq, tag, different, verifierPool, verifierToken, unique, laneOwner, pageOwner, markerOwner,
    samePage, markerZero, ⟨shapeV, live⟩, carried, entryData, entryLamports, entryOwner, clones, metadata, sites, tokenId,
    reached, height, topSdk, accepted, topOne, allSuccess, handler⟩
  obtain ⟨inputs, header, marker, plan, verified, dispatch, append, pub, masterBytes,
    source, _, values, _, _, _, _, _⟩ :=
    source_values_with_host18_core vRt fixed tag unique markerOwner samePage carried entryData tokenId handler
  rcases values with ⟨program, _, _, _, _, _, _, _, operation⟩
  obtain ⟨b, v, c, w1, w2, w3, w4, tokenBody, ix, masterBytes', entryProgram, keyBytes', shape, readOnly,
    tokenRows, wl, wr, wf, wm⟩ := sites inputs header marker plan verified dispatch append source
  have verifierFrame := verifier_frame24 a dispatch b v readOnly
  have hpre : root.pre = b := by rw [shape]; rfl
  have ran : exec plan.instruction v = some c := by
    have t := trace
    rw [shape] at t
    unfold Raw6 at t
    simp only [Execution21.Valid, Body18] at t
    obtain ⟨-, ⟨-, ⟨⟨hex, -⟩, -, -⟩, -⟩, -⟩ := t
    simpa [Invoke6] using hex
  have shapeV' : NonNativeShape48 token (v (a 12).key) := by rw [verifierFrame, ← hpre]; exact shapeV
  have live' : Live11 (v (a 12).key) := by rw [verifierFrame, ← hpre]; exact live
  have nn : NonNative3 token (v (a 12).key) :=
    nonNative_of_touch49 rowF (plan.instruction, []) v c _ program ran operation
      (Or.inl ⟨(a 13).key, plan.amount.val, rfl⟩) live' shapeV'
  refine ⟨fixed, dataEq, tag, different, verifierPool, verifierToken, unique, laneOwner, pageOwner, markerOwner,
    samePage, markerZero, ?_, carried, entryData, entryLamports, entryOwner, clones, metadata, sites, tokenId,
    reached, height, topSdk, accepted, topOne, allSuccess, handler⟩
  rw [hpre, ← verifierFrame]; exact nn

/-- Full host-parametric Layer-1 theorem for 18-account SPL withdrawal (matching `withdraw_layer1_25`). -/
theorem withdraw_layer1_with_host25
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : WithdrawAntecedent18H vRt pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n) :
    Layer1Conclusion25H vRt pool token a data slot rent runtime runtimeOut root depth := by
  rcases h with ⟨fixed, dataEq, tag, different, verifierPool, verifierToken, unique, laneOwner, pageOwner, markerOwner,
    samePage, markerZero, nonnative, carried, entryData, entryLamports, entryOwner, clones, metadata, sites, tokenId,
    reached, height, topSdk, accepted, topOne, allSuccess, handler⟩
  obtain ⟨inputs, header, marker, plan, verified, dispatch, append, pub, masterBytes,
    source, publicEq, values, keyBytes, authorityCreate, vaultCreate, writes, invoked⟩ :=
    source_values_with_host18_core vRt fixed tag unique markerOwner samePage carried entryData tokenId handler
  rcases values with ⟨program, vaultEq, mint, destination, authority, amount, positive, built, operation⟩
  obtain ⟨b, v, c, w1, w2, w3, w4, tokenBody, ix, masterBytes', entryProgram, keyBytes', shape, readOnly,
    tokenRows, wl, wr, wf, wm⟩ := sites inputs header marker plan verified dispatch append source
  obtain ⟨reported, returnedBytes, selected, reportedEq, callOk, allocated, returnedDecoded⟩ :=
    verifier_return_with_runtime vRt a dispatch verified.authenticated fixed clones invoked
  obtain ⟨vp, keyOf, registered⟩ := dispatch_registered25 pool a inputs slot dispatch source.2.2.2.1
  have hDepth : depth = 1#usize := accepted.trans topOne
  have hRootSucc : root.RootSuccess := by
    obtain ⟨_, _, _, _, _, _, rshape⟩ := reached
    rw [rshape] at allSuccess ⊢
    exact allSuccess.1
  have hEndpoints : Endpoints4 pool token [] root := by
    rw [shape]
    simp [Endpoints4, Body18, Execution21.pre, Execution21.post, entryProgram, program,
      VerifierInstruction18, selected, different, verifierPool, verifierToken]
  have hNested : Nested4 pool token [] root := by
    rw [shape]
    simp [Nested4, Body18, entryProgram, program, VerifierInstruction18, selected, different,
      Ne.symm different, verifierPool, verifierToken]
  have decodedParent := transfer_operation24 _ _ _ _ _ _ _ _ [pool] built
  have hScope : Scope4 pool token (a 12).key [] root := by
    rw [shape]
    simp [Scope4, Body18, entryProgram, program, VerifierInstruction18, selected, different,
      verifierPool, verifierToken, decodedParent]
  have verifierFrame := verifier_frame24 a dispatch b v readOnly
  have hFrames : Frames4 pool token (a 12).key [] root := by
    obtain ⟨laneLen, pageLen, markerLen, laneRead, pageRead, markerRead,
      laneBounds, rootBounds, filledBounds, markerBounds, writeCalls⟩ :=
      source_write_bounds24 (appended := source.2.2.2.2.2.2) (success := writes)
    have laneLength := entry_length24 a cells root 2 laneLen carried entryData laneRead
    have pageLength := entry_length24 a cells root 3 pageLen carried entryData pageRead
    have markerLength := entry_length24 a cells root 4 markerLen carried entryData markerRead
    rw [shape] at laneLength pageLength markerLength
    change laneLen.val = (b (a 2).key).copied_data.deref.val.length at laneLength
    change pageLen.val = (b (a 3).key).copied_data.deref.val.length at pageLength
    change markerLen.val = (b (a 4).key).copied_data.deref.val.length at markerLength
    have tokenFrame := tokenRows.1 ⟨rfl, [(a 14).key], v, c, tokenBody, rfl⟩
    have laneFrame := tokenFrame (a 2).key (write_accounts_unpassed24 token a plan unique built 2 (by decide))
    have pageFrame := tokenFrame (a 3).key (write_accounts_unpassed24 token a plan unique built 3 (by decide))
    have markerFrame := tokenFrame (a 4).key (write_accounts_unpassed24 token a plan unique built 4 (by decide))
    simp only [Execution21.pre, Execution21.post, ite_true] at laneFrame pageFrame markerFrame
    have pageDifferent : (a 3).key ≠ (a 2).key := by
      intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
    have markerLaneDifferent : (a 4).key ≠ (a 2).key := by
      intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
    have markerPageDifferent : (a 4).key ≠ (a 3).key := by
      intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
    have lanePhysical : WriteBounds16 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) c := by
      refine ⟨laneBounds.1, laneBounds.2.1, ?_⟩
      rw [laneFrame, verifierFrame, ← laneLength]; exact laneBounds.2.2
    have laneRow := wl lanePhysical.1 lanePhysical.2.1 lanePhysical.2.2 writeCalls.1
    have rootPhysical : WriteBounds16 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 := by
      refine ⟨rootBounds.1, rootBounds.2.1, ?_⟩
      rw [laneRow.2.2.2 (a 3).key pageDifferent, pageFrame, verifierFrame, ← pageLength]; exact rootBounds.2.2
    have rootRow := wr rootPhysical.1 rootPhysical.2.1 rootPhysical.2.2 writeCalls.2.1
    have rootLength := AspisRefine.BorrowFix17.write_preserves_length17 _ _ _ _ _ _ rootPhysical wr writeCalls.2.1
    have filledPhysical : WriteBounds16 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 := by
      refine ⟨filledBounds.1, filledBounds.2.1, ?_⟩
      rw [rootLength, laneRow.2.2.2 (a 3).key pageDifferent, pageFrame, verifierFrame, ← pageLength]; exact filledBounds.2.2
    have filledRow := wf filledPhysical.1 filledPhysical.2.1 filledPhysical.2.2 writeCalls.2.2.1
    have markerPhysical : WriteBounds16 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) w3 := by
      refine ⟨markerBounds.1, markerBounds.2.1, ?_⟩
      rw [filledRow.2.2.2 (a 4).key markerPageDifferent, rootRow.2.2.2 (a 4).key markerPageDifferent,
        laneRow.2.2.2 (a 4).key markerLaneDifferent, markerFrame, verifierFrame, ← markerLength]
      exact markerBounds.2.2
    have laneDifferent : (a 12).key ≠ (a 2).key := by
      intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
    have pageVaultDifferent : (a 12).key ≠ (a 3).key := by
      intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
    have markerVaultDifferent : (a 12).key ≠ (a 4).key := by
      intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
    have fl := (wl lanePhysical.1 lanePhysical.2.1 lanePhysical.2.2 writeCalls.1).2.2.2 (a 12).key laneDifferent
    have fr := (wr rootPhysical.1 rootPhysical.2.1 rootPhysical.2.2 writeCalls.2.1).2.2.2 (a 12).key pageVaultDifferent
    have ff := (wf filledPhysical.1 filledPhysical.2.1 filledPhysical.2.2 writeCalls.2.2.1).2.2.2 (a 12).key pageVaultDifferent
    have fm := (wm markerPhysical.1 markerPhysical.2.1 markerPhysical.2.2 writeCalls.2.2.2).2.2.2 (a 12).key markerVaultDifferent
    rw [shape]
    simp [Frames4, Body18, entryProgram, program, VerifierInstruction18, selected, different,
      verifierPool, verifierToken, verifierFrame, fl, fr, ff, fm]
  have hTokenEffects : TokenEffects4 pool token (a 12).key [] root := by
    have domain : NonNative3 token (v (a 12).key) := by
      rw [verifierFrame]
      simpa only [shape, Execution21.pre] using nonnative
    let child := Execution21.call plan.instruction (Settlement18 a) [(a 14).key] v c true tokenBody
    have reachedChild : ReachedCall [child] 0 plan.instruction (Settlement18 a) child :=
      ⟨rfl, [(a 14).key], v, c, tokenBody, rfl⟩
    obtain ⟨op, observed, raw⟩ := tokenRows.2.2 reachedChild program (a 12).key domain
    have opEq := Option.some.inj (observed.symm.trans operation)
    subst op
    have width := transfer_width16 (a 12).key (a 13).key (a 12).key plan.amount.val (v (a 12).key) (c (a 12).key) raw
    rw [shape]
    simpa [TokenEffects4, Body18, entryProgram, program, VerifierInstruction18, selected, different,
      verifierPool, verifierToken] using
      And.intro domain (And.intro width (show ∃ op, instructionOp3 (plan.instruction, [pool]) = some op ∧
        RawEffect3 op (a 12).key (v (a 12).key) (c (a 12).key) from ⟨_, decodedParent, raw⟩))
  have hReceipts : scopedReceipts16 token [] root = [(plan.instruction, [pool])] := by
    rw [shape]
    simp [scopedReceipts16, Body18, entryProgram, program, VerifierInstruction18, selected, different, verifierToken]
  exact ⟨⟨hRootSucc, hEndpoints, hFrames, hNested, hTokenEffects, hScope⟩, hDepth,
    inputs, header, marker, plan, verified, dispatch, append, pub, masterBytes,
    source, publicEq, program, vaultEq, mint, destination, authority, amount, positive, built,
    decodedParent, hReceipts, keyBytes, authorityCreate, vaultCreate,
    reported, returnedBytes, vp, registered, ⟨selected, keyOf, reportedEq, callOk, rfl, rfl, rfl⟩,
    allocated, returnedDecoded⟩

theorem withdraw_tag12_with_host58
    {vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit}
    {pool token : solana_pubkey.Pubkey} {a : Fin 18 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}
    (h : WithdrawAntecedent18H vRt pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ReceiptsTag12_47 token root := by
  obtain ⟨-, -, _, _, _, plan, _, _, _, _, _, _, _, _, _, _, _, _, _, _, built, _, receipts, _⟩ :=
    withdraw_layer1_with_host25 vRt pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n h
  intro r hr
  have hr0 : r ∈ scopedReceipts16 token [] root := hr
  rw [receipts] at hr0
  have := List.mem_singleton.mp hr0
  subst this
  exact head12_of_transferChecked47 token _ _ _ _ plan.amount plan.decimals plan.instruction built

theorem withdraw_step_with_host58
    {vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit}
    {pool token key mint pda : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (a : Fin 18 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (system : solana_pubkey.Pubkey)
    (antecedent : WithdrawAntecedent18H vRt pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (f : TxFacts41 pool token system root t rss)
    (vault : (a 12).key = key) (init : Initial11 token mint pda initial)
    (writes : Writes6) (exec : Exec6) (trace : Raw6 writes exec root)
    (rules : PoolRules45 token pool root)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token)
    (inv : Inv44 initial key t.1.before) :
    PhysicalTransaction pool token key t rss ∧ Inv44 initial key t.1.after := by
  subst vault
  have l1 := withdraw_layer1_with_host25 vRt pool token a data slot rent runtime runtimeOut cells lamports root
    entryIx depth top n antecedent
  have nonnative := antecedent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have allSuccess := antecedent.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have physical := physical_single18 pool token (a 12).key system root t rss nonnative l1.1 allSuccess
    f.systemDifferent f.preprocess f.committed f.rootEnumeration f.soleRoot f.threading f.receiptAssembly
  refine ⟨physical, ?_⟩
  obtain ⟨⟨-, ph⟩, -, allOK⟩ := physical
  simp only [f.committed, ite_true] at ph
  obtain ⟨-, -, -, roots⟩ := ph
  have rootMem : root ∈ t.2.map Prod.fst := by rw [f.soleRoot]; simp
  obtain ⟨r, hr, hre⟩ := List.mem_map.mp rootMem
  obtain ⟨-, ep, fr, ne, -, -⟩ := roots r hr
  rw [hre] at ep fr ne
  have rootIn : root ∈ t.1.instructions := by rw [f.rootEnumeration, f.soleRoot]; simp
  have ab : AllCallsSucceeded root := allOK f.committed _ rootIn
  have entryInv := inv_entry44 system token (a 12).key initial init.1 t.1 f.preprocess f.systemDifferent inv
  have result := thread_roots44 (Inv44 initial (a 12).key) (fun _ => True) t.1.instructions t.1.entry
    t.1.tentative f.threading (by
      intro e he pre
      have hroot : e = root := by
        rw [f.rootEnumeration, f.soleRoot] at he
        simpa using he
      subst hroot
      exact ⟨trivial, tree47 writes exec pool token (a 12).key mint pda initial init spl _ pool [] ab trace ep
        fr ne (withdraw_tag12_with_host58 antecedent) rules pre.1 pre.2⟩) entryInv
  have endpoint : t.1.after = t.1.tentative := by simp [Transaction21.after, f.committed]
  rw [endpoint]
  exact result.2

/-! ## 3. Parametric 19-Account SPL Fee-Withdrawal Chain (`FeeAntecedent19H`, `FeeAntecedent19wH`) -/

/-- Host-parametric `SourceSites19`: replaces `SolanaPairForestTerminalHostV1` with
`hostOfVerifierRuntime vRt`. Every record is uniquely pinned by deterministic forward-run equalities. -/
def SourceSites19H
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan fplan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1) : Prop :=
  pair_forest.load_terminal_inputs_v1 pool (Entry19 a) data = .ok (.Ok inputs) ∧
  pair_forest.prepare_terminal_marker_v1 solana pool (Entry19 a) inputs rent runtime =
    .ok (.Ok (Layout19 header, marker, some (.Spl plan), some (.Spl fplan), none), runtime) ∧
  marker.preparation = .PopulateProgramOwnedZeroed ∧
  pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
    inputs.master.verifier_policy (Registry18 (V19 a)) (a 9) (a 10) (VerifierCheckpoint18 (V19 a))
    inputs.request slot = .ok (.Ok dispatch) ∧
  pair_forest.verify_terminal_v1 (hostOfVerifierRuntime vRt)
    pool (Entry19 a) inputs (Layout19 header) slot () = .ok (.Ok verified, ()) ∧
  pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry19 a) (a 0) 11#usize (some (.Spl plan)) =
    .ok (.Ok (), runtime) ∧
  pair_forest.settle_terminal_fee_v1 solana runtime (Entry19 a) (a 0) 11#usize true (.Spl fplan) =
    .ok (.Ok (), runtimeOut) ∧
  history.root_page_append_one_v1 header verified.authenticated.value.verified_afterstate.next_root = .ok append

/-- Quantifier audit certificate: every record in `SourceSites19H` is uniquely determined by
the deterministic forward run on `(vRt, pool, a, data, slot, rent, runtime, runtimeOut)`. -/
theorem source_sites_unique_with_host19
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    {inputs1 inputs2 : pair_forest.TerminalInputsV1}
    {header1 header2 : history.RootPageHeaderV1}
    {marker1 marker2 : nullifier.PlannedPairForestNullifierMarkerV1}
    {plan1 plan2 fplan1 fplan2 : vault.LegacyWithdrawalTransferPlanV1}
    {verified1 verified2 : pair_forest.TerminalVerifiedV1}
    {dispatch1 dispatch2 : pair_forest_dispatch.PlannedPairForestDispatchV1}
    {append1 append2 : history.RootPageAppendOneV1}
    (h1 : SourceSites19H vRt pool a data slot rent runtime runtimeOut
      inputs1 header1 marker1 plan1 fplan1 verified1 dispatch1 append1)
    (h2 : SourceSites19H vRt pool a data slot rent runtime runtimeOut
      inputs2 header2 marker2 plan2 fplan2 verified2 dispatch2 append2) :
    inputs1 = inputs2 ∧ header1 = header2 ∧ marker1 = marker2 ∧ plan1 = plan2 ∧
    fplan1 = fplan2 ∧ verified1 = verified2 ∧ dispatch1 = dispatch2 ∧ append1 = append2 := by
  have hi : inputs1 = inputs2 := core.result.Result.Ok.inj (Result.ok_injective (h1.1.symm.trans h2.1))
  subst hi
  have hp := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (h1.2.1.symm.trans h2.2.1)))
  have hLay : Layout19 header1 = Layout19 header2 := congrArg Prod.fst hp
  have hh : header1 = header2 := by
    have := congrArg pair_forest.PairForestSpendLayoutV1.page hLay
    simpa [Layout19] using this
  subst hh
  have hm : marker1 = marker2 := congrArg (fun x => x.2.1) hp
  subst hm
  have hpl : plan1 = plan2 :=
    pair_forest.TerminalWithdrawalPlanV1.Spl.inj (Option.some.inj (congrArg (fun x => x.2.2.1) hp))
  subst hpl
  have hfpl : fplan1 = fplan2 :=
    pair_forest.TerminalWithdrawalPlanV1.Spl.inj (Option.some.inj (congrArg (fun x => x.2.2.2.1) hp))
  subst hfpl
  have hd : dispatch1 = dispatch2 :=
    core.result.Result.Ok.inj (Result.ok_injective (h1.2.2.2.1.symm.trans h2.2.2.2.1))
  subst hd
  have hv : verified1 = verified2 :=
    core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (h1.2.2.2.2.1.symm.trans h2.2.2.2.2.1)))
  subst hv
  have ha : append1 = append2 := Result.ok_injective (h1.2.2.2.2.2.2.2.symm.trans h2.2.2.2.2.2.2.2)
  subst ha
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Host-parametric `AtSuccessfulSites19`: every universally quantified record is guarded by
`SourceSites19H`, uniquely pinning it to the forward run (`source_sites_unique_with_host19`). -/
def AtSuccessfulSites19H
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (root : Execution21) : Prop :=
  ∀ inputs header marker plan fplan verified dispatch append,
    SourceSites19H vRt pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append →
    ∃ (b v c d w1 w2 w3 w4 : PhysicalAccountState) (tokenBody feeBody : Execution21)
      (entryIx : solana_instruction.Instruction) (masterBytes : Array U8 32#usize),
      entryIx.program_id = pool ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      root = .call entryIx (Entry19 a) [] b w4 true
        (Body19 (VerifierInstruction18 (V19 a) dispatch) plan.instruction fplan.instruction a [(a 14).key]
          b v c d w1 w2 w3 w4 tokenBody feeBody) ∧
      (let verifier := Execution21.call (VerifierInstruction18 (V19 a) dispatch) (VerifierInfos18 (V19 a))
          [] b v true (.atom b v)
       AspisContracts.RuntimeCpi.readonlyAccountsAt18 [verifier] 0
         (VerifierInstruction18 (V19 a) dispatch) (VerifierInfos18 (V19 a)) verifier) ∧
      (let child := Execution21.call plan.instruction (Settlement18 (V19 a)) [(a 14).key] v c true tokenBody
       AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0 plan.instruction (Settlement18 (V19 a)) child ∧
       AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt
         (fun _ ix infos seeds i j => account_write.invoke_signed_copy_two_v1 ix infos seeds i j)
         [child] 0 plan.instruction (Settlement18 (V19 a)) (SignedSeeds18 masterBytes plan.authority_bump)
         0#usize 2#usize child ∧
       AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0 plan.instruction (Settlement18 (V19 a)) child ∧
       AspisContracts.SPL_LEGACY_EXEC21.domainKeptAt30 token [child] 0 plan.instruction (Settlement18 (V19 a)) child) ∧
      (let child := Execution21.call fplan.instruction (FeeSettlement19 a) [(a 14).key] c d true feeBody
       AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0 fplan.instruction (FeeSettlement19 a) child ∧
       AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt
         (fun _ ix infos seeds i j => account_write.invoke_signed_copy_two_v1 ix infos seeds i j)
         [child] 0 fplan.instruction (FeeSettlement19 a) (SignedSeeds18 masterBytes fplan.authority_bump)
         0#usize 2#usize child ∧
       AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0 fplan.instruction (FeeSettlement19 a) child) ∧
      WriteAt10 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) d w1 ∧
      WriteAt10 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 w2 ∧
      WriteAt10 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 w3 ∧
      WriteAt10 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) w3 w4

/-- Host-parametric full 19-account SPL fee-withdrawal antecedent. -/
def FeeAntecedent19H
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat) : Prop :=
  Fixed10 ∧ entryIx.data.slice = data ∧ data.val[5]? = some (2#u8) ∧
  pool ≠ token ∧ (a 9).key ≠ pool ∧ (a 9).key ≠ token ∧
  Function.Injective (fun i => (a i).key) ∧
  (a 2).owner = pool ∧ (a 3).owner = pool ∧ (a 4).owner = pool ∧
  SamePageEntry10 root.pre (a 2).key n ∧
  (root.pre (a 4).key).copied_data.deref.val = List.replicate 208 (0#u8) ∧
  NonNative3 token (root.pre (a 12).key) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (Entry19 a) root ∧
  AspisContracts.EntryLamports lamports (Entry19 a) root ∧
  AspisContracts.EntryOwner (Entry19 a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (Entry19 a) ∧
  AtSuccessfulSites19H vRt pool token a data slot rent runtime runtimeOut root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (Entry19 a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
    [root] 0 entryIx (Entry19 a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_terminal_with_host_v1 solana (hostOfVerifierRuntime vRt)
    pool (Entry19 a) data slot rent runtime () = .ok (.Ok (), runtimeOut, ())

/-- Host-parametric weak 19-account SPL fee-withdrawal antecedent (matching `FeeAntecedent19w`). -/
def FeeAntecedent19wH
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat) : Prop :=
  Fixed10 ∧ entryIx.data.slice = data ∧ data.val[5]? = some (2#u8) ∧
  pool ≠ token ∧ (a 9).key ≠ pool ∧ (a 9).key ≠ token ∧
  Function.Injective (fun i => (a i).key) ∧
  (a 2).owner = pool ∧ (a 3).owner = pool ∧ (a 4).owner = pool ∧
  SamePageEntry10 root.pre (a 2).key n ∧
  (root.pre (a 4).key).copied_data.deref.val = List.replicate 208 (0#u8) ∧
  (NonNativeShape48 token (root.pre (a 12).key) ∧ Live11 (root.pre (a 12).key)) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (Entry19 a) root ∧
  AspisContracts.EntryLamports lamports (Entry19 a) root ∧
  AspisContracts.EntryOwner (Entry19 a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (Entry19 a) ∧
  AtSuccessfulSites19H vRt pool token a data slot rent runtime runtimeOut root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (Entry19 a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
    [root] 0 entryIx (Entry19 a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_terminal_with_host_v1 solana (hostOfVerifierRuntime vRt)
    pool (Entry19 a) data slot rent runtime () = .ok (.Ok (), runtimeOut, ())

/-- Host-parametric Layer-1 conclusion for 19-account SPL fee withdrawal (matching `FeeLayer1Conclusion30`). -/
def FeeLayer1Conclusion30H
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) (root : Execution21) (depth : Usize) : Prop :=
  LocalPhysical10 pool token (a 12).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan fplan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (masterBytes : Array U8 32#usize) (raw : vault.LegacyWithdrawalTransferPlanV1)
    (fee : U32) (payoutBytes : Array U8 32#usize),
    SourceSites19H vRt pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append ∧
    inputs.request.public = .Withdrawal pub ∧
    plan.instruction.program_id = token ∧ plan.vault = (a 12).key ∧ plan.mint = (a 11).key ∧
    plan.destination = (a 13).key ∧ plan.authority = (a 14).key ∧
    (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧
      plan.amount.val = pub.amount.val * unit.val) ∧ 0 < plan.amount.val ∧
    TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key plan.amount plan.decimals = .ok plan.instruction ∧
    instructionOp3 (plan.instruction, [pool]) = some (.transfer (a 12).key (a 13).key plan.amount.val) ∧
    pair_forest.terminal_fee_v1 inputs.request = .ok (fee, payoutBytes) ∧ 0 < fee.val ∧
    pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) inputs.master inputs.request 11#usize inputs.hints true false rent =
      .ok (.Ok (.Spl raw)) ∧ FeeAdjusted27 (some plan) raw (some fplan) ∧
    fplan.instruction.program_id = token ∧ fplan.vault = (a 12).key ∧ fplan.mint = (a 11).key ∧
    fplan.destination = (a 16).key ∧ fplan.authority = (a 14).key ∧
    (∃ unit : U64, vault.value_unit_from_decimals fplan.decimals = .ok (.Ok unit) ∧
      fplan.amount.val = fee.val * unit.val) ∧ 0 < fplan.amount.val ∧
    TransferChecked10 token (a 12).key (a 11).key (a 16).key (a 14).key fplan.amount fplan.decimals = .ok fplan.instruction ∧
    instructionOp3 (fplan.instruction, [pool]) = some (.transfer (a 12).key (a 16).key fplan.amount.val) ∧
    scopedReceipts16 token [] root = [(plan.instruction, [pool]), (fplan.instruction, [pool])] ∧
    solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
    solana_pubkey.Pubkey.create_program_address
      (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
    solana_pubkey.Pubkey.create_program_address
      (AuthoritySeeds18 masterBytes fplan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
    solana_pubkey.Pubkey.create_program_address
      (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
    ∃ (reported : solana_pubkey.Pubkey) (returnedBytes : alloc.vec.Vec U8) (program : Array U8 32#usize),
      RegisteredProgram25 inputs.master.verifier_policy (V19 a) program ∧
      VerifierConclusion25H vRt (V19 a) dispatch reported returnedBytes program ∧
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global returnedBytes = .ok verified.authenticated.exact_bytes ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
        returnedBytes.deref = .ok (.Ok verified.authenticated.value)

theorem handler_stages_with_host19
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.process_pair_forest_terminal_with_host_v1 solana (hostOfVerifierRuntime vRt)
      pool (Entry19 a) data slot rent runtime () = .ok (.Ok (), runtimeOut, ())) :
    ∃ inputs layout marker withdrawal feePlan created runtime1 runtime2 verified,
      pair_forest.load_terminal_inputs_v1 pool (Entry19 a) data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1 solana pool (Entry19 a) inputs rent runtime =
        .ok (.Ok (layout, marker, withdrawal, feePlan, created), runtime1) ∧
      pair_forest.verify_terminal_v1 (hostOfVerifierRuntime vRt)
        pool (Entry19 a) inputs layout slot () = .ok (.Ok verified, ()) ∧
      pair_forest.settle_terminal_withdrawal_v1 solana runtime1 (Entry19 a) (a 0) layout.token_start withdrawal =
        .ok (.Ok (), runtime2) ∧
      (match feePlan with
       | none => runtime2 = runtimeOut
       | some p => pair_forest.settle_terminal_fee_v1 solana runtime2 (Entry19 a) (a 0) layout.token_start
           inputs.withdrawal p = .ok (.Ok (), runtimeOut)) ∧
      pair_forest.write_terminal_accounts_v1 (Entry19 a) layout inputs.lane verified marker.encoded_marker created =
        .ok (.Ok ()) := by
  have at0 : Slice.index_usize (Entry19 a) 0#usize = .ok (a 0) := by simp [Entry19, Slice.index_usize]
  obtain ⟨inputs, layout, marker, withdrawal, feePlan, created, runtime1, runtime2, host1, verified,
    master, markerImage, loaded, prepared, verifiedOk, masterAt, settled, fee, encoded, writes⟩ :=
    AspisRefine.Pool.terminal_fee_stage solana (hostOfVerifierRuntime vRt)
      pool (Entry19 a) data slot rent runtime runtimeOut () () success
  have hm : master = a 0 := Result.ok_injective (masterAt.symm.trans at0)
  subst hm
  cases host1
  have enc : marker.encoded_marker = markerImage := by
    have h := encoded
    simp only [nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker] at h
    exact Result.ok_injective h
  rw [← enc] at writes
  exact ⟨inputs, layout, marker, withdrawal, feePlan, created, runtime1, runtime2, verified,
    loaded, prepared, verifiedOk, settled, fee, writes⟩

theorem host_dispatch_with_runtime19
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (slot : U64) (auth : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (success : (hostOfVerifierRuntime vRt).verify
      () pool (a 0) (a 1) (a 2) inputs.master.verifier_policy (Registry18 (V19 a)) (a 9) (a 10)
      (VerifierCheckpoint18 (V19 a)) inputs.request slot = .ok (.Ok auth, ())) :
    ∃ dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1,
      pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
        inputs.master.verifier_policy (Registry18 (V19 a)) (a 9) (a 10) (VerifierCheckpoint18 (V19 a))
        inputs.request slot = .ok (.Ok dispatch) ∧
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 vRt dispatch
        (a 10) (a 0) (a 1) (a 2) (Registry18 (V19 a)) (a 9) (VerifierCheckpoint18 (V19 a)) () =
        .ok (.Ok auth, ()) :=
  host_dispatch_with_runtime vRt pool (V19 a) inputs slot auth success

theorem verify_dispatch_with_host19
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (header : history.RootPageHeaderV1) (slot : U64) (verified : pair_forest.TerminalVerifiedV1)
    (success : pair_forest.verify_terminal_v1 (hostOfVerifierRuntime vRt)
      pool (Entry19 a) inputs (Layout19 header) slot () = .ok (.Ok verified, ())) :
    ∃ dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1,
      pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
        inputs.master.verifier_policy (Registry18 (V19 a)) (a 9) (a 10) (VerifierCheckpoint18 (V19 a))
        inputs.request slot = .ok (.Ok dispatch) ∧
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 vRt dispatch
        (a 10) (a 0) (a 1) (a 2) (Registry18 (V19 a)) (a 9) (VerifierCheckpoint18 (V19 a)) () =
        .ok (.Ok verified.authenticated, ()) := by
  have at0 : Slice.index_usize (Entry19 a) 0#usize = .ok (a 0) := by simp [Entry19, Slice.index_usize]
  have at1 : Slice.index_usize (Entry19 a) 1#usize = .ok (a 1) := by simp [Entry19, Slice.index_usize]
  have at2 : Slice.index_usize (Entry19 a) 2#usize = .ok (a 2) := by simp [Entry19, Slice.index_usize]
  have at9 : Slice.index_usize (Entry19 a) 9#usize = .ok (a 9) := by simp [Entry19, Slice.index_usize]
  have at10 : Slice.index_usize (Entry19 a) 10#usize = .ok (a 10) := by simp [Entry19, Slice.index_usize]
  have w7 : Usize.wrapping_add (7#usize) (2#usize) = 9#usize := usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize := usize_add_eq _ _ _ (by decide)
  unfold pair_forest.verify_terminal_v1 at success
  simp only [Layout19, at0, at1, at2, at9, at10, w7, w17,
    (verifier_ranges24F a).1, (verifier_ranges24F a).2, lift, bind_ok] at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    rw [← same]
    apply host_dispatch_with_runtime19 vRt
    first | assumption | simpa only [Subsingleton.elim (α := Unit) _ ()] using (by assumption)

private theorem source_with_host19_core
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    {pool : solana_pubkey.Pubkey} {a : Fin 19 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {root : Execution21} {n : Nat}
    (fixed : Fixed10) (tag : data.val[5]? = some (2#u8))
    (markerOwner : (a 4).owner = pool)
    (samePage : SamePageEntry10 root.pre (a 2).key n)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entryData : AspisContracts.EntryData cells (Entry19 a) root)
    (handler : pair_forest.process_pair_forest_terminal_with_host_v1 solana (hostOfVerifierRuntime vRt)
      pool (Entry19 a) data slot rent runtime () = .ok (.Ok (), runtimeOut, ())) :
    ∃ inputs header marker plan fplan verified dispatch append pub masterBytes destination raw,
      SourceSites19H vRt pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append ∧
      inputs.request.public = .Withdrawal pub ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool (a 0).key inputs.master.identity
        (Token18 (V19 a)) destination pub.amount
        (some ⟨inputs.hints.vault_authority, inputs.hints.vault_token_account⟩) = .ok (.Ok plan) ∧
      pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) inputs.master inputs.request 11#usize
        inputs.hints true false rent = .ok (.Ok (.Spl raw)) ∧
      FeeAdjusted27 (some plan) raw (some fplan) ∧
      pair_forest.write_terminal_accounts_v1 (Entry19 a) (Layout19 header) inputs.lane verified
        marker.encoded_marker none = .ok (.Ok ()) ∧
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 vRt dispatch
        (a 10) (a 0) (a 1) (a 2) (Registry18 (V19 a)) (a 9) (VerifierCheckpoint18 (V19 a)) () =
        .ok (.Ok verified.authenticated, ()) := by
  obtain ⟨inputs, layout, marker, withdrawal, feePlan, created, runtime1, runtime2, verified,
    loaded, prepared, verifiedOk, settled, feeSettled, writes⟩ :=
    handler_stages_with_host19 vRt pool a data slot rent runtime runtimeOut handler
  obtain ⟨is_native, hnat, layoutOk⟩ :=
    prepare_layout24F pool a inputs layout marker withdrawal feePlan created rent runtime runtime1 prepared
  have counter := (loaded_counter24F pool a data inputs cells root carried entryData loaded).trans samePage.2.1
  have flag := AspisRefine.TagFlag26.load_tag_withdrawal26 pool (V19 a) data inputs tag
    (by rw [← load_reduce19]; exact loaded)
  obtain ⟨header, layoutEq, hasFee, natEq, _⟩ :=
    layout_same_page_fee27 pool a inputs.lane inputs.withdrawal inputs.has_fee is_native flag
      inputs.hints layout n counter samePage.2.2.1 samePage.2.2.2.1 samePage.2.2.2.2 layoutOk
  subst layout; subst natEq
  obtain ⟨preparation, createdEq, masterBytes, raw, wOpt, fOpt, hwOpt, hfOpt, keyBytes, plannedW, plannedF, adj⟩ :=
    prepare_fee27 pool a inputs header marker withdrawal feePlan created rent runtime runtime1
      fixed.1 markerOwner hasFee hnat layoutOk prepared
  subst created
  obtain ⟨pub, publicEq⟩ := loaded_withdrawal24F pool a data inputs flag loaded
  obtain ⟨plan, destination, planEq, _, identityPlan⟩ :=
    terminal_plan24F pool a inputs pub rent withdrawal publicEq plannedW
  rw [planEq] at hwOpt
  subst planEq
  cases wOpt with
  | none => simp at hwOpt
  | some w0 =>
    simp only [Option.map_some, Option.some.injEq, pair_forest.TerminalWithdrawalPlanV1.Spl.injEq] at hwOpt
    subst hwOpt
    obtain ⟨v, v1, hv, hv1, hf⟩ := adj
    subst hf
    simp only [Option.map_some] at hfOpt
    subst hfOpt
    have runtimeEq : runtime1 = runtime := Subsingleton.elim _ _
    subst runtimeEq
    have runtime2Eq : runtime2 = runtime1 := Subsingleton.elim _ _
    subst runtime2Eq
    rw [flag] at feeSettled plannedF
    obtain ⟨dispatch, dispatchOk, invoked⟩ := verify_dispatch_with_host19 vRt pool a inputs header slot verified verifiedOk
    obtain ⟨append, appended⟩ := write_append24F a inputs header marker verified writes
    exact ⟨inputs, header, marker, plan, {raw with vault_before := v, vault_after := v1}, verified,
      dispatch, append, pub, masterBytes, destination, raw,
      ⟨loaded, prepared, preparation, dispatchOk, verifiedOk, settled, feeSettled, appended⟩,
      publicEq, keyBytes, identityPlan, plannedF, ⟨v, v1, hv, hv1, rfl⟩, writes, invoked⟩

theorem source_values_with_host19_core
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    {pool token : solana_pubkey.Pubkey} {a : Fin 19 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {root : Execution21} {n : Nat}
    (fixed : Fixed10) (tag : data.val[5]? = some (2#u8))
    (unique : Function.Injective (fun i => (a i).key))
    (markerOwner : (a 4).owner = pool)
    (samePage : SamePageEntry10 root.pre (a 2).key n)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entryData : AspisContracts.EntryData cells (Entry19 a) root)
    (clones : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (handler : pair_forest.process_pair_forest_terminal_with_host_v1 solana (hostOfVerifierRuntime vRt)
      pool (Entry19 a) data slot rent runtime () = .ok (.Ok (), runtimeOut, ())) :
    ∃ inputs header marker plan fplan verified dispatch append pub masterBytes raw,
    ∃ (fee : U32) (payoutBytes : Array U8 32#usize),
      SourceSites19H vRt pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append ∧
      inputs.request.public = .Withdrawal pub ∧ TokenValues24 token (V19 a) pub plan ∧
      pair_forest.terminal_fee_v1 inputs.request = .ok (fee, payoutBytes) ∧ FeeValues19 token a fee fplan ∧
      pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) inputs.master inputs.request 11#usize
        inputs.hints true false rent = .ok (.Ok (.Spl raw)) ∧ FeeAdjusted27 (some plan) raw (some fplan) ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      solana_pubkey.Pubkey.create_program_address (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
      solana_pubkey.Pubkey.create_program_address (AuthoritySeeds18 masterBytes fplan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
      solana_pubkey.Pubkey.create_program_address (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
      pair_forest.write_terminal_accounts_v1 (Entry19 a) (Layout19 header) inputs.lane verified
        marker.encoded_marker none = .ok (.Ok ()) ∧
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 vRt dispatch
        (a 10) (a 0) (a 1) (a 2) (Registry18 (V19 a)) (a 9) (VerifierCheckpoint18 (V19 a)) () =
        .ok (.Ok verified.authenticated, ()) := by
  obtain ⟨inputs, header, marker, plan, fplan, verified, dispatch, append, pub, masterBytes,
    destination, raw, source, publicEq, keyBytes, identityPlan, plannedF, adj, writes, invoked⟩ :=
    source_with_host19_core vRt fixed tag markerOwner samePage carried entryData handler
  obtain ⟨vaultAmount, destinationAmount, decimals, bump, checked, positive, empty, expected, authOk, vaultOk⟩ :=
    identity_checked24 pool (V19 a) inputs.master.identity destination pub.amount
      ⟨inputs.hints.vault_authority, inputs.hints.vault_token_account⟩ plan fixed (v19_inj a unique) identityPlan
  obtain ⟨program, vaultEq, mint, dest, auth, amount, bumpEq, built⟩ :=
    checked_fields24 token _ _ _ _ pub.amount vaultAmount destinationAmount decimals bump plan fixed tokenId checked
  have authorityCreate := authority_source24 pool (V19 a) _ empty expected bump fixed masterBytes keyBytes authOk
  rw [← bumpEq] at authorityCreate
  have vaultCreate := vault_source24 pool (V19 a) _ fixed masterBytes keyBytes vaultOk
  obtain ⟨fee, payoutBytes, hfee, feePositive, fprogram, fvault, fmint, fdest, fauth, famount,
    fpositive, fbuilt, fauthCreate, _⟩ :=
    fee_values19 clones pool token a inputs raw fixed unique tokenId masterBytes keyBytes rent plannedF
  obtain ⟨v, v1, hv, hv1, hf⟩ := adj
  have hfp := Option.some.inj hf
  subst hfp
  refine ⟨inputs, header, marker, plan, _, verified, dispatch, append, pub, masterBytes, raw,
    fee, payoutBytes, source, publicEq,
    ⟨program, vaultEq, mint, dest, auth, amount, ?_, built, transfer_operation24 _ _ _ _ _ _ _ _ [] built⟩,
    hfee,
    ⟨feePositive, fprogram, fvault, fmint, fdest, fauth, famount, fpositive, fbuilt,
      transfer_operation24 _ _ _ _ _ _ _ _ [] fbuilt⟩,
    plannedF, ⟨v, v1, hv, hv1, rfl⟩, keyBytes, authorityCreate, fauthCreate, vaultCreate, writes, invoked⟩
  obtain ⟨unit, hunit, hval⟩ := amount
  rw [hval]; exact Nat.mul_pos positive (value_unit_pos _ _ hunit)

theorem full_of_weak_with_host19
    {vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit}
    {pool token : solana_pubkey.Pubkey} {a : Fin 19 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}
    {exec : Exec6} {writes : Writes6}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (trace : Raw6 writes exec root)
    (h : FeeAntecedent19wH vRt pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n) :
    FeeAntecedent19H vRt pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n := by
  rcases h with ⟨fixed, dataEq, tag, different, verifierPool, verifierToken, unique, laneOwner, pageOwner, markerOwner,
    samePage, markerZero, ⟨shapeV, live⟩, carried, entryData, entryLamports, entryOwner, clones, metadata, sites, tokenId,
    reached, height, topSdk, accepted, topOne, allSuccess, handler⟩
  obtain ⟨inputs, header, marker, plan, fplan, verified, dispatch, append, pub, masterBytes, raw,
    fee, payout, source, _, values, _, _, _, _, _, _, _, _, _, _⟩ :=
    source_values_with_host19_core vRt fixed tag unique markerOwner samePage carried entryData clones tokenId handler
  rcases values with ⟨program, _, _, _, _, _, _, _, operation⟩
  obtain ⟨b, v, c, d, w1, w2, w3, w4, tokenBody, feeBody, ix, masterBytes', entryProgram, keyBytes', shape,
    readOnly, tokenRows, feeRows, wl, wr, wf, wm⟩ :=
    sites inputs header marker plan fplan verified dispatch append source
  have verifierFrame := verifier_frame24 (V19 a) dispatch b v readOnly
  have hpre : root.pre = b := by rw [shape]; rfl
  have ran : exec plan.instruction v = some c := by
    have t := trace
    rw [shape] at t
    unfold Raw6 at t
    simp only [Execution21.Valid, Body19] at t
    obtain ⟨-, ⟨-, ⟨⟨hex, -⟩, -, -⟩, -⟩, -⟩ := t
    simpa [Invoke6] using hex
  have shapeV' : NonNativeShape48 token (v (a 12).key) := by rw [verifierFrame, ← hpre]; exact shapeV
  have live' : Live11 (v (a 12).key) := by rw [verifierFrame, ← hpre]; exact live
  have nn : NonNative3 token (v (a 12).key) :=
    nonNative_of_touch49 rowF (plan.instruction, []) v c _ program ran operation
      (Or.inl ⟨(a 13).key, plan.amount.val, rfl⟩) live' shapeV'
  refine ⟨fixed, dataEq, tag, different, verifierPool, verifierToken, unique, laneOwner, pageOwner, markerOwner,
    samePage, markerZero, ?_, carried, entryData, entryLamports, entryOwner, clones, metadata, sites, tokenId,
    reached, height, topSdk, accepted, topOne, allSuccess, handler⟩
  rw [hpre, ← verifierFrame]; exact nn

/-- Full host-parametric Layer-1 theorem for 19-account SPL fee withdrawal (matching `withdraw_fee_layer1_30`). -/
theorem withdraw_fee_layer1_with_host30
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : FeeAntecedent19H vRt pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n) :
    FeeLayer1Conclusion30H vRt pool token a data slot rent runtime runtimeOut root depth := by
  rcases h with ⟨fixed, dataEq, tag, different, verifierPool, verifierToken, unique, laneOwner, pageOwner, markerOwner,
    samePage, markerZero, nonnative, carried, entryData, entryLamports, entryOwner, clones, metadata, sites, tokenId,
    reached, height, topSdk, accepted, topOne, allSuccess, handler⟩
  obtain ⟨inputs, header, marker, plan, fplan, verified, dispatch, append, pub, masterBytes, raw,
    fee, payout, source, publicEq, values, feeEq, feeValues, plannedF, adj, keyBytes,
    authorityCreate, fauthorityCreate, vaultCreate, writes, invoked⟩ :=
    source_values_with_host19_core vRt fixed tag unique markerOwner samePage carried entryData clones tokenId handler
  rcases values with ⟨program, vaultEq, mint, destination, authority, amount, positive, built, operation⟩
  rcases feeValues with ⟨feePositive, fprogram, fvaultEq, fmint, fdestination, fauthority, famount,
    fpositive, fbuilt, foperation⟩
  obtain ⟨b, v, c, d, w1, w2, w3, w4, tokenBody, feeBody, ix, masterBytes', entryProgram, keyBytes', shape,
    readOnly, tokenRows, feeRows, wl, wr, wf, wm⟩ :=
    sites inputs header marker plan fplan verified dispatch append source
  obtain ⟨reported, returnedBytes, selected, reportedEq, callOk, allocated, returnedDecoded⟩ :=
    verifier_return_with_runtime vRt (V19 a) dispatch verified.authenticated fixed clones invoked
  obtain ⟨vp, keyOf, registered⟩ := dispatch_registered25 pool (V19 a) inputs slot dispatch source.2.2.2.1
  have hDepth : depth = 1#usize := accepted.trans topOne
  have hRootSucc : root.RootSuccess := by
    obtain ⟨_, _, _, _, _, _, rshape⟩ := reached
    rw [rshape] at allSuccess ⊢
    exact allSuccess.1
  have hEndpoints : Endpoints4 pool token [] root := by
    rw [shape]
    simp [Endpoints4, Body19, Execution21.pre, Execution21.post, entryProgram, program, fprogram,
      VerifierInstruction18, selected, different, verifierPool, verifierToken]
  have hNested : Nested4 pool token [] root := by
    rw [shape]
    simp [Nested4, Body19, entryProgram, program, fprogram, VerifierInstruction18, selected, different,
      Ne.symm different, verifierPool, verifierToken]
  have decodedParent := transfer_operation24 _ _ _ _ _ _ _ _ [pool] built
  have decodedParent2 := transfer_operation24 _ _ _ _ _ _ _ _ [pool] fbuilt
  have hScope : Scope4 pool token (a 12).key [] root := by
    rw [shape]
    simp [Scope4, Body19, entryProgram, program, fprogram, VerifierInstruction18, selected, different,
      verifierPool, verifierToken, decodedParent, decodedParent2]
  have verifierFrame := verifier_frame24 (V19 a) dispatch b v readOnly
  have hFrames : Frames4 pool token (a 12).key [] root := by
    obtain ⟨laneLen, pageLen, markerLen, laneRead, pageRead, markerRead,
      laneBounds, rootBounds, filledBounds, markerBounds, writeCalls⟩ :=
      source_write_bounds19 a inputs header verified marker append source.2.2.2.2.2.2.2 writes
    have laneLength := entry_length19 a cells root 2 laneLen carried entryData laneRead
    have pageLength := entry_length19 a cells root 3 pageLen carried entryData pageRead
    have markerLength := entry_length19 a cells root 4 markerLen carried entryData markerRead
    rw [shape] at laneLength pageLength markerLength
    change laneLen.val = (b (a 2).key).copied_data.deref.val.length at laneLength
    change pageLen.val = (b (a 3).key).copied_data.deref.val.length at pageLength
    change markerLen.val = (b (a 4).key).copied_data.deref.val.length at markerLength
    have tokenFrame := tokenRows.1 ⟨rfl, [(a 14).key], v, c, tokenBody, rfl⟩
    have feeFrame := feeRows.1 ⟨rfl, [(a 14).key], c, d, feeBody, rfl⟩
    have laneFrame := tokenFrame (a 2).key (write_accounts_unpassed19 token a 13 (by decide) plan unique built 2 (by decide))
    have pageFrame := tokenFrame (a 3).key (write_accounts_unpassed19 token a 13 (by decide) plan unique built 3 (by decide))
    have markerFrame := tokenFrame (a 4).key (write_accounts_unpassed19 token a 13 (by decide) plan unique built 4 (by decide))
    have laneFrame2 := feeFrame (a 2).key (write_accounts_unpassed19 token a 16 (by decide) fplan unique fbuilt 2 (by decide))
    have pageFrame2 := feeFrame (a 3).key (write_accounts_unpassed19 token a 16 (by decide) fplan unique fbuilt 3 (by decide))
    have markerFrame2 := feeFrame (a 4).key (write_accounts_unpassed19 token a 16 (by decide) fplan unique fbuilt 4 (by decide))
    simp only [Execution21.pre, Execution21.post, ite_true] at laneFrame pageFrame markerFrame laneFrame2 pageFrame2 markerFrame2
    have pageDifferent : (a 3).key ≠ (a 2).key := by
      intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
    have markerLaneDifferent : (a 4).key ≠ (a 2).key := by
      intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
    have markerPageDifferent : (a 4).key ≠ (a 3).key := by
      intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
    have lanePhysical : WriteBounds16 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) d := by
      refine ⟨laneBounds.1, laneBounds.2.1, ?_⟩
      rw [laneFrame2, laneFrame, verifierFrame, ← laneLength]; exact laneBounds.2.2
    have laneRow := wl lanePhysical.1 lanePhysical.2.1 lanePhysical.2.2 writeCalls.1
    have rootPhysical : WriteBounds16 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 := by
      refine ⟨rootBounds.1, rootBounds.2.1, ?_⟩
      rw [laneRow.2.2.2 (a 3).key pageDifferent, pageFrame2, pageFrame, verifierFrame, ← pageLength]; exact rootBounds.2.2
    have rootRow := wr rootPhysical.1 rootPhysical.2.1 rootPhysical.2.2 writeCalls.2.1
    have rootLength := AspisRefine.BorrowFix17.write_preserves_length17 _ _ _ _ _ _ rootPhysical wr writeCalls.2.1
    have filledPhysical : WriteBounds16 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 := by
      refine ⟨filledBounds.1, filledBounds.2.1, ?_⟩
      rw [rootLength, laneRow.2.2.2 (a 3).key pageDifferent, pageFrame2, pageFrame, verifierFrame, ← pageLength]
      exact filledBounds.2.2
    have filledRow := wf filledPhysical.1 filledPhysical.2.1 filledPhysical.2.2 writeCalls.2.2.1
    have markerPhysical : WriteBounds16 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) w3 := by
      refine ⟨markerBounds.1, markerBounds.2.1, ?_⟩
      rw [filledRow.2.2.2 (a 4).key markerPageDifferent, rootRow.2.2.2 (a 4).key markerPageDifferent,
        laneRow.2.2.2 (a 4).key markerLaneDifferent, markerFrame2, markerFrame, verifierFrame, ← markerLength]
      exact markerBounds.2.2
    have laneDifferent : (a 12).key ≠ (a 2).key := by
      intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
    have pageVaultDifferent : (a 12).key ≠ (a 3).key := by
      intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
    have markerVaultDifferent : (a 12).key ≠ (a 4).key := by
      intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
    have fl := (wl lanePhysical.1 lanePhysical.2.1 lanePhysical.2.2 writeCalls.1).2.2.2 (a 12).key laneDifferent
    have fr := (wr rootPhysical.1 rootPhysical.2.1 rootPhysical.2.2 writeCalls.2.1).2.2.2 (a 12).key pageVaultDifferent
    have ff := (wf filledPhysical.1 filledPhysical.2.1 filledPhysical.2.2 writeCalls.2.2.1).2.2.2 (a 12).key pageVaultDifferent
    have fm := (wm markerPhysical.1 markerPhysical.2.1 markerPhysical.2.2 writeCalls.2.2.2).2.2.2 (a 12).key markerVaultDifferent
    rw [shape]
    simp [Frames4, Body19, entryProgram, program, fprogram, VerifierInstruction18, selected, different,
      verifierPool, verifierToken, verifierFrame, fl, fr, ff, fm]
  have hTokenEffects : TokenEffects4 pool token (a 12).key [] root := by
    have domain : NonNative3 token (v (a 12).key) := by
      rw [verifierFrame]
      simpa only [shape, Execution21.pre] using nonnative
    let child := Execution21.call plan.instruction (Settlement18 (V19 a)) [(a 14).key] v c true tokenBody
    have reachedChild : ReachedCall [child] 0 plan.instruction (Settlement18 (V19 a)) child :=
      ⟨rfl, [(a 14).key], v, c, tokenBody, rfl⟩
    obtain ⟨op, observed, raw1⟩ := tokenRows.2.2.1 reachedChild program (a 12).key domain
    have opEq := Option.some.inj (observed.symm.trans operation)
    subst op
    have width := transfer_width16 (a 12).key (a 13).key (a 12).key plan.amount.val (v (a 12).key) (c (a 12).key) raw1
    have domain2 : NonNative3 token (c (a 12).key) :=
      tokenRows.2.2.2 reachedChild program _ _ _ operation (a 12).key domain
    let child2 := Execution21.call fplan.instruction (FeeSettlement19 a) [(a 14).key] c d true feeBody
    have reachedChild2 : ReachedCall [child2] 0 fplan.instruction (FeeSettlement19 a) child2 :=
      ⟨rfl, [(a 14).key], c, d, feeBody, rfl⟩
    obtain ⟨op2, observed2, raw2⟩ := feeRows.2.2 reachedChild2 fprogram (a 12).key domain2
    have opEq2 := Option.some.inj (observed2.symm.trans foperation)
    subst op2
    have width2 := transfer_width16 (a 12).key (a 16).key (a 12).key fplan.amount.val (c (a 12).key) (d (a 12).key) raw2
    rw [shape]
    simpa [TokenEffects4, Body19, entryProgram, program, fprogram, VerifierInstruction18, selected, different,
      verifierPool, verifierToken] using
      And.intro domain (And.intro width (And.intro (show ∃ op, instructionOp3 (plan.instruction, [pool]) = some op ∧
        RawEffect3 op (a 12).key (v (a 12).key) (c (a 12).key) from ⟨_, decodedParent, raw1⟩)
        (And.intro domain2 (And.intro width2 (show ∃ op, instructionOp3 (fplan.instruction, [pool]) = some op ∧
        RawEffect3 op (a 12).key (c (a 12).key) (d (a 12).key) from ⟨_, decodedParent2, raw2⟩)))))
  have hReceipts : scopedReceipts16 token [] root = [(plan.instruction, [pool]), (fplan.instruction, [pool])] := by
    rw [shape]
    simp [scopedReceipts16, Body19, entryProgram, program, fprogram, VerifierInstruction18, selected, different, verifierToken]
  exact ⟨⟨hRootSucc, hEndpoints, hFrames, hNested, hTokenEffects, hScope⟩, hDepth,
    inputs, header, marker, plan, fplan, verified, dispatch, append, pub, masterBytes, raw, fee, payout,
    source, publicEq, program, vaultEq, mint, destination, authority, amount, positive, built,
    decodedParent, feeEq, feePositive, plannedF, adj,
    fprogram, fvaultEq, fmint, fdestination, fauthority, famount, fpositive, fbuilt,
    decodedParent2, hReceipts, keyBytes, authorityCreate, fauthorityCreate, vaultCreate,
    reported, returnedBytes, vp, registered, ⟨selected, keyOf, reportedEq, callOk, rfl, rfl, rfl⟩,
    allocated, returnedDecoded⟩

theorem fee_tag12_with_host58
    {vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit}
    {pool token : solana_pubkey.Pubkey} {a : Fin 19 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}
    (h : FeeAntecedent19H vRt pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ReceiptsTag12_47 token root := by
  obtain ⟨-, -, _, _, _, plan, fplan, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, built, _, _, _, _, _,
    _, _, _, _, _, _, _, fbuilt, _, receipts, _⟩ :=
    withdraw_fee_layer1_with_host30 vRt pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n h
  intro r hr
  have hr0 : r ∈ scopedReceipts16 token [] root := hr
  rw [receipts] at hr0
  rcases List.mem_cons.mp hr0 with rfl | hr1
  · exact head12_of_transferChecked47 token _ _ _ _ plan.amount plan.decimals plan.instruction built
  · have := List.mem_singleton.mp hr1
    subst this
    exact head12_of_transferChecked47 token _ _ _ _ fplan.amount fplan.decimals fplan.instruction fbuilt

theorem fee_step_with_host58
    {vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit}
    {pool token key mint pda : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (a : Fin 19 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (system : solana_pubkey.Pubkey)
    (antecedent : FeeAntecedent19H vRt pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (f : TxFacts41 pool token system root t rss)
    (vault : (a 12).key = key) (init : Initial11 token mint pda initial)
    (writes : Writes6) (exec : Exec6) (trace : Raw6 writes exec root)
    (rules : PoolRules45 token pool root)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token)
    (inv : Inv44 initial key t.1.before) :
    PhysicalTransaction pool token key t rss ∧ Inv44 initial key t.1.after := by
  subst vault
  have l1 := withdraw_fee_layer1_with_host30 vRt pool token a data slot rent runtime runtimeOut cells lamports root
    entryIx depth top n antecedent
  have nonnative := antecedent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have allSuccess := antecedent.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have physical := physical_single18 pool token (a 12).key system root t rss nonnative l1.1 allSuccess
    f.systemDifferent f.preprocess f.committed f.rootEnumeration f.soleRoot f.threading f.receiptAssembly
  refine ⟨physical, ?_⟩
  obtain ⟨⟨-, ph⟩, -, allOK⟩ := physical
  simp only [f.committed, ite_true] at ph
  obtain ⟨-, -, -, roots⟩ := ph
  have rootMem : root ∈ t.2.map Prod.fst := by rw [f.soleRoot]; simp
  obtain ⟨r, hr, hre⟩ := List.mem_map.mp rootMem
  obtain ⟨-, ep, fr, ne, -, -⟩ := roots r hr
  rw [hre] at ep fr ne
  have rootIn : root ∈ t.1.instructions := by rw [f.rootEnumeration, f.soleRoot]; simp
  have ab : AllCallsSucceeded root := allOK f.committed _ rootIn
  have entryInv := inv_entry44 system token (a 12).key initial init.1 t.1 f.preprocess f.systemDifferent inv
  have result := thread_roots44 (Inv44 initial (a 12).key) (fun _ => True) t.1.instructions t.1.entry
    t.1.tentative f.threading (by
      intro e he pre
      have hroot : e = root := by
        rw [f.rootEnumeration, f.soleRoot] at he
        simpa using he
      subst hroot
      exact ⟨trivial, tree47 writes exec pool token (a 12).key mint pda initial init spl _ pool [] ab trace ep
        fr ne (fee_tag12_with_host58 antecedent) rules pre.1 pre.2⟩) entryInv
  have endpoint : t.1.after = t.1.tentative := by simp [Transaction21.after, f.committed]
  rw [endpoint]
  exact result.2

/-! ## 4. Host-Parametric SPL Sequence Class (`TxClassFeeWithHost58`) & Solvency -/

/-- The 5 non-debiting SPL deposit kinds of `Tx49` (none of which calls the terminal host). -/
inductive SplDeposit49 (pool token : solana_pubkey.Pubkey) (t : ObservedTransaction13)
    (rss : List (List Receipt1)) : Type where
  | existingSamePage
      (a : Fin 8 → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
      (system : solana_pubkey.Pubkey)
      (antecedent : AspisRefine.BorrowFix49.Antecedent16w pool token a data rent runtime runtimeOut cells
        lamports root entryIx depth top n)
      (frame : AspisRefine.BorrowFix18m.TokenFrame17m root)
      (facts : TxFacts41 pool token system root t rss) : SplDeposit49 pool token t rss
  | genesisProgramOwned
      (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
      (antecedent : AspisRefine.BorrowFix29.Antecedent29w pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top)
      (frame : AspisRefine.BorrowFix26.CpiFrames26 root)
      (facts : TxFacts41 pool token system root t rss) : SplDeposit49 pool token t rss
  | rolloverProgramOwned
      (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
      (antecedent : AspisRefine.BorrowFix34.Antecedent34w pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top)
      (frame : AspisRefine.BorrowFix26.CpiFrames26 root)
      (facts : TxFacts41 pool token system root t rss) : SplDeposit49 pool token t rss
  | genesisSystemCreated
      (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
      (rows : AdoptedRows41)
      (antecedent : AspisRefine.BorrowFix40G.Antecedent40w pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top)
      (frame : AspisRefine.BorrowFix26.CpiFrames26 root)
      (rowS : AspisRefine.BorrowFix26.SystemBodies26 system root)
      (facts : TxFacts41 pool token system root t rss) : SplDeposit49 pool token t rss
  | rolloverSystemCreated
      (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
      (rows : AdoptedRows41)
      (antecedent : AspisRefine.BorrowFix40R.Antecedent40w pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top)
      (frame : AspisRefine.BorrowFix26.CpiFrames26 root)
      (rowS : AspisRefine.BorrowFix26.SystemBodies26 system root)
      (facts : TxFacts41 pool token system root t rss) : SplDeposit49 pool token t rss

def SplDeposit49.toTx49 {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} : SplDeposit49 pool token t rss → Tx49 pool token t rss
  | .existingSamePage a data rent rt rtOut cells lamports root entryIx depth top n system ant frame f =>
    .existingSamePage a data rent rt rtOut cells lamports root entryIx depth top n system ant frame f
  | .genesisProgramOwned system a data rent rt rtOut cells lamports root entryIx depth top ant frame f =>
    .genesisProgramOwned system a data rent rt rtOut cells lamports root entryIx depth top ant frame f
  | .rolloverProgramOwned system a data rent rt rtOut cells lamports root entryIx depth top ant frame f =>
    .rolloverProgramOwned system a data rent rt rtOut cells lamports root entryIx depth top ant frame f
  | .genesisSystemCreated system a data rent rt rtOut cells lamports root entryIx depth top rows ant frame rowS f =>
    .genesisSystemCreated system a data rent rt rtOut cells lamports root entryIx depth top rows ant frame rowS f
  | .rolloverSystemCreated system a data rent rt rtOut cells lamports root entryIx depth top rows ant frame rowS f =>
    .rolloverSystemCreated system a data rent rt rtOut cells lamports root entryIx depth top rows ant frame rowS f

def SplDeposit49.vault {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} (x : SplDeposit49 pool token t rss) : solana_pubkey.Pubkey :=
  x.toTx49.vault

def SplDeposit49.root {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} (x : SplDeposit49 pool token t rss) : Execution21 :=
  x.toTx49.root

/-- Host-parametric SPL transaction class covering EVERY SPL transaction kind:
- 5 non-debiting deposit kinds (`deposit`),
- 4 non-debiting non-pool / checkpoint / failed / third-party-token kinds (`checkpoint`, `failed`,
  `foreign`, `token`),
- host-parametric 18-account SPL withdrawal (`withdrawalH` via `WithdrawAntecedent18wH vRt`),
- host-parametric 19-account SPL fee withdrawal (`withdrawalFeeH` via `FeeAntecedent19wH vRt`).

ZERO hardcoded `process_pair_forest_terminal_v1` anywhere in this class. -/
inductive TxClassFeeWithHost58
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop where
  | deposit (x : SplDeposit49 pool token t rss) (vault : x.vault = key)
      (writes : Writes6) (exec : Exec6)
      (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
      (trace : Raw6 writes exec x.root)
      (rules : PoolRules45 token pool x.root)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token) :
      TxClassFeeWithHost58 vRt pool token key initial t rss
  | checkpoint (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = true)
      (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
      (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token) (poolToken : pool ≠ token)
      (aborts : ∀ e ∈ t.1.instructions, AllCallsSucceeded e)
      (roots : ∀ r ∈ t.2, ∃ ix infos sg b a s body, r.1 = .call ix infos sg b a s body)
      (poolRoot : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body → ix.program_id = pool)
      (bodyOnly : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ForeignOnly43 pool token body)
      (writes : Writes6) (exec : Exec6) (trace : ∀ r ∈ t.2, Raw6 writes exec r.1)
      (rules : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ForeignRules44 token ix.program_id body) :
      TxClassFeeWithHost58 vRt pool token key initial t rss
  | failed (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = false) (receipts : rss = [])
      (row : FailedTransactionRow43 system t.1)
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token) :
      TxClassFeeWithHost58 vRt pool token key initial t rss
  | foreign (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = true)
      (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
      (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token)
      (aborts : ∀ e ∈ t.1.instructions, AllCallsSucceeded e)
      (roots : ∀ r ∈ t.2, ∃ ix infos sg b a s body, r.1 = .call ix infos sg b a s body)
      (foreignOnly : ∀ r ∈ t.2, ForeignOnly43 pool token r.1)
      (writes : Writes6) (exec : Exec6) (trace : ∀ r ∈ t.2, Raw6 writes exec r.1)
      (rules : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ForeignRules44 token ix.program_id body) :
      TxClassFeeWithHost58 vRt pool token key initial t rss
  | token (system pda : solana_pubkey.Pubkey)
      (canonical : Canonical11 pool pda) (initialization : ∃ mint, Initial11 token mint pda initial)
      (committed : t.1.committed = true)
      (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
      (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token)
      (aborts : ∀ e ∈ t.1.instructions, AllCallsSucceeded e)
      (roots : ∀ r ∈ t.2, ∃ ix infos sg b a s body, r.1 = .call ix infos sg b a s body)
      (noPool : ∀ r ∈ t.2, NoPool44 pool r.1)
      (writes : Writes6) (exec : Exec6) (trace : ∀ r ∈ t.2, Raw6 writes exec r.1)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
      (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
      (rowG : AspisContracts.SPL_LEGACY_EXEC21.freezeThawState49 exec token)
      (rowH : AspisContracts.SPL_LEGACY_EXEC21.frozenOnlyThawClose50 exec token)
      (rules : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        RawRules16 pool token pda initial ix.program_id [] r.1) :
      TxClassFeeWithHost58 vRt pool token key initial t rss
  | withdrawalH
      (a : Fin 18 → solana_account_info.AccountInfo)
      (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
      (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
      (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
      (system : solana_pubkey.Pubkey)
      (antecedent : WithdrawAntecedent18wH vRt pool token a data slot rent runtime runtimeOut
        cells lamports root entryIx depth top n)
      (facts : TxFacts41 pool token system root t rss)
      (vault : (a 12).key = key)
      (writes : Writes6) (exec : Exec6)
      (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
      (trace : Raw6 writes exec root)
      (rules : PoolRules45 token pool root)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token) :
      TxClassFeeWithHost58 vRt pool token key initial t rss
  | withdrawalFeeH
      (a : Fin 19 → solana_account_info.AccountInfo)
      (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
      (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
      (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
      (system : solana_pubkey.Pubkey)
      (antecedent : FeeAntecedent19wH vRt pool token a data slot rent runtime runtimeOut
        cells lamports root entryIx depth top n)
      (facts : TxFacts41 pool token system root t rss)
      (vault : (a 12).key = key)
      (writes : Writes6) (exec : Exec6)
      (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
      (trace : Raw6 writes exec root)
      (rules : PoolRules45 token pool root)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token) :
      TxClassFeeWithHost58 vRt pool token key initial t rss

theorem class_facts_with_host58
    {vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit}
    {pool token key mint pda : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (c : TxClassFeeWithHost58 vRt pool token key initial t rss)
    (init : Initial11 token mint pda initial)
    (inv : Inv44 initial key t.1.before) :
    PhysicalTransactionC50 pool token key t rss ∧ Inv44 initial key t.1.after := by
  cases c with
  | deposit x vault writes exec rowF trace rules spl =>
    exact class_facts58 (TxClass58.old (TxClass51.kind x.toTx49 vault writes exec rowF trace rules spl)) init inv
  | checkpoint system committed rootEnumeration threading receiptAssembly preprocess systemDifferent
      poolToken aborts roots poolRoot bodyOnly writes exec trace rules =>
    exact class_facts58 (TxClass58.checkpoint system committed rootEnumeration threading receiptAssembly
      preprocess systemDifferent poolToken aborts roots poolRoot bodyOnly writes exec trace rules) init inv
  | failed system committed receipts row preprocess systemDifferent =>
    exact class_facts58 (TxClass58.old (TxClass51.failed system committed receipts row preprocess systemDifferent))
      init inv
  | foreign system committed rootEnumeration threading receiptAssembly preprocess systemDifferent
      aborts roots foreignOnly writes exec trace rules =>
    exact class_facts58 (TxClass58.old (TxClass51.foreign system committed rootEnumeration threading
      receiptAssembly preprocess systemDifferent aborts roots foreignOnly writes exec trace rules)) init inv
  | token system pda' canonical initialization committed rootEnumeration threading receiptAssembly
      preprocess systemDifferent aborts roots noPool writes exec trace spl rowF rowG rowH rules =>
    exact class_facts58 (TxClass58.old (TxClass51.token system pda' canonical initialization committed
      rootEnumeration threading receiptAssembly preprocess systemDifferent aborts roots noPool writes
      exec trace spl rowF rowG rowH rules)) init inv
  | withdrawalH a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system
      antecedent f vault writes exec rowF trace rules spl =>
    have r := withdraw_step_with_host58 a data slot rent runtime runtimeOut cells lamports root
      entryIx depth top n system (full_of_weak_with_host18 rowF trace antecedent) f vault init
      writes exec trace rules spl inv
    exact ⟨physical50_of r.1, r.2⟩
  | withdrawalFeeH a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system
      antecedent f vault writes exec rowF trace rules spl =>
    have r := fee_step_with_host58 a data slot rent runtime runtimeOut cells lamports root
      entryIx depth top n system (full_of_weak_with_host19 rowF trace antecedent) f vault init
      writes exec trace rules spl inv
    exact ⟨physical50_of r.1, r.2⟩

theorem physical_seq_with_host58
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (init : Initial11 token mint pda initial)
    (a : PhysicalAccountState) (ts : List ObservedTransaction13) (obs : Observations1)
    (classes : List.Forall₂ (TxClassFeeWithHost58 vRt pool token key initial) ts obs) :
    ∀ b : PhysicalAccountState, Transactions13 ts b a → Inv44 initial key b →
      List.Forall₂ (PhysicalTransactionC50 pool token key) ts obs := by
  induction classes with
  | nil => intro _ _ _; exact List.Forall₂.nil
  | @cons t rs ts' obs' c _ ih =>
    intro b thread inv
    obtain ⟨first, rest⟩ := thread
    have inv' : Inv44 initial key t.1.before := by rw [first]; exact inv
    have r := class_facts_with_host58 c init inv'
    exact List.Forall₂.cons r.1 (ih _ rest r.2)

/-- **Host-Parametric SPL Sequence Solvency (`sequence_solvency_with_host58`)**:
Deterministic SPL physical vault conservation (`SolvencyConclusion4`) for ANY verifier runtime
`vRt : PairForestVerifierRuntimeV1 Unit`. -/
theorem sequence_solvency_with_host58
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState)
    (init : Initial11 token mint pda initial)
    (start : before key = initial)
    (thread : Transactions13 ts before after)
    (classes : List.Forall₂ (TxClassFeeWithHost58 vRt pool token key initial) ts observations) :
    SolvencyConclusion4 pool token key observations before after := by
  have startInv : Inv44 initial key before := by
    refine ⟨by rw [start], ?_⟩
    rw [start]; exact initial_live13 token mint pda initial init
  exact layer2_sequence50 pool token key initial ts observations before after
    (initial_shape51 token mint pda initial init).1 start thread
    (physical_seq_with_host58 vRt pool token key mint pda initial init after ts observations classes before thread startInv)

/-! ## 5. Exact Debit-or-Terminal-Call Extraction (Closing the Pool-Side Half of `SplHostParametricity`) -/

private theorem contribution4_debit_zero_of_not_mem
    (pool token key : solana_pubkey.Pubkey) (r : Receipt1) (h : pool ∉ r.2) :
    (contribution4 pool token key r).2.1 = 0 := by
  unfold contribution4
  split_ifs
  · rfl
  · cases hflow : decodedFlow4 r with
    | none => rfl
    | some v =>
      rcases v with ⟨minted, src, dst, amt⟩
      dsimp only
      split_ifs <;> first | rfl | exact absurd ‹pool ∈ r.2› h

private theorem contribution4_debit_zero_of_dst_eq
    (pool token key : solana_pubkey.Pubkey) (r : Receipt1) (src : solana_pubkey.Pubkey) (amt : Nat)
    (hop : instructionOp3 r = some (.transfer src key amt)) :
    (contribution4 pool token key r).2.1 = 0 := by
  unfold contribution4 decodedFlow4
  rw [hop]
  by_cases hprog : r.1.program_id ≠ token
  · simp [hprog]
  · by_cases hself : src = key
    · simp [hprog, hself]
    · by_cases hmem : pool ∈ r.2
      · simp [hprog, hself, hmem]
      · simp [hprog, hself, hmem]

private theorem scopedReceipts16_foreign_nil
    (pool token : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey) (e : Execution21)
    (hf : ForeignOnly43 pool token e) :
    scopedReceipts16 token anc e = [] := by
  induction e generalizing anc with
  | atom _ _ => rfl
  | seq a b iha ihb =>
    simp only [scopedReceipts16, iha anc hf.1, ihb anc hf.2, List.append_nil]
  | call ix infos sg b a s body ih =>
    simp only [scopedReceipts16]
    split_ifs with hs ht
    · exact absurd ht hf.2.1
    · exact ih (anc ++ [ix.program_id]) hf.2.2
    · rfl

private theorem scopedReceipts16_noPool_not_mem
    (pool token : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey) (e : Execution21)
    (hanc : pool ∉ anc) (hnp : NoPool44 pool e) :
    ∀ r ∈ scopedReceipts16 token anc e, pool ∉ r.2 := by
  induction e generalizing anc with
  | atom _ _ => intro _ hr; cases hr
  | seq a b iha ihb =>
    intro r hr
    simp only [scopedReceipts16, List.mem_append] at hr
    rcases hr with ha | hb
    · exact iha anc hanc hnp.1 r ha
    · exact ihb anc hanc hnp.2 r hb
  | call ix infos sg b a s body ih =>
    intro r hr
    simp only [scopedReceipts16] at hr
    split_ifs at hr with hs ht
    · simp only [List.mem_singleton] at hr
      subst hr; exact hanc
    · have hne : ix.program_id ≠ pool := hnp.1
      have hanc' : pool ∉ anc ++ [ix.program_id] := by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hanc, Ne.symm hne⟩
      exact ih (anc ++ [ix.program_id]) hanc' hnp.2 r hr
    · cases hr

private theorem debits16_eq_zero_of_all
    (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1)
    (h : ∀ r ∈ rs, (contribution4 pool token key r).2.1 = 0) :
    debits16 pool token key rs = 0 := by
  unfold debits16
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, List.sum_cons, h r (List.mem_cons_self ..), Nat.zero_add]
    exact ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

private theorem debits16_flatten_eq_zero
    (pool token key : solana_pubkey.Pubkey) (rss : List (List Receipt1))
    (h : ∀ rs ∈ rss, ∀ r ∈ rs, (contribution4 pool token key r).2.1 = 0) :
    debits16 pool token key rss.flatten = 0 := by
  apply debits16_eq_zero_of_all
  intro r hr
  obtain ⟨rs, hrs, hr'⟩ := List.mem_flatten.mp hr
  exact h rs hrs r hr'

theorem rss_of_soleRoot
    (token : solana_pubkey.Pubkey) (root : Execution21)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (hSole : t.2.map Prod.fst = [root])
    (hAsm : rss = t.2.map (fun r => scopedReceipts16 token [] r.1)) :
    rss.flatten = scopedReceipts16 token [] root := by
  cases h2 : t.2 with
  | nil => rw [h2] at hSole; cases hSole
  | cons p rest =>
    rw [h2] at hSole
    cases rest with
    | cons _ _ => simp at hSole
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hSole
      rw [hAsm, h2, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, hSole]

theorem contribution4_pool_debit_eq
    (pool token key dst : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction) (amt : Nat)
    (hProg : ix.program_id = token)
    (hNe : key ≠ dst)
    (hOp : instructionOp3 (ix, [pool]) = some (.transfer key dst amt)) :
    (contribution4 pool token key (ix, [pool])).2.1 = amt := by
  unfold contribution4 decodedFlow4
  rw [hOp]
  have hProg' : ¬ ix.program_id ≠ token := not_not.mpr hProg
  have hNe' : ¬ (some key = some dst) := fun h => hNe (Option.some.inj h)
  simp [hProg', hNe']

/-- Pure Pool-side (`AspisX2`-only) debit-or-terminal characterization for one transaction in
`TxClassFeeWithHost58 vRt`:
EITHER `debits16 pool token key rss.flatten = 0`,
OR there is a successful `process_pair_forest_terminal_with_host_v1 solana (hostOfVerifierRuntime vRt)`
execution whose loaded request is `.Withdrawal pub_pool` and whose exact SPL vault debit equals
`pub_pool.amount.val * unit.val` (withdrawal) or
`pub_pool.amount.val * unit.val + pub_pool.fee_amount.val * funit.val` (fee withdrawal),
with `0 < debits16 pool token key rss.flatten`. -/
def SplTxDebitOrHostTerminal
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token key : solana_pubkey.Pubkey)
    (rss : List (List Receipt1)) : Prop :=
  debits16 pool token key rss.flatten = 0 ∨
  ∃ (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent)
    (rt rtOut : processor.SolanaPoolCpiRuntimeV1)
    (inputs : pair_forest.TerminalInputsV1)
    (pub_pool : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (unit : U64),
    pair_forest.process_pair_forest_terminal_with_host_v1 solana (hostOfVerifierRuntime vRt)
      pool accounts data slot rent rt () = .ok (.Ok (), rtOut, ()) ∧
    pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
    inputs.request.public = .Withdrawal pub_pool ∧
    0 < debits16 pool token key rss.flatten ∧
    (debits16 pool token key rss.flatten = pub_pool.amount.val * unit.val ∨
     ∃ funit : U64,
       debits16 pool token key rss.flatten =
         pub_pool.amount.val * unit.val + pub_pool.fee_amount.val * funit.val)

theorem spl_deposit49_debit_zero
    {pool token key : solana_pubkey.Pubkey} {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (x : SplDeposit49 pool token t rss) (hVault : x.vault = key)
    (writes : Writes6) (exec : Exec6)
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (trace : Raw6 writes exec x.root) :
    debits16 pool token key rss.flatten = 0 := by
  cases x with
  | existingSamePage a data rent rt rtOut cells lamports root entryIx depth top n system ant frame f =>
    simp only [SplDeposit49.vault, SplDeposit49.toTx49, Tx49.vault] at hVault; subst hVault
    have hFull := AspisRefine.BorrowFix49.full_of_weak16 rowF trace ant
    obtain ⟨_, _, _, _, plan, _, _, _, _, _, _, _, _, hBuilt, hRec, _⟩ :=
      AspisRefine.BorrowFix18m.deposit_layer1_17m pool token a data rent rt rtOut cells lamports root
        entryIx depth top n hFull frame
    obtain ⟨amt, hOp⟩ := AspisRefine.BorrowFix16.transfer_class16 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals plan.instruction [pool] hBuilt
    rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
    unfold debits16
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact contribution4_debit_zero_of_dst_eq pool token (a 6).key (plan.instruction, [pool]) (a 4).key amt hOp
  | genesisProgramOwned system a data rent rt rtOut cells lamports root entryIx depth top ant frame f =>
    simp only [SplDeposit49.vault, SplDeposit49.toTx49, Tx49.vault] at hVault; subst hVault
    have hFull := AspisRefine.BorrowFix29.full_of_weak29 rowF trace ant
    obtain ⟨_, _, _, _, _, plan, _, _, _, _, _, _, _, _, hBuilt, hRec, _⟩ :=
      AspisRefine.BorrowFix29.deposit_layer1_29 pool token system a data rent rt rtOut cells lamports root
        entryIx depth top hFull frame
    obtain ⟨amt, hOp⟩ := AspisRefine.BorrowFix16.transfer_class16 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals plan.instruction [pool] hBuilt
    rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
    unfold debits16
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact contribution4_debit_zero_of_dst_eq pool token (a 6).key (plan.instruction, [pool]) (a 4).key amt hOp
  | rolloverProgramOwned system a data rent rt rtOut cells lamports root entryIx depth top ant frame f =>
    simp only [SplDeposit49.vault, SplDeposit49.toTx49, Tx49.vault] at hVault; subst hVault
    have hFull := AspisRefine.BorrowFix34.full_of_weak34 rowF trace ant
    obtain ⟨_, _, _, _, _, plan, _, _, _, _, _, _, _, _, hBuilt, hRec, _⟩ :=
      AspisRefine.BorrowFix34.deposit_layer1_34 pool token system a data rent rt rtOut cells lamports root
        entryIx depth top hFull frame
    obtain ⟨amt, hOp⟩ := AspisRefine.BorrowFix16.transfer_class16 token (a 5).key (a 4).key (a 7).key (a 6).key
      plan.amount plan.decimals plan.instruction [pool] hBuilt
    rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
    unfold debits16
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact contribution4_debit_zero_of_dst_eq pool token (a 7).key (plan.instruction, [pool]) (a 5).key amt hOp
  | genesisSystemCreated system a data rent rt rtOut cells lamports root entryIx depth top rows ant frame rowS f =>
    simp only [SplDeposit49.vault, SplDeposit49.toTx49, Tx49.vault] at hVault; subst hVault
    have hFull := AspisRefine.BorrowFix40G.full_of_weak40 rows.poolSystemTokenDistinct rows.systemMetas33
      rowS rowF trace ant
    obtain ⟨_, _, _, _, _, plan, _, _, _, _, _, _, _, _, hBuilt, hRec, _⟩ :=
      AspisRefine.BorrowFix40G.deposit_layer1_40_genesis pool token system a data rent rt rtOut cells
        lamports root entryIx depth top rows.poolSystemTokenDistinct rows.systemMetas33 hFull frame rowS
    obtain ⟨amt, hOp⟩ := AspisRefine.BorrowFix16.transfer_class16 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals plan.instruction [pool] hBuilt
    rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
    unfold debits16
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact contribution4_debit_zero_of_dst_eq pool token (a 6).key (plan.instruction, [pool]) (a 4).key amt hOp
  | rolloverSystemCreated system a data rent rt rtOut cells lamports root entryIx depth top rows ant frame rowS f =>
    simp only [SplDeposit49.vault, SplDeposit49.toTx49, Tx49.vault] at hVault; subst hVault
    have hFull := AspisRefine.BorrowFix40R.full_of_weak40 rows.poolSystemTokenDistinct rows.systemMetas33
      rowS rowF trace ant
    have hB := AspisRefine.BorrowFix40R.antecedentB40_of40 rows.poolSystemTokenDistinct rows.systemMetas33 hFull
    obtain ⟨_, _, _, _, _, plan, _, _, _, _, _, _, _, _, hBuilt, hRec, _⟩ :=
      AspisRefine.BorrowFix40R.deposit_layer1_40 pool token system a data rent rt rtOut cells
        lamports root entryIx depth top rows.poolSystemTokenDistinct hB frame rowS
    obtain ⟨amt, hOp⟩ := AspisRefine.BorrowFix16.transfer_class16 token (a 5).key (a 4).key (a 7).key (a 6).key
      plan.amount plan.decimals plan.instruction [pool] hBuilt
    rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
    unfold debits16
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact contribution4_debit_zero_of_dst_eq pool token (a 7).key (plan.instruction, [pool]) (a 5).key amt hOp

theorem txClass_with_host_debit_or_terminal
    {vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit}
    {pool token key : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (hCls : TxClassFeeWithHost58 vRt pool token key initial t rss) :
    SplTxDebitOrHostTerminal vRt pool token key rss := by
  cases hCls with
  | deposit x vault writes exec rowF trace _ _ =>
    exact Or.inl (spl_deposit49_debit_zero x vault writes exec rowF trace)
  | checkpoint _ _ _ _ hAsm _ _ hPoolTok _ hRoots hPoolRoot hBodyOnly _ _ _ _ =>
    left
    apply debits16_flatten_eq_zero
    intro rs hrs
    rw [hAsm] at hrs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrs
    obtain ⟨ix, infos, sg, b, a, s, body, hEq⟩ := hRoots r hr
    have hIsPool := hPoolRoot r hr ix infos sg b a s body hEq
    have hFO := hBodyOnly r hr ix infos sg b a s body hEq
    rw [hEq]
    simp only [scopedReceipts16]
    split_ifs with hs ht
    · exact absurd (hIsPool.symm.trans ht) hPoolTok
    · rw [scopedReceipts16_foreign_nil pool token _ body hFO]; intro _ h; cases h
    · intro _ h; cases h
  | failed _ _ hRec _ _ _ =>
    left; rw [hRec]; rfl
  | foreign _ _ _ _ hAsm _ _ _ _ hForeignOnly _ _ _ _ =>
    left
    apply debits16_flatten_eq_zero
    intro rs hrs
    rw [hAsm] at hrs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrs
    rw [scopedReceipts16_foreign_nil pool token [] r.1 (hForeignOnly r hr)]
    intro _ h; cases h
  | token _ _ _ _ _ _ _ hAsm _ _ _ _ hNoPool _ _ _ _ _ _ _ _ =>
    left
    apply debits16_flatten_eq_zero
    intro rs hrs
    rw [hAsm] at hrs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrs
    intro rec hrec
    exact contribution4_debit_zero_of_not_mem pool token key rec
      (scopedReceipts16_noPool_not_mem pool token [] r.1 (by simp) (hNoPool r hr) rec hrec)
  | withdrawalH a data slot rent rt rtOut cells lamports root entryIx depth top n system
      ant f hVault writes exec rowF trace _ _ =>
    subst hVault
    have hFull := full_of_weak_with_host18 rowF trace ant
    have hEntry := hFull.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hL1 := withdraw_layer1_with_host25 vRt pool token a data slot rent rt rtOut cells lamports
      root entryIx depth top n hFull
    obtain ⟨_, _, inputs, _, _, plan, _, _, _, pub_pool, _, hSrc, hPub, hProg, _, _, _, _,
      ⟨unit, _, hAmtEq⟩, hPos, _, hOp, hRec, _⟩ := hL1
    have hInj : Function.Injective (fun i : Fin 18 => (a i).key) := hFull.2.2.2.2.2.2.1
    have hNe : (a 12).key ≠ (a 13).key := fun heq => absurd (hInj heq) (by decide)
    have hDebEq : debits16 pool token (a 12).key rss.flatten = plan.amount.val := by
      rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
      unfold debits16
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact contribution4_pool_debit_eq pool token (a 12).key (a 13).key plan.instruction plan.amount.val
        hProg hNe hOp
    right
    refine ⟨Entry18 a, data, slot, rent, rt, rtOut, inputs, pub_pool, unit, hEntry, hSrc.1, hPub,
      by rw [hDebEq]; exact hPos, Or.inl (hDebEq.trans hAmtEq)⟩
  | withdrawalFeeH a data slot rent rt rtOut cells lamports root entryIx depth top n system
      ant f hVault writes exec rowF trace _ _ =>
    subst hVault
    have hFull := full_of_weak_with_host19 rowF trace ant
    have hEntry := hFull.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hL1 := withdraw_fee_layer1_with_host30 vRt pool token a data slot rent rt rtOut cells lamports
      root entryIx depth top n hFull
    obtain ⟨_, _, inputs, _, _, plan, fplan, _, _, _, pub_pool, _, _, fee, _, hSrc, hPub,
      hProg, _, _, _, _, ⟨unit, _, hAmtEq⟩, hPos, _, hOp, hFeeEq, _, _, _,
      hfProg, _, _, _, _, ⟨funit, _, hfAmtEq⟩, hfPos, _, hfOp, hRec, _⟩ := hL1
    have hInj : Function.Injective (fun i : Fin 19 => (a i).key) := hFull.2.2.2.2.2.2.1
    have hNe13 : (a 12).key ≠ (a 13).key := fun heq => absurd (hInj heq) (by decide)
    have hNe16 : (a 12).key ≠ (a 16).key := fun heq => absurd (hInj heq) (by decide)
    have hFeeVal : fee = pub_pool.fee_amount := by
      unfold pair_forest.terminal_fee_v1 at hFeeEq
      rw [hPub] at hFeeEq
      exact (Prod.mk.inj (Result.ok_injective hFeeEq)).1.symm
    have hDebEq : debits16 pool token (a 12).key rss.flatten = plan.amount.val + fplan.amount.val := by
      rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
      unfold debits16
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [contribution4_pool_debit_eq pool token (a 12).key (a 13).key plan.instruction plan.amount.val
          hProg hNe13 hOp,
        contribution4_pool_debit_eq pool token (a 12).key (a 16).key fplan.instruction fplan.amount.val
          hfProg hNe16 hfOp]
    right
    refine ⟨Entry19 a, data, slot, rent, rt, rtOut, inputs, pub_pool, unit, hEntry, hSrc.1, hPub,
      by rw [hDebEq]; omega, Or.inr ⟨funit, by rw [hDebEq, hAmtEq, hfAmtEq, hFeeVal]⟩⟩

/-- **Pool-Side Half of `SplHostParametricity` (CLOSED)**:
For ANY `vRt : PairForestVerifierRuntimeV1 Unit`, any SPL sequence in `TxClassFeeWithHost58 vRt`
satisfies BOTH deterministic SPL physical vault conservation (`SolvencyConclusion4`) AND
per-transaction `SplTxDebitOrHostTerminal vRt` (either zero debit, or a successful
`process_pair_forest_terminal_with_host_v1 solana (hostOfVerifierRuntime vRt)` execution matching
the exact SPL token debit). -/
theorem spl_host_parametricity_pool_half
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (ts : List ObservedTransaction13)
    (observations : Observations1)
    (before after : PhysicalAccountState)
    (init : Initial11 token mint pda initial)
    (start : before key = initial)
    (thread : Transactions13 ts before after)
    (classes : List.Forall₂ (TxClassFeeWithHost58 vRt pool token key initial) ts observations) :
    SolvencyConclusion4 pool token key observations before after ∧
    List.Forall₂ (fun _ rss => SplTxDebitOrHostTerminal vRt pool token key rss) ts observations :=
  ⟨sequence_solvency_with_host58 vRt pool token key mint pda initial ts observations before after
    init start thread classes,
   classes.imp fun _ _ hCls => txClass_with_host_debit_or_terminal hCls⟩

#check @host_dispatch_with_runtime
#check @verifier_return_with_runtime
#check @source_sites_unique_with_host18
#check @source_sites_unique_with_host19
#check @full_of_weak_with_host18
#check @withdraw_layer1_with_host25
#check @withdraw_step_with_host58
#check @full_of_weak_with_host19
#check @withdraw_fee_layer1_with_host30
#check @fee_step_with_host58
#check @sequence_solvency_with_host58
#check @txClass_with_host_debit_or_terminal
#check @spl_host_parametricity_pool_half

end AspisE2E.SplHost
end
