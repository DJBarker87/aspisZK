import E2ESplTheoremA5
import E2ETheoremA5ConditionalNonVacuity

/-!
# E2ESplNonVacuity — Conditional & Structural Non-Vacuity for SPL Token End-to-End Soundness

Constructs a concrete 7-round SPL Token pool history from genesis (`s0_devnetDeploy ks infra`)
with:
- Round 0 (`AS8I`): SPL pool initialization (`SourceStartClean`), initializing `ks.master`, 8 lanes,
  and the 165-byte Tokenkeg-owned SPL vault `sv.vaultKey = ks.vault` (`SplVaultShape token sv`);
- Round 1 (`AS8D`): SPL Token deposit crediting `sv.vaultKey` via `TransferChecked`
  (`splVaultAmount` strictly increases);
- Round 2 (`AS8C`): Checkpoint 0;
- Round 3 (`ASPU`): gated non-Pool proof upload preserving `sv.vaultKey` identically;
- Round 4 (`ASQ8`): valid SPL Token withdrawal (`is_native = false`, signed `TransferChecked`)
  committing at `H0`, recording `nWdr ∈ committedNullifiersForMaster`, preserving `SplVaultShape`,
  and **PROVED** to strictly debit `sv.vaultKey` (`splVaultAmount` decreases with `splPaid`);
- Round 5 (`cDbl`): derived 208-byte occupied-marker double spend replaying `nWdr`, **PROVED**
  (not assumed) to pass the `i != 208` length guard, return `NullifierAlreadyConsumed`, reject under
  both `oracleSpec dc lc H` (for all `H`) and `processTraceAt7S solanaSpec`, fail (`committed = false`),
  and leave `splVaultAmount` unchanged;
- Round 6 (`cForged`): fresh-nullifier / unoccupied-marker `"ASQ8"` forgery carrying Round-3
  uploaded `forgedProof55815`, **PROVED** to reach the verifier CPI and reject via
  `verify_unobserved` under both `oracleSpec dc lc H` (all `H`) and `solanaSpec` +
  `CpiReturnDataAttributionRow`, leaving `splVaultAmount` unchanged.

Follows the owner's 18 Dec 2026 rule: the payout branch uses ONE named concrete-history hypothesis
`ValidSplWithdrawalExecutes` (strictly zero completeness rows, zero `ProgReadsBounded`, zero
universal quantifiers). Also proves unconditional non-vacuous joint satisfiability of all five
narrowed ADOPTED (owner, 20 Dec 2026) SPL runtime rows (`SPL-R1`..`SPL-R5`) in
`spl_rows_jointly_satisfiable_unconditional` (fixing AUDIT-SPL SPL-F4).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.Spl

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.NativeSol AspisRefine.BorrowFix43
open AspisRefine.BorrowFix12 (Lane12)
open AspisRefine.State.Log5 AspisRefine.State.MarkerFold33.PortS
open AspisSequenceInvariants.PoolSeq4 AspisSequenceInvariants.PoolSeq4.PortS
open AspisSequenceInvariants.PoolSeq58V3 (NullifierWords)
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G1.DriverWork
open AspisE2E.PortH.G2 AspisE2E.PortH.G3 AspisE2E.PortH.G4 AspisE2E.PortH.L5
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime AspisE2E.PortH.NonVacuity
open AspisE2E.DriverReplay (project)
open AspisE2E.Bounded
open AspisE2E.Adopted20261219
open AspisE2E.TheoremA AspisE2E.TheoremB4
open AspisE2E.PoolExecWitness AspisE2E.TheoremA4WitnessV6
open AspisE2E.PreGenesisWitnessV7
open AspisE2E.PayoutWitnessV9
open AspisE2E.ValidWithdrawal
open AspisE2E.ConditionalLayoutBridge
open AspisE2E.ConditionalDoubleSpend
open AspisE2E.ConditionalForgery
open AspisE2E.TheoremA5ConditionalNonVacuity
open AspisE2E.TheoremB5.NonVacuityA4 (emptyVec5)

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Positive Base-Unit Scaling and SPL Withdrawal Characterization -/

/-- Every decimals value accepted by `vault.value_unit_from_decimals` produces a strictly positive
scaling unit (`1 ≤ unit ≤ 10^10`). -/
theorem value_unit_from_decimals_pos (d : U8) (unit : U64)
    (h : vault.value_unit_from_decimals d = .ok (.Ok unit)) :
    0 < unit.val := by
  unfold vault.value_unit_from_decimals at h
  split at h
  all_goals first
    | (have hEq := core.result.Result.Ok.inj (Result.ok_injective h); subst hEq; decide)
    | (obtain ⟨_, _, hErr⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective hErr)

private theorem plan_terminal_withdrawal_false_rent_indep
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (r1 r2 : solana_rent.Rent) :
    pair_forest.plan_terminal_withdrawal_v1 program accounts masterAcc master request start hints false r1 =
    pair_forest.plan_terminal_withdrawal_v1 program accounts masterAcc master request start hints false r2 := by
  unfold pair_forest.plan_terminal_withdrawal_v1
  cases request.public <;> simp

private theorem usize_wrapping_add_small_nv (x y : Usize) (h : x.val + y.val < 2 ^ 32) :
    (Std.Usize.wrapping_add x y).val = x.val + y.val := by
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have hSize : 2 ^ 32 ≤ UScalar.size .Usize := by
    simp only [UScalar.size_def, UScalarTy.numBits]
    rcases System.Platform.numBits_eq with hB | hB <;> simp [hB]
  omega

private theorem range_slice_index_nv
    (accounts tokens : Slice solana_account_info.AccountInfo)
    (start stop i : Usize) (acc : solana_account_info.AccountInfo)
    (hRange : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo) accounts
      { start := start, «end» := stop } = .ok tokens)
    (hIdx : Slice.index_usize tokens i = .ok acc)
    (hSmall : start.val + i.val < 2 ^ 32) :
    Slice.index_usize accounts (Std.Usize.wrapping_add start i) = .ok acc := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hRange
  split at hRange
  · rename_i hCond
    have hTokEq := (Result.ok_injective hRange).symm
    subst tokens
    have hStartLe : start.val ≤ stop.val := hCond.1
    have hStopLe : stop.val ≤ accounts.val.length := hCond.2
    have hListLen : (accounts.val.slice start.val stop.val).length = stop.val - start.val := by
      simp only [List.slice, List.length_take, List.length_drop]; omega
    simp only [Slice.index_usize] at hIdx ⊢
    cases hQ : (Slice.from (accounts.val.slice start.val stop.val) (by
        have hM : accounts.val.length ≤ Usize.max := accounts.property; omega))[i]? with
    | none => rw [hQ] at hIdx; exact False.elim (by have := congrArg Result.match hIdx; simp at this)
    | some x =>
      rw [hQ] at hIdx
      have hXEq : x = acc := Result.ok_injective hIdx
      subst hXEq
      have hGetOpt : (accounts.val.slice start.val stop.val)[i.val]? = some x := by
        simpa [Slice.getElem?_Usize_eq, Slice.from_val] using hQ
      have hiLt : i.val < (accounts.val.slice start.val stop.val).length := by
        by_contra hGe
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at hGetOpt
        cases hGetOpt
      have hAddVal := usize_wrapping_add_small_nv start i hSmall
      have hInB : (Std.Usize.wrapping_add start i).val < accounts.val.length := by omega
      have hGet : accounts.val[(Std.Usize.wrapping_add start i).val]? = some x := by
        rw [List.getElem?_eq_getElem hInB]
        rw [List.getElem?_eq_getElem hiLt] at hGetOpt
        have hValEq := Option.some.inj hGetOpt
        rw [← hValEq]
        congr 1
        simp only [List.slice, List.getElem_take, List.getElem_drop]
        congr 1
      have hAccQ : accounts[Std.Usize.wrapping_add start i]? = some x := by
        simpa [Slice.getElem?_Usize_eq] using hGet
      rw [hAccQ]
  · exact False.elim (by have := congrArg Result.match hRange; simp at this)

private theorem plan_fee_false_not_native
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal : Bool) (nf : vault.NativeWithdrawalTransferPlanV1) (rent : solana_rent.Rent)
    (h : pair_forest.plan_terminal_fee_v1 program accounts masterAcc master request start hints
      withdrawal false rent = .ok (.Ok (.Native nf))) :
    False := by
  unfold pair_forest.plan_terminal_fee_v1 at h
  simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, bind_ok] at h
  accepted_steps h

private theorem plan_fee_after_not_native_of_false
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal hasFee : Bool)
    (wp : vault.LegacyWithdrawalTransferPlanV1)
    (nf : vault.NativeWithdrawalTransferPlanV1) (rent : solana_rent.Rent)
    (h : pair_forest.plan_terminal_fee_after_withdrawal_v1 program accounts masterAcc master
      request start hints withdrawal hasFee false (some (.Spl wp)) rent = .ok (.Ok (some (.Native nf)))) :
    False := by
  unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at h
  cases hasFee with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases core.result.Result.Ok.inj (Result.ok_injective h)
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rFee, hFee, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases rFee with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      accepted_steps h
    | Ok raw =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      cases raw with
      | Native np => exact plan_fee_false_not_native program accounts masterAcc master request start hints withdrawal np rent hFee
      | Spl sp =>
        dsimp only at h
        cases hs : U64.checked_sub sp.vault_before wp.amount with
        | none => simp only [hs, Aeneas.Std.lift, bind_ok] at h; accepted_steps h
        | some vb =>
          simp only [hs, Aeneas.Std.lift, bind_ok] at h
          cases ht : U64.checked_sub vb sp.amount with
          | none => simp only [ht] at h; accepted_steps h
          | some va =>
            simp only [ht] at h
            have hEq := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective h))
            cases hEq

/-- Concrete SPL withdrawal predicate (SPL analogue of `IsNativeVaultWithdrawal9`):
`cWdr` loads `inputs` with `is_native_sol_identity_v1 = .ok false`, plans an SPL withdrawal
`some (.Spl wp)` targeting `sv.vaultKey`, and `envRent` matches `cWdr.rent`. -/
def IsSplVaultWithdrawal (pool : solana_pubkey.Pubkey) (sv : SplVaultSpec)
    (env : InvocationSyscalls7) (cWdr : TerminalCall Unit) : Prop :=
  env.rent = .ok (.Ok cWdr.rent) ∧
  ∃ (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (masterAcc : solana_account_info.AccountInfo)
    (wp : vault.LegacyWithdrawalTransferPlanV1),
    pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputs) ∧
    vault.is_native_sol_identity_v1 inputs.master.identity = .ok false ∧
    pair_forest.plan_pair_forest_spend_layout_v1 pool cWdr.accounts
      inputs.lane inputs.withdrawal inputs.has_fee false inputs.hints = .ok (.Ok layout) ∧
    Slice.index_usize cWdr.accounts 0#usize = .ok masterAcc ∧
    pair_forest.plan_terminal_withdrawal_v1 pool cWdr.accounts masterAcc inputs.master
      inputs.request layout.token_start inputs.hints false cWdr.rent = .ok (.Ok (some (.Spl wp))) ∧
    wp.vault = sv.vaultKey

/-! ## 2. Exact Statement of `ValidSplWithdrawalExecutes` (Owner 18 Dec 2026 Rule) -/

/-- **ONE Named Conditional Non-Vacuity Hypothesis for SPL (`ValidSplWithdrawalExecutes`)**
(Owner decision 18 Dec 2026; strictly ZERO completeness rows, ZERO `ProgReadsBounded`,
ZERO universal quantifiers over oracles, keys, or states).

States ONLY concrete execution facts about ONE devnet-ordered SPL Token lifecycle history
`[cInit ("AS8I" SPL init), cDep ("AS8D" SPL deposit), cCkpt ("AS8C"), uploadProofsCall ("ASPU"),
cWdr ("ASQ8" SPL withdrawal), cDbl (derived 208-byte occupied-marker replay), cForged (fresh-marker
"ASQ8" forgery reaching verifier CPI with forgedProof55815)]` from `s0_devnetDeploy ks infra`
at ONE fixed oracle `H0`. -/
def ValidSplWithdrawalExecutes
    (dc : DataCells) (lc : LamportCells)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (H0 : Bytes → State)
    (sv : SplVaultSpec)
    (cInit cDep cCkpt cWdr cForged : TerminalCall Unit) : Prop :=
  let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
  let deployState := s0_devnetDeploy ks infra
  let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
    rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
  let step0 := stepTx pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, []⟩
  let step1 := stepTx pool runner step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, []⟩
  let step2 := stepTx pool runner step1.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H0, []⟩
  let step3 := stepTx pool runner step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩
  let step4 := stepTx pool runner step3.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, []⟩
  -- 0. Concrete SPL vault key binding and Solana genesis preconditions (ZERO assumed `Initial11`,
  --    ZERO assumed `Canonical11`, ZERO assumed `SplVaultSpecValid`, ZERO assumed `SplVaultShape` —
  --    all of those are PROVED from `AS8I` via `E2ESplGenesisBridge` + `as8i_pre_genesis_discharges_vault_spec_and_shape`!):
  sv.vaultKey = ks.vault ∧
  (cInit.accounts.val.length = 14 ∧
   (deployState sv.authority).copied_owner = system ∧
   sv.authority ≠ system ∧
   (∀ inc, SOLANA_INCINERATOR_ID = .ok inc → sv.authority ≠ inc)) ∧
  -- 1–4. Round 0 (`AS8I` 14-account SPL pool initialization creating `ks.master` and 165-byte SPL vault):
  cInit.pool = pool ∧
  cInit.data.val.take 4 = magicAS8I_cond ∧
  (∃ mInitAcc mintInitAcc vaultInitAcc aBump,
    Slice.index_usize cInit.accounts 0#usize = .ok mInitAcc ∧
    Slice.index_usize cInit.accounts 9#usize = .ok mintInitAcc ∧
    Slice.index_usize cInit.accounts 10#usize = .ok vaultInitAcc ∧
    mInitAcc.key = ks.master ∧
    mintInitAcc.key = sv.mint ∧
    vaultInitAcc.key = sv.vaultKey ∧
    vault.pool_v1_vault_authority_address pool mInitAcc.key = .ok (sv.authority, aBump)) ∧
  (∃ logInit, processTraceAt7S solanaSpec (envOf H0 cInit.data) pool cInit.accounts cInit.data [] = .ok (.Ok (), logInit)) ∧
  sv.initial = step0.2 sv.vaultKey ∧
  -- 5–8. Round 1 (`AS8D` SPL Token deposit crediting `sv.vaultKey` via `TransferChecked`):
  cDep.pool = pool ∧
  cDep.data.val.take 4 = magicAS8D_cond ∧
  (∃ logDep, processTraceAt7S solanaSpec (envOf H0 cDep.data) pool cDep.accounts cDep.data [] = .ok (.Ok (), logDep)) ∧
  splVaultAmount (step0.2 sv.vaultKey) < splVaultAmount (step1.2 sv.vaultKey) ∧
  -- 9–11. Round 2 (`AS8C` checkpoint 0):
  cCkpt.pool = pool ∧
  cCkpt.data.val.take 4 = magicAS8C_cond ∧
  (∃ logCkpt, processTraceAt7S solanaSpec (envOf H0 cCkpt.data) pool cCkpt.accounts cCkpt.data [] = .ok (.Ok (), logCkpt)) ∧
  -- 12. Post-`AS8I`/`AS8D`/`AS8C` SPL vault holds positive token balance (its `SplVaultShape` is PROVED, not assumed),
  --     and proof buffers are still uninitialized System-owned before Round-3 upload:
  (0 < splVaultAmount (step2.2 sv.vaultKey) ∧
   (step2.2 infra.proofKey).copied_owner = system ∧
   (step2.2 infra.proofKey).copied_data = emptyVec5 ∧
   (step2.2 infra.forgedProofKey).copied_owner = system ∧
   (step2.2 infra.forgedProofKey).copied_data = emptyVec5) ∧
  -- 13–18. Round 4 (valid SPL Token `ASQ8` withdrawal at fixed oracle `H0`):
  cWdr.pool = pool ∧
  hasTerminalMagic cWdr.data ∧
  (∃ mWdrAcc, Slice.index_usize cWdr.accounts 0#usize = .ok mWdrAcc ∧ mWdrAcc.key = ks.master) ∧
  IsSplVaultWithdrawal pool sv (envOf H0 cWdr.data) cWdr ∧
  (∃ logWdr, processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr)) ∧
  terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true ∧
  -- 19. Round 5 (concrete-history `AccountInfo.data` cell alignment for the post-payout 208-byte marker in `step4.2`):
  (∃ (inputsWdr : pair_forest.TerminalInputsV1) (is_nativeWdr : Bool)
     (layoutWdr : pair_forest.PairForestSpendLayoutV1)
     (maWdr : solana_account_info.AccountInfo)
     (postMarkerCell : AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell (Slice U8))),
    pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
    vault.is_native_sol_identity_v1 inputsWdr.master.identity = .ok is_nativeWdr ∧
    pair_forest.plan_pair_forest_spend_layout_v1 pool cWdr.accounts
      inputsWdr.lane inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints = .ok (.Ok layoutWdr) ∧
    Slice.index_usize cWdr.accounts layoutWdr.marker_index = .ok maWdr ∧
    (cellBytes1 ∘ dc) postMarkerCell = (step4.2 maWdr.key).copied_data.deref) ∧
  -- 20. Round 6 (fresh-nullifier, unoccupied-marker `"ASQ8"` forgery `cForged` reaching verifier CPI):
  (cForged.pool = pool ∧
   hasTerminalMagic cForged.data ∧
   ∃ (inputsWdr : pair_forest.TerminalInputsV1) (nWdr : NullifierWords)
     (is_nativeWdr : Bool) (layoutWdr : pair_forest.PairForestSpendLayoutV1)
     (maWdr : solana_account_info.AccountInfo)
     (inputsF : pair_forest.TerminalInputsV1) (nF : NullifierWords)
     (is_nativeF : Bool) (layoutF : pair_forest.PairForestSpendLayoutV1)
     (freshMarkerAcc forgedProofAcc : solana_account_info.AccountInfo)
     (readyF : nullifier.PlannedPairForestNullifierMarkerV1)
     (wpF fpF : Option pair_forest.TerminalWithdrawalPlanV1)
     (crF : Option Usize) (rtF : Unit) (lF : List (Entry32 Unit)),
     pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
     aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
       inputsWdr.request.public = .ok nWdr ∧
     vault.is_native_sol_identity_v1 inputsWdr.master.identity = .ok is_nativeWdr ∧
     pair_forest.plan_pair_forest_spend_layout_v1 pool cWdr.accounts
       inputsWdr.lane inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints = .ok (.Ok layoutWdr) ∧
     Slice.index_usize cWdr.accounts layoutWdr.marker_index = .ok maWdr ∧
     pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsF) ∧
     aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
       inputsF.request.public = .ok nF ∧
     nF ≠ nWdr ∧
     vault.is_native_sol_identity_v1 inputsF.master.identity = .ok is_nativeF ∧
     pair_forest.plan_pair_forest_spend_layout_v1 pool cForged.accounts
       inputsF.lane inputsF.withdrawal inputsF.has_fee is_nativeF inputsF.hints = .ok (.Ok layoutF) ∧
     Slice.index_usize cForged.accounts layoutF.marker_index = .ok freshMarkerAcc ∧
     freshMarkerAcc.key ≠ maWdr.key ∧
     (step4.2 freshMarkerAcc.key).copied_owner = system ∧
     (step4.2 freshMarkerAcc.key).copied_data = emptyVec5 ∧
     (cellBytes1 ∘ dc) freshMarkerAcc.data = (step4.2 freshMarkerAcc.key).copied_data.deref ∧
     outcome (sharedDigest H0) (prepareTrace32Reads solana pool cForged.accounts inputsF cForged.rent () []) =
       .ok ((.Ok (layoutF, readyF, wpF, fpF, crF), rtF), lF) ∧
     Slice.index_usize cForged.accounts layoutF.proof_index = .ok forgedProofAcc ∧
     forgedProofAcc.key = infra.forgedProofKey ∧
     forgedProofAcc.owner = infra.proofOwner ∧
     (cellBytes1 ∘ dc) forgedProofAcc.data = (step3.2 infra.forgedProofKey).copied_data.deref)

/-- Deterministic Round-5 208-byte post-payout double-spend `cDbl` extracted from
`ValidSplWithdrawalExecutes` Conjunct 19. -/
def derived208DblCallSpl
    (dc : DataCells) (lc : LamportCells)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (H0 : Bytes → State) (sv : SplVaultSpec) (cInit cDep cCkpt cWdr cForged : TerminalCall Unit)
    (hValid : ValidSplWithdrawalExecutes dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 sv cInit cDep cCkpt cWdr cForged) :
    TerminalCall Unit :=
  let h19 := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let h19_1 := Classical.choose_spec h19
  let h19_2 := Classical.choose_spec h19_1
  let layoutWdr := Classical.choose h19_2
  let h19_3 := Classical.choose_spec h19_2
  let maWdr := Classical.choose h19_3
  let h19_4 := Classical.choose_spec h19_3
  let postMarkerCell := Classical.choose h19_4
  let postSt := postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
    envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr
  buildPostPayoutDblCall cWdr layoutWdr.marker_index maWdr postSt postMarkerCell

/-! ## 3. SPL Marker Occupancy and SPL Vault Debit Derivation for Round 4 -/

/-- `natives := []` version of `txWdr_leaves_occupied_208_marker`: derives that committed Round-4
SPL withdrawal `txWdr` writes a Pool-owned, 208-byte, non-zero nullifier marker at `maWdr.key`. -/
theorem txWdr_leaves_occupied_208_marker_spl
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (ks : PoolWitnessKeys6)
    (infra : VerifierInfraDeploy ks)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (st : PhysicalAccountState) (cWdr : TerminalCall Unit) (own : ShaHistory)
    (hPool : cWdr.pool = ks.pool)
    (hMagic : hasTerminalMagic cWdr.data)
    (hWdrExec : ∃ logWdr, processTraceAt7S solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data [] =
      .ok (.Ok (), logWdr))
    (hSuccH0 : terminalCallSucceeded ks.pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true)
    (inputsWdr : pair_forest.TerminalInputsV1)
    (is_nativeWdr : Bool)
    (layoutWdr : pair_forest.PairForestSpendLayoutV1)
    (maWdr : solana_account_info.AccountInfo)
    (hLoadWdr : pair_forest.load_terminal_inputs_v1 ks.pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr))
    (hNatWdr : vault.is_native_sol_identity_v1 inputsWdr.master.identity = .ok is_nativeWdr)
    (hLayWdr : pair_forest.plan_pair_forest_spend_layout_v1 ks.pool cWdr.accounts
      inputsWdr.lane inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints = .ok (.Ok layoutWdr))
    (hMaWdr : Slice.index_usize cWdr.accounts layoutWdr.marker_index = .ok maWdr) :
    let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf
    let ansH0 := (ShaCall.terminal cWdr).run dc lc H0
    let res := stepTx ks.pool runner st ⟨.terminal cWdr, ansH0, own⟩
    (res.1.1.committed = true → ∀ r ∈ res.1.1.instructions,
      AdoptedRootRows ks.pool (cellBytes1 ∘ dc) cellLamports []
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnvOf6 envOf r) r) →
    (res.1.1.committed = true → ∀ r ∈ res.1.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnvOf6 envOf r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (res.2 maWdr.key).copied_owner = ks.pool ∧
    (∃ (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
       (markerImage : Array U8 208#usize),
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload = .ok (.Ok markerImage) ∧
      (res.2 maWdr.key).copied_data.deref.val = markerImage.val) ∧
    (res.2 maWdr.key).copied_data.deref.val.length = 208 ∧
    history.page_bytes_are_zero (res.2 maWdr.key).copied_data.deref = .ok false ∧
    AspisRefine.State.Occupied ks.pool res.2 maWdr.key := by
  intro runner ansH0 res hAdopted hReadback
  have hCom : res.1.1.committed = true := by
    dsimp only [res, stepTx]; rw [ite_eq_left ⟨hPool, hMagic⟩]; exact hSuccH0
  obtain ⟨logWdr, hTrace⟩ := hWdrExec
  have hProc : processAt7V solanaSpec.host (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data = .ok (.Ok ()) :=
    (processAt7V_logged_iff solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data (.Ok ())).mpr ⟨logWdr, hTrace⟩
  let rWdr : Execution21 :=
    .call { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ansH0, own⟩,
            data := vecOfSlice cWdr.data }
      cWdr.accounts [ks.payer] (debitFee st ks.payer 5000)
      (runner.postState st ⟨.terminal cWdr, ansH0, own⟩) res.1.1.committed
      (bodyOf st ⟨.terminal cWdr, ansH0, own⟩).toExec
  have hRootMem : rWdr ∈ res.1.1.instructions := List.mem_cons_self
  have hAdoptedR := hAdopted hCom rWdr hRootMem
  have hPoolRoot : AdoptedPoolRootRows ks.pool (cellBytes1 ∘ dc) cellLamports []
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnvOf6 envOf rWdr) rWdr := by
    generalize hrEq : rWdr = r at hAdoptedR
    cases hAdoptedR with
    | poolRoot _ hP => exact hrEq ▸ hP
    | nonPoolRoot ix0 _ _ _ _ _ _ hNe _ _ _ _ _ =>
      dsimp only [rWdr] at hrEq; injection hrEq with hIx0; rw [← hIx0] at hNe; exact absurd hPool hNe
  rcases hPoolRoot with ⟨ix, infos, sg, b0, a0, ok0, body0, hEqR, hProgR, hFaithR, _, hOwnerR, hDataR, hLamR, _, _⟩
  dsimp only [rWdr] at hEqR
  injection hEqR with hIxEq hInfosEq hSgEq hB0Eq hA0Eq hOk0Eq hBody0Eq
  subst hIxEq; subst hInfosEq; subst hSgEq; subst hB0Eq; subst hA0Eq; subst hOk0Eq; subst hBody0Eq
  have hSliceEq : (vecOfSlice cWdr.data).slice = cWdr.data := vecOfSlice_slice cWdr.data
  have hEnvEq : rootEnvOf6 envOf rWdr = envOf cWdr.data := by
    dsimp only [rootEnvOf6, rWdr]; rw [hSliceEq]
  rw [hEnvEq, hSliceEq] at hFaithR
  have hReadR : SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost rWdr.pre logWdr := by
    have hR := hReadback hCom rWdr hRootMem
      { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ansH0, own⟩, data := vecOfSlice cWdr.data }
      cWdr.accounts [ks.payer] (debitFee st ks.payer 5000)
      (runner.postState st ⟨.terminal cWdr, ansH0, own⟩) res.1.1.committed
      (bodyOf st ⟨.terminal cWdr, ansH0, own⟩).toExec rfl hPool logWdr
    rw [hEnvEq, hSliceEq] at hR; exact hR hTrace
  have hPostEqRes2 : rWdr.post = res.2 := by
    dsimp only [rWdr, res, stepTx, Transaction21.after]; rw [ite_eq_left ⟨hPool, hMagic⟩, hSuccH0]; rfl
  have hRootSucc : rWdr.RootSuccess := hCom
  obtain ⟨_, _, _, _, inputsS, nS, hLoadS, hNullS⟩ :=
    processTraceAt7S_withdrawal_stages rows.metas (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data
      logWdr hMagic hTrace
  have hRootN : AspisSequenceInvariants.PoolSeq4.rootNullifier ks.pool rWdr = some nS :=
    AspisSequenceInvariants.PoolSeq4.rootNullifier_of_call (sg := [ks.payer])
      (b := debitFee st ks.payer 5000) (a := runner.postState st ⟨.terminal cWdr, ansH0, own⟩)
      (s := res.1.1.committed) (body := (bodyOf st ⟨.terminal cWdr, ansH0, own⟩).toExec)
      (ix := { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ansH0, own⟩,
               data := vecOfSlice cWdr.data })
      (infos := cWdr.accounts) hPool (by rw [hSliceEq]; exact hLoadS) hNullS
  rcases (processAt7_dispatch_faithfulS (sp := solanaSpec)) (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost rWdr hProc hFaithR with
    ⟨rent, hInit, _⟩ | ⟨rent, hChk, _⟩ | ⟨rent, hDep, _⟩ | ⟨slot, rent, hRent, hTerm, hTermFaith⟩
  · exfalso
    have hNone := AspisSequenceInvariants.PoolSeq4.initialize_rootNullifier_none
      (ix := { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ansH0, own⟩,
               data := vecOfSlice cWdr.data })
      (sg := [ks.payer]) (b := debitFee st ks.payer 5000)
      (a := runner.postState st ⟨.terminal cWdr, ansH0, own⟩)
      (s := res.1.1.committed) (body := (bodyOf st ⟨.terminal cWdr, ansH0, own⟩).toExec)
      (by rw [hSliceEq]; exact hInit)
    rw [hNone] at hRootN; cases hRootN
  · exfalso
    have hNone := AspisSequenceInvariants.PoolSeq4.checkpoint_rootNullifier_none
      (ix := { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ansH0, own⟩,
               data := vecOfSlice cWdr.data })
      (sg := [ks.payer]) (b := debitFee st ks.payer 5000)
      (a := runner.postState st ⟨.terminal cWdr, ansH0, own⟩)
      (s := res.1.1.committed) (body := (bodyOf st ⟨.terminal cWdr, ansH0, own⟩).toExec)
      (cellBytes1 ∘ dc) rows.hBorrowCarried (by rw [hSliceEq]; exact hChk)
    rw [hNone] at hRootN; cases hRootN
  · exfalso
    have hNone := AspisSequenceInvariants.PoolSeq4.deposit_rootNullifier_none
      (ix := { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ansH0, own⟩,
               data := vecOfSlice cWdr.data })
      (sg := [ks.payer]) (b := debitFee st ks.payer 5000)
      (a := runner.postState st ⟨.terminal cWdr, ansH0, own⟩)
      (s := res.1.1.committed) (body := (bodyOf st ⟨.terminal cWdr, ansH0, own⟩).toExec)
      (by rw [hSliceEq]; exact hDep)
    rw [hNone] at hRootN; cases hRootN
  · have hCreateVis := terminalCreationCopyVisible_of_signedCopyCpiReadbackRow32 hTrace hReadR rent hRent
    have hEntryOwner : AspisContracts.EntryOwner cWdr.accounts rWdr :=
      fun i acc hi => (hOwnerR i acc hi).symm
    obtain ⟨inputs', layout', _, _, _, _, _, ma', payload, markerImage,
        hLoad', hPrep', _, hMa', hEnc, hPostOwn, hPostData⟩ :=
      AspisSequenceInvariants.PoolSeq58V2.PortS.terminal_root_marker_postS (sp := solanaSpec)
        rows.eqRow rows.clone rows.metas rows.createExecute rows.createBoundary
        rows.unsigned rows.signed rows.createMeta rows.allocateMeta rows.assignMeta rows.transferMeta
        rows.unsignedFrame rows.signedFrame rows.createFrame
        rows.VerifierAccepts rows.response rows.verifier
        (AspisE2E.PortH.solanaSpec_boundary _ rows.verifierBoundary) rows.verifierFrame
        rows.execute rows.boundary rows.frame rows.writePost rows.writeBoundary
        rows.lamportPost rows.lamportBoundary rWdr (cellBytes1 ∘ dc) rows.hBorrowCarried cellLamports
        ks.pool cWdr.accounts (fun _ acc lam _ hlam => rows.hLamportsCarried acc lam hlam)
        hDataR hLamR cWdr.data slot rent () () hCreateVis hEntryOwner hTerm hTermFaith hRootSucc
    have hInpEq : inputs' = inputsWdr :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoadWdr))
    subst inputs'
    have hLayEq : layout' = layoutWdr := by
      have hPrepT := (prepareTerminal_sdk solana ks.pool cWdr.accounts inputsWdr rent ()).trans hPrep'
      obtain ⟨is_native', _, _, hNat', hLay', _, _⟩ :=
        prepareTerminal_ok_implies_layout_marker_classify sdkDigest solana ks.pool cWdr.accounts
          inputsWdr rent () _ layout' _ _ _ _ hPrepT
      have hNatEq : is_native' = is_nativeWdr := Result.ok_injective (hNat'.symm.trans hNatWdr)
      subst is_native'
      exact core.result.Result.Ok.inj (Result.ok_injective (hLay'.symm.trans hLayWdr))
    subst layout'
    have hMaEq : ma' = maWdr := Result.ok_injective (hMa'.symm.trans hMaWdr)
    subst ma'
    rw [hPostEqRes2] at hPostOwn hPostData
    have hLen208 : (res.2 maWdr.key).copied_data.deref.val.length = 208 := by
      rw [hPostData]; exact markerImage.property
    have hNz : history.page_bytes_are_zero (res.2 maWdr.key).copied_data.deref = .ok false :=
      AspisSequenceInvariants.PoolSeq58.encoded_marker_nonzero payload markerImage
        (res.2 maWdr.key).copied_data.deref hEnc hPostData
    exact ⟨hPostOwn, ⟨payload, markerImage, hEnc, hPostData⟩, hLen208, hNz, ⟨hPostOwn, hNz⟩⟩

/-- **Derived SPL Vault Debit for Round 4 (`devnetExecRunner_spl_wdr_commits_and_debits`)**:
From a committed Round-4 SPL withdrawal `cWdr` (`IsSplVaultWithdrawal`) together with
`AdoptedRootRows ... []` and ADOPTED (owner, 20 Dec 2026) rows `SPL-R1`..`SPL-R3`, derives:
- `txWdr.1.committed = true`, `4 ≤ logWdr.length`, `verifierRecords logWdr ≠ []`,
- `nWdr ∈ committedNullifiersForMaster ks.pool ks.master [txWdr]`,
- `SplVaultShape ks.token sv txWdr.1.after sv.vaultKey`,
- `0 < wp.amount.val`, and
- `splVaultAmount (txWdr.1.after sv.vaultKey) < splVaultAmount (st sv.vaultKey)`. -/
theorem devnetExecRunner_spl_wdr_commits_and_debits
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (ks : PoolWitnessKeys6)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports)
    (hTokOwner : TokenCpiOwnerWriteRow ks.pool ks.token ks.system rows.unsigned rows.signed)
    (hSplCpi : SplTokenProgramPoolCpiRow ks.pool ks.token ks.system rows.unsigned rows.signed)
    (infra : VerifierInfraDeploy ks)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (st : PhysicalAccountState) (sv : SplVaultSpec) (cWdr : TerminalCall Unit) (own : ShaHistory)
    (mWdrAcc : solana_account_info.AccountInfo)
    (hSvKey : sv.vaultKey = ks.vault)
    (hSvValid : SplVaultSpecValid ks.pool ks.token ks.system sv)
    (hSvShape : SplVaultShape ks.pool ks.token ks.system sv st)
    (hPool : cWdr.pool = ks.pool)
    (hMagic : hasTerminalMagic cWdr.data)
    (hIdx0 : Slice.index_usize cWdr.accounts 0#usize = .ok mWdrAcc)
    (hMaster : mWdrAcc.key = ks.master)
    (hSplWdr : IsSplVaultWithdrawal ks.pool sv (envOf cWdr.data) cWdr)
    (hWdrExec : ∃ logWdr, processTraceAt7S solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data [] =
      .ok (.Ok (), logWdr))
    (hSuccH0 : terminalCallSucceeded ks.pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true) :
    let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf
    let ansH0 := (ShaCall.terminal cWdr).run dc lc H0
    let res := stepTx ks.pool runner st ⟨.terminal cWdr, ansH0, own⟩
    (res.1.1.committed = true → ∀ r ∈ res.1.1.instructions,
      AdoptedRootRows ks.pool (cellBytes1 ∘ dc) cellLamports []
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnvOf6 envOf r) r) →
    (res.1.1.committed = true → ∀ r ∈ res.1.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnvOf6 envOf r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    res.1.1.committed = true ∧
    ∃ (logWdr : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
      (inputsWdr : pair_forest.TerminalInputsV1)
      (nWdr : NullifierWords)
      (wp : vault.LegacyWithdrawalTransferPlanV1),
      processTraceAt7S solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data [] =
        .ok (.Ok (), logWdr) ∧
      4 ≤ logWdr.length ∧ (∀ e, logWdr ≠ [e]) ∧ verifierRecords logWdr ≠ [] ∧
      pair_forest.load_terminal_inputs_v1 ks.pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputsWdr.request.public = .ok nWdr ∧
      res.1.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        (debitFee st ks.payer 5000) logWdr ∧
      AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool ks.master [res.1] = [nWdr] ∧
      SplVaultShape ks.pool ks.token ks.system sv res.1.1.after ∧
      0 < wp.amount.val ∧
      splVaultAmount (res.1.1.after sv.vaultKey) < splVaultAmount (st sv.vaultKey) := by
  intro runner ansH0 res hAdopted hCopyTwo
  have hCom : res.1.1.committed = true := by
    dsimp only [res, stepTx]; rw [ite_eq_left ⟨hPool, hMagic⟩]; exact hSuccH0
  obtain ⟨logWdr, hTrace⟩ := hWdrExec
  have hProc : processAt7V solanaSpec.host (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data = .ok (.Ok ()) :=
    (processAt7V_logged_iff solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data (.Ok ())).mpr ⟨logWdr, hTrace⟩
  obtain ⟨_, hNeSing, hVerNe, hGe4, inputsS, nWdr, hLoadS, hNullS⟩ :=
    processTraceAt7S_withdrawal_stages rows.metas (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data
      logWdr hMagic hTrace
  let rWdr : Execution21 :=
    .call { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ansH0, own⟩,
            data := vecOfSlice cWdr.data }
      cWdr.accounts [ks.payer] (debitFee st ks.payer 5000)
      (runner.postState st ⟨.terminal cWdr, ansH0, own⟩) res.1.1.committed
      (bodyOf st ⟨.terminal cWdr, ansH0, own⟩).toExec
  have hRootMem : rWdr ∈ res.1.1.instructions := List.mem_cons_self
  have hAdoptedR := hAdopted hCom rWdr hRootMem
  have hPoolRoot : AdoptedPoolRootRows ks.pool (cellBytes1 ∘ dc) cellLamports []
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnvOf6 envOf rWdr) rWdr := by
    generalize hrEq : rWdr = r at hAdoptedR
    cases hAdoptedR with
    | poolRoot _ hP => exact hrEq ▸ hP
    | nonPoolRoot ix0 _ _ _ _ _ _ hNe _ _ _ _ _ =>
      dsimp only [rWdr] at hrEq; injection hrEq with hIx0; rw [← hIx0] at hNe; exact absurd hPool hNe
  rcases hPoolRoot with ⟨ix, infos, sg, b0, a0, ok0, body0, hEqR, hProgR, hFaithR, hWriteBoundsR, hOwnerR, hDataR, hLamR, _, _⟩
  dsimp only [rWdr] at hEqR
  injection hEqR with hIxEq hInfosEq hSgEq hB0Eq hA0Eq hOk0Eq hBody0Eq
  subst hIxEq; subst hInfosEq; subst hSgEq; subst hB0Eq; subst hA0Eq; subst hOk0Eq; subst hBody0Eq
  have hSliceEq : (vecOfSlice cWdr.data).slice = cWdr.data := vecOfSlice_slice cWdr.data
  have hEnvEq : rootEnvOf6 envOf rWdr = envOf cWdr.data := by
    dsimp only [rootEnvOf6, rWdr]; rw [hSliceEq]
  rw [hEnvEq, hSliceEq] at hFaithR hWriteBoundsR
  have hPostEq : rWdr.post = res.1.1.after := by
    dsimp only [rWdr, res, stepTx, Transaction21.after]; rw [ite_eq_left ⟨hPool, hMagic⟩, hSuccH0]; rfl
  have hEndWdr : res.1.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
      (debitFee st ks.payer 5000) logWdr := by
    rw [← hPostEq]; exact hFaithR hCom logWdr hTrace
  have hPreSvEq : rWdr.pre sv.vaultKey = st sv.vaultKey := by
    dsimp only [rWdr, Execution21.pre, debitFee, FeeRollback43]
    rw [hSvKey, ite_eq_right ks.hPV.symm]
  have hPreAuthSafe : SafeAuthorityOwner ks.pool ks.token ks.system (rWdr.pre sv.authority) := by
    dsimp only [rWdr, Execution21.pre, debitFee, FeeRollback43]
    by_cases hAP : sv.authority = ks.payer
    · rw [ite_eq_left hAP]; exact safeAuthorityOwner_of_same_owner_len rfl rfl hSvShape.2.2.2
    · rw [ite_eq_right hAP]; exact hSvShape.2.2.2
  have hShapePre : SplVaultShape ks.pool ks.token ks.system sv rWdr.pre :=
    ⟨by rw [hPreSvEq]; exact hSvShape.1,
     by rw [hPreSvEq]; exact hSvShape.2.1,
     by rw [hPreSvEq]; exact hSvShape.2.2.1,
     hPreAuthSafe⟩
  have hRB : ∀ log, processTraceAt7S solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data [] = .ok (.Ok (), log) →
      SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost rWdr.pre log := by
    intro log hTr
    have hR := hCopyTwo hCom rWdr hRootMem
      { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ansH0, own⟩, data := vecOfSlice cWdr.data }
      cWdr.accounts [ks.payer] (debitFee st ks.payer 5000)
      (runner.postState st ⟨.terminal cWdr, ansH0, own⟩) res.1.1.committed
      (bodyOf st ⟨.terminal cWdr, ansH0, own⟩).toExec rfl hPool log
    rw [hEnvEq, hSliceEq] at hR; exact hR hTr
  -- Apply `spl_terminal_frames` to extract `plan`, `feePlan`, `l2`, `l3`, `l4`, `log`, and frame equations!
  let rowsS := doubleSpendRows_toS rows
  obtain ⟨rent, inputs, masterAcc, is_native, layout, plan, feePlan, r1, r2, l2, l3, l4, log,
    hLog, hEnd, hLoad, hMaster0, hNat, hLay, hPlanW, hPlanF, hs32, hf32,
    ⟨tail4, hLogEq4⟩, ⟨tail3, hL4Eq3⟩, hTokFrame, hSvFrame, _, unique, hSmall⟩ :=
    spl_terminal_frames rowsS hTokOwner hSplCpi (envOf cWdr.data) cWdr.accounts cWdr.data rWdr
      hCom hProc hFaithR hWriteBoundsR hOwnerR hMagic
  obtain ⟨hEnvRent, inputsW, layoutW, masterAccW, wp, hLoadW, hNatW, hLayW, hMastW, hPlanWW, hWpV⟩ := hSplWdr
  have hLogEq : log = logWdr := (Prod.mk.inj (Result.ok_injective (hLog.symm.trans hTrace))).2
  have hInpEq : inputs = inputsW := core.result.Result.Ok.inj (Result.ok_injective (hLoad.symm.trans hLoadW))
  subst inputs
  have hInpSEq : inputsS = inputsW := core.result.Result.Ok.inj (Result.ok_injective (hLoadS.symm.trans hLoadW))
  subst inputsS
  have hNatEq : is_native = false := Result.ok_injective (hNat.symm.trans hNatW)
  subst is_native
  have hLayEq : layout = layoutW := core.result.Result.Ok.inj (Result.ok_injective (hLay.symm.trans hLayW))
  subst layout
  have hMastEq : masterAcc = masterAccW := Result.ok_injective (hMaster0.symm.trans hMastW)
  subst masterAcc
  have hPlanW' : pair_forest.plan_terminal_withdrawal_v1 ks.pool cWdr.accounts masterAccW inputsW.master
      inputsW.request layoutW.token_start inputsW.hints false cWdr.rent = .ok (.Ok plan) := by
    rw [← plan_terminal_withdrawal_false_rent_indep ks.pool cWdr.accounts masterAccW inputsW.master
      inputsW.request layoutW.token_start inputsW.hints rent cWdr.rent]
    exact hPlanW
  have hPlanEq : plan = some (.Spl wp) :=
    core.result.Result.Ok.inj (Result.ok_injective (hPlanW'.symm.trans hPlanWW))
  subst plan
  -- Use `spl_terminal_shape_and_debit` for shape preservation, and `spl_settle_single_step` + `spl_fee_settle_single_step`
  -- to prove strict debit `splVaultAmount (rWdr.post sv.vaultKey) < splVaultAmount (rWdr.pre sv.vaultKey)`!
  have hShapePost : SplVaultShape ks.pool ks.token ks.system sv rWdr.post :=
    (spl_terminal_shape_and_debit rowsS hTokOwner hSplCpi (envOf cWdr.data) cWdr.accounts cWdr.data rWdr
      hCom hProc hFaithR hWriteBoundsR hOwnerR
      (fun i a hi => (hDataR i a hi).symm) (fun i a hi => (hLamR i a hi).symm)
      hMagic hRB sv hSvValid hShapePre).1
  have hRBLog := hRB log hLog
  have hRB4 : SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost rWdr.pre l4 :=
    (signedCopyTwoCpiReadbackRow32_append rows.execute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost rWdr.pre l4 tail4 (hLogEq4 ▸ hRBLog)).1
  have hRB3 : SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost rWdr.pre l3 :=
    (signedCopyTwoCpiReadbackRow32_append rows.execute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost rWdr.pre l3 tail3 (hL4Eq3 ▸ hRB4)).1
  have hExecMatch : ∀ (rA rB : processor.SolanaPoolCpiRuntimeV1) ix infos seeds i1 i2 res,
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
        rA ix infos seeds i1 i2 = .ok (res, rB) →
      rows.execute ix infos seeds i1 i2 = .ok res := by
    intro rA rB ix infos seeds i1 i2 res hC
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1 at hC
    obtain ⟨ans, hAns, hRet⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
    have hEq := (Prod.mk.inj (Result.ok_injective hRet)).1; subst res; rw [← rows.boundary]; exact hAns
  obtain ⟨_, pub, tokens, destKey, vh, _, hRange, _, _, hIdPlan⟩ :=
    terminal_plan_calls ks.pool cWdr.accounts masterAccW inputsW.master inputsW.request
      layoutW.token_start inputsW.hints cWdr.rent wp hPlanWW
  obtain ⟨vaW, daW, unitW, vpW, _, hVaTok, _, hWpV', _, _, _, hPosW,
    hUnitW, hAmtW, hSubW, _, hVParseW, hVAmtW, _, _, _, _, hTokIdW, hTag12W, hMeta0W, hOnlyWrW⟩ :=
    spl_identity_withdrawal_full_spec rows.eqRow rows.metas rows.hBorrowCarried ks.pool masterAccW.key
      destKey inputsW.master.identity tokens pub.amount (some vh) wp hIdPlan
  have hUnitPos : 0 < unitW.val := value_unit_from_decimals_pos wp.decimals unitW hUnitW
  have hWpPos : 0 < wp.amount.val := by rw [hAmtW]; exact Nat.mul_pos hPosW hUnitPos
  have hTokProgW : wp.instruction.program_id = ks.token :=
    Result.ok_injective (hTokIdW.symm.trans rows.tokenId)
  have hStepW := spl_settle_single_step rows.eqRow rows.clone rows.frame hSplCpi cWdr.accounts
    masterAccW layoutW.token_start wp hTokProgW hTag12W hMeta0W hOnlyWrW
    rWdr.pre r1 r2 l2 l3 hs32 hRB3 (hExecMatch r1 r2)
  have hVaAcc : Slice.index_usize cWdr.accounts (Std.Usize.wrapping_add layoutW.token_start 1#usize) = .ok vaW :=
    range_slice_index_nv cWdr.accounts tokens layoutW.token_start _ 1#usize vaW hRange hVaTok
      (by change layoutW.token_start.val + 1 < 2 ^ 32; omega)
  have hVCellW : (cellBytes1 ∘ dc) vaW.data = (rWdr.pre vaW.key).copied_data.deref := hDataR _ vaW hVaAcc
  rw [hVCellW] at hVParseW
  have hVPreFacts := parse_legacy_token_account_facts (rWdr.pre vaW.key) vpW hVParseW
  have hPreAmt : splVaultAmount (rWdr.pre sv.vaultKey) = wp.vault_before.val := by
    rw [← hWpV, hWpV', hVPreFacts.2.2.1, hVAmtW]
  obtain ⟨_, _, _, hSvPost4⟩ := hSvFrame sv hSvValid hShapePre
  have hDebitLt : splVaultAmount (rWdr.post sv.vaultKey) < splVaultAmount (rWdr.pre sv.vaultKey) := by
    rw [hSvPost4, hPreAmt]
    dsimp only [rowsS, doubleSpendRows_toS]
    cases feePlan with
    | none =>
      rw [← hf32.2, ← hWpV, hStepW.2.1]; omega
    | some fpTp =>
      cases fpTp with
      | Native nf =>
        exact False.elim (plan_fee_after_not_native_of_false ks.pool cWdr.accounts masterAccW inputsW.master
          inputsW.request layoutW.token_start inputsW.hints inputsW.withdrawal inputsW.has_fee
          wp nf rent hPlanF)
      | Spl fp =>
        obtain ⟨_, _, raw, hRawPlan, _, hV, hD, _, _, _, _, _, hIxF, hRes1, hRes2⟩ :=
          spl_fee_after_withdrawal_spec ks.pool cWdr.accounts masterAccW inputsW.master inputsW.request
            layoutW.token_start inputsW.hints inputsW.withdrawal inputsW.has_fee false (some (.Spl wp)) fp rent hPlanF
        obtain ⟨_, _, _, idxs, i1, i2, vaF, _, _, vpF, _,
          _, hIdxs, hi1, hi2, hvaF, _, hRawV, _, _, _, _, _, _, _, _, hVParseF, hVAmtF, _, _, _, _,
          hTokIdF, hTag12F, hMeta0F, hOnlyWrF⟩ :=
          spl_fee_plan_full_spec rows.eqRow rows.metas rows.clone rows.hBorrowCarried ks.pool cWdr.accounts
            masterAccW inputsW.master inputsW.request layoutW.token_start inputsW.hints inputsW.withdrawal rent raw hRawPlan
        have hTokProgF : fp.instruction.program_id = ks.token := by
          rw [hIxF]; exact Result.ok_injective (hTokIdF.symm.trans rows.tokenId)
        have hStepF := spl_fee_settle_single_step rows.eqRow rows.clone rows.frame hSplCpi cWdr.accounts
          masterAccW layoutW.token_start inputsW.withdrawal fp hTokProgF (by rw [hIxF]; exact hTag12F)
          (by rw [hIxF, hV]; exact hMeta0F) (by rw [hIxF, hV, hD]; exact hOnlyWrF)
          rWdr.pre r2 () l3 l4 hf32 hRB4 (hExecMatch r2 ())
        have hI0Ex : ∃ i0, Aeneas.Std.Array.index_usize idxs 0#usize = .ok i0 :=
          ⟨idxs.val[0]'(by simp), by simp [Array.index_usize]⟩
        obtain ⟨i0, hi0⟩ := hI0Ex
        have hIdxsVals := spl_fee_indices_values layoutW.token_start inputsW.withdrawal idxs i0 i1 i2 hSmall hIdxs hi0 hi1 hi2
        have hI1Eq : i1 = Std.Usize.wrapping_add layoutW.token_start 1#usize :=
          UScalar.eq_of_val_eq (by
            rw [hIdxsVals.2.1, usize_wrapping_add_small_nv _ _ (by change layoutW.token_start.val + 1 < 2 ^ 32; omega)]; rfl)
        have hVaEq : vaF = vaW := Result.ok_injective ((hI1Eq ▸ hvaF).symm.trans hVaAcc); subst vaF
        rw [hVCellW] at hVParseF
        have hVpEq : vpF = vpW := core.result.Result.Ok.inj (Result.ok_injective (hVParseF.symm.trans hVParseW))
        have hRawVbEq : raw.vault_before = wp.vault_before := by rw [← hVAmtF, hVpEq, hVAmtW]
        have hFpVEq : fp.vault = sv.vaultKey := by rw [hV, hRawV, ← hWpV', hWpV]
        rw [← hFpVEq, hStepF.2.1]; rw [hRawVbEq] at hRes1; omega
  -- `committedNullifiersForMaster ks.pool ks.master [res.1] = [nWdr]`:
  have hSingle : AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool ks.master [res.1] = [nWdr] := by
    unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
      AspisSequenceInvariants.Multi.committedNullifiersMulti
      AspisSequenceInvariants.Multi.rootsNullifiers
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hCom' : res.1.1.committed = true := hCom
    rw [ite_eq_left hCom']
    have hInsts : res.1.1.instructions = [rWdr] := rfl
    rw [hInsts]
    simp only [List.filterMap_cons, List.filterMap_nil]
    have hRMN : AspisSequenceInvariants.PoolSeq4.rootMasterNullifier ks.pool rWdr = some (ks.master, nWdr) := by
      dsimp only [AspisSequenceInvariants.PoolSeq4.rootMasterNullifier, rWdr]
      rw [ite_eq_left hPool]
      have hEx : ∃ (mAcc : solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
          (n : NullifierWords),
          Slice.index_usize cWdr.accounts 0#usize = .ok mAcc ∧
          pair_forest.load_terminal_inputs_v1 ks.pool cWdr.accounts (vecOfSlice cWdr.data).slice = .ok (.Ok inputs) ∧
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputs.request.public = .ok n :=
        ⟨mWdrAcc, inputsW, nWdr, hIdx0, by rw [hSliceEq]; exact hLoadW, hNullS⟩
      rw [dite_eq_left hEx]
      have hSpec := Classical.choose_spec hEx
      have hSpec2 := Classical.choose_spec hSpec
      obtain ⟨hIdxC, hLoadC, hNullC⟩ := Classical.choose_spec hSpec2
      have hMA : Classical.choose hEx = mWdrAcc := Result.ok_injective (hIdxC.symm.trans hIdx0)
      have hLoadW' : pair_forest.load_terminal_inputs_v1 ks.pool cWdr.accounts (vecOfSlice cWdr.data).slice = .ok (.Ok inputsW) := by
        rw [hSliceEq]; exact hLoadW
      have hIn : Classical.choose hSpec = inputsW :=
        core.result.Result.Ok.inj (Result.ok_injective (hLoadC.symm.trans hLoadW'))
      have hNullS' : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          (Classical.choose hSpec).request.public = .ok nWdr := by
        rw [hIn]; exact hNullS
      have hNu : Classical.choose hSpec2 = nWdr :=
        Result.ok_injective (hNullC.symm.trans hNullS')
      exact congrArg some (Prod.ext ((congrArg solana_account_info.AccountInfo.key hMA).trans hMaster) hNu)
    dsimp only [AspisSequenceInvariants.PoolSeq4.rootNullifierForMaster]
    rw [hRMN]; simp
  rw [hPostEq] at hShapePost hDebitLt
  rw [hPreSvEq] at hDebitLt
  exact ⟨hCom, logWdr, inputsW, nWdr, wp, hTrace, hGe4, hNeSing, hVerNe, hLoadW, hNullS,
    hEndWdr, hSingle, hShapePost, hWpPos, hDebitLt⟩

theorem applyProofUpload_preserves_notTokenMultisig {ks : PoolWitnessKeys6}
    (infra : VerifierInfraDeploy ks) (st : PhysicalAccountState) (k : solana_pubkey.Pubkey)
    (hNM : NotTokenMultisig ks.token (st k)) :
    NotTokenMultisig ks.token (applyProofUpload infra (debitFee st ks.payer 5000) k) := by
  unfold applyProofUpload
  split_ifs with h1 h2
  · exact notTokenMultisig_of_len_ne (by simp [alloc.vec.Vec.deref, infra.hProofLen])
  · exact notTokenMultisig_of_len_ne (by simp [alloc.vec.Vec.deref, infra.hForgedProofLen])
  · by_cases hp : k = ks.payer
    · subst hp
      dsimp only [debitFee, FeeRollback43]
      rw [ite_eq_left rfl]
      exact notTokenMultisig_of_same_owner_len rfl rfl hNM
    · dsimp only [debitFee, FeeRollback43]
      rw [ite_eq_right hp]
      exact hNM

/-! ## 4. Conditional Non-Vacuity for `theoremA5_SPL` (7-Round SPL History from Genesis) -/

/-- **Conditional non-vacuity for `theoremA5_SPL` (`nonvacuity_theoremA5_SPL_conditional`)**:
From the ONE named concrete-history hypothesis `ValidSplWithdrawalExecutes` (Owner 18 Dec 2026 rule;
zero completeness rows, zero `ProgReadsBounded`, zero universal quantifiers) plus the adopted rows
and five ADOPTED (owner, 20 Dec 2026) SPL runtime rows (`SPL-R1`..`SPL-R5`), instantiates `theoremA5_SPL_from_as8i_genesis` on a
concrete 7-round SPL Token history from genesis (`s0_devnetDeploy ks infra`) with positive mass, SPL
deposit credit, SPL withdrawal debit, derived 208-byte occupied-marker double-spend rejection
(`NullifierAlreadyConsumed`), fresh-marker forgery rejection at the verifier CPI, `Reached.PathLedger`,
`.Nodup` committed nullifiers, `SplVaultShape` preservation, and the `TheoremA3BadSpl` bound. -/
theorem nonvacuity_theoremA5_SPL_conditional
    (dc : DataCells) (lc : LamportCells)
    (H0 : Bytes → State)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (padding : EntryContext)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (hBox8 : StdBoxArrayFromVec8Preserve Lane12)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (sv : SplVaultSpec)
    (cInit cDep cCkpt cWdr cForged : TerminalCall Unit)
    -- THE ONE NAMED CONDITIONAL HYPOTHESIS (Owner 18 Dec 2026; zero universal quantifiers):
    (hValid : ValidSplWithdrawalExecutes dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 sv cInit cDep cCkpt cWdr cForged) :
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    let masterBytes := concreteMasterBytes
    let cDbl := derived208DblCallSpl dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 sv cInit cDep cCkpt cWdr cForged hValid
    let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
    let deployState := s0_devnetDeploy ks infra
    let spls := [sv]
    let driver := canonicalShaCampaign dc lc (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged) roundStep6 (4 + 3) 0 []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullTs := fun H => visibleTransactions (campaignTxLog pool runner deployState) (eval H driver).2
    let campTxs := fun H => visibleTransactions (fun str => (campaignTxLog pool runner deployState str).drop 4) (eval H driver).2
    let after := fun H => campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
    let rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7 := fun _ => rootEnvOf6 (envOf H0)
    -- Adopted headline runtime & std rows ALREADY used by `theoremA5_SPL`:
    (∀ H, ∀ t ∈ fullTs H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports []
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- Adopted 11/13 Dec 2026 Solana runtime rows (discharging SPL-R2(c) empty-data precondition on `AS8I`):
    AspisE2E.PortH.L5.UnseededWritableRow →
    AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed →
    (∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink (cellBytes1 ∘ dc) ac) →
    (∀ st (log : List (AspisRefine.Pool.Combined30.Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log) →
    -- ADOPTED (owner, 20 Dec 2026) SPL-R1..R5:
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed →
    SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      NonPoolSplTokenCustodyRow pool token system r) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      RootPdaNonSignerRow pool token system r) →
    -- Adopted Poseidon2 collision-resistance assumption of `theoremA5_SPL` at `g := H0`:
    Bounded.CollisionBound (campaignMassPair (domV D d0 adv 7) H0)
      NotePreimage.commit 3 realisticA5QPExtCond (f1CollisionAllowance 4 3)
      (f1CollisionStrategy D d0 ContractAny adv 7 dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs 4 3) →
    -- Conclusions (including PROVED `SplVaultSpecValid` & `SplVaultShape` from `AS8I` genesis):
    PreInitClean pool masterBytes deployState ∧
    (deployState sv.vaultKey).copied_owner = ks.system ∧
    (deployState sv.vaultKey).copied_data.deref.val.length = 0 ∧
    SplVaultSpecValid pool token system sv ∧
    0 < campaignMass (domV D d0 adv 7) H0 (fun H _ => H = H0) ∧
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) ∧
    (∀ H, realisticOwnQ9 ≤ (eval H driver).1.length ∧ (eval H driver).1.length ≤ realisticA5QCond) ∧
    -- Concrete 7-round devnet-ordered SPL history at `H0`:
    (∃ txInit txDep txCkpt txUpload txWdr txDbl txForged,
      fullTs H0 = [txInit, txDep, txCkpt, txUpload, txWdr, txDbl, txForged] ∧
      txInit.1.committed = true ∧
      SplVaultShape pool token system sv txInit.1.after ∧
      txDep.1.committed = true ∧
      splVaultAmount (txInit.1.after sv.vaultKey) < splVaultAmount (txDep.1.after sv.vaultKey) ∧
      txCkpt.1.committed = true ∧
      txUpload.1.committed = true ∧
      txUpload.1.after sv.vaultKey = txCkpt.1.after sv.vaultKey ∧
      txWdr.1.committed = true ∧
      (∃ (logWdr : _) (inputsWdr : _) (nWdr : _) (wp : vault.LegacyWithdrawalTransferPlanV1),
        processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr) ∧
        4 ≤ logWdr.length ∧ verifierRecords logWdr ≠ [] ∧
        pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
        pair_forest.load_terminal_inputs_v1 pool cDbl.accounts cDbl.data = .ok (.Ok inputsWdr) ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputsWdr.request.public = .ok nWdr ∧
        nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool ks.master (fullTs H0) ∧
        SplVaultShape pool token system sv txWdr.1.after ∧
        0 < wp.amount.val ∧
        splVaultAmount (txWdr.1.after sv.vaultKey) < splVaultAmount (txUpload.1.after sv.vaultKey)) ∧
      -- Round 5: derived 208-byte occupied-marker double-spend rejection:
      (∃ postMarkerAcc,
        postMarkerAcc.owner = pool ∧
        ((cellBytes1 ∘ dc) postMarkerAcc.data).val.length = 208 ∧
        history.page_bytes_are_zero ((cellBytes1 ∘ dc) postMarkerAcc.data) = .ok false ∧
        (∀ prep, nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc ≠ .ok (.Ok prep))) ∧
      (∀ H, terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = false) ∧
      (∀ env log, processTraceAt7S solanaSpec env pool cDbl.accounts cDbl.data [] ≠ .ok (.Ok (), log)) ∧
      txDbl.1.committed = false ∧
      splVaultAmount (txDbl.1.after sv.vaultKey) = splVaultAmount (txWdr.1.after sv.vaultKey) ∧
      -- Round 6: fresh-marker forgery reaching verifier CPI and rejected:
      (∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false) ∧
      (∀ env log,
        processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc) → False) ∧
      txForged.1.committed = false ∧
      splVaultAmount (txForged.1.after sv.vaultKey) = splVaultAmount (txDbl.1.after sv.vaultKey)) ∧
    -- Full `theoremA5_SPL_from_as8i_genesis` conclusions across ALL oracles `H`:
    (∀ H, ∃ initTx rest, fullTs H = initTx :: rest ∧
      Nonempty { L : Reached.PathLedger D d0 adv 7 dc lc cellBytes1 pool token system
          (cellBytes1 ∘ dc) cellLamports H //
        L.master = ks.master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
    (∀ H m, (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) ∧
    (∀ sv' ∈ spls, ∀ H, SplVaultShape pool token system sv' (after H)) ∧
    campaignMass (domV D d0 adv 7) H0
      (TheoremA3BadSpl D d0 ContractAny adv 7 dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs spls) ≤
      ((realisticA5QCond : ℚ) + 7) / (2 : ℚ) ^ 100 + epsP2Coll (realisticA5QPExtCond + f1CollisionAllowance 4 3) := by
  intro ks masterBytes cDbl runner deployState spls driver contexts adv fullTs campTxs after rootEnv
    hAdopted hRetAttr hCopyVis hInitCopyVis
    hUnseeded hCopyOA hDataEmpty hTransferPres
    hCopyTwoFull hTokOwner hSplCpi hNonPoolFull hNonSigFull hF1CR
  -- Unpack `ValidSplWithdrawalExecutes` (NO assumed `SplVaultSpecValid` or `SplVaultShape`!):
  have hSvKey := hValid.1
  obtain ⟨hInitLen14, hAuthDeploySys, hAuthNeSys, hAuthNeInc⟩ := hValid.2.1
  have hInitPool := hValid.2.2.1
  have hInitMagic := hValid.2.2.2.1
  obtain ⟨mInitAcc, mintInitAcc, vaultInitAcc, aBumpInit,
    hInitIdx0, hInitIdx9, hInitIdx10, hInitMaster, hInitMint, hInitVault, hInitAuthPda⟩ := hValid.2.2.2.2.1
  have hInitExec := hValid.2.2.2.2.2.1
  have hInitCopyBind := hValid.2.2.2.2.2.2.1
  have hDepPool := hValid.2.2.2.2.2.2.2.1
  have hDepMagic := hValid.2.2.2.2.2.2.2.2.1
  have hDepExec := hValid.2.2.2.2.2.2.2.2.2.1
  have hDepCredit := hValid.2.2.2.2.2.2.2.2.2.2.1
  have hCkptPool := hValid.2.2.2.2.2.2.2.2.2.2.2.1
  have hCkptMagic := hValid.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCkptExec := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hVaultPosCkpt, hProofOwnPre, hProofDataPre, hForgedOwnPre, hForgedDataPre⟩ :=
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrPool := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrMagic := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨mWdrAcc, hWdrIdx0, hWdrMaster⟩ := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrSpl := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrExec := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrCommitH0 := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let h19 := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let inputsWdr0 := Classical.choose h19
  let h19_1 := Classical.choose_spec h19
  let is_nativeWdr0 := Classical.choose h19_1
  let h19_2 := Classical.choose_spec h19_1
  let layoutWdr0 := Classical.choose h19_2
  let h19_3 := Classical.choose_spec h19_2
  let maWdr0 := Classical.choose h19_3
  let h19_4 := Classical.choose_spec h19_3
  let postMarkerCell0 := Classical.choose h19_4
  obtain ⟨hLoadWdr0, hNatWdr0, hLayWdr0, hMaWdr0, hPostMarkerEntry0⟩ := Classical.choose_spec h19_4
  obtain ⟨hForgedPool, hForgedMagic,
      inputsWdr1, nWdr1, is_nativeWdr1, layoutWdr1, maWdr1,
      inputsF0, nF0, is_nativeF0, layoutF0, freshMarkerAcc0, forgedProofAcc0,
      readyF0, wpF0, fpF0, crF0, rtF0, lF0,
      hLoadWdr1, hNullWdr1, hNatWdr1, hLayWdr1, hMaWdr1,
      hLoadF0, hNullF0, hNullFresh0, hNatF0, hLayF0, hMaF0,
      hFreshKeyNe0, hFreshOwn0, hFreshData0, hFreshCell0, hPrepF0,
      hProofF0, hForgedAccKey0, hForgedAccOwn0, hForgedProofEntry0⟩ :=
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Marker metadata from `withdrawal_extracts_marker`:
  obtain ⟨_, _, _, inputsE, is_nativeE, layoutE, maE,
      hLoadE, hNatE, hLayE, hM45_E, hLt_E, hMaE, hMaExE, hMaSgE, hMaWrE⟩ :=
    withdrawal_extracts_marker dc lc H0 pool cWdr hWdrCommitH0
  have hInpEq0 : inputsE = inputsWdr0 := core.result.Result.Ok.inj (Result.ok_injective (hLoadE.symm.trans hLoadWdr0))
  subst inputsE
  have hNatEq0 : is_nativeE = is_nativeWdr0 := Result.ok_injective (hNatE.symm.trans hNatWdr0)
  subst is_nativeE
  have hLayEq0 : layoutE = layoutWdr0 := core.result.Result.Ok.inj (Result.ok_injective (hLayE.symm.trans hLayWdr0))
  subst layoutE
  have hMaEq0 : maE = maWdr0 := Result.ok_injective (hMaE.symm.trans hMaWdr0)
  subst maE
  -- Exact 7-transaction shape for every oracle `H`:
  have hFullTsShape : ∀ H,
      let ownWdr := (eval H (askShaN realisticOwnQ9 (ShaCall.terminal cWdr))).1
      let step0 := stepTx pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩
      let step1 := stepTx pool runner step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩
      let step2 := stepTx pool runner step1.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H, []⟩
      let step3 := stepTx pool runner step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H, []⟩
      let step4 := stepTx pool runner step3.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, ownWdr⟩
      let step5 := stepTx pool runner step4.2 ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H, []⟩
      let step6 := stepTx pool runner step5.2 ⟨.terminal cForged, (ShaCall.terminal cForged).run dc lc H, []⟩
      fullTs H = [step0.1, step1.1, step2.1, step3.1, step4.1, step5.1, step6.1] := by
    intro H; dsimp only [fullTs, visibleTransactions]; rw [sevenRoundSelectCond_frames]; rfl
  let ownWdrH0 := (eval H0 (askShaN realisticOwnQ9 (ShaCall.terminal cWdr))).1
  let step0H0 := stepTx pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, []⟩
  let step1H0 := stepTx pool runner step0H0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, []⟩
  let step2H0 := stepTx pool runner step1H0.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H0, []⟩
  let step3H0 := stepTx pool runner step2H0.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩
  let step4H0 := stepTx pool runner step3H0.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, ownWdrH0⟩
  have hMem4H0 : step4H0.1 ∈ fullTs H0 := by
    rw [hFullTsShape H0]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hMem4CampH0 : step4H0.1 ∈ campTxs H0 := by
    change step4H0.1 ∈ (fullTs H0).drop 4
    rw [hFullTsShape H0]; exact List.mem_cons_self
  have hRootsWdrH0 : step4H0.1.1.committed = true → ∀ r ∈ step4H0.1.1.instructions,
      AdoptedRootRows pool (cellBytes1 ∘ dc) cellLamports []
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H0 r) r := by
    intro hCom; have hAd := hAdopted H0 _ hMem4H0; unfold AdoptedTxRows at hAd; rw [ite_eq_left hCom] at hAd; exact hAd.2
  have hReadWdrH0 : step4H0.1.1.committed = true → ∀ r ∈ step4H0.1.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H0 r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log :=
    fun hCom r hr => hCopyVis H0 _ hMem4H0 hCom r hr
  have hCopyTwoWdrH0 : step4H0.1.1.committed = true → ∀ r ∈ step4H0.1.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H0 r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log :=
    fun hCom r hr => hCopyTwoFull H0 _ hMem4H0 hCom r hr
  -- Derive post-payout 208-byte occupied marker & Round-5 double-spend rejection:
  obtain ⟨hPostOwn, _, hPostLen208, hPostNz, _⟩ :=
    txWdr_leaves_occupied_208_marker_spl dc lc H0 cellBytes1 ks infra cellLamports rows (envOf H0) metasOf bodyOf
      step3H0.2 cWdr ownWdrH0 hWdrPool hWdrMagic hWdrExec hWdrCommitH0
      inputsWdr0 is_nativeWdr0 layoutWdr0 maWdr0 hLoadWdr0 hNatWdr0 hLayWdr0 hMaWdr0
      hRootsWdrH0 hReadWdrH0
  have hPostStEq : postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr = step4H0.2 :=
    devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost (envOf H0) metasOf bodyOf step3H0.2 (.terminal cWdr) _ [] ownWdrH0
  change (step4H0.2 maWdr0.key).copied_owner = pool at hPostOwn
  change (step4H0.2 maWdr0.key).copied_data.deref.val.length = 208 at hPostLen208
  change history.page_bytes_are_zero (step4H0.2 maWdr0.key).copied_data.deref = .ok false at hPostNz
  rw [← hPostStEq] at hPostOwn hPostLen208 hPostNz
  obtain ⟨_, hDblPool, _, _, hDblMagic, hLoadDbl0,
    hPMOwn, _, _, _, hPMLen208, hPMNz, hPMClsNever, _, _, hDblNeverH, hDblNeverSolana⟩ :=
    occupied_208_double_spend_from_withdrawal (cellBytes1 ∘ dc) rows.hBorrowCarried rows.eqRow
      dc lc H0 pool cWdr hWdrMagic hWdrCommitH0
      inputsWdr0 is_nativeWdr0 layoutWdr0 maWdr0 hLoadWdr0 hNatWdr0 hLayWdr0 hM45_E hLt_E hMaWdr0
      hMaExE hMaSgE hMaWrE
      (postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
        envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr)
      postMarkerCell0 hPostOwn hPostLen208 hPostNz hPostMarkerEntry0
  -- Derive Round-3 (`uploadProofsCall`) gated proof upload & Round-6 (`cForged`) rejection:
  obtain ⟨hUpComH0, _, hUpVaultH0, hUpProofH0, hUpForgedH0⟩ :=
    devnetExecRunner_upload_post infra rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost (envOf H0) metasOf bodyOf step2H0.2 ((uploadProofsCall infra).run dc lc H0) []
      ⟨hProofOwnPre, hProofDataPre⟩ ⟨hForgedOwnPre, hForgedDataPre⟩
  have hForgedCellLen : (cellBytes1 (dc forgedProofAcc0.data)).val.length = 56503 := by
    change ((cellBytes1 ∘ dc) forgedProofAcc0.data).val.length = 56503
    rw [hForgedProofEntry0]
    change ((stepTx ks.pool runner step2H0.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩).2
      infra.forgedProofKey).copied_data.deref.val.length = 56503
    rw [hUpForgedH0]; simpa [alloc.vec.Vec.deref] using infra.hForgedProofLen
  have hForgedCellTail : (cellBytes1 (dc forgedProofAcc0.data)).val.drop 688 = forgedProof55815.val := by
    change ((cellBytes1 ∘ dc) forgedProofAcc0.data).val.drop 688 = forgedProof55815.val
    rw [hForgedProofEntry0]
    change ((stepTx ks.pool runner step2H0.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩).2
      infra.forgedProofKey).copied_data.deref.val.drop 688 = forgedProof55815.val
    rw [hUpForgedH0]; exact infra.hForgedProofTail
  have hFreshLen0 : (postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr freshMarkerAcc0.key).copied_data.deref.val.length = 0 := by
    change ((stepTx pool runner step3H0.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, []⟩).2
      freshMarkerAcc0.key).copied_data.deref.val.length = 0
    rw [hFreshData0]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hForgedNeverH, hForgedNeverSolana⟩ :=
    forged_call_fresh_marker_reaches_cpi_and_rejected D d0 ContractAny ContractReserve dc lc H0
      cellBytes1 refBytes borrow deref rows.metas rows.clone pool system cWdr cForged hWdrCommitH0
      hForgedPool hForgedMagic inputsF0 layoutF0 readyF0 wpF0 fpF0 crF0 rtF0 lF0 nWdr1 nF0
      maWdr1 freshMarkerAcc0 forgedProofAcc0
      (postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
        envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr)
      hLoadF0 hNullF0 hNullFresh0 hPrepF0 hMaF0 hFreshKeyNe0 hFreshOwn0 hFreshLen0
      hProofF0 hForgedCellLen hForgedCellTail
  -- 1. PROVE `AgaveExecutesPoolEntrypointRow` across ALL 7 rounds and ALL oracles `H`:
  have hPoolExec : ∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r := by
    intro H t ht hc r hr
    let ownWdr := (eval H (askShaN realisticOwnQ9 (ShaCall.terminal cWdr))).1
    let step0 := stepTx pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩
    let step1 := stepTx pool runner step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩
    let step2 := stepTx pool runner step1.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H, []⟩
    let step3 := stepTx pool runner step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H, []⟩
    let step4 := stepTx pool runner step3.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, ownWdr⟩
    let step5 := stepTx pool runner step4.2 ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H, []⟩
    let step6 := stepTx pool runner step5.2 ⟨.terminal cForged, (ShaCall.terminal cForged).run dc lc H, []⟩
    rw [hFullTsShape H] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact devnetExecRunner_agaveExec_nonTerminal infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf deployState cInit _ [] (not_hasTerminalMagic_of_init cInit.data hInitMagic) hc r hr
    · exact devnetExecRunner_agaveExec_nonTerminal infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step0.2 cDep _ [] (not_hasTerminalMagic_of_deposit cDep.data hDepMagic) hc r hr
    · exact devnetExecRunner_agaveExec_nonTerminal infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step1.2 cCkpt _ [] (not_hasTerminalMagic_of_ckpt cCkpt.data hCkptMagic) hc r hr
    · exact devnetExecRunner_agaveExec_upload infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step2.2 _ [] hc r hr
    · exact devnetExecRunner_agaveExec_terminal_of_solanaSpec infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step3.2 cWdr _ ownWdr hWdrExec hc r hr
    · have hDblF : step5.1.1.committed = false := by
        dsimp only [step5, stepTx]; rw [ite_eq_left ⟨hDblPool, hDblMagic⟩]; exact hDblNeverH H
      exact absurd hc (by rw [hDblF]; decide)
    · have hForgedF : step6.1.1.committed = false := by
        dsimp only [step6, stepTx]; rw [ite_eq_left ⟨hForgedPool, hForgedMagic⟩]; exact hForgedNeverH H
      exact absurd hc (by rw [hForgedF]; decide)
  -- 2. PROVE `hAs8i` across ALL oracles `H`, then DERIVE `SplVaultSpecValid`, `SplVaultShape ... step0H0.2`,
  --    and `SplVaultShape ... step3H0.2` directly from `AS8I` via `E2ESplGenesisBridge`!
  have hAs8iAt : ∀ sv' ∈ spls, ∀ H,
      ∃ pre0 initTx mid0 ixInit infosInit sgInit bInit aInit okInit bodyInit masterAcc mintAcc vaultAcc aBump,
        (fullTs H).take 4 = pre0 ++ initTx :: mid0 ∧
        initTx.1.committed = true ∧
        initTx.1.instructions = [.call ixInit infosInit sgInit bInit aInit okInit bodyInit] ∧
        ixInit.program_id = pool ∧
        ixInit.data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] ∧
        infosInit.val.length = 14 ∧
        Slice.index_usize infosInit 0#usize = .ok masterAcc ∧
        Slice.index_usize infosInit 9#usize = .ok mintAcc ∧
        Slice.index_usize infosInit 10#usize = .ok vaultAcc ∧
        mintAcc.key = sv'.mint ∧
        vaultAcc.key = sv'.vaultKey ∧
        sv'.initial = initTx.1.after sv'.vaultKey ∧
        vault.pool_v1_vault_authority_address pool masterAcc.key = .ok (sv'.authority, aBump) ∧
        (initTx.1.before sv'.authority).copied_owner = system ∧
        sv'.authority ≠ system ∧
        (∀ inc, SOLANA_INCINERATOR_ID = .ok inc → sv'.authority ≠ inc) := by
    intro sv' hsv' H
    simp only [spls, List.mem_singleton] at hsv'; subst sv'
    let step0 := stepTx pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩
    let step1 := stepTx pool runner step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩
    let step2 := stepTx pool runner step1.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H, []⟩
    let step3 := stepTx pool runner step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H, []⟩
    obtain ⟨hInitComH, _, _, _, _, _, _, _, _⟩ :=
      devnetExecRunner_init_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf deployState cInit _ [] hInitPool hInitMagic hInitExec
    have hS0Eq : step0.2 = step0H0.2 :=
      devnetExecRunner_nonTerminal_after_indep infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf deployState cInit _ _ [] []
        (not_hasTerminalMagic_of_init cInit.data hInitMagic)
    have hTake4 : (fullTs H).take 4 = [] ++ step0.1 :: [step1.1, step2.1, step3.1] := by
      rw [hFullTsShape H]; rfl
    have hDataTake4 : (vecOfSlice cInit.data).slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] := by
      rw [vecOfSlice_slice]; exact hInitMagic
    refine ⟨[], step0.1, [step1.1, step2.1, step3.1],
      { program_id := cInit.pool, accounts := metasOf deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩,
        data := vecOfSlice cInit.data },
      cInit.accounts, [ks.payer], debitFee deployState ks.payer 5000,
      runner.postState deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩,
      step0.1.1.committed, (bodyOf deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩).toExec,
      mInitAcc, mintInitAcc, vaultInitAcc, aBumpInit,
      hTake4, hInitComH, rfl, hInitPool, hDataTake4, hInitLen14,
      hInitIdx0, hInitIdx9, hInitIdx10, hInitMint, hInitVault,
      by change sv.initial = step0.2 sv.vaultKey; rw [hS0Eq]; exact hInitCopyBind,
      hInitAuthPda, hAuthDeploySys, hAuthNeSys, hAuthNeInc⟩
  have hDischInit : SplVaultSpecValid pool token system sv ∧
      SplVaultShape pool token system sv step0H0.2 := by
    obtain ⟨hInitComH0, _, _, _, _, _, _, _, _⟩ :=
      devnetExecRunner_init_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf deployState cInit _ [] hInitPool hInitMagic hInitExec
    have hDataTake4 : (vecOfSlice cInit.data).slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] := by
      rw [vecOfSlice_slice]; exact hInitMagic
    have hTake1 : (fullTs H0).take 1 = [] ++ step0H0.1 :: [] := by rw [hFullTsShape H0]; rfl
    have hDisch1 := as8i_pre_genesis_discharges_vault_spec_and_shape dc lc cellBytes1
      (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged) roundStep6 1 6 0
      pool token system cellLamports rows deployState runner (rootEnv H0) H0 sv
      hUnseeded hCopyOA hDataEmpty hTransferPres hTokOwner hSplCpi
      (hAdopted H0) (hPoolExec H0) (hRetAttr H0) (hCopyVis H0)
      (hCopyTwoFull H0) (hNonPoolFull H0) (hNonSigFull H0)
      ⟨[], step0H0.1, [],
       { program_id := cInit.pool, accounts := metasOf deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, []⟩,
         data := vecOfSlice cInit.data },
       cInit.accounts, [ks.payer], debitFee deployState ks.payer 5000,
       runner.postState deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, []⟩,
       step0H0.1.1.committed, (bodyOf deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, []⟩).toExec,
       mInitAcc, mintInitAcc, vaultInitAcc, aBumpInit,
       hTake1, hInitComH0, rfl, hInitPool, hDataTake4, hInitLen14,
       hInitIdx0, hInitIdx9, hInitIdx10, hInitMint, hInitVault,
       hInitCopyBind, hInitAuthPda, hAuthDeploySys, hAuthNeSys, hAuthNeInc⟩
    have hInitStEq : campaignFinalState pool runner deployState
        (((eval H0 driver).2.map ShaFrame.visible).take 1) = step0H0.2 := by
      rw [sevenRoundSelectCond_frames]; rfl
    exact ⟨hDisch1.1, by rw [← hInitStEq]; exact hDisch1.2⟩
  have hSvValid : SplVaultSpecValid pool token system sv := hDischInit.1
  have hInitShape : SplVaultShape pool token system sv step0H0.2 := hDischInit.2
  have hStep3Shape : SplVaultShape pool token system sv step3H0.2 := by
    have hDisch4 := as8i_pre_genesis_discharges_vault_spec_and_shape dc lc cellBytes1
      (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged) roundStep6 4 3 0
      pool token system cellLamports rows deployState runner (rootEnv H0) H0 sv
      hUnseeded hCopyOA hDataEmpty hTransferPres hTokOwner hSplCpi
      (hAdopted H0) (hPoolExec H0) (hRetAttr H0) (hCopyVis H0)
      (hCopyTwoFull H0) (hNonPoolFull H0) (hNonSigFull H0)
      (hAs8iAt sv List.mem_cons_self H0)
    have hSt3Eq : campaignFinalState pool runner deployState
        (((eval H0 driver).2.map ShaFrame.visible).take 4) = step3H0.2 := by
      rw [sevenRoundSelectCond_frames]; rfl
    rw [← hSt3Eq]; exact hDisch4.2
  -- 3. Instantiate `theoremA5_SPL_from_as8i_genesis` (ZERO assumed `Initial11`/`Canonical11`/`SplVaultShape`!):
  have hInitStart : ∀ H,
      SourceStartClean pool ks.master masterBytes
        (stepTx pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩).1 :=
    fun H => devnetExecRunner_sourceStartClean_cond dc lc pool token system cellBytes1
      cellLamports rows infra (envOf H0) metasOf bodyOf cInit ((ShaCall.terminal cInit).run dc lc H) [] mInitAcc
      hInitPool hInitMagic hInitIdx0 hInitMaster hInitExec
  have hInitEx : ∀ H, ∃ pre initTx rest, fullTs H = pre ++ initTx :: rest ∧
      Nonempty (SourceStartClean pool ks.master masterBytes initTx) := by
    intro H
    let ownWdr := (eval H (askShaN realisticOwnQ9 (ShaCall.terminal cWdr))).1
    let step0 := stepTx pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩
    let step1 := stepTx pool runner step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩
    let step2 := stepTx pool runner step1.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H, []⟩
    let step3 := stepTx pool runner step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H, []⟩
    let step4 := stepTx pool runner step3.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, ownWdr⟩
    let step5 := stepTx pool runner step4.2 ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H, []⟩
    let step6 := stepTx pool runner step5.2 ⟨.terminal cForged, (ShaCall.terminal cForged).run dc lc H, []⟩
    exact ⟨[], step0.1, [step1.1, step2.1, step3.1, step4.1, step5.1, step6.1], hFullTsShape H, ⟨hInitStart H⟩⟩
  have hA5 := theoremA5_SPL_from_as8i_genesis dc lc D d0 ContractAny cellBytes1 refBytes borrow deref
    (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged) roundStep6 4 3 0 padding realisticA5QCond 7
    pool token system ks.master masterBytes cellLamports rows deployState runner rootEnv spls
    realisticA5QPExtCond H0
    ContractReserve hBox8 (by decide) (by decide)
    (fun H => (sevenRoundSelectCond_budgets infra dc lc cInit cDep cCkpt cWdr cDbl cForged H).2.2.1)
    (fun H => (sevenRoundSelectCond_budgets infra dc lc cInit cDep cCkpt cWdr cDbl cForged H).2.2.2)
    hAdopted hPoolExec hRetAttr hCopyVis hInitCopyVis
    hUnseeded hCopyOA hDataEmpty hTransferPres
    hCopyTwoFull hTokOwner hSplCpi hNonPoolFull hNonSigFull
    hInitEx hAs8iAt hF1CR
  -- 4. Concrete 7-round SPL lifecycle at `H0`:
  have hSevenRoundH0 : ∃ txInit txDep txCkpt txUpload txWdr txDbl txForged,
      fullTs H0 = [txInit, txDep, txCkpt, txUpload, txWdr, txDbl, txForged] ∧
      txInit.1.committed = true ∧
      SplVaultShape pool token system sv txInit.1.after ∧
      txDep.1.committed = true ∧
      splVaultAmount (txInit.1.after sv.vaultKey) < splVaultAmount (txDep.1.after sv.vaultKey) ∧
      txCkpt.1.committed = true ∧
      txUpload.1.committed = true ∧
      txUpload.1.after sv.vaultKey = txCkpt.1.after sv.vaultKey ∧
      txWdr.1.committed = true ∧
      (∃ (logWdr : _) (inputsWdr : _) (nWdr : _) (wp : vault.LegacyWithdrawalTransferPlanV1),
        processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr) ∧
        4 ≤ logWdr.length ∧ verifierRecords logWdr ≠ [] ∧
        pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
        pair_forest.load_terminal_inputs_v1 pool cDbl.accounts cDbl.data = .ok (.Ok inputsWdr) ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputsWdr.request.public = .ok nWdr ∧
        nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool ks.master (fullTs H0) ∧
        SplVaultShape pool token system sv txWdr.1.after ∧
        0 < wp.amount.val ∧
        splVaultAmount (txWdr.1.after sv.vaultKey) < splVaultAmount (txUpload.1.after sv.vaultKey)) ∧
      (∃ postMarkerAcc,
        postMarkerAcc.owner = pool ∧
        ((cellBytes1 ∘ dc) postMarkerAcc.data).val.length = 208 ∧
        history.page_bytes_are_zero ((cellBytes1 ∘ dc) postMarkerAcc.data) = .ok false ∧
        (∀ prep, nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc ≠ .ok (.Ok prep))) ∧
      (∀ H, terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = false) ∧
      (∀ env log, processTraceAt7S solanaSpec env pool cDbl.accounts cDbl.data [] ≠ .ok (.Ok (), log)) ∧
      txDbl.1.committed = false ∧
      splVaultAmount (txDbl.1.after sv.vaultKey) = splVaultAmount (txWdr.1.after sv.vaultKey) ∧
      (∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false) ∧
      (∀ env log,
        processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc) → False) ∧
      txForged.1.committed = false ∧
      splVaultAmount (txForged.1.after sv.vaultKey) = splVaultAmount (txDbl.1.after sv.vaultKey) := by
    let step5H0 := stepTx pool runner step4H0.2 ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H0, []⟩
    let step6H0 := stepTx pool runner step5H0.2 ⟨.terminal cForged, (ShaCall.terminal cForged).run dc lc H0, []⟩
    obtain ⟨hInitCom, _, _, _, _, _, _, _, _⟩ :=
      devnetExecRunner_init_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf deployState cInit _ _ hInitPool hInitMagic hInitExec
    obtain ⟨hDepCom, _, _, _, _, _, _, _, _, _, _⟩ :=
      devnetExecRunner_dep_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf step0H0.2 cDep _ _ hDepPool hDepMagic hDepExec
    obtain ⟨hCkptCom, _, _, _, _, _, _, _, _⟩ :=
      devnetExecRunner_ckpt_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf step1H0.2 cCkpt _ _ hCkptPool hCkptMagic hCkptExec
    obtain ⟨hWdrCom, logWdr, inputsWdr, nWdr, wp, hTrWdr, hWdrGe4, _, hVerNe,
      hLoadWdr, hNullWdr, _, hSingle, hWdrShapePost, hWpPos, hDebitLt⟩ :=
      devnetExecRunner_spl_wdr_commits_and_debits dc lc H0 cellBytes1 ks cellLamports rows hTokOwner hSplCpi infra
        (envOf H0) metasOf bodyOf step3H0.2 sv cWdr ownWdrH0 mWdrAcc hSvKey hSvValid hStep3Shape
        hWdrPool hWdrMagic hWdrIdx0 hWdrMaster hWdrSpl hWdrExec hWdrCommitH0 hRootsWdrH0 hCopyTwoWdrH0
    have hInputsEq0 : inputsWdr0 = inputsWdr :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoadWdr0.symm.trans hLoadWdr))
    rw [hInputsEq0] at hLoadDbl0
    have hNullMem : nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool ks.master (fullTs H0) := by
      rw [hFullTsShape H0]
      unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
        AspisSequenceInvariants.Multi.committedNullifiersMulti
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      right; right; right; right; left
      unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
        AspisSequenceInvariants.Multi.committedNullifiersMulti at hSingle
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hSingle
      exact hSingle ▸ List.mem_cons_self
    have hDblCom : step5H0.1.1.committed = false := by
      dsimp only [step5H0, stepTx]; rw [ite_eq_left ⟨hDblPool, hDblMagic⟩]; exact hDblNeverH H0
    have hDblVaultEq : splVaultAmount (step5H0.1.1.after sv.vaultKey) = splVaultAmount (step4H0.1.1.after sv.vaultKey) := by
      change splVaultAmount (step5H0.1.1.after sv.vaultKey) = splVaultAmount (step4H0.2 sv.vaultKey)
      unfold Transaction21.after; rw [hDblCom]; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [step5H0, stepTx, runner, devnetExecRunner, debitFee, FeeRollback43]
      rw [hSvKey, ite_eq_right ks.hPV.symm]
    have hForgedCom : step6H0.1.1.committed = false := by
      dsimp only [step6H0, stepTx]; rw [ite_eq_left ⟨hForgedPool, hForgedMagic⟩]; exact hForgedNeverH H0
    have hForgedVaultEq : splVaultAmount (step6H0.1.1.after sv.vaultKey) = splVaultAmount (step5H0.1.1.after sv.vaultKey) := by
      change splVaultAmount (step6H0.1.1.after sv.vaultKey) = splVaultAmount (step5H0.2 sv.vaultKey)
      unfold Transaction21.after; rw [hForgedCom]; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [step6H0, stepTx, runner, devnetExecRunner, debitFee, FeeRollback43]
      rw [hSvKey, ite_eq_right ks.hPV.symm]
    have hStep0After : step0H0.1.1.after = step0H0.2 := rfl
    have hStep1After : step1H0.1.1.after = step1H0.2 := rfl
    have hStep2After : step2H0.1.1.after = step2H0.2 := rfl
    have hStep3After : step3H0.1.1.after = step3H0.2 := by
      have hNePool : infra.proofOwner ≠ pool := infra.hProofOwnNePool
      dsimp only [step3H0, stepTx, uploadProofsCall, uploadProofsIx]; rw [ite_eq_right hNePool]
    have hUpVaultEq : step3H0.1.1.after sv.vaultKey = step2H0.1.1.after sv.vaultKey := by
      rw [hStep3After, hStep2After, hSvKey]; exact hUpVaultH0
    exact ⟨step0H0.1, step1H0.1, step2H0.1, step3H0.1, step4H0.1, step5H0.1, step6H0.1,
      hFullTsShape H0, hInitCom, by rw [hStep0After]; exact hInitShape,
      hDepCom, by rw [hStep0After, hStep1After]; exact hDepCredit,
      hCkptCom, hUpComH0, hUpVaultEq,
      hWdrCom, ⟨logWdr, inputsWdr, nWdr, wp, hTrWdr, hWdrGe4, hVerNe, hLoadWdr, hLoadDbl0, hNullWdr,
        hNullMem, hWdrShapePost, hWpPos, by rw [hStep3After]; exact hDebitLt⟩,
      ⟨_, hPMOwn, hPMLen208, hPMNz, hPMClsNever⟩,
      hDblNeverH, hDblNeverSolana, hDblCom, hDblVaultEq,
      hForgedNeverH, hForgedNeverSolana, hForgedCom, hForgedVaultEq⟩
  have hTrackedHead : ∀ H, ∃ initTx rest, fullTs H = initTx :: rest ∧
      Nonempty { L : Reached.PathLedger D d0 adv 7 dc lc cellBytes1 pool token system
          (cellBytes1 ∘ dc) cellLamports H //
        L.master = ks.master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest } := by
    intro H
    let ownWdr := (eval H (askShaN realisticOwnQ9 (ShaCall.terminal cWdr))).1
    let step0 := stepTx pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩
    let step1 := stepTx pool runner step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩
    let step2 := stepTx pool runner step1.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H, []⟩
    let step3 := stepTx pool runner step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H, []⟩
    let step4 := stepTx pool runner step3.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, ownWdr⟩
    let step5 := stepTx pool runner step4.2 ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H, []⟩
    let step6 := stepTx pool runner step5.2 ⟨.terminal cForged, (ShaCall.terminal cForged).run dc lc H, []⟩
    exact ⟨step0.1, [step1.1, step2.1, step3.1, step4.1, step5.1, step6.1], hFullTsShape H,
      hA5.2.2.2.2.2.2.1 H ks.master masterBytes [] step0.1 [step1.1, step2.1, step3.1, step4.1, step5.1, step6.1]
        (hFullTsShape H) (hInitStart H)⟩
  have hV0 := s0_devnetDeploy_at_vault ks infra
  have hV0Len : (deployState sv.vaultKey).copied_data.deref.val.length = 0 := by
    dsimp only [deployState]; rw [hSvKey, hV0]; rfl
  exact ⟨s0_devnetDeploy_preInitClean ks infra masterBytes,
    by dsimp only [deployState]; rw [hSvKey, hV0], hV0Len,
    hSvValid,
    (H0_in_campaignMass_support_cond (domV D d0 adv 7) H0).2,
    hPoolExec,
    fun H => ⟨(sevenRoundSelectCond_budgets infra dc lc cInit cDep cCkpt cWdr cDbl cForged H).2.1,
              (sevenRoundSelectCond_budgets infra dc lc cInit cDep cCkpt cWdr cDbl cForged H).2.2.1⟩,
    hSevenRoundH0, hTrackedHead, hA5.1, hA5.2.1, hA5.2.2.2.2.1⟩

/-! ## 5. Unconditional Non-Vacuous Joint Satisfiability of SPL-R1..R5 (SPL-F4 & SPL2-N1) -/

/-- **Unconditional Non-Vacuous Joint Satisfiability (SPL-F4 & SPL2-N1)**: All five ADOPTED
(owner, 20 Dec 2026) SPL runtime rows (`SPL-R1`..`SPL-R5`) are simultaneously satisfiable on a single
concrete `(execute, execCopyOne, u, s, v, w, lp)` interpretation where `execute` returns
`.ok (.Ok (st a1.key, st a2.key))` on EVERY in-bounds `(i1, i2)` pair and `execCopyOne` returns
`.ok (.Ok (st a.key))` on EVERY in-bounds index `idx`. -/
theorem spl_rows_jointly_satisfiable_unconditional
    (pool token system : solana_pubkey.Pubkey)
    (st : PhysicalAccountState) (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (r : Execution21) (hEq : r.post = r.pre)
    (hNonSig : RootPdaNonSignerRow pool token system r) :
    ∃ (execute : SignedCopyTwoSemantics)
      (execCopyOne : solana_instruction.Instruction → Slice solana_account_info.AccountInfo → Usize →
        Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError))
      (u : InvocationPostState) (s : SignedInvocationPostState)
      (v : InvocationPostState) (w : WriteDataPostState)
      (lp : TransferLamportsPostState),
      (∀ ix infos seeds i1 i2 a1 a2,
        Slice.index_usize infos i1 = .ok a1 →
        Slice.index_usize infos i2 = .ok a2 →
        execute ix infos seeds i1 i2 = .ok (.Ok (st a1.key, st a2.key))) ∧
      (∀ ix infos idx a,
        Slice.index_usize infos idx = .ok a →
        execCopyOne ix infos idx = .ok (.Ok (st a.key))) ∧
      SignedCopyTwoCpiReadbackRow32For execute execCopyOne u s v w lp st log ∧
      TokenCpiOwnerWriteRow pool token system u s ∧
      SplTokenProgramPoolCpiRow pool token system u s ∧
      NonPoolSplTokenCustodyRow pool token system r ∧
      RootPdaNonSignerRow pool token system r := by
  let u : InvocationPostState := fun _ _ st0 => st0
  let s : SignedInvocationPostState := fun _ _ _ st0 => st0
  let v : InvocationPostState := fun _ _ st0 => st0
  let w : WriteDataPostState := fun _ _ _ _ st0 => st0
  let lp : TransferLamportsPostState := fun _ _ _ st0 => st0
  let execute : SignedCopyTwoSemantics := fun _ infos _ i1 i2 =>
    match (Slice.index_usize infos i1).match, (Slice.index_usize infos i2).match with
    | .ok a1, .ok a2 => .ok (.Ok (st a1.key, st a2.key))
    | _, _ => .ok (.Err .InvalidAccountData)
  let execCopyOne : solana_instruction.Instruction → Slice solana_account_info.AccountInfo → Usize →
      Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError) :=
    fun _ infos idx =>
      match (Slice.index_usize infos idx).match with
      | .ok a => .ok (.Ok (st a.key))
      | _ => .ok (.Err .InvalidAccountData)
  have hEffId : ∀ e : Entry32 processor.SolanaPoolCpiRuntimeV1,
      effect32 u s v w lp st e = st := by
    intro e
    cases e with
    | pool c => cases c <;> rfl
    | verifier c => cases c; rfl
    | WRITE _ _ _ _ _ => rfl
    | TRANSFER_LAMPORTS _ _ _ _ => rfl
  refine ⟨execute, execCopyOne, u, s, v, w, lp, ?_, ?_, ?_, ?_, ?_, ?_, hNonSig⟩
  · intro ix infos seeds i1 i2 a1 a2 h1 h2
    simp only [execute, h1, h2, Result.match.ok]
  · intro ix infos idx a h1
    simp only [execCopyOne, h1, Result.match.ok]
  · induction log with
    | nil => trivial
    | cons e rest ih =>
      refine ⟨?_, by rw [hEffId e]; exact ih⟩
      cases e with
      | pool c =>
        cases c with
        | invoke_signed_copy_two_v1 _ _ ix infos seeds i1 i2 res =>
          cases res with
          | Err _ => trivial
          | Ok pair =>
            rcases pair with ⟨c1, c2⟩
            intro hExec
            refine ⟨?_, ?_⟩
            · intro a1 h1
              dsimp only [execute] at hExec; rw [h1] at hExec
              cases hm2 : (Slice.index_usize infos i2).match with
              | ok a2 =>
                simp only [Result.match.ok, hm2] at hExec
                exact (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hExec))).1
              | vis _ _ => simp only [Result.match.ok, hm2] at hExec; cases Result.ok_injective hExec
              | div => simp only [Result.match.ok, hm2] at hExec; cases Result.ok_injective hExec
            · intro a2 h2
              dsimp only [execute] at hExec; rw [h2] at hExec
              cases hm1 : (Slice.index_usize infos i1).match with
              | ok a1 =>
                simp only [Result.match.ok, hm1] at hExec
                exact (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hExec))).2
              | vis _ _ => simp only [Result.match.ok, hm1] at hExec; cases Result.ok_injective hExec
              | div => simp only [Result.match.ok, hm1] at hExec; cases Result.ok_injective hExec
        | invoke_copy_v1 _ _ ix infos idx res =>
          cases res with
          | Err _ => trivial
          | Ok copy =>
            intro hExec a h1
            dsimp only [execCopyOne] at hExec; rw [h1] at hExec
            simp only [Result.match.ok] at hExec
            exact core.result.Result.Ok.inj (Result.ok_injective hExec)
        | _ => trivial
      | _ => trivial
  · exact fun _ _ =>
      ⟨fun _ _ _ _ _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩,
       fun _ _ _ _ _ hSafe => ⟨fun _ => hSafe, fun _ _ => hSafe⟩,
       fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSafe => hSafe⟩
  · exact ⟨⟨fun _ _ _ _ _ _ _ _ => ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
            fun _ _ _ _ _ _ hSafe => ⟨hSafe, fun _ => hSafe⟩⟩,
           fun _ _ _ _ _ _ _ _ hS => ⟨hS, le_refl _⟩,
           fun _ _ _ _ _ _ _ _ hS => ⟨hS, fun _ => le_refl _⟩⟩
  · intro _ _ _ hShape
    rw [hEq]
    exact ⟨hShape, le_rfl⟩

/-- **SPL2-N1 Concrete Non-Vacuous Joint Satisfiability on a `.call` Root with Non-Empty `infos`**:
Simultaneously satisfies all five ADOPTED (owner, 20 Dec 2026) SPL runtime rows (`SPL-R1`..`SPL-R5`) on a
concrete `.call` root carrying non-empty `infos = [acc]` (`acc.is_signer = false`), exercising
BOTH `SPL-R1` (`.ok (.Ok ...)`) AND `SPL-R5` (non-vacuous `.call` branch). -/
theorem spl_rows_jointly_satisfiable_concrete
    (pool token system : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction)
    (acc : solana_account_info.AccountInfo) (hAccNoSig : acc.is_signer = false)
    (st : PhysicalAccountState) (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) :
    ∃ (execute : SignedCopyTwoSemantics)
      (execCopyOne : solana_instruction.Instruction → Slice solana_account_info.AccountInfo → Usize →
        Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError))
      (u : InvocationPostState) (s : SignedInvocationPostState)
      (v : InvocationPostState) (w : WriteDataPostState)
      (lp : TransferLamportsPostState) (r : Execution21),
      r = .call ix (Slice.from [acc] (by scalar_tac)) [] st st true (.atom st st) ∧
      (∀ ix' infos seeds i1 i2 a1 a2,
        Slice.index_usize infos i1 = .ok a1 →
        Slice.index_usize infos i2 = .ok a2 →
        execute ix' infos seeds i1 i2 = .ok (.Ok (st a1.key, st a2.key))) ∧
      (∀ ix' infos idx a,
        Slice.index_usize infos idx = .ok a →
        execCopyOne ix' infos idx = .ok (.Ok (st a.key))) ∧
      SignedCopyTwoCpiReadbackRow32For execute execCopyOne u s v w lp st log ∧
      TokenCpiOwnerWriteRow pool token system u s ∧
      SplTokenProgramPoolCpiRow pool token system u s ∧
      NonPoolSplTokenCustodyRow pool token system r ∧
      RootPdaNonSignerRow pool token system r := by
  let r : Execution21 := .call ix (Slice.from [acc] (by scalar_tac)) [] st st true (.atom st st)
  have hNonSig : RootPdaNonSignerRow pool token system r := by
    intro _ _ a ha _
    simp only [Slice.from_val, List.mem_singleton] at ha
    subst ha
    exact hAccNoSig
  obtain ⟨execute, execCopyOne, u, s, v, w, lp, hOk, hOk1, h1, h2, h3, h4, h5⟩ :=
    spl_rows_jointly_satisfiable_unconditional pool token system st log r rfl hNonSig
  exact ⟨execute, execCopyOne, u, s, v, w, lp, r, rfl, hOk, hOk1, h1, h2, h3, h4, h5⟩

#print axioms value_unit_from_decimals_pos
#print axioms txWdr_leaves_occupied_208_marker_spl
#print axioms devnetExecRunner_spl_wdr_commits_and_debits
#print axioms nonvacuity_theoremA5_SPL_conditional
#print axioms spl_rows_jointly_satisfiable_unconditional
#print axioms spl_rows_jointly_satisfiable_concrete

end AspisE2E.Spl
