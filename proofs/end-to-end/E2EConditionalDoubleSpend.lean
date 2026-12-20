import E2EConditionalLayoutBridge
import E2EValidWithdrawalExecutes
import E2EWitnessV10Components

/-!
# E2EConditionalDoubleSpend — Derived 208-Byte Post-Payout Double-Spend Rejection (B10-4 / B11-3)

Repairs Audit B10 Finding B10-4 and updates for Audit B11 (`e2e-conditional3`):
zero spliced 192-byte checkpoint bytes; zero completeness rows; zero `hDblFail` / `hUnearned` /
`hPayerPres`:

1. **`txWdr_leaves_occupied_208_marker`**:
   From the committed Round-4 withdrawal transaction `txWdr` produced by `devnetExecRunner`
   together with the already-adopted `AdoptedRootRows` and `SignedCopyCpiReadbackRow32`, applies
   `AspisSequenceInvariants.PoolSeq58V2.PortS.terminal_root_marker_postS (sp := solanaSpec)` and
   `AspisSequenceInvariants.PoolSeq58.encoded_marker_nonzero` to DERIVE that on `cWdr`'s exact
   marker account `maWdr` in `txWdr.1.after`:
   - `(txWdr.1.after maWdr.key).copied_owner = pool`,
   - `(txWdr.1.after maWdr.key).copied_data.deref.val = markerImage.val` where
     `encode_pool_v1_nullifier_marker payload = .ok (.Ok markerImage)`,
   - `(txWdr.1.after maWdr.key).copied_data.deref.val.length = 208` (exact marker length!),
   - `history.page_bytes_are_zero (txWdr.1.after maWdr.key).copied_data.deref = .ok false`,
   - `AspisRefine.State.Occupied pool txWdr.1.after maWdr.key`.
2. **`occupied_208_marker_classify_rejects_past_len_guard`**:
   On a Pool-owned **208-byte** writable non-signer non-executable marker account with
   `page_bytes_are_zero = .ok false`:
   - execution **passes** the `i != 208` length check (defeating Audit B10 Probe C1),
   - `classify_nullifier_marker_account_v1` and `recheck_pair_forest_nullifier_marker_v1` reject
     unconditionally (`≠ .ok (.Ok prep)`), AND
   - whenever `try_borrow_data`, `deref`, and `decode_pool_v1_nullifier_marker` return `.ok (.Ok _)`,
     `classify_nullifier_marker_account_v1` returns exact error
     `PoolV1ProgramError.NullifierAlreadyConsumed`.
3. **`occupied_208_double_spend_from_withdrawal`**:
   Uses `buildPostPayoutDblCall` (from `E2EValidWithdrawalExecutes`) to build `cDbl` from `cWdr` by
   replacing ONLY `cWdr.accounts[layoutWdr.marker_index]` with
   `postMarkerAcc := { maWdr with owner := (postWdrState maWdr.key).copied_owner, data := postMarkerCell }`
   (linked via pure `EntryData`: `cellBytes postMarkerCell = (postWdrState maWdr.key).copied_data.deref`),
   and derives:
   - `load_terminal_inputs_v1 pool cDbl.accounts cDbl.data = .ok (.Ok inputsWdr)` (same request/nullifier),
   - `postMarkerAcc.owner = pool`, `(cellBytes postMarkerAcc.data).val.length = 208`,
     `page_bytes_are_zero (cellBytes postMarkerAcc.data) = .ok false`,
   - `∀ H, terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = false`,
   - `∀ env log, processTraceAt7S solanaSpec env pool cDbl.accounts cDbl.data [] ≠ .ok (.Ok (), log)`.
4. **`unconditional_nonvacuity_init_deposit_ckpt_and_rejections`**:
   Updated for the devnet-ordered deploy state `s0_devnetDeploy ks infra` (`ks.vault`, `proofKey`,
   and `forgedProofKey` start System-owned with `0` lamports and `0` bytes; full 7-round mainnet
   rent budget `118,297,080 ≤ 1,000,000,000`; decoded V2 registry & entry).

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

noncomputable section

namespace AspisE2E.ConditionalDoubleSpend

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisX2 AspisX2.PortS
open AspisRefine
open AspisRefine.Payment
open AspisRefine.Pool (spend_layout_checks)
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.Combined32 (Entry32)
open AspisRefine.Pool.Combined32.PortS (terminalTrace32S run32S)
open AspisRefine.State.MarkerFold33.PortS
open AspisE2E.LeafTreeCore (PreInitClean PoolTreeStateInv)
open AspisE2E.Assembly.DS
open AspisE2E.PoolDispatch32.PortS
open AspisE2E.PortH (solanaSpec oracleSpec)
open AspisE2E.OracleRow
open AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha
open AspisE2E.PortH.G1
open AspisE2E.PortH.CampaignTrace
open AspisE2E.PortH.ProposedRuntime
open AspisE2E.PortH.NonVacuity
open AspisE2E.F16BoundCorollary.PortS (answer answer_eq)
open AspisE2E.PoolExecWitness (PoolWitnessKeys6)
open AspisE2E.TheoremA4WitnessV6
open AspisE2E.PreGenesisWitnessV7
open AspisE2E.PayoutWitnessV9
open AspisE2E.ValidWithdrawal
open AspisE2E.WitnessV10Components
open AspisE2E.ConditionalLayoutBridge
open AspisE2E.CampaignConservation (extendWith campaignMass)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisE2E.TheoremB3 (toHonestProg)
open AspisRREnv (ProgReadsBounded)

local notation "solana" =>
  AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Metadata & 208-Byte Occupied-Page Classifier Lemmas -/

/-- Any marker account accepted by `classify_nullifier_marker_account_v1` has
`executable = false`, `is_signer = false`, and `is_writable = true`. -/
theorem classify_marker_ok_metadata
    (pool : solana_pubkey.Pubkey)
    (ma : AspisX2.solana_account_info.AccountInfo)
    (prep : AspisX2.nullifier.NullifierMarkerPreparationV1)
    (hCls : AspisX2.nullifier.classify_nullifier_marker_account_v1 pool ma = .ok (.Ok prep)) :
    ma.executable = false ∧ ma.is_signer = false ∧ ma.is_writable = true := by
  unfold AspisX2.nullifier.classify_nullifier_marker_account_v1 at hCls
  cases hEx : ma.executable with
  | true =>
    rw [hEx] at hCls
    simp only [↓reduceIte] at hCls
    obtain ⟨_, _, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCls
    cases Result.ok_injective hEq
  | false =>
    rw [hEx] at hCls
    simp only [Bool.false_eq_true, ↓reduceIte] at hCls
    cases hSg : ma.is_signer with
    | true =>
      rw [hSg] at hCls
      simp only [↓reduceIte] at hCls
      obtain ⟨_, _, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCls
      cases Result.ok_injective hEq
    | false =>
      rw [hSg] at hCls
      simp only [Bool.false_eq_true, ↓reduceIte] at hCls
      cases hWr : ma.is_writable with
      | false =>
        rw [hWr] at hCls
        simp only [Bool.false_eq_true, ↓reduceIte] at hCls
        obtain ⟨_, _, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCls
        cases Result.ok_injective hEq
      | true =>
        exact ⟨rfl, rfl, rfl⟩

/-- **B10-4 Classifier Theorem (208-byte occupied marker passes length guard)**:
On a Pool-owned, writable, non-signer, non-executable **208-byte** marker account with
`page_bytes_are_zero = .ok false`:
1. Both `classify_nullifier_marker_account_v1` and `recheck_pair_forest_nullifier_marker_v1`
   reject unconditionally (`≠ .ok (.Ok prep)`), passing the `i != 208` length guard and entering the
   occupied-page branch.
2. Whenever `try_borrow_data`, `deref`, and `decode_pool_v1_nullifier_marker` return `.ok (.Ok _)`,
   `classify_nullifier_marker_account_v1` returns the exact `NullifierAlreadyConsumed` error. -/
theorem occupied_208_marker_classify_rejects_past_len_guard
    (cellBytes : PoolCellBytes)
    (hCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (hEqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey)
    (ma : AspisX2.solana_account_info.AccountInfo)
    (hEx : ma.executable = false)
    (hSg : ma.is_signer = false)
    (hWr : ma.is_writable = true)
    (hOwn : ma.owner = pool)
    (hLen208 : (cellBytes ma.data).val.length = 208)
    (hNz : AspisX2.history.page_bytes_are_zero (cellBytes ma.data) = .ok false) :
    (∀ prep, AspisX2.nullifier.classify_nullifier_marker_account_v1 pool ma ≠ .ok (.Ok prep)) ∧
    (∀ prep, AspisX2.nullifier.recheck_pair_forest_nullifier_marker_v1 pool ma ≠ .ok (.Ok prep)) ∧
    (∀ ref rel s decoded,
      solana_account_info.AccountInfo.try_borrow_data ma = .ok (.Ok ref, rel) →
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s →
      aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker s = .ok (.Ok decoded) →
      AspisX2.nullifier.classify_nullifier_marker_account_v1 pool ma =
        (do
          let pe ← core.convert.IntoFrom.into
            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
            error.PoolV1ProgramError.NullifierAlreadyConsumed
          ok (core.result.Result.Err pe))) := by
  refine ⟨
    fun prep => occupied_marker_classify_never_ok cellBytes hCarried hEqRow pool ma hOwn (Or.inr hNz) prep,
    fun prep => occupied_marker_recheck_never_ok cellBytes hCarried hEqRow pool ma hOwn (Or.inr hNz) prep,
    ?_⟩
  intro ref rel s decoded hBorrow hDeref hDec
  have hsEq : s = cellBytes ma.data := hCarried ma ref rel s hBorrow hDeref
  have hLenEq : Slice.len s = aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len, aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES, hsEq] using hLen208
  have hNzS : AspisX2.history.page_bytes_are_zero s = .ok false := by
    rw [hsEq]; exact hNz
  have hPubEq : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq ma.owner pool = .ok true := by
    rw [hOwn, hEqRow pool pool]
    simp
  unfold AspisX2.nullifier.classify_nullifier_marker_account_v1
  rw [hEx, hSg, hWr]
  simp only [Bool.false_eq_true, ↓reduceIte, hPubEq, bind_ok, hBorrow, uncurry, hDeref,
    hLenEq, bne_self_eq_false, hNzS, hDec, core.result.Result.is_ok]

/-! ## 2. Marker Extraction From `cWdr` and Post-Payout 208-Byte State Derivation -/

/-- Extract `(inputs, is_native, layout, ma)` and marker metadata from an accepting
`terminalCallSucceeded` run (NO spliced checkpoint account needed!). -/
theorem withdrawal_extracts_marker
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (pool : solana_pubkey.Pubkey) (cWdr : TerminalCall Unit)
    (hSucc : terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true) :
    cWdr.inst = solana ∧ cWdr.pool = pool ∧ cWdr.initial = [] ∧
    ∃ inputs is_native layout ma,
      AspisX2.pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputs) ∧
      AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool cWdr.accounts
        inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok layout) ∧
      (layout.marker_index.val = 4 ∨ layout.marker_index.val = 5) ∧
      layout.marker_index.val < cWdr.accounts.val.length ∧
      Slice.index_usize cWdr.accounts layout.marker_index = .ok ma ∧
      ma.executable = false ∧ ma.is_signer = false ∧ ma.is_writable = true := by
  unfold terminalCallSucceeded at hSucc
  obtain ⟨hInst, hPool, hInit, hAns⟩ := of_decide_eq_true hSucc
  have hRun : ∃ out, (ShaCall.terminal cWdr).run dc lc H0 = .ok ((.Ok (), (), ()), out) := by
    cases hOpt : answer ((ShaCall.terminal cWdr).run dc lc H0) with
    | none => rw [hOpt] at hAns; cases hAns
    | some p =>
      rw [hOpt] at hAns
      rcases p with ⟨⟨res, rt, host⟩, out⟩
      cases res with
      | Err _ => cases hAns
      | Ok u =>
        cases u; cases rt; cases host
        exact ⟨out, (answer_eq _ ((core.result.Result.Ok (), (), ()), out)).mp hOpt⟩
  obtain ⟨log, hRunEq⟩ := hRun
  change terminalWithDigest (sharedDigest H0) (oracleSpec dc lc H0)
      cWdr.inst cWdr.pool cWdr.accounts cWdr.data cWdr.slot cWdr.rent cWdr.runtime cWdr.host cWdr.initial =
      .ok ((.Ok (), (), ()), log) at hRunEq
  rw [hPool] at hRunEq
  obtain ⟨inputs, is_native, layout, ma, prep, hLoad, hNat, hLay, hMa, hCls⟩ :=
    terminalWithDigest_ok_implies_inputs_layout_marker_classify
      (sharedDigest H0) (oracleSpec dc lc H0) cWdr.inst pool cWdr.accounts cWdr.data
      cWdr.slot cWdr.rent cWdr.runtime () cWdr.host () cWdr.initial log hRunEq
  obtain ⟨_, hM45, _, _, _⟩ :=
    spend_layout_checks pool cWdr.accounts inputs.lane inputs.withdrawal inputs.has_fee is_native
      inputs.hints layout hLay
  have hLt : layout.marker_index.val < cWdr.accounts.val.length := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hMa
    by_contra hGe
    have hNone : cWdr.accounts.val[layout.marker_index.val]? = none :=
      List.getElem?_eq_none (Nat.le_of_not_lt hGe)
    rw [hNone] at hMa
    simp at hMa
  obtain ⟨hEx, hSg, hWr⟩ := classify_marker_ok_metadata pool ma prep hCls
  exact ⟨hInst, hPool, hInit, inputs, is_native, layout, ma,
    hLoad, hNat, hLay, hM45, hLt, hMa, hEx, hSg, hWr⟩

/-- **Derived Post-Payout 208-Byte Marker State (`txWdr_leaves_occupied_208_marker`)**:
From the committed Round-4 withdrawal transaction `txWdr` executed by `devnetExecRunner` at `H0`,
together with the already-adopted `AdoptedRootRows` and `SignedCopyCpiReadbackRow32` on `txWdr`,
DERIVES that `txWdr.1.after` (`= res.2`) leaves `cWdr`'s exact marker account `maWdr` as:
- Pool-owned (`(res.2 maWdr.key).copied_owner = ks.pool`),
- Carrying the exact 208-byte `encode_pool_v1_nullifier_marker payload` image (`length = 208`),
- Non-zero (`history.page_bytes_are_zero (res.2 maWdr.key).copied_data.deref = .ok false`),
- `AspisRefine.State.Occupied ks.pool res.2 maWdr.key`. -/
theorem txWdr_leaves_occupied_208_marker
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
      AdoptedRootRows ks.pool (cellBytes1 ∘ dc) cellLamports [trackedVault ks.vault]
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
    dsimp only [res, stepTx]
    rw [ite_eq_left ⟨hPool, hMagic⟩]
    exact hSuccH0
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
  have hPoolRoot : AdoptedPoolRootRows ks.pool (cellBytes1 ∘ dc) cellLamports [trackedVault ks.vault]
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnvOf6 envOf rWdr) rWdr := by
    generalize hrEq : rWdr = r at hAdoptedR
    cases hAdoptedR with
    | poolRoot _ hP => exact hrEq ▸ hP
    | nonPoolRoot ix0 _ _ _ _ _ _ hNe _ _ _ _ _ =>
      dsimp only [rWdr] at hrEq
      injection hrEq with hIx0
      rw [← hIx0] at hNe
      exact absurd hPool hNe
  rcases hPoolRoot with ⟨ix, infos, sg, b0, a0, ok0, body0, hEqR, hProgR, hFaithR, _, hOwnerR, hDataR, hLamR, _, _⟩
  dsimp only [rWdr] at hEqR
  injection hEqR with hIxEq hInfosEq hSgEq hB0Eq hA0Eq hOk0Eq hBody0Eq
  subst hIxEq; subst hInfosEq; subst hSgEq; subst hB0Eq; subst hA0Eq; subst hOk0Eq; subst hBody0Eq
  have hSliceEq : (vecOfSlice cWdr.data).slice = cWdr.data := vecOfSlice_slice cWdr.data
  have hEnvEq : rootEnvOf6 envOf rWdr = envOf cWdr.data := by
    dsimp only [rootEnvOf6, rWdr]; rw [hSliceEq]
  rw [hEnvEq] at hFaithR
  rw [hSliceEq] at hFaithR
  have hReadR : SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost rWdr.pre logWdr := by
    have hR := hReadback hCom rWdr hRootMem
      { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ansH0, own⟩, data := vecOfSlice cWdr.data }
      cWdr.accounts [ks.payer] (debitFee st ks.payer 5000)
      (runner.postState st ⟨.terminal cWdr, ansH0, own⟩) res.1.1.committed
      (bodyOf st ⟨.terminal cWdr, ansH0, own⟩).toExec rfl hPool logWdr
    rw [hEnvEq, hSliceEq] at hR
    exact hR hTrace
  have hPostEqRes2 : rWdr.post = res.2 := by
    dsimp only [rWdr, res, stepTx, Transaction21.after]
    rw [ite_eq_left ⟨hPool, hMagic⟩, hSuccH0]
    rfl
  have hRootSucc : rWdr.RootSuccess := hCom
  obtain ⟨_, _, _, _, inputsS, nS, hLoadS, hNullS⟩ :=
    processTraceAt7S_withdrawal_stages rows.metas (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data
      logWdr hMagic hTrace
  have hRootN : AspisSequenceInvariants.PoolSeq4.rootNullifier ks.pool rWdr = some nS := by
    have hRN := AspisSequenceInvariants.PoolSeq4.rootNullifier_of_call (sg := [ks.payer])
      (b := debitFee st ks.payer 5000) (a := runner.postState st ⟨.terminal cWdr, ansH0, own⟩)
      (s := res.1.1.committed) (body := (bodyOf st ⟨.terminal cWdr, ansH0, own⟩).toExec)
      (ix := { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ansH0, own⟩,
               data := vecOfSlice cWdr.data })
      (infos := cWdr.accounts) hPool (by rw [hSliceEq]; exact hLoadS) hNullS
    exact hRN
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

/-! ## 3. Deterministic 208-Byte Post-Payout Double-Spend Rejection -/

/-- **B10-4 Derived 208-Byte Post-Payout Double-Spend Rejection**:
Given an accepting withdrawal `cWdr`, a post-payout physical state `postWdrState` whose marker
account `maWdr.key` is Pool-owned, **208 bytes**, and non-zero (`page_bytes_are_zero = .ok false`)
(all DERIVED from `txWdr` via `txWdr_leaves_occupied_208_marker`!), and `postMarkerCell` carrying
`(postWdrState maWdr.key).copied_data.deref` (pure `EntryData` link), proves that
`cDbl := buildPostPayoutDblCall cWdr layoutWdr.marker_index maWdr postWdrState postMarkerCell`:
1. targets the EXACT SAME withdrawal request and nullifier (`load_terminal_inputs_v1 = .ok (.Ok inputsWdr)`),
2. presents a Pool-owned, writable, non-signer, non-executable **208-byte** marker account
   `postMarkerAcc` (`length = 208`, passing the `i != 208` length guard!),
3. fails `page_bytes_are_zero = .ok false` (rejecting unconditionally in `classify` and `recheck`,
   and returning `PoolV1ProgramError.NullifierAlreadyConsumed` whenever `decode_pool_v1_nullifier_marker`
   succeeds),
4. rejects across ALL oracles `H` (`∀ H, terminalCallSucceeded pool cDbl (... H) = false`), AND
5. rejects under `processTraceAt7S solanaSpec` (`∀ env log, processTraceAt7S solanaSpec ... ≠ .ok (.Ok (), log)`). -/
theorem occupied_208_double_spend_from_withdrawal
    (cellBytes : PoolCellBytes)
    (hCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (hEqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (pool : solana_pubkey.Pubkey) (cWdr : TerminalCall Unit)
    (hMagicWdr : hasTerminalMagic cWdr.data)
    (hSucc : terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true)
    (inputsWdr : pair_forest.TerminalInputsV1)
    (is_nativeWdr : Bool)
    (layoutWdr : pair_forest.PairForestSpendLayoutV1)
    (maWdr : solana_account_info.AccountInfo)
    (hLoadWdr : pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr))
    (hNatWdr : vault.is_native_sol_identity_v1 inputsWdr.master.identity = .ok is_nativeWdr)
    (hLayWdr : pair_forest.plan_pair_forest_spend_layout_v1 pool cWdr.accounts
      inputsWdr.lane inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints = .ok (.Ok layoutWdr))
    (hM45 : layoutWdr.marker_index.val = 4 ∨ layoutWdr.marker_index.val = 5)
    (hLt : layoutWdr.marker_index.val < cWdr.accounts.val.length)
    (hMaWdr : Slice.index_usize cWdr.accounts layoutWdr.marker_index = .ok maWdr)
    (hMaEx : maWdr.executable = false)
    (hMaSg : maWdr.is_signer = false)
    (hMaWr : maWdr.is_writable = true)
    (postWdrState : PhysicalAccountState)
    (postMarkerCell : AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell (Slice U8)))
    (hPostOwner : (postWdrState maWdr.key).copied_owner = pool)
    (hPostLen : (postWdrState maWdr.key).copied_data.deref.val.length = 208)
    (hPostNz : history.page_bytes_are_zero (postWdrState maWdr.key).copied_data.deref = .ok false)
    (hCellEq : cellBytes postMarkerCell = (postWdrState maWdr.key).copied_data.deref) :
    let postMarkerAcc : solana_account_info.AccountInfo :=
      { maWdr with owner := (postWdrState maWdr.key).copied_owner, data := postMarkerCell }
    let cDbl := buildPostPayoutDblCall cWdr layoutWdr.marker_index maWdr postWdrState postMarkerCell
    cDbl.inst = solana ∧
    cDbl.pool = pool ∧
    cDbl.initial = [] ∧
    cDbl.data = cWdr.data ∧
    hasTerminalMagic cDbl.data ∧
    pair_forest.load_terminal_inputs_v1 pool cDbl.accounts cDbl.data = .ok (.Ok inputsWdr) ∧
    postMarkerAcc.owner = pool ∧
    postMarkerAcc.executable = false ∧
    postMarkerAcc.is_signer = false ∧
    postMarkerAcc.is_writable = true ∧
    (cellBytes postMarkerAcc.data).val.length = 208 ∧
    history.page_bytes_are_zero (cellBytes postMarkerAcc.data) = .ok false ∧
    (∀ prep, nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc ≠ .ok (.Ok prep)) ∧
    (∀ prep, nullifier.recheck_pair_forest_nullifier_marker_v1 pool postMarkerAcc ≠ .ok (.Ok prep)) ∧
    (∀ ref rel s decoded,
      solana_account_info.AccountInfo.try_borrow_data postMarkerAcc = .ok (.Ok ref, rel) →
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s →
      aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker s = .ok (.Ok decoded) →
      nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc =
        (do
          let pe ← core.convert.IntoFrom.into
            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
            error.PoolV1ProgramError.NullifierAlreadyConsumed
          ok (core.result.Result.Err pe))) ∧
    (∀ H, terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = false) ∧
    (∀ env log, processTraceAt7S solanaSpec env pool cDbl.accounts cDbl.data [] ≠ .ok (.Ok (), log)) := by
  intro postMarkerAcc cDbl
  have hInstPoolInit : cWdr.inst = solana ∧ cWdr.pool = pool ∧ cWdr.initial = [] := by
    unfold terminalCallSucceeded at hSucc
    obtain ⟨h1, h2, h3, _⟩ := of_decide_eq_true hSucc
    exact ⟨h1, h2, h3⟩
  rcases hInstPoolInit with ⟨hInst, hPool, hInit⟩
  have hGe4 : 4 ≤ layoutWdr.marker_index.val := by rcases hM45 with h4 | h5 <;> omega
  have hLoadDbl : pair_forest.load_terminal_inputs_v1 pool cDbl.accounts cDbl.data = .ok (.Ok inputsWdr) := by
    dsimp only [cDbl, buildPostPayoutDblCall]
    rw [load_terminal_inputs_v1_congr pool _ cWdr.accounts cWdr.data
      (setSliceAt_len _ _ _)
      (setSliceAt_index_ne _ _ 0#usize _ (by change layoutWdr.marker_index.val ≠ 0; omega))
      (setSliceAt_index_ne _ _ 1#usize _ (by change layoutWdr.marker_index.val ≠ 1; omega))
      (setSliceAt_index_ne _ _ 2#usize _ (by change layoutWdr.marker_index.val ≠ 2; omega))]
    exact hLoadWdr
  have hIdx3Eq : Slice.index_usize cWdr.accounts 3#usize = Slice.index_usize cDbl.accounts 3#usize :=
    (setSliceAt_index_ne cWdr.accounts layoutWdr.marker_index.val 3#usize postMarkerAcc
      (by change layoutWdr.marker_index.val ≠ 3; omega)).symm
  have hMarkerAt : Slice.index_usize cDbl.accounts layoutWdr.marker_index = .ok postMarkerAcc :=
    setSliceAt_index_eq cWdr.accounts layoutWdr.marker_index postMarkerAcc hLt
  have hPostLenCell : (cellBytes postMarkerAcc.data).val.length = 208 := by
    change (cellBytes postMarkerCell).val.length = 208
    rw [hCellEq]; exact hPostLen
  have hPostNzCell : history.page_bytes_are_zero (cellBytes postMarkerAcc.data) = .ok false := by
    change history.page_bytes_are_zero (cellBytes postMarkerCell) = .ok false
    rw [hCellEq]; exact hPostNz
  obtain ⟨hClsNever, hRecheckNever, hAlreadyConsumed⟩ :=
    occupied_208_marker_classify_rejects_past_len_guard cellBytes hCarried hEqRow pool postMarkerAcc
      hMaEx hMaSg hMaWr hPostOwner hPostLenCell hPostNzCell
  have hNeverDigest : ∀ (d : Parts → Result DigestBytes) (sp : AspisE2E.PortH.TerminalSpec)
      (slot : U64) (rent : AspisX2.solana_rent.Rent) (rtOut hOut : Unit) (log : List (Entry32 Unit)),
      terminalWithDigest d sp solana pool cDbl.accounts cDbl.data slot rent () () [] ≠
        .ok ((.Ok (), rtOut, hOut), log) := by
    intro d sp slot rent rtOut hOut log hOk
    obtain ⟨inputs', is_native', layout', ma', prep', hLoad', hNat', hLay', hMa', hCls'⟩ :=
      terminalWithDigest_ok_implies_inputs_layout_marker_classify d sp solana pool
        cDbl.accounts cDbl.data slot rent () rtOut () hOut [] log hOk
    have hInEq : inputs' = inputsWdr :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoadDbl))
    subst inputs'
    have hNatEq : is_native' = is_nativeWdr := Result.ok_injective (hNat'.symm.trans hNatWdr)
    subst is_native'
    have hMarkIdxEq : layout'.marker_index = layoutWdr.marker_index :=
      spend_layout_marker_index_det pool cWdr.accounts cDbl.accounts inputsWdr.lane
        inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints layoutWdr layout'
        hLayWdr hLay' hIdx3Eq
    rw [hMarkIdxEq] at hMa'
    have hMaEq : ma' = postMarkerAcc := Result.ok_injective (hMa'.symm.trans hMarkerAt)
    subst ma'
    exact hClsNever prep' hCls'
  have hNeverH : ∀ H, terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = false := by
    intro H
    by_contra hNotF
    have hTrue : terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = true := by
      cases hb : terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) with
      | true => rfl
      | false => exact absurd hb hNotF
    unfold terminalCallSucceeded at hTrue
    obtain ⟨_, _, _, hAns⟩ := of_decide_eq_true hTrue
    have hRun : ∃ out, (ShaCall.terminal cDbl).run dc lc H = .ok ((.Ok (), (), ()), out) := by
      cases hOpt : answer ((ShaCall.terminal cDbl).run dc lc H) with
      | none => rw [hOpt] at hAns; cases hAns
      | some p =>
        rw [hOpt] at hAns
        rcases p with ⟨⟨res, rt, host⟩, out⟩
        cases res with
        | Err _ => cases hAns
        | Ok u =>
          cases u; cases rt; cases host
          exact ⟨out, (answer_eq _ ((core.result.Result.Ok (), (), ()), out)).mp hOpt⟩
    obtain ⟨log, hRunEq⟩ := hRun
    change terminalWithDigest (sharedDigest H) (oracleSpec dc lc H)
        cDbl.inst cDbl.pool cDbl.accounts cDbl.data cDbl.slot cDbl.rent cDbl.runtime cDbl.host cDbl.initial =
        .ok ((.Ok (), (), ()), log) at hRunEq
    dsimp only [cDbl, buildPostPayoutDblCall] at hRunEq
    rw [hInst, hPool, hInit] at hRunEq
    cases cWdr.runtime; cases cWdr.host
    exact hNeverDigest (sharedDigest H) (oracleSpec dc lc H) cWdr.slot cWdr.rent () () log hRunEq
  have hNeverSolana : ∀ env log,
      processTraceAt7S solanaSpec env pool cDbl.accounts cDbl.data [] ≠ .ok (.Ok (), log) := by
    intro env log hOk
    have hDisp := AspisE2E.CheckpointRoots.PortS.processTraceAt7_with_magicS (sp := solanaSpec)
      env pool cDbl.accounts cDbl.data log hOk
    cases hDisp with
    | init _ _ hM _ _ _ =>
      unfold hasTerminalMagic at hMagicWdr
      change cWdr.data.val.take 4 = _ at hM
      rw [hMagicWdr] at hM; exact absurd hM (by decide)
    | checkpoint _ _ hM _ _ _ =>
      unfold hasTerminalMagic at hMagicWdr
      change cWdr.data.val.take 4 = _ at hM
      rw [hMagicWdr] at hM; exact absurd hM (by decide)
    | deposit _ _ hM _ _ _ =>
      unfold hasTerminalMagic at hMagicWdr
      change cWdr.data.val.take 4 = _ at hM
      rw [hMagicWdr] at hM; exact absurd hM (by decide)
    | terminal clock rent _ _ _ hRun32 =>
      unfold run32S at hRun32
      simp only [Bind.bind, StateT.bind, Pure.pure, StateT.pure] at hRun32
      obtain ⟨⟨⟨ans, sOut, hOut⟩, log'⟩, hTerm, hTail⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRun32
      have hTailEq := Result.ok_injective hTail
      have hAnsEq : ans = .Ok () := (Prod.mk.inj (Prod.mk.inj hTailEq).1).1
      have hTerm2 : terminalWithDigest sdkDigest solanaSpec solana pool cDbl.accounts cDbl.data
          clock.slot rent () () [] = .ok ((.Ok (), sOut, hOut), log') :=
        (terminalWithDigest_sdk solanaSpec solana pool cDbl.accounts cDbl.data clock.slot rent () () []).trans
          (hAnsEq ▸ hTerm)
      exact hNeverDigest sdkDigest solanaSpec clock.slot rent sOut hOut log' hTerm2
  exact ⟨hInst, hPool, hInit, rfl, hMagicWdr, hLoadDbl,
    hPostOwner, hMaEx, hMaSg, hMaWr, hPostLenCell, hPostNzCell,
    hClsNever, hRecheckNever, hAlreadyConsumed, hNeverH, hNeverSolana⟩

/-! ## 4. Unconditional Non-Vacuity Results (Devnet-Ordered Deploy State) -/

/-- **Unconditional non-vacuity for devnet-ordered deploy state, init/deposit/checkpoint magics,
208-byte occupied-marker rejection, and `campaignMass` support** (ZERO `ValidWithdrawalExecutes`,
ZERO completeness rows). -/
theorem unconditional_nonvacuity_init_deposit_ckpt_and_rejections
    (ks : PoolWitnessKeys6) (infra : VerifierInfraDeploy ks)
    (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes)
    (hCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (hEqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (S : Finset Bytes) (H0 : Bytes → State)
    (dI dD dC : Slice U8)
    (hI : dI.val.take 4 = magicAS8I_v10)
    (hD : dD.val.take 4 = magicAS8D_v10)
    (hC : dC.val.take 4 = magicAS8C_v10)
    {α : Type} (ckpt0 : α) :
    PreInitClean ks.pool masterBytes (s0_devnetDeploy ks infra) ∧
    (∀ laneKeys laneLeaves events snapshots,
      ¬ PoolTreeStateInv ks.pool ks.master masterBytes laneKeys laneLeaves events snapshots
          (s0_devnetDeploy ks infra)) ∧
    118297080 ≤ (s0_devnetDeploy ks infra ks.payer).copied_lamports.val ∧
    ((s0_devnetDeploy ks infra ks.vault).copied_owner = ks.system ∧
     (s0_devnetDeploy ks infra ks.vault).copied_lamports.val = 0 ∧
     (s0_devnetDeploy ks infra ks.vault).copied_data.deref.val.length = 0 ∧
     (s0_devnetDeploy ks infra infra.proofKey).copied_owner = ks.system ∧
     (s0_devnetDeploy ks infra infra.proofKey).copied_data.deref.val.length = 0 ∧
     (s0_devnetDeploy ks infra infra.forgedProofKey).copied_owner = ks.system ∧
     (s0_devnetDeploy ks infra infra.forgedProofKey).copied_data.deref.val.length = 0) ∧
    ((s0_devnetDeploy ks infra infra.registryKey).copied_data.deref.val.length = 128 ∨
     (s0_devnetDeploy ks infra infra.registryKey).copied_data.deref.val.length = 256) ∧
    (¬ hasTerminalMagic dI ∧ ¬ hasTerminalMagic dD ∧ ¬ hasTerminalMagic dC) ∧
    (([] : List α) ++ [ckpt0] = [ckpt0] ∧ ckpt0 ∈ ([] : List α) ++ [ckpt0]) ∧
    (∀ (ma : AspisX2.solana_account_info.AccountInfo) (prep : AspisX2.nullifier.NullifierMarkerPreparationV1),
      ma.executable = false → ma.is_signer = false → ma.is_writable = true →
      ma.owner = ks.pool →
      (cellBytes ma.data).val.length = 208 →
      AspisX2.history.page_bytes_are_zero (cellBytes ma.data) = .ok false →
      AspisX2.nullifier.classify_nullifier_marker_account_v1 ks.pool ma ≠ .ok (.Ok prep) ∧
      AspisX2.nullifier.recheck_pair_forest_nullifier_marker_v1 ks.pool ma ≠ .ok (.Ok prep)) ∧
    (extendWith S (fun q => H0 q.val) H0 = H0 ∧
      0 < campaignMass S H0 (fun H _ => H = H0)) := by
  have hClean := s0_devnetDeploy_preInitClean ks infra masterBytes
  have hNotInv := fun laneKeys laneLeaves events snapshots =>
    s0_devnetDeploy_not_poolTreeStateInv ks infra masterBytes laneKeys laneLeaves events snapshots
  have hRent : 118297080 ≤ (s0_devnetDeploy ks infra ks.payer).copied_lamports.val :=
    s0_devnetDeploy_payer_covers_seven_round_rent ks infra
  have hVault0 := s0_devnetDeploy_at_vault ks infra
  have hProof0 := s0_devnetDeploy_at_proof_empty ks infra
  have hForged0 := s0_devnetDeploy_at_forgedProof_empty ks infra
  have hUninit :
      (s0_devnetDeploy ks infra ks.vault).copied_owner = ks.system ∧
      (s0_devnetDeploy ks infra ks.vault).copied_lamports.val = 0 ∧
      (s0_devnetDeploy ks infra ks.vault).copied_data.deref.val.length = 0 ∧
      (s0_devnetDeploy ks infra infra.proofKey).copied_owner = ks.system ∧
      (s0_devnetDeploy ks infra infra.proofKey).copied_data.deref.val.length = 0 ∧
      (s0_devnetDeploy ks infra infra.forgedProofKey).copied_owner = ks.system ∧
      (s0_devnetDeploy ks infra infra.forgedProofKey).copied_data.deref.val.length = 0 := by
    rw [hVault0, hProof0, hForged0]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hReg := (s0_devnetDeploy_has_registry_and_blocks_pool_only_sizes ks infra).1
  have hMag := six_round_magics_distinct_and_nonTerminal dI dD dC hI hD hC
  have hCk := ckptHistory_after_AS8C_contains_anchor ckpt0
  have hMass := H0_in_campaignMass_support_cond S H0
  refine ⟨hClean, hNotInv, hRent, hUninit,
    hReg, ⟨hMag.1, hMag.2.1, hMag.2.2.1⟩, hCk,
    fun ma prep hEx hSg hWr hOwn hLen hNz =>
      let h := occupied_208_marker_classify_rejects_past_len_guard cellBytes hCarried hEqRow
        ks.pool ma hEx hSg hWr hOwn hLen hNz
      ⟨h.1 prep, h.2.1 prep⟩,
    hMass⟩

/-! ## 5. B12-1: Unconditional `ProgReadsBounded 2` for Concrete Pool Preparation -/

private def OnlyTag (tag : U8) (l : List (Parts × Result DigestBytes)) : Prop :=
  l.length ≤ 1 ∧ ∀ p ∈ l, (flatten p.1)[6]? = some (byteOf tag)

private def TwoTagged (l : List (Parts × Result DigestBytes)) : Prop :=
  ∃ l1 l2, l = l1 ++ l2 ∧ OnlyTag 100#u8 l1 ∧ OnlyTag 109#u8 l2

private theorem onlyTag_nil (tag : U8) : OnlyTag tag [] :=
  ⟨Nat.zero_le 1, fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem twoTagged_nil : TwoTagged [] :=
  ⟨[], [], rfl, onlyTag_nil 100#u8, onlyTag_nil 109#u8⟩

private theorem twoTagged_of_onlyTag100 {l : List (Parts × Result DigestBytes)}
    (h : OnlyTag 100#u8 l) : TwoTagged l :=
  ⟨l, [], (List.append_nil l).symm, h, onlyTag_nil 109#u8⟩

private theorem twoTagged_of_onlyTag109 {l : List (Parts × Result DigestBytes)}
    (h : OnlyTag 109#u8 l) : TwoTagged l :=
  ⟨[], l, rfl, onlyTag_nil 100#u8, h⟩

private theorem twoTagged_append {l1 l2 : List (Parts × Result DigestBytes)}
    (h1 : OnlyTag 100#u8 l1) (h2 : OnlyTag 109#u8 l2) : TwoTagged (l1 ++ l2) :=
  ⟨l1, l2, rfl, h1, h2⟩

private theorem trace_bind_reads_eq {α β : Type} (digest : Parts → Result DigestBytes)
    (p : Trace α) (k : α → Trace β) :
    (eval digest (Trace.bind p k)).1 =
      match (outcome digest p).match with
      | .ok a => (eval digest p).1 ++ (eval digest (k a)).1
      | _ => (eval digest p).1 := by
  unfold Trace.bind
  rw [AspisV8R19.OracleProgramOps.eval_bind]
  dsimp only
  rcases AspisE2E.PoolCostF.result_trichotomy (outcome digest p) with
    ⟨a, h⟩ | ⟨e, h⟩ | h
  · have h' : (eval digest p).2 = .ok a := h
    simp [h', outcome]
  · have h' : (eval digest p).2 = .fail e := h
    simp [h', outcome, eval]
  · have h' : (eval digest p).2 = .div := h
    simp [h', outcome, eval]

private theorem trace_after_lift_reads {α β : Type} (digest : Parts → Result DigestBytes)
    (r : Result α) (k : α → Trace β) (P : List (Parts × Result DigestBytes) → Prop)
    (hNil : P []) (hK : ∀ a, P (eval digest (k a)).1) :
    P (eval digest (Trace.bind (Trace.lift r) k)).1 := by
  rw [trace_bind_reads_eq]
  have hL : (eval digest (Trace.lift r)).1 = [] := rfl
  rw [hL, outcome_lift]
  rcases AspisE2E.PoolCostF.result_trichotomy r with ⟨a, hr⟩ | ⟨e, hr⟩ | hr
  · rw [hr]; simpa using hK a
  · rw [hr]; exact hNil
  · rw [hr]; exact hNil

private theorem trace_after_lift_nil {α β : Type} (digest : Parts → Result DigestBytes)
    (r : Result α) (k : α → Trace β)
    (hK : ∀ a, (eval digest (k a)).1 = []) :
    (eval digest (Trace.bind (Trace.lift r) k)).1 = [] :=
  trace_after_lift_reads digest r k (· = []) rfl hK

private theorem trace_bind_onlyTag_lift {α β : Type} (digest : Parts → Result DigestBytes)
    (tag : U8) (p : Trace α) (k : α → Trace β)
    (hp : OnlyTag tag (eval digest p).1)
    (hk : ∀ a, (eval digest (k a)).1 = []) :
    OnlyTag tag (eval digest (Trace.bind p k)).1 := by
  rw [trace_bind_reads_eq]
  rcases AspisE2E.PoolCostF.result_trichotomy (outcome digest p) with ⟨a, h⟩ | ⟨e, h⟩ | h
  · rw [h]; simpa [hk a] using hp
  · rw [h]; exact hp
  · rw [h]; exact hp

private theorem trace_bind_twoTagged {α β : Type} (digest : Parts → Result DigestBytes)
    (p : Trace α) (k : α → Trace β)
    (hp : OnlyTag 100#u8 (eval digest p).1)
    (hk : ∀ a, OnlyTag 109#u8 (eval digest (k a)).1) :
    TwoTagged (eval digest (Trace.bind p k)).1 := by
  rw [trace_bind_reads_eq]
  rcases AspisE2E.PoolCostF.result_trichotomy (outcome digest p) with ⟨a, h⟩ | ⟨e, h⟩ | h
  · rw [h]; exact twoTagged_append hp (hk a)
  · rw [h]; exact twoTagged_of_onlyTag100 hp
  · rw [h]; exact twoTagged_of_onlyTag100 hp

private theorem delivery_domain_byte6 (s6 : Slice U8) :
    let parts := Array.to_slice (Array.make 2#usize [
      aspis_statement.pool_v1.delivery_digest.POOL_V1_DELIVERY_DIGEST_DOMAIN, s6])
    (flatten parts)[6]? = some (byteOf 100#u8) := by
  intro parts
  have hFlat : flatten parts =
      aspis_statement.pool_v1.delivery_digest.POOL_V1_DELIVERY_DIGEST_DOMAIN.val.map byteOf ++
      s6.val.map byteOf := by
    simp [parts, flatten, Array.to_slice, Array.make_val]
  rw [hFlat, List.getElem?_append_left]
  · unfold aspis_statement.pool_v1.delivery_digest.POOL_V1_DELIVERY_DIGEST_DOMAIN; rfl
  · unfold aspis_statement.pool_v1.delivery_digest.POOL_V1_DELIVERY_DIGEST_DOMAIN; decide

private theorem marker_domain_byte6 (bytes : Slice U8) (nf : DigestBytes) :
    (flatten (markerParts bytes nf))[6]? = some (byteOf 109#u8) := by
  have hFlat : flatten (markerParts bytes nf) =
      (Array.to_slice nullifier.POOL_V1_PAIR_FOREST_MARKER_SEED_DOMAIN).val.map byteOf ++
      (bytes.val.map byteOf ++ (Array.to_slice nf).val.map byteOf) := by
    simp [markerParts, flatten, Array.to_slice, Array.make_val]
  rw [hFlat, List.getElem?_append_left]
  · simp only [Array.to_slice]; unfold nullifier.POOL_V1_PAIR_FOREST_MARKER_SEED_DOMAIN; rfl
  · simp only [Array.to_slice]; unfold nullifier.POOL_V1_PAIR_FOREST_MARKER_SEED_DOMAIN; decide

private theorem bind_ok_inr_step {α : Type} (r : Result α)
    (k : α → Result (solana_program_error.ProgramError ⊕ Parts)) (parts : Parts)
    (h : Aeneas.Std.bind r k = .ok (.inr parts)) :
    ∃ a, r = .ok a ∧ k a = .ok (.inr parts) :=
  AspisRefine.Pool.bind_ok_inv r k (.inr parts) h

private theorem deliveryPrefix_inr_byte6
    (sysvar_data : Slice U8) (program_id : Array U8 32#usize) (withdrawal : Bool) (parts : Parts)
    (h : deliveryPrefix sysvar_data program_id withdrawal = .ok (.inr parts)) :
    (flatten parts)[6]? = some (byteOf 100#u8) := by
  unfold deliveryPrefix at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, hEq⟩ := bind_ok_inr_step _ _ _ h; cases Result.ok_injective hEq
  obtain ⟨_, _, h⟩ := bind_ok_inr_step _ _ _ h
  obtain ⟨o, _, h⟩ := bind_ok_inr_step _ _ _ h
  cases o with
  | none => dsimp only at h; obtain ⟨_, _, hEq⟩ := bind_ok_inr_step _ _ _ h; cases Result.ok_injective hEq
  | some value =>
    dsimp only at h
    split at h
    · obtain ⟨_, _, hEq⟩ := bind_ok_inr_step _ _ _ h; cases Result.ok_injective hEq
    obtain ⟨o1, _, h⟩ := bind_ok_inr_step _ _ _ h
    cases o1 with
    | none => dsimp only at h; obtain ⟨_, _, hEq⟩ := bind_ok_inr_step _ _ _ h; cases Result.ok_injective hEq
    | some ranges =>
      rcases ranges with ⟨cp, _, _⟩
      dsimp only at h
      obtain ⟨_, _, h⟩ := bind_ok_inr_step _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inr_step _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inr_step _ _ _ h
      obtain ⟨b, _, h⟩ := bind_ok_inr_step _ _ _ h
      cases b with
      | true => simp only [↓reduceIte] at h; obtain ⟨_, _, hEq⟩ := bind_ok_inr_step _ _ _ h; cases Result.ok_injective hEq
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_ok_inr_step _ _ _ h
        obtain ⟨o2, _, h⟩ := bind_ok_inr_step _ _ _ h
        cases o2 with
        | none => dsimp only at h; obtain ⟨_, _, hEq⟩ := bind_ok_inr_step _ _ _ h; cases Result.ok_injective hEq
        | some ranges1 =>
          rcases ranges1 with ⟨prog, body, len⟩
          dsimp only at h
          obtain ⟨_, _, h⟩ := bind_ok_inr_step _ _ _ h
          obtain ⟨_, _, h⟩ := bind_ok_inr_step _ _ _ h
          obtain ⟨_, _, h⟩ := bind_ok_inr_step _ _ _ h
          obtain ⟨b1, _, h⟩ := bind_ok_inr_step _ _ _ h
          cases b1 with
          | true => simp only [↓reduceIte] at h; obtain ⟨_, _, hEq⟩ := bind_ok_inr_step _ _ _ h; cases Result.ok_injective hEq
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · obtain ⟨_, _, hEq⟩ := bind_ok_inr_step _ _ _ h; cases Result.ok_injective hEq
            split at h
            · obtain ⟨_, _, hEq⟩ := bind_ok_inr_step _ _ _ h; cases Result.ok_injective hEq
            obtain ⟨_, _, h⟩ := bind_ok_inr_step _ _ _ h
            obtain ⟨carrier, _, h⟩ := bind_ok_inr_step _ _ _ h
            obtain ⟨kind, _, h⟩ := bind_ok_inr_step _ _ _ h
            obtain ⟨_, _, h⟩ := bind_ok_inr_step _ _ _ h
            obtain ⟨_, _, h⟩ := bind_ok_inr_step _ _ _ h
            obtain ⟨b2, _, h⟩ := bind_ok_inr_step _ _ _ h
            cases b2 with
            | true => simp only [↓reduceIte] at h; obtain ⟨_, _, hEq⟩ := bind_ok_inr_step _ _ _ h; cases Result.ok_injective hEq
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨_, _, h⟩ := bind_ok_inr_step _ _ _ h
              split at h
              · obtain ⟨_, _, hEq⟩ := bind_ok_inr_step _ _ _ h; cases Result.ok_injective hEq
              obtain ⟨_, _, h⟩ := bind_ok_inr_step _ _ _ h
              split at h
              · obtain ⟨_, _, hEq⟩ := bind_ok_inr_step _ _ _ h; cases Result.ok_injective hEq
              obtain ⟨_, _, h⟩ := bind_ok_inr_step _ _ _ h
              split at h
              · obtain ⟨_, _, hEq⟩ := bind_ok_inr_step _ _ _ h; cases Result.ok_injective hEq
              obtain ⟨s6, _, h⟩ := bind_ok_inr_step _ _ _ h
              obtain ⟨s7, hS7, hEq⟩ := bind_ok_inr_step _ _ _ h
              have hParts : s7 = parts := Sum.inr.inj (Result.ok_injective hEq)
              have hS7Eq : s7 = Array.to_slice (Array.make 2#usize [
                  aspis_statement.pool_v1.delivery_digest.POOL_V1_DELIVERY_DIGEST_DOMAIN, s6]) :=
                (Result.ok_injective hS7).symm
              rw [← hParts, hS7Eq]
              exact delivery_domain_byte6 s6

private theorem delivery_onlyTag (digest : Parts → Result DigestBytes)
    (sysvarData : Slice U8) (program : DigestBytes) (withdrawal : Bool) (expected : DigestBytes) :
    OnlyTag 100#u8 (eval digest (delivery sysvarData program withdrawal expected)).1 := by
  rw [delivery_log]
  rcases AspisE2E.PoolCostF.result_trichotomy (deliveryPrefix sysvarData program withdrawal) with
    ⟨p, hp⟩ | ⟨e, hp⟩ | hp
  · rw [hp]
    cases p with
    | inl err => exact onlyTag_nil 100#u8
    | inr parts =>
      refine ⟨Nat.le_refl 1, ?_⟩
      intro q hq
      rcases List.mem_singleton.mp hq with rfl
      exact deliveryPrefix_inr_byte6 sysvarData program withdrawal parts hp
  · rw [hp]; exact onlyTag_nil 100#u8
  · rw [hp]; exact onlyTag_nil 100#u8

private theorem requireDelivery_onlyTag (digest : Parts → Result DigestBytes)
    (program : solana_pubkey.Pubkey) (sysvar : solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) :
    OnlyTag 100#u8 (eval digest (requireDelivery program sysvar request)).1 := by
  unfold requireDelivery
  apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro _
  apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro b
  cases b with
  | true =>
    apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro _
    exact onlyTag_nil _
  | false =>
    cases sysvar.is_writable with
    | true =>
      apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro _
      exact onlyTag_nil _
    | false =>
      cases sysvar.is_signer with
      | true =>
        apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro _
        exact onlyTag_nil _
      | false =>
        cases request.public with
        | PrivateTransfer p1 =>
          apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro pair
          rcases pair with ⟨r, _⟩
          cases r with
          | Ok data =>
            apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro s
            apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro a
            exact delivery_onlyTag digest s a false p1.delivery_digest
          | Err _ =>
            apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro _
            exact onlyTag_nil _
        | Withdrawal p1 =>
          apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro pair
          rcases pair with ⟨r, _⟩
          cases r with
          | Ok data =>
            apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro s
            apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro a
            exact delivery_onlyTag digest s a true p1.delivery_digest
          | Err _ =>
            apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro _
            exact onlyTag_nil _

private theorem markerSeed_onlyTag (digest : Parts → Result DigestBytes)
    (master : solana_pubkey.Pubkey) (nf : DigestBytes) :
    OnlyTag 109#u8 (eval digest (markerSeed master nf)).1 := by
  unfold markerSeed
  apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro bytes
  apply trace_bind_onlyTag_lift _ _ _ _ _ (fun _ => rfl)
  refine ⟨Nat.le_refl 1, ?_⟩
  intro q hq
  rcases List.mem_singleton.mp hq with rfl
  exact marker_domain_byte6 bytes nf

private theorem markerAddress_onlyTag (digest : Parts → Result DigestBytes)
    (program master : solana_pubkey.Pubkey) (nf : DigestBytes) :
    OnlyTag 109#u8 (eval digest (markerAddress program master nf)).1 := by
  unfold markerAddress
  apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro _
  apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro _
  apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro cf
  cases cf with
  | Break _ => exact onlyTag_nil _
  | Continue _ =>
    apply trace_bind_onlyTag_lift _ _ _ _ (markerSeed_onlyTag digest master nf)
    intro seed
    apply trace_after_lift_nil; intro _
    apply trace_after_lift_nil; intro cf1
    cases cf1 with
    | Break _ => rfl
    | Continue _ =>
      apply trace_after_lift_nil; intro _
      apply trace_after_lift_nil; intro _
      apply trace_after_lift_nil; intro cf2
      cases cf2 with
      | Break _ => rfl
      | Continue _ => rfl

private theorem planMarker_onlyTag (digest : Parts → Result DigestBytes)
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (marker : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1) :
    OnlyTag 109#u8 (eval digest (planMarker program account marker)).1 := by
  unfold planMarker
  apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro _
  apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro _
  apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro cf
  cases cf with
  | Break _ => exact onlyTag_nil _
  | Continue _ =>
    apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro pool
    apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro a
    apply trace_bind_onlyTag_lift _ _ _ _ (markerAddress_onlyTag digest program pool a)
    intro r2
    apply trace_after_lift_nil; intro cf1
    cases cf1 with
    | Break _ => rfl
    | Continue val1 =>
      rcases val1 with ⟨expected_address, seed⟩
      apply trace_after_lift_nil; intro b
      cases b with
      | true =>
        apply trace_after_lift_nil; intro _
        rfl
      | false =>
        apply trace_after_lift_nil; intro b1
        cases b1 with
        | true =>
          apply trace_after_lift_nil; intro _
          rfl
        | false =>
          apply trace_after_lift_nil; intro _
          apply trace_after_lift_nil; intro cf2
          cases cf2 with
          | Break _ => rfl
          | Continue _ => rfl

private theorem prepareTerminal_twoTagged {R : Type} (digest : Parts → Result DigestBytes)
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime : R) :
    TwoTagged (eval digest (prepareTerminal inst program accounts inputs rent runtime)).1 := by
  unfold prepareTerminal
  apply trace_after_lift_reads _ _ _ _ twoTagged_nil; intro ai
  apply trace_after_lift_reads _ _ _ _ twoTagged_nil; intro is_native
  apply trace_after_lift_reads _ _ _ _ twoTagged_nil; intro r
  apply trace_after_lift_reads _ _ _ _ twoTagged_nil; intro cf
  cases cf with
  | Break _ =>
    apply trace_after_lift_reads _ _ _ _ twoTagged_nil; intro _
    exact twoTagged_nil
  | Continue val =>
    apply trace_after_lift_reads _ _ _ _ twoTagged_nil; intro ai1
    apply trace_after_lift_reads _ _ _ _ twoTagged_nil; intro ai2
    apply trace_after_lift_reads _ _ _ _ twoTagged_nil; intro r1
    apply trace_after_lift_reads _ _ _ _ twoTagged_nil; intro cf1
    cases cf1 with
    | Break _ =>
      apply trace_after_lift_reads _ _ _ _ twoTagged_nil; intro _
      exact twoTagged_nil
    | Continue _ =>
      apply trace_after_lift_reads _ _ _ _ twoTagged_nil; intro ai3
      apply trace_bind_twoTagged digest _ _ (requireDelivery_onlyTag digest program ai3 inputs.request)
      intro r2
      apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro cf2
      cases cf2 with
      | Break _ =>
        apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro _
        exact onlyTag_nil _
      | Continue _ =>
        apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro ai4
        apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro pvtk
        apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro a
        apply trace_after_lift_reads _ _ _ _ (onlyTag_nil _); intro a1
        apply trace_bind_onlyTag_lift _ _ _ _ (planMarker_onlyTag digest program ai4 _)
        intro r3
        apply trace_after_lift_nil; intro cf3
        cases cf3 with
        | Break _ =>
          apply trace_after_lift_nil; intro _
          rfl
        | Continue val1 =>
          apply trace_after_lift_nil; intro r4
          apply trace_after_lift_nil; intro cf4
          cases cf4 with
          | Break _ =>
            apply trace_after_lift_nil; intro _
            rfl
          | Continue val2 =>
            apply trace_after_lift_nil; intro r5
            apply trace_after_lift_nil; intro cf5
            cases cf5 with
            | Break _ =>
              apply trace_after_lift_nil; intro _
              rfl
            | Continue val3 =>
              apply trace_after_lift_nil; intro s
              apply trace_after_lift_nil; intro s1
              apply trace_after_lift_nil; intro seeds
              apply trace_after_lift_nil; intro pair6
              rcases pair6 with ⟨r6, runtime1⟩
              apply trace_after_lift_nil; intro cf6
              cases cf6 with
              | Break _ =>
                apply trace_after_lift_nil; intro _
                rfl
              | Continue val4 =>
                rcases val4 with ⟨_, _⟩
                rfl

private theorem twoTagged_nodup_and_len {l : List (Parts × Result DigestBytes)}
    (h : TwoTagged l) :
    l.length ≤ 2 ∧ (l.map (fun p => flatten p.1)).Nodup := by
  rcases h with ⟨l1, l2, rfl, ⟨hLen1, hTag1⟩, ⟨hLen2, hTag2⟩⟩
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  have h1 : (l1.map (fun p => flatten p.1)).Nodup := by
    cases l1 with
    | nil => exact List.nodup_nil
    | cons a t =>
      cases t with
      | nil => exact List.nodup_singleton _
      | cons _ _ => simp at hLen1
  have h2 : (l2.map (fun p => flatten p.1)).Nodup := by
    cases l2 with
    | nil => exact List.nodup_nil
    | cons a t =>
      cases t with
      | nil => exact List.nodup_singleton _
      | cons _ _ => simp at hLen2
  rw [List.map_append, List.nodup_append]
  refine ⟨h1, h2, ?_⟩
  intro q1 hq1 q2 hq2 hEq
  rcases List.mem_map.mp hq1 with ⟨p1, hp1, rfl⟩
  rcases List.mem_map.mp hq2 with ⟨p2, hp2, rfl⟩
  have ht1 := hTag1 p1 hp1
  have ht2 := hTag2 p2 hp2
  rw [hEq] at ht1
  have hByteEq : byteOf 100#u8 = byteOf 109#u8 := Option.some.inj (ht1.symm.trans ht2)
  have hVal : (100 : Nat) = 109 := congrArg Fin.val hByteEq
  exact absurd hVal (by decide)

/-- **B12-1 Unconditional `ProgReadsBounded 2` for Concrete Pool Preparation**:
For ANY terminal call parameters, `oracleProgram (prepareTrace32Reads ...)` issues at most 2
pairwise distinct SHA-256 queries across every oracle `H` (delivery domain byte 6 = `100#u8` vs.
marker-seed domain byte 6 = `109#u8`). By `nodup_functional_bound_implies_progReadsBounded`, its
syntactic read-depth bound `ProgReadsBounded 2` (and hence `ProgReadsBounded 1587`) is proved
unconditionally in Lean with ZERO `ProgReadsBounded` axioms.
(For `cDbl`, `cDbl.canonicalProgram dc lc` is only prevented from inheriting this bound by frozen
`E2EPortHNightCanonicalCall.loadedProgram` being `private` and `TerminalCall.canonicalProgram_spec`
omitting `select a = .stop _ → verifier = []`.) -/
theorem prepareTrace32Reads_nodup_and_progReadsBounded_two {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime : R) (initial : List (Entry32 R)) :
    let prepProg := oracleProgram (prepareTrace32Reads inst program accounts inputs rent runtime initial)
    (∀ H : Bytes → State, (AspisV8R19.MemoizedProgramLaw.eval H prepProg).1.length ≤ 2) ∧
    (∀ H : Bytes → State, ((AspisV8R19.MemoizedProgramLaw.eval H prepProg).1.map Prod.fst).Nodup) ∧
    ProgReadsBounded 2 (toHonestProg prepProg) ∧
    ProgReadsBounded 1587 (toHonestProg prepProg) := by
  intro prepProg
  have hLen : ∀ H : Bytes → State, (AspisV8R19.MemoizedProgramLaw.eval H prepProg).1.length ≤ 2 := by
    intro H
    dsimp only [prepProg]
    rw [oracleProgram_eval, List.length_map, prepareTrace32Reads_log]
    exact (twoTagged_nodup_and_len (prepareTerminal_twoTagged _ _ _ _ _ _ _)).1
  have hNodup : ∀ H : Bytes → State,
      ((AspisV8R19.MemoizedProgramLaw.eval H prepProg).1.map Prod.fst).Nodup := by
    intro H
    dsimp only [prepProg]
    rw [oracleProgram_eval, List.map_map, prepareTrace32Reads_log]
    exact (twoTagged_nodup_and_len (prepareTerminal_twoTagged _ _ _ _ _ _ _)).2
  have hB2 : ProgReadsBounded 2 (toHonestProg prepProg) :=
    nodup_functional_bound_implies_progReadsBounded 2 prepProg hLen hNodup
  exact ⟨hLen, hNodup, hB2, progReadsBounded_mono (by decide) prepProg hB2⟩

#print axioms classify_marker_ok_metadata
#print axioms occupied_208_marker_classify_rejects_past_len_guard
#print axioms withdrawal_extracts_marker
#print axioms txWdr_leaves_occupied_208_marker
#print axioms occupied_208_double_spend_from_withdrawal
#print axioms unconditional_nonvacuity_init_deposit_ckpt_and_rejections
#print axioms prepareTrace32Reads_nodup_and_progReadsBounded_two

end AspisE2E.ConditionalDoubleSpend
