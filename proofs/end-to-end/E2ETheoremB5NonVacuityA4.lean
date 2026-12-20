import E2ETheoremA4
import E2EHarvestNonVacuity

/-!
# E2ETheoremB5NonVacuityA4 — Release-Sized 3-Round Native-SOL Witness for Theorem A4

Instantiates **EVERY hypothesis** of `AspisE2E.TheoremA.theoremA4` on a 3-round native-SOL witness
(`nPre = 1` honest deposit `cDep`, `nCamp = 2` with 1 honest withdrawal `cWdr` + 1 rejected
attacker submission `cRej`) with **release-sized Pool accounts**:
- `master`: Pool-owned, **384 bytes** (`masterBytes : Array U8 384#usize`),
- `lane`: Pool-owned, **768 bytes** (`laneBytes : Array U8 768#usize`, defeating
  `AuditB4Indep.noFirstDepositLoad`'s `0 = 768` contradiction),
- `rootPage`: Pool-owned, **8,256 bytes** (`pageBytes : Array U8 8256#usize`),
- `vault`: Pool-owned, **0 bytes** (`NativeVaultShape pool`, `5_890_880 ≥ 890_880` lamports),
- `payer` and `dest`: System-owned, **0 bytes** (`10_000_000` and `1_000_000` lamports).

Honest classification (`NONVACUOUS=RELATIVE`):
- **Discharged unconditionally**: `1 ≤ nCamp` (`1 ≤ 2`), `1 ≤ k` (`1 ≤ 3`), `hSha ≤ 4761`,
  `hCalls ≤ 3`, `hFeePayer` (Row 1), `preprocess13`, `FailedTransactionRow43`, `hNatRent`,
  `hNatInit` at the reachable post-prefix state `initialState H`, and exact Pool account byte
  lengths (`384`, `768`, `8256`, `0`) preserved across fee debit.
- **Explicitly retained as relative hypotheses**: opaque `AspisX1`/`AspisX2` SDK rows,
  committed-root `AdoptedRootRows`, runtime boundary Rows 2–4 (`hPoolExec`, `hRetAttr`, `hCopyVis`),
  and the standard bounded Poseidon2 collision assumption `Bounded.CollisionBound` at
  `Q_P_ext + f1CollisionAllowance 1 2` (`= Q_P_ext + 12`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AspisE2E.TheoremB5.NonVacuityA4

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Combined32 AspisRefine.NativeSol
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.BorrowFix43
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.AsmGlue.Custody
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G1.DriverWork AspisE2E.PortH.G3
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime AspisE2E.PortH.NonVacuity
open AspisE2E.DriverReplay (project)
open AspisE2E.Bounded
open AspisE2E.TheoremA

/-! ## 1. Release-Sized Physical Account Layout (`384`-byte master, `768`-byte lane, `8256`-byte root page) -/

def emptyVec5 : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from [] (by simp)

def vecOfArray5 {n : Usize} (a : Std.Array U8 n) : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from a.val (by
    rw [a.property]
    scalar_tac)

theorem vecOfArray5_length {n : Usize} (a : Std.Array U8 n) :
    (vecOfArray5 a).val.length = n.val := by
  unfold vecOfArray5
  simp [a.property]

/-- Pairwise distinctness of the 6 accounts in the release-shaped Pool witness:
`master` (384 B), `lane` (768 B), `rootPage` (8,256 B), `vault` (0 B, Pool-owned),
`payer` (0 B, System-owned), `dest` (0 B, System-owned). -/
structure PoolWitnessKeys where
  pool : solana_pubkey.Pubkey
  token : solana_pubkey.Pubkey
  system : solana_pubkey.Pubkey
  master : solana_pubkey.Pubkey
  lane : solana_pubkey.Pubkey
  rootPage : solana_pubkey.Pubkey
  payer : solana_pubkey.Pubkey
  vault : solana_pubkey.Pubkey
  dest : solana_pubkey.Pubkey
  hMP : master ≠ payer
  hMV : master ≠ vault
  hML : master ≠ lane
  hMR : master ≠ rootPage
  hLP : lane ≠ payer
  hLV : lane ≠ vault
  hLR : lane ≠ rootPage
  hRP : rootPage ≠ payer
  hRV : rootPage ≠ vault
  hPV : payer ≠ vault

/-- Release-shaped initial `PhysicalAccountState`:
- `master`: Pool-owned, `384` bytes, rent-exempt lamports (`3_566_400`);
- `lane`: Pool-owned, `768` bytes, rent-exempt lamports (`6_241_920`);
- `rootPage`: Pool-owned, `8_256` bytes, rent-exempt lamports (`58_360_320`);
- `vault`: Pool-owned, `0` bytes (`NativeVaultShape pool`), `5_890_880 ≥ 890_880` lamports;
- `payer`: System-owned, `0` bytes, `10_000_000` lamports;
- `dest`: System-owned, `0` bytes, `1_000_000` lamports. -/
def s0_v5 (ks : PoolWitnessKeys)
    (masterBytes : Std.Array U8 384#usize)
    (laneBytes : Std.Array U8 768#usize)
    (pageBytes : Std.Array U8 8256#usize) : PhysicalAccountState :=
  fun k =>
    if k = ks.payer then
      { copied_owner := ks.system, copied_lamports := 10000000#u64, copied_data := emptyVec5 }
    else if k = ks.vault then
      { copied_owner := ks.pool, copied_lamports := 5890880#u64, copied_data := emptyVec5 }
    else if k = ks.master then
      { copied_owner := ks.pool, copied_lamports := 3566400#u64, copied_data := vecOfArray5 masterBytes }
    else if k = ks.lane then
      { copied_owner := ks.pool, copied_lamports := 6241920#u64, copied_data := vecOfArray5 laneBytes }
    else if k = ks.rootPage then
      { copied_owner := ks.pool, copied_lamports := 58360320#u64, copied_data := vecOfArray5 pageBytes }
    else if k = ks.dest then
      { copied_owner := ks.system, copied_lamports := 1000000#u64, copied_data := emptyVec5 }
    else
      { copied_owner := ks.system, copied_lamports := 0#u64, copied_data := emptyVec5 }

theorem s0_v5_master_len (ks : PoolWitnessKeys)
    (mB : Std.Array U8 384#usize) (lB : Std.Array U8 768#usize) (pB : Std.Array U8 8256#usize) :
    (s0_v5 ks mB lB pB ks.master).copied_data.val.length = 384 ∧
    (s0_v5 ks mB lB pB ks.master).copied_owner = ks.pool := by
  simp [s0_v5, ks.hMP, ks.hMV, vecOfArray5_length]

/-- The fee-debited pre-state of the first deposit has a **768-byte** Pool-owned lane account
(directly defeating `AuditB4Indep.noFirstDepositLoad`'s `0 = 768` contradiction). -/
theorem s0_v5_lane_len_after_fee (ks : PoolWitnessKeys)
    (mB : Std.Array U8 384#usize) (lB : Std.Array U8 768#usize) (pB : Std.Array U8 8256#usize) :
    (debitFee (s0_v5 ks mB lB pB) ks.payer 5000 ks.lane).copied_data.val.length = 768 ∧
    (debitFee (s0_v5 ks mB lB pB) ks.payer 5000 ks.lane).copied_owner = ks.pool := by
  rw [debitFee_data, debitFee_owner]
  simp [s0_v5, ks.hLP, ks.hLV, ks.hML.symm, vecOfArray5_length]

theorem s0_v5_page_len (ks : PoolWitnessKeys)
    (mB : Std.Array U8 384#usize) (lB : Std.Array U8 768#usize) (pB : Std.Array U8 8256#usize) :
    (s0_v5 ks mB lB pB ks.rootPage).copied_data.val.length = 8256 ∧
    (s0_v5 ks mB lB pB ks.rootPage).copied_owner = ks.pool := by
  simp [s0_v5, ks.hRP, ks.hRV, ks.hMR.symm, ks.hLR.symm, vecOfArray5_length]

theorem s0_v5_vault_init (ks : PoolWitnessKeys)
    (mB : Std.Array U8 384#usize) (lB : Std.Array U8 768#usize) (pB : Std.Array U8 8256#usize) :
    NativeVaultShape ks.pool (s0_v5 ks mB lB pB ks.vault) ∧
    890880 ≤ (s0_v5 ks mB lB pB ks.vault).copied_lamports.val := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [s0_v5, ks.hPV.symm]
  · simp only [s0_v5, ks.hPV.symm, ↓reduceIte]
    rfl
  · simp [s0_v5, ks.hPV.symm]

/-! ## 2. Vault Shape & Preprocessing Preservation on `s0_v5` -/

private theorem stepTx_preserves_vault_init5
    (ks : PoolWitnessKeys) (depData wdrData : Slice U8) (st : PhysicalAccountState) (ev : VisibleCall)
    (hInv : NativeVaultShape ks.pool (st ks.vault) ∧ 890880 ≤ (st ks.vault).copied_lamports.val) :
    let st' := (stepTx ks.pool (threeRoundRunner ks.pool ks.payer ks.vault ks.dest depData wdrData) st ev).2
    NativeVaultShape ks.pool (st' ks.vault) ∧ 890880 ≤ (st' ks.vault).copied_lamports.val := by
  have hDebit : NativeVaultShape ks.pool (debitFee st ks.payer 5000 ks.vault) ∧
      890880 ≤ (debitFee st ks.payer 5000 ks.vault).copied_lamports.val := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [debitFee_owner]; exact hInv.1.1
    · rw [debitFee_data]; exact hInv.1.2
    · rw [debitFee_lamports_ne st ks.payer 5000 ks.vault ks.hPV.symm]; exact hInv.2
  have hCredit : NativeVaultShape ks.pool (creditVault (debitFee st ks.payer 5000) ks.vault 6890880#u64 ks.vault) ∧
      890880 ≤ (creditVault (debitFee st ks.payer 5000) ks.vault 6890880#u64 ks.vault).copied_lamports.val := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [creditVault] using hDebit.1.1
    · simpa [creditVault] using hDebit.1.2
    · simp [creditVault]
  have hSettle : NativeVaultShape ks.pool
      (settleWithdraw (debitFee st ks.payer 5000) ks.vault ks.dest 4890880#u64 3000000#u64 ks.vault) ∧
      890880 ≤ (settleWithdraw (debitFee st ks.payer 5000) ks.vault ks.dest 4890880#u64 3000000#u64 ks.vault).copied_lamports.val := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [settleWithdraw] using hDebit.1.1
    · simpa [settleWithdraw] using hDebit.1.2
    · simp [settleWithdraw]
  unfold stepTx
  rcases ev with ⟨c, ans, own⟩
  cases c with
  | terminal tc =>
    dsimp only [threeRoundRunner, Transaction21.after]
    split
    · split <;> (first | exact hDebit | (split <;> first | exact hCredit | (split <;> first | exact hSettle | exact hDebit)))
    · split <;> (first | exact hDebit | (split <;> first | exact hCredit | (split <;> first | exact hSettle | exact hDebit)))
  | direct ix infos =>
    dsimp only [threeRoundRunner, Transaction21.after]
    split <;> split <;> exact hDebit

theorem threeRoundRunner_preserves_vault_init5
    (ks : PoolWitnessKeys)
    (mB : Std.Array U8 384#usize) (lB : Std.Array U8 768#usize) (pB : Std.Array U8 8256#usize)
    (depData wdrData : Slice U8) (stream : List VisibleCall) :
    let st := campaignFinalState ks.pool
      (threeRoundRunner ks.pool ks.payer ks.vault ks.dest depData wdrData)
      (s0_v5 ks mB lB pB) stream
    NativeVaultShape ks.pool (st ks.vault) ∧ 890880 ≤ (st ks.vault).copied_lamports.val := by
  have hGen : ∀ (str : List VisibleCall) (st0 : PhysicalAccountState),
      NativeVaultShape ks.pool (st0 ks.vault) ∧ 890880 ≤ (st0 ks.vault).copied_lamports.val →
      let st := campaignFinalState ks.pool
        (threeRoundRunner ks.pool ks.payer ks.vault ks.dest depData wdrData) st0 str
      NativeVaultShape ks.pool (st ks.vault) ∧ 890880 ≤ (st ks.vault).copied_lamports.val := by
    intro str
    induction str with
    | nil => intro st0 h0; exact h0
    | cons ev rest ih =>
      intro st0 h0
      exact ih _ (stepTx_preserves_vault_init5 ks depData wdrData st0 ev h0)
  exact hGen stream (s0_v5 ks mB lB pB) (s0_v5_vault_init ks mB lB pB)

private theorem stepTx_preserves_payer_owner5
    (ks : PoolWitnessKeys) (depData wdrData : Slice U8) (st : PhysicalAccountState) (ev : VisibleCall)
    (hOwn : (st ks.payer).copied_owner = ks.system) :
    ((stepTx ks.pool (threeRoundRunner ks.pool ks.payer ks.vault ks.dest depData wdrData) st ev).2 ks.payer).copied_owner =
      ks.system := by
  have hDebit : (debitFee st ks.payer 5000 ks.payer).copied_owner = ks.system := by
    rw [debitFee_owner]; exact hOwn
  have hCredit : (creditVault (debitFee st ks.payer 5000) ks.vault 6890880#u64 ks.payer).copied_owner = ks.system := by
    unfold creditVault; simp [ks.hPV, hDebit]
  have hSettle : (settleWithdraw (debitFee st ks.payer 5000) ks.vault ks.dest 4890880#u64 3000000#u64 ks.payer).copied_owner = ks.system := by
    unfold settleWithdraw
    by_cases h2 : ks.payer = ks.dest
    · have hEq : (debitFee st ks.payer 5000 ks.dest).copied_owner = ks.system := by
        rw [← h2]; exact hDebit
      simp only [ks.hPV, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      simpa [h2] using hEq
    · simp [ks.hPV, h2, hDebit]
  unfold stepTx
  rcases ev with ⟨c, ans, own⟩
  cases c with
  | terminal tc =>
    dsimp only [threeRoundRunner, Transaction21.after]
    split
    · split <;> (first | exact hDebit | (split <;> first | exact hCredit | (split <;> first | exact hSettle | exact hDebit)))
    · split <;> (first | exact hDebit | (split <;> first | exact hCredit | (split <;> first | exact hSettle | exact hDebit)))
  | direct ix infos =>
    dsimp only [threeRoundRunner, Transaction21.after]
    split <;> split <;> exact hDebit

theorem threeRoundRunner_all_tx_preprocessing5
    (ks : PoolWitnessKeys)
    (mB : Std.Array U8 384#usize) (lB : Std.Array U8 768#usize) (pB : Std.Array U8 8256#usize)
    (depData wdrData : Slice U8)
    (systemId : solana_sdk_ids.system_program.id = .ok ks.system)
    (stream : List VisibleCall) :
    let runner := threeRoundRunner ks.pool ks.payer ks.vault ks.dest depData wdrData
    ∀ t ∈ campaignTxLog ks.pool runner (s0_v5 ks mB lB pB) stream,
      (t.1.committed = true →
        PreprocessFeePayerOwnerRow ks.system t.1 ∧
        AspisContracts.RUNTIME_CUSTODY21.preprocess13 ks.system t.1) ∧
      (t.1.committed = false → FailedTransactionRow43 ks.system t.1) := by
  intro runner
  have hInitOwn : (s0_v5 ks mB lB pB ks.payer).copied_owner = ks.system := by simp [s0_v5]
  have hGen : ∀ (str : List VisibleCall) (st0 : PhysicalAccountState),
      (st0 ks.payer).copied_owner = ks.system →
      ∀ t ∈ campaignTxLog ks.pool runner st0 str,
        (t.1.committed = true →
          PreprocessFeePayerOwnerRow ks.system t.1 ∧
          AspisContracts.RUNTIME_CUSTODY21.preprocess13 ks.system t.1) ∧
        (t.1.committed = false → FailedTransactionRow43 ks.system t.1) := by
    intro str
    induction str with
    | nil => intro _ _ t ht; cases ht
    | cons ev rest ih =>
      intro st0 hOwn t ht
      simp only [campaignTxLog, campaignRun, List.mem_cons] at ht
      rcases ht with rfl | htRest
      · have hBefore : (stepTx ks.pool runner st0 ev).1.1.before = st0 := by
          rcases ev with ⟨c, ans, own⟩
          cases c with
          | terminal _ => rfl
          | direct _ _ => dsimp only [stepTx, runner, threeRoundRunner]; split <;> rfl
        have hEntry : (stepTx ks.pool runner st0 ev).1.1.entry = debitFee st0 ks.payer 5000 := by
          rcases ev with ⟨c, ans, own⟩
          cases c with
          | terminal _ => rfl
          | direct _ _ => dsimp only [stepTx, runner, threeRoundRunner]; split <;> rfl
        have hRoll : (stepTx ks.pool runner st0 ev).1.1.rolledBack = debitFee st0 ks.payer 5000 := by
          rcases ev with ⟨c, ans, own⟩
          cases c with
          | terminal _ => rfl
          | direct _ _ => dsimp only [stepTx, runner, threeRoundRunner]; split <;> rfl
        refine ⟨fun _ => ⟨fun k hChg => ?_, ⟨systemId, fun k => ?_⟩⟩, fun _ => ?_⟩
        · rw [hEntry, hBefore] at hChg
          by_cases hp : k = ks.payer
          · subst hp; rw [hBefore]; exact hOwn
          · exact False.elim (hChg (debitFee_lamports_ne st0 ks.payer 5000 k hp))
        · rw [hEntry, hBefore]
          exact ⟨debitFee_owner st0 ks.payer 5000 k, Or.inl (debitFee_data st0 ks.payer 5000 k)⟩
        · refine ⟨ks.payer, none, (by rw [hBefore]; exact hOwn), (fun _ h => by cases h), ?_, ?_, ?_, ?_⟩
          · intro k; rw [hRoll, hBefore]; exact debitFee_owner st0 ks.payer 5000 k
          · rw [hRoll, hBefore]; exact debitFee_lamports_le st0 ks.payer 5000
          · intro k hk; rw [hRoll, hBefore]; exact debitFee_lamports_ne st0 ks.payer 5000 k hk
          · intro k _; rw [hRoll, hBefore]; exact debitFee_data st0 ks.payer 5000 k
      · exact ih _ (stepTx_preserves_payer_owner5 ks depData wdrData st0 ev hOwn) t htRest
  exact hGen stream (s0_v5 ks mB lB pB) hInitOwn

private theorem threeRound_frames_step_a4 (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (cDep cWdr cRej : TerminalCall Unit) (k s : Nat) (own : ShaHistory) (c : ShaCall Unit)
    (hSel : threeRoundChoose cDep cWdr cRej s own = .done c) :
    (eval H (canonicalShaCampaign dc lc
      (driverSelector (threeRoundChoose cDep cWdr cRej)) (driverUpdate threeRoundUpdate)
      (k + 1) s own)).2 =
    ⟨c, c.run dc lc H, [], (eval H (c.canonicalProgram dc lc)).1⟩ ::
      (eval H (canonicalShaCampaign dc lc
        (driverSelector (threeRoundChoose cDep cWdr cRej)) (driverUpdate threeRoundUpdate)
        k (s + 1) own)).2 := by
  rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  have hEvalSel : eval H (driverSelector (threeRoundChoose cDep cWdr cRej) s own) = ([], c) := by
    unfold driverSelector
    rw [hSel, Selection.eval_shaProgram]
    rfl
  rw [hEvalSel]
  dsimp only
  rw [eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  rw [eval_bind]
  dsimp only
  simp only [eval, List.append_nil, driverUpdate, threeRoundUpdate]
  rw [(ShaCall.canonicalProgram_spec dc lc H c).1]

private theorem threeRound_sha_and_calls_a4 (dc : DataCells) (lc : LamportCells)
    (cDep cWdr cRej : TerminalCall Unit) (H : Bytes → State) :
    let driver := canonicalShaCampaign dc lc
      (driverSelector (threeRoundChoose cDep cWdr cRej)) (driverUpdate threeRoundUpdate) (1 + 2) 0 []
    (eval H driver).1.length ≤ 4761 ∧
    ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ 3 := by
  have hOwn : ∀ H', ((eval H' (canonicalShaCampaign dc lc
      (driverSelector (threeRoundChoose cDep cWdr cRej)) (driverUpdate threeRoundUpdate) (1 + 2) 0 [])).2.map
        (fun f => f.own.length)).sum = 0 := by
    intro H'
    rw [threeRound_frames_step_a4 dc lc H' cDep cWdr cRej 2 0 [] (.terminal cDep) rfl,
        threeRound_frames_step_a4 dc lc H' cDep cWdr cRej 1 1 [] (.terminal cWdr) rfl,
        threeRound_frames_step_a4 dc lc H' cDep cWdr cRej 0 2 [] (.terminal cRej) rfl]
    rfl
  have hCaps : ∀ H',
      let fs := (eval H' (canonicalShaCampaign dc lc
        (driverSelector (threeRoundChoose cDep cWdr cRej)) (driverUpdate threeRoundUpdate) (1 + 2) 0 [])).2
      (fs.map (fun f => f.own.length)).sum ≤ 0 ∧
      (fs.map (fun f => f.call.isPool.toNat)).sum ≤ 3 ∧
      (fs.map (ShaFrame.verifierInvocations dc lc H')).sum ≤ 3 := fun H' =>
    have hHor := canonicalShaCampaign_horizon dc lc
      (driverSelector (threeRoundChoose cDep cWdr cRej)) (driverUpdate threeRoundUpdate) H' (1 + 2) 0 []
    ⟨Nat.le_of_eq (hOwn H'), hHor.1, hHor.2⟩
  exact ⟨shared_sha_budget_of_decomposed dc lc _ _ (1 + 2) 0 0 3 3 hCaps H, (hCaps H).2.2⟩

/-! ## 3. Full-Hypothesis Non-Vacuity Witness for Theorem A4 -/

/-- **Release-sized 3-round native-SOL witness instantiating EVERY hypothesis of `theoremA4`**
(`master` = 384 B, `lane` = 768 B, `rootPage` = 8,256 B, `vault` = 0 B `NativeVaultShape`,
`nPre = 1`, `nCamp = 2`, `Q = 4761`, `k = 3`, bounded collision search at `Q_P_ext + 12`). -/
theorem nonvacuity_theoremA4_release_sized
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (padding : EntryContext)
    (ks : PoolWitnessKeys)
    (mB : Std.Array U8 384#usize) (lB : Std.Array U8 768#usize) (pB : Std.Array U8 8256#usize)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports)
    (cDep cWdr cRej : TerminalCall Unit)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (Q_P_ext : Nat) (g : Bytes → State) :
    let runner := threeRoundRunner ks.pool ks.payer ks.vault ks.dest cDep.data cWdr.data
    let deployState := s0_v5 ks mB lB pB
    let natives := [trackedVault ks.vault]
    let driver := canonicalShaCampaign dc lc
      (driverSelector (threeRoundChoose cDep cWdr cRej)) (driverUpdate threeRoundUpdate) (1 + 2) 0 []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullTs := fun H => visibleTransactions (campaignTxLog ks.pool runner deployState) (eval H driver).2
    let campTxs := fun H => visibleTransactions (fun str => (campaignTxLog ks.pool runner deployState str).drop 1) (eval H driver).2
    let after := fun H => campaignFinalState ks.pool runner deployState ((eval H driver).2.map ShaFrame.visible)
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AdoptedRootRows ks.pool (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H r) r) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow ks.pool (rootEnv H r) r) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- Standard bounded Poseidon2 collision assumption on `f1CollisionStrategy` at `Q_P_ext + 12`:
    Bounded.CollisionBound (campaignMassPair (domV D d0 adv 3) g)
      NotePreimage.commit 3 Q_P_ext (f1CollisionAllowance 1 2)
      (f1CollisionStrategy D d0 ContractAny adv 3 dc lc cellBytes1 refBytes borrow deref
        ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports fullTs 1 2) →
    -- Conclusions of Theorem A4 + explicit release account sizes:
    (debitFee deployState ks.payer 5000 ks.lane).copied_data.val.length = 768 ∧
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool m (fullTs H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, NativeVaultShape ks.pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass (domV D d0 adv 3) g
      (TheoremA3Bad D d0 ContractAny adv 3 dc lc cellBytes1 refBytes borrow deref
        ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
      ((4761 : ℚ) + 3) / (2 : ℚ) ^ 100 + epsP2Coll (Q_P_ext + f1CollisionAllowance 1 2) := by
  intro runner deployState natives driver contexts adv fullTs campTxs after
    hRoots hPoolExec hRetAttr hCopyVis hF1CR
  have hPreproc : ∀ H, ∀ t ∈ fullTs H,
      (t.1.committed = true →
        PreprocessFeePayerOwnerRow ks.system t.1 ∧
        AspisContracts.RUNTIME_CUSTODY21.preprocess13 ks.system t.1) ∧
      (t.1.committed = false → FailedTransactionRow43 ks.system t.1) := fun H t ht =>
    threeRoundRunner_all_tx_preprocessing5 ks mB lB pB cDep.data cWdr.data rows.systemId
      ((eval H driver).2.map ShaFrame.visible) t ht
  have hAdopted : ∀ H, ∀ t ∈ fullTs H, AdoptedTxRows ks.pool ks.system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t := by
    intro H t ht
    unfold AdoptedTxRows
    split
    · rename_i hc
      exact ⟨((hPreproc H t ht).1 hc).2, fun r hr => hRoots H t ht hc r hr⟩
    · rename_i hf
      exact (hPreproc H t ht).2 (Bool.eq_false_iff.mpr hf)
  have hFeePayer : ∀ H, ∀ t ∈ campTxs H, t.1.committed = true → PreprocessFeePayerOwnerRow ks.system t.1 :=
    fun H t ht hc => ((hPreproc H t (List.mem_of_mem_drop ht)).1 hc).1
  have hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin := by
    intro nv hnv; simp only [natives, List.mem_singleton] at hnv; subst hnv; change 0 < 890880; decide
  have hNatInit : ∀ nv ∈ natives, ∀ H,
      NativeVaultShape ks.pool
        (campaignFinalState ks.pool runner deployState (((eval H driver).2.map ShaFrame.visible).take 1) nv.vaultKey) ∧
      nv.rentMin ≤
        (campaignFinalState ks.pool runner deployState (((eval H driver).2.map ShaFrame.visible).take 1) nv.vaultKey).copied_lamports.val := by
    intro nv hnv H
    simp only [natives, List.mem_singleton] at hnv
    subst hnv
    exact threeRoundRunner_preserves_vault_init5 ks mB lB pB cDep.data cWdr.data
      (((eval H driver).2.map ShaFrame.visible).take 1)
  have hA4 := theoremA4 dc lc D d0 ContractAny cellBytes1 refBytes borrow deref
    (driverSelector (threeRoundChoose cDep cWdr cRej)) (driverUpdate threeRoundUpdate)
    1 2 0 padding 4761 3 ks.pool ks.token ks.system cellLamports rows deployState runner
    rootEnv natives Q_P_ext g ContractReserve (by decide) (by decide)
    (fun H => (threeRound_sha_and_calls_a4 dc lc cDep cWdr cRej H).1)
    (fun H => (threeRound_sha_and_calls_a4 dc lc cDep cWdr cRej H).2)
    hAdopted hFeePayer hPoolExec hRetAttr hCopyVis hNatRent hNatInit hF1CR
  exact ⟨(s0_v5_lane_len_after_fee ks mB lB pB).1, hA4.1, hA4.2.1, hA4.2.2.2.2⟩

#print axioms s0_v5_master_len
#print axioms s0_v5_lane_len_after_fee
#print axioms s0_v5_page_len
#print axioms s0_v5_vault_init
#print axioms nonvacuity_theoremA4_release_sized

end AspisE2E.TheoremB5.NonVacuityA4
