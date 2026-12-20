import E2ETheoremA5
import E2EConditionalDoubleSpend
import E2EConditionalForgery

/-!
# E2ETheoremA5ConditionalNonVacuity — Conditional Non-Vacuity for Theorems A4 & A5 (Audit B12 Repairs)

Proves conditional non-vacuity from the single named hypothesis `ValidWithdrawalExecutes` alone
(plus the owner-adopted runtime and cryptographic rows — **zero** completeness rows, **zero**
`ProgReadsBounded`, **zero** universal quantifiers in `ValidWithdrawalExecutes`), with all Audit B12
repairs wired in:

- **B12-1 (Zero `ProgReadsBounded` in `ValidWithdrawalExecutes`; Headline Premise Reporting)**:
  - `ValidWithdrawalExecutes` contains **zero** `ProgReadsBounded` clauses and **zero** universal
    quantifiers over oracles, keys, or states (strictly concrete-history facts at `H0`).
  - Neither `theoremA4` nor `theoremA5` uses `ProgReadsBounded` at all.
  - **`nonvacuity_theoremA4_conditional`** carries **ZERO** non-adopted binders (strictly only
    `ValidWithdrawalExecutes` and the owner-adopted runtime/crypto rows).
  - The A5 example constructs `SourceStartClean` from the deployment history. The two
    adopted rows cover vector conversion and signed owner and account readback.
- **B12-2 (Round-6 fresh-nullifier / unoccupied-marker forgery reaches verifier CPI)**:
  - Round 6 (`cForged`) uses a **fresh nullifier** (`nF ≠ nWdr`) and an **unoccupied** System-owned
    0-byte marker account (`freshMarkerAcc.key ≠ maWdr.key`), **passing** `prepareTrace32Reads` at
    `H0` and `classify_nullifier_marker_account_v1` (NOT `NullifierAlreadyConsumed`), while carrying
    the Round-3 uploaded 56,503-byte forged proof buffer (`forgedProof55815`).
  - Proves rejection via `verify_unobserved` (round-0 sumcheck boundary `0 + 0 ≠ 1`, honestly
    labelled as an oracle-independent protocol-consistency rejection) under **BOTH**
    `oracleSpec dc lc H` (for all `H`) **AND** `processTraceAt7S solanaSpec` + adopted
    `OnReplies log (CpiReturnDataAttributionRow dc lc)` (reaching the verifier CPI!).
- **B12-4 & B12-5 (Cross-field consistent V2 registry & gated `.direct` proof upload)**:
  - `mkConcreteVerifierInfraDeploy` passes the adapter's cross-field checks (`pool`, `registry_program`,
    `verifier_program` consistent with `ks`) with non-zero proof and checkpoint data.
  - `devnetExecRunner` gates `.direct` proof uploads on `validProofUploadCall` (exact `"ASPU"` magic,
    exact metas, and uninitialized System-owned pre-state for both proof buffers, discharged from
    Conjunct 11).

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.TheoremA5ConditionalNonVacuity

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

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. 7-Round Devnet-Ordered Selector (`sevenRoundSelectCond`) and Symbolic Budget Bounds -/

/-- Realistic 7-round SHA-256 budget (`honestCallShaCap + 7 * 1587 = 28,435,859`). -/
def realisticA5QCond : Nat := realisticOwnQ9 + 7 * 1587

/-- Realistic 7-round Poseidon2 budget (`2^20`). -/
def realisticA5QPExtCond : Nat := realisticA5QPExt9

/-- 7-round devnet-ordered selector (`nPre = 4`, `nCamp = 3`):
- Round 0 (`nPre` 1): `cInit` (`"AS8I"`);
- Round 1 (`nPre` 2): `cDep` (`"AS8D"`);
- Round 2 (`nPre` 3): `cCkpt` (`"AS8C"`);
- Round 3 (`nPre` 4): `uploadProofsCall infra` (non-Pool proof upload AFTER `AS8C`);
- Round 4 (`nCamp` 1): `askShaN realisticOwnQ9` (`28,424,750` queries) then `cWdr` (`"ASQ8"`);
- Round 5 (`nCamp` 2): derived 208-byte post-payout double-spend `cDbl` (`"ASQ8"`);
- Round 6 (`nCamp` 3): derived Round-6 forgery `cForged` (`"ASQ8"`) carrying BOTH current
  post-payout 208-byte marker state AND uploaded `forgedProof55815`. -/
def sevenRoundSelectCond {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks)
    (cInit cDep cCkpt cWdr cDbl cForged : TerminalCall Unit)
    (s : Nat) (_own : ShaHistory) : Program Bytes State (ShaCall Unit) :=
  match s with
  | 0 => .done (.terminal cInit)
  | 1 => .done (.terminal cDep)
  | 2 => .done (.terminal cCkpt)
  | 3 => .done (uploadProofsCall infra)
  | 4 => askShaN realisticOwnQ9 (.terminal cWdr)
  | 5 => .done (.terminal cDbl)
  | _ => .done (.terminal cForged)

private theorem canonicalShaCampaign_step_done_cond (dc : DataCells) (lc : LamportCells)
    (H : Bytes → State)
    (sel : Nat → ShaHistory → Program Bytes State (ShaCall Unit))
    (k s : Nat) (own : ShaHistory) (c : ShaCall Unit)
    (hSel : sel s own = .done c) :
    (eval H (canonicalShaCampaign dc lc sel roundStep6 (k + 1) s own)).2 =
    ⟨c, c.run dc lc H, [], (eval H (c.canonicalProgram dc lc)).1⟩ ::
      (eval H (canonicalShaCampaign dc lc sel roundStep6 k (s + 1) own)).2 := by
  rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record]
  dsimp only; rw [hSel]; dsimp only [eval]
  rw [eval_bind, OracleProgramRecording.eval_record]
  dsimp only; rw [eval_bind]; dsimp only
  simp only [eval, List.append_nil, roundStep6]
  rw [(ShaCall.canonicalProgram_spec dc lc H c).1]

private theorem canonicalShaCampaign_step_askN_cond (dc : DataCells) (lc : LamportCells)
    (H : Bytes → State)
    (sel : Nat → ShaHistory → Program Bytes State (ShaCall Unit))
    (k s m : Nat) (own : ShaHistory) (c : ShaCall Unit)
    (hSel : sel s own = askShaN m c) :
    let ownM := (eval H (askShaN m c)).1
    (eval H (canonicalShaCampaign dc lc sel roundStep6 (k + 1) s own)).2 =
    ⟨c, c.run dc lc H, ownM, (eval H (c.canonicalProgram dc lc)).1⟩ ::
      (eval H (canonicalShaCampaign dc lc sel roundStep6 k (s + 1) (own ++ ownM))).2 := by
  intro ownM
  rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record]
  dsimp only; rw [hSel]
  have hEval : eval H (askShaN m c) = (ownM, c) := Prod.ext rfl (eval_askShaN_val H m c)
  rw [hEval]; dsimp only
  rw [eval_bind, OracleProgramRecording.eval_record]
  dsimp only; rw [eval_bind]; dsimp only
  simp only [eval, roundStep6]
  rw [(ShaCall.canonicalProgram_spec dc lc H c).1]

private theorem canonicalShaCampaign_step_done_cond_len (dc : DataCells) (lc : LamportCells)
    (H : Bytes → State)
    (sel : Nat → ShaHistory → Program Bytes State (ShaCall Unit))
    (k s : Nat) (own : ShaHistory) (c : ShaCall Unit)
    (hSel : sel s own = .done c) :
    (eval H (canonicalShaCampaign dc lc sel roundStep6 k (s + 1) own)).1.length ≤
    (eval H (canonicalShaCampaign dc lc sel roundStep6 (k + 1) s own)).1.length := by
  rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record]
  dsimp only; rw [hSel]; dsimp only [eval]
  rw [eval_bind, OracleProgramRecording.eval_record]
  dsimp only; rw [eval_bind]; dsimp only
  simp only [eval, List.append_nil, List.nil_append, List.length_append, roundStep6]
  omega

private theorem canonicalShaCampaign_step_askN_cond_len (dc : DataCells) (lc : LamportCells)
    (H : Bytes → State)
    (sel : Nat → ShaHistory → Program Bytes State (ShaCall Unit))
    (k s m : Nat) (own : ShaHistory) (c : ShaCall Unit)
    (hSel : sel s own = askShaN m c) :
    m ≤ (eval H (canonicalShaCampaign dc lc sel roundStep6 (k + 1) s own)).1.length := by
  rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record]
  dsimp only; rw [hSel]
  have hEval : eval H (askShaN m c) = ((eval H (askShaN m c)).1, c) :=
    Prod.ext rfl (eval_askShaN_val H m c)
  rw [hEval]; dsimp only
  rw [eval_bind, OracleProgramRecording.eval_record]
  dsimp only; rw [eval_bind]; dsimp only
  simp only [eval, List.length_append]
  have hLen := eval_askShaN_len H m c
  omega

/-- Exact symbolic 7-frame list for `sevenRoundSelectCond` (zero kernel evaluation of `realisticOwnQ9`). -/
theorem sevenRoundSelectCond_frames {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks)
    (dc : DataCells) (lc : LamportCells)
    (cInit cDep cCkpt cWdr cDbl cForged : TerminalCall Unit) (H : Bytes → State) :
    let ownWdr := (eval H (askShaN realisticOwnQ9 (ShaCall.terminal cWdr))).1
    (eval H (canonicalShaCampaign dc lc (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged) roundStep6 (4 + 3) 0 [])).2 =
    [ ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, [],
        (eval H ((ShaCall.terminal cInit).canonicalProgram dc lc)).1⟩,
      ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, [],
        (eval H ((ShaCall.terminal cDep).canonicalProgram dc lc)).1⟩,
      ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H, [],
        (eval H ((ShaCall.terminal cCkpt).canonicalProgram dc lc)).1⟩,
      ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H, [],
        (eval H ((uploadProofsCall infra).canonicalProgram dc lc)).1⟩,
      ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, ownWdr,
        (eval H ((ShaCall.terminal cWdr).canonicalProgram dc lc)).1⟩,
      ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H, [],
        (eval H ((ShaCall.terminal cDbl).canonicalProgram dc lc)).1⟩,
      ⟨.terminal cForged, (ShaCall.terminal cForged).run dc lc H, [],
        (eval H ((ShaCall.terminal cForged).canonicalProgram dc lc)).1⟩ ] := by
  intro ownWdr
  rw [canonicalShaCampaign_step_done_cond dc lc H _ 6 0 [] (.terminal cInit) rfl,
      canonicalShaCampaign_step_done_cond dc lc H _ 5 1 [] (.terminal cDep) rfl,
      canonicalShaCampaign_step_done_cond dc lc H _ 4 2 [] (.terminal cCkpt) rfl,
      canonicalShaCampaign_step_done_cond dc lc H _ 3 3 [] (uploadProofsCall infra) rfl,
      canonicalShaCampaign_step_askN_cond dc lc H _ 2 4 realisticOwnQ9 [] (.terminal cWdr) rfl,
      canonicalShaCampaign_step_done_cond dc lc H _ 1 5 ([] ++ ownWdr) (.terminal cDbl) rfl,
      canonicalShaCampaign_step_done_cond dc lc H _ 0 6 ([] ++ ownWdr) (.terminal cForged) rfl]
  rfl

/-- Symbolic realistic budget bounds for `sevenRoundSelectCond` (ZERO kernel reduction of
`realisticOwnQ9 = honestCallShaCap = 28,424,750`). -/
theorem sevenRoundSelectCond_budgets {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks)
    (dc : DataCells) (lc : LamportCells)
    (cInit cDep cCkpt cWdr cDbl cForged : TerminalCall Unit) (H : Bytes → State) :
    let driver := canonicalShaCampaign dc lc (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged) roundStep6 (4 + 3) 0 []
    ((eval H driver).2.map (fun f => f.own.length)).sum = realisticOwnQ9 ∧
    realisticOwnQ9 ≤ (eval H driver).1.length ∧
    (eval H driver).1.length ≤ realisticA5QCond ∧
    ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ 7 := by
  intro driver
  have hOwn : ∀ H', ((eval H' driver).2.map (fun f => f.own.length)).sum = realisticOwnQ9 := by
    intro H'
    dsimp only [driver]
    rw [sevenRoundSelectCond_frames]
    simp [eval_askShaN_len]
  have hCaps : ∀ H',
      let fs := (eval H' driver).2
      (fs.map (fun f => f.own.length)).sum ≤ realisticOwnQ9 ∧
      (fs.map (fun f => f.call.isPool.toNat)).sum ≤ 7 ∧
      (fs.map (ShaFrame.verifierInvocations dc lc H')).sum ≤ 7 := fun H' =>
    have hHor := canonicalShaCampaign_horizon dc lc (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged) roundStep6 H' (4 + 3) 0 []
    ⟨Nat.le_of_eq (hOwn H'), hHor.1, hHor.2⟩
  have hShaLe : (eval H driver).1.length ≤ realisticA5QCond := by
    have h := shared_sha_budget_of_decomposed dc lc _ _ (4 + 3) 0 realisticOwnQ9 7 7 hCaps H
    exact le_trans h (by unfold realisticA5QCond realisticOwnQ9; omega)
  have hShaPos : realisticOwnQ9 ≤ (eval H driver).1.length := by
    have h4 := canonicalShaCampaign_step_askN_cond_len dc lc H (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged)
      2 4 realisticOwnQ9 [] (.terminal cWdr) rfl
    have h3 := canonicalShaCampaign_step_done_cond_len dc lc H (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged)
      3 3 [] (uploadProofsCall infra) rfl
    have h2 := canonicalShaCampaign_step_done_cond_len dc lc H (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged)
      4 2 [] (.terminal cCkpt) rfl
    have h1 := canonicalShaCampaign_step_done_cond_len dc lc H (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged)
      5 1 [] (.terminal cDep) rfl
    have h0 := canonicalShaCampaign_step_done_cond_len dc lc H (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged)
      6 0 [] (.terminal cInit) rfl
    exact le_trans h4 (le_trans h3 (le_trans h2 (le_trans h1 h0)))
  exact ⟨hOwn H, hShaPos, hShaLe, (hCaps H).2.2⟩

/-! ## 2. Deterministic Post-Upload & Post-Payout States, `cDbl`, and `cForged` (Zero Extra Binders) -/

/-- For non-terminal Pool calls (`AS8I`, `AS8D`, `AS8C`), `devnetExecRunner`'s resulting physical
state `stepTx.2` depends ONLY on `processTraceAt7S solanaSpec (envOf H0 ...)` and is independent of
the oracle answer `ans` and `own` history. -/
theorem devnetExecRunner_nonTerminal_after_indep {ks : PoolWitnessKeys6}
    (infra : VerifierInfraDeploy ks)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envH0 : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (st : PhysicalAccountState) (c : TerminalCall Unit)
    (ans1 ans2 : (ShaCall.terminal c).Answer) (own1 own2 : ShaHistory)
    (hNotTerm : ¬ hasTerminalMagic c.data) :
    let runner := devnetExecRunner infra u s v w lp envH0 metasOf bodyOf
    (stepTx ks.pool runner st ⟨.terminal c, ans1, own1⟩).2 =
    (stepTx ks.pool runner st ⟨.terminal c, ans2, own2⟩).2 := by
  intro runner
  have hNe : ¬ (c.pool = ks.pool ∧ hasTerminalMagic c.data) := fun h => hNotTerm h.2
  simp only [stepTx, Transaction21.after, runner, devnetExecRunner, hNe, ↓reduceIte]

/-- Exact physical state after Round 3 (`AS8I → AS8D → AS8C → uploadProofsCall`) at `H0` under
`devnetExecRunner` starting from `s0_devnetDeploy ks infra`. -/
def postUploadStateCond
    (dc : DataCells) (lc : LamportCells)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (H0 : Bytes → State) (cInit cDep cCkpt : TerminalCall Unit) : PhysicalAccountState :=
  let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
  let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
    rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
  let s0 := s0_devnetDeploy ks infra
  let s1 := (stepTx pool runner s0 ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, []⟩).2
  let s2 := (stepTx pool runner s1 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, []⟩).2
  let s3 := (stepTx pool runner s2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H0, []⟩).2
  (stepTx pool runner s3 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩).2

/-- Exact physical state after Round 4 (`AS8I → AS8D → AS8C → uploadProofsCall → cWdr`) at `H0`
under `devnetExecRunner` starting from `s0_devnetDeploy ks infra`. -/
def postWdrStateCond
    (dc : DataCells) (lc : LamportCells)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (H0 : Bytes → State) (cInit cDep cCkpt cWdr : TerminalCall Unit) : PhysicalAccountState :=
  let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
    rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
  let s4 := postUploadStateCond dc lc pool token system cellBytes1 cellLamports rows infra
    envOf metasOf bodyOf H0 cInit cDep cCkpt
  (stepTx pool runner s4 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, []⟩).2

/-- Deterministic Round-5 208-byte post-payout double-spend `cDbl` extracted directly from
`ValidWithdrawalExecutes` Conjunct 18 (ZERO extra cell binders, ZERO `ProgReadsBounded`). -/
def derived208DblCallCond
    (dc : DataCells) (lc : LamportCells)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (H0 : Bytes → State) (cInit cDep cCkpt cWdr cForged : TerminalCall Unit)
    (hValid : ValidWithdrawalExecutes dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr cForged) :
    TerminalCall Unit :=
  let h18 := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let h18_1 := Classical.choose_spec h18
  let h18_2 := Classical.choose_spec h18_1
  let layoutWdr := Classical.choose h18_2
  let h18_3 := Classical.choose_spec h18_2
  let maWdr := Classical.choose h18_3
  let h18_4 := Classical.choose_spec h18_3
  let postMarkerCell := Classical.choose h18_4
  let postSt := postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
    envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr
  buildPostPayoutDblCall cWdr layoutWdr.marker_index maWdr postSt postMarkerCell

/-! ## 3. Shared 7-Round Core Proof (Used by Both `nonvacuity_theoremA4_conditional` and `nonvacuity_theoremA5_conditional`) -/

private theorem sevenRound_core_cond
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
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (cInit cDep cCkpt cWdr cForged : TerminalCall Unit)
    (hValid : ValidWithdrawalExecutes dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr cForged) :
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    let cDbl := derived208DblCallCond dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr cForged hValid
    let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
    let deployState := s0_devnetDeploy ks infra
    let natives := [trackedVault ks.vault]
    let driver := canonicalShaCampaign dc lc (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged) roundStep6 (4 + 3) 0 []
    let fullTs := fun H => visibleTransactions (campaignTxLog pool runner deployState) (eval H driver).2
    let rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7 := fun _ => rootEnvOf6 (envOf H0)
    (∀ H, ∀ t ∈ fullTs H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- 1. `AgaveExecutesPoolEntrypointRow` proved across all 7 rounds and ALL oracles `H`:
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) ∧
    -- 2. `hNatInit` proved across ALL oracles `H` (from Conjunct 11 + gated Round-3 vault preservation):
    (∀ nv ∈ natives, ∀ H,
      NativeVaultShape pool
        (campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take 4) nv.vaultKey) ∧
      nv.rentMin ≤
        (campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take 4) nv.vaultKey).copied_lamports.val) ∧
    -- 3. Full 7-round devnet-ordered history at `H0`:
    (∃ txInit txDep txCkpt txUpload txWdr txDbl txForged,
      fullTs H0 = [txInit, txDep, txCkpt, txUpload, txWdr, txDbl, txForged] ∧
      txInit.1.committed = true ∧
      (∃ logInit, processTraceAt7S solanaSpec (envOf H0 cInit.data) pool cInit.accounts cInit.data [] =
          .ok (.Ok (), logInit) ∧
        txInit.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
          (debitFee deployState ks.payer 5000) logInit) ∧
      txDep.1.committed = true ∧
      (∃ logDep, processTraceAt7S solanaSpec (envOf H0 cDep.data) pool cDep.accounts cDep.data [] =
          .ok (.Ok (), logDep) ∧
        2 ≤ logDep.length ∧ (∀ e, logDep ≠ [e]) ∧
        txDep.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
          (debitFee txInit.1.after ks.payer 5000) logDep) ∧
      txCkpt.1.committed = true ∧
      (∃ logCkpt, processTraceAt7S solanaSpec (envOf H0 cCkpt.data) pool cCkpt.accounts cCkpt.data [] =
          .ok (.Ok (), logCkpt) ∧
        txCkpt.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
          (debitFee txDep.1.after ks.payer 5000) logCkpt) ∧
      -- Round 3 (B12-5): gated non-Pool proof upload AFTER `AS8C`, preserving `ks.vault` identically:
      txUpload.1.committed = true ∧
      txUpload.1.after ks.vault = txCkpt.1.after ks.vault ∧
      (txUpload.1.after infra.proofKey).copied_data = infra.proofData ∧
      (txUpload.1.after infra.forgedProofKey).copied_data = infra.forgedProofData ∧
      -- Round 4: valid native-SOL withdrawal committing at `H0` and strictly debiting `ks.vault`:
      txWdr.1.committed = true ∧
      (∃ (logWdr : _) (inputsWdr : _) (nWdr : _) (wplan : vault.NativeWithdrawalTransferPlanV1),
        processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] =
          .ok (.Ok (), logWdr) ∧
        4 ≤ logWdr.length ∧ (∀ e, logWdr ≠ [e]) ∧ verifierRecords logWdr ≠ [] ∧
        pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
        pair_forest.load_terminal_inputs_v1 pool cDbl.accounts cDbl.data = .ok (.Ok inputsWdr) ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputsWdr.request.public = .ok nWdr ∧
        txWdr.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
          (debitFee txUpload.1.after ks.payer 5000) logWdr ∧
        nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool ks.master (fullTs H0) ∧
        0 < wplan.amount.val ∧
        (txWdr.1.after ks.vault).copied_lamports.val + wplan.amount.val = (txUpload.1.after ks.vault).copied_lamports.val ∧
        (txWdr.1.after ks.vault).copied_lamports.val < (txUpload.1.after ks.vault).copied_lamports.val) ∧
      -- Round 5: derived 208-byte post-payout occupied marker double-spend rejection:
      (∃ postMarkerAcc,
        postMarkerAcc.owner = pool ∧
        ((cellBytes1 ∘ dc) postMarkerAcc.data).val.length = 208 ∧
        history.page_bytes_are_zero ((cellBytes1 ∘ dc) postMarkerAcc.data) = .ok false ∧
        (∀ prep, nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc ≠ .ok (.Ok prep)) ∧
        (∀ ref rel s decoded,
          solana_account_info.AccountInfo.try_borrow_data postMarkerAcc = .ok (.Ok ref, rel) →
          core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s →
          aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker s = .ok (.Ok decoded) →
          nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc =
            (do
              let pe ← core.convert.IntoFrom.into
                solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                error.PoolV1ProgramError.NullifierAlreadyConsumed
              ok (core.result.Result.Err pe)))) ∧
      (∀ H, terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = false) ∧
      (∀ env log, processTraceAt7S solanaSpec env pool cDbl.accounts cDbl.data [] ≠ .ok (.Ok (), log)) ∧
      txDbl.1.committed = false ∧
      (txDbl.1.after ks.vault).copied_lamports = (txWdr.1.after ks.vault).copied_lamports ∧
      -- Round 6 (B12-2): fresh-nullifier, unoccupied-marker `"ASQ8"` forgery reaching verifier CPI:
      -- passes `prepareTrace32Reads` at `H0` and `classify_nullifier_marker_account_v1`, carries
      -- uploaded `forgedProof55815`, and rejects via `verify_unobserved` (round-0 sumcheck boundary
      -- `0 + 0 ≠ 1`, oracle-independent protocol-consistency rejection) under BOTH `oracleSpec dc lc H`
      -- (all `H`) AND `processTraceAt7S solanaSpec` + `OnReplies log (CpiReturnDataAttributionRow dc lc)`:
      hasTerminalMagic cForged.data ∧
      (∃ (inputsF : pair_forest.TerminalInputsV1) (nWdr nF : NullifierWords)
         (layoutF : pair_forest.PairForestSpendLayoutV1)
         (maWdr freshMarkerAcc forgedProofAcc : solana_account_info.AccountInfo),
        pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsF) ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputsF.request.public = .ok nF ∧
        nF ≠ nWdr ∧
        Slice.index_usize cForged.accounts layoutF.marker_index = .ok freshMarkerAcc ∧
        freshMarkerAcc.key ≠ maWdr.key ∧
        (txWdr.1.after freshMarkerAcc.key).copied_owner = system ∧
        (txWdr.1.after freshMarkerAcc.key).copied_data.deref.val.length = 0 ∧
        (∃ prepF, nullifier.classify_nullifier_marker_account_v1 pool freshMarkerAcc = .ok (.Ok prepF)) ∧
        Slice.index_usize cForged.accounts layoutF.proof_index = .ok forgedProofAcc ∧
        forgedProofAcc.key = infra.forgedProofKey) ∧
      forgedProof55815.val.length = 55815 ∧
      forgedProof55815.val[8]? = some 2#u8 ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape forgedProof55815 = .ok (.Ok ()) ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan forgedProof55815 = .ok (.Ok ()) ∧
      (∀ (dDig : AspisX1.aspis_core.digest.Digest32 Unit) (pub : AspisRefine.Join.Public),
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
          dDig pub forgedProof55815 () ≠ .ok (.Ok ())) ∧
      (∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false) ∧
      (∀ env log,
        processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc) → False) ∧
      txForged.1.committed = false ∧
      (txForged.1.after ks.vault).copied_lamports = (txDbl.1.after ks.vault).copied_lamports) := by
  intro ks cDbl runner deployState natives driver fullTs rootEnv hAdopted hCopyVis
  -- Unpack `ValidWithdrawalExecutes` (all 19 concrete-history conjuncts; ZERO universal quantifiers)
  have hInitPool := hValid.1
  have hInitMagic := hValid.2.1
  have hInitIdxEx := hValid.2.2.1
  have hInitExec := hValid.2.2.2.1
  have hDepPool := hValid.2.2.2.2.1
  have hDepMagic := hValid.2.2.2.2.2.1
  have hDepExec := hValid.2.2.2.2.2.2.1
  have hCkptPool := hValid.2.2.2.2.2.2.2.1
  have hCkptMagic := hValid.2.2.2.2.2.2.2.2.1
  have hCkptExec := hValid.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hVaultShapeCkpt, hVaultRentCkpt, hProofOwnPre, hProofDataPre, hForgedOwnPre, hForgedDataPre⟩ :=
    hValid.2.2.2.2.2.2.2.2.2.2.1
  have hWdrPool := hValid.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrMagic := hValid.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨mWdrAcc, hWdrIdx0, hWdrMaster⟩ := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrNative := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrExec := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrCommitH0 := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Unpack Conjunct 18 (exact witnesses used by `derived208DblCallCond`; ZERO `ProgReadsBounded`)
  let h18 := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let inputsWdr0 := Classical.choose h18
  let h18_1 := Classical.choose_spec h18
  let is_nativeWdr0 := Classical.choose h18_1
  let h18_2 := Classical.choose_spec h18_1
  let layoutWdr0 := Classical.choose h18_2
  let h18_3 := Classical.choose_spec h18_2
  let maWdr0 := Classical.choose h18_3
  let h18_4 := Classical.choose_spec h18_3
  let postMarkerCell0 := Classical.choose h18_4
  obtain ⟨hLoadWdr0, hNatWdr0, hLayWdr0, hMaWdr0, hPostMarkerEntry0⟩ :=
    Classical.choose_spec h18_4
  -- Unpack Conjunct 19 (B12-2 fresh-nullifier / unoccupied-marker Round-6 `cForged`)
  obtain ⟨hForgedPool, hForgedMagic,
      inputsWdr1, nWdr1, is_nativeWdr1, layoutWdr1, maWdr1,
      inputsF0, nF0, is_nativeF0, layoutF0, freshMarkerAcc0, forgedProofAcc0,
      readyF0, wpF0, fpF0, crF0, rtF0, lF0,
      hLoadWdr1, hNullWdr1, hNatWdr1, hLayWdr1, hMaWdr1,
      hLoadF0, hNullF0, hNullFresh0, hNatF0, hLayF0, hMaF0,
      hFreshKeyNe0, hFreshOwn0, hFreshData0, hFreshCell0, hPrepF0,
      hProofF0, hForgedAccKey0, hForgedAccOwn0, hForgedProofEntry0⟩ :=
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Align marker metadata (`hM45_0`, `hLt_0`, `hMaEx0`, `hMaSg0`, `hMaWr0`) from `withdrawal_extracts_marker`
  obtain ⟨_, _, _, inputsE, is_nativeE, layoutE, maE,
      hLoadE, hNatE, hLayE, hM45_E, hLt_E, hMaE, hMaExE, hMaSgE, hMaWrE⟩ :=
    withdrawal_extracts_marker dc lc H0 pool cWdr hWdrCommitH0
  have hInpEq0 : inputsE = inputsWdr0 :=
    core.result.Result.Ok.inj (Result.ok_injective (hLoadE.symm.trans hLoadWdr0))
  subst inputsE
  have hNatEq0 : is_nativeE = is_nativeWdr0 := Result.ok_injective (hNatE.symm.trans hNatWdr0)
  subst is_nativeE
  have hLayEq0 : layoutE = layoutWdr0 :=
    core.result.Result.Ok.inj (Result.ok_injective (hLayE.symm.trans hLayWdr0))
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
    intro H
    dsimp only [fullTs, visibleTransactions]
    rw [sevenRoundSelectCond_frames]
    rfl
  -- Concrete steps at `H0`:
  let ownWdrH0 := (eval H0 (askShaN realisticOwnQ9 (ShaCall.terminal cWdr))).1
  let step0H0 := stepTx pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, []⟩
  let step1H0 := stepTx pool runner step0H0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, []⟩
  let step2H0 := stepTx pool runner step1H0.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H0, []⟩
  let step3H0 := stepTx pool runner step2H0.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩
  let step4H0 := stepTx pool runner step3H0.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, ownWdrH0⟩
  have hMem4H0 : step4H0.1 ∈ fullTs H0 := by
    rw [hFullTsShape H0]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hRootsWdrH0 : step4H0.1.1.committed = true → ∀ r ∈ step4H0.1.1.instructions,
      AdoptedRootRows pool (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H0 r) r := by
    intro hCom
    have hAd := hAdopted H0 _ hMem4H0
    unfold AdoptedTxRows at hAd
    rw [ite_eq_left hCom] at hAd
    exact hAd.2
  have hReadWdrH0 : step4H0.1.1.committed = true → ∀ r ∈ step4H0.1.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H0 r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log :=
    fun hCom r hr => hCopyVis H0 _ hMem4H0 hCom r hr
  -- Derive post-payout 208-byte occupied marker from Round-4 `txWdr` at `H0`!
  obtain ⟨hPostOwn, _, hPostLen208, hPostNz, _⟩ :=
    txWdr_leaves_occupied_208_marker dc lc H0 cellBytes1 ks infra cellLamports rows (envOf H0) metasOf bodyOf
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
  -- Derive Round-5 (`cDbl`) 208-byte occupied-marker rejection across all `H` and `solanaSpec`:
  have hDblAll :=
    occupied_208_double_spend_from_withdrawal (cellBytes1 ∘ dc) rows.hBorrowCarried rows.eqRow
      dc lc H0 pool cWdr hWdrMagic hWdrCommitH0
      inputsWdr0 is_nativeWdr0 layoutWdr0 maWdr0 hLoadWdr0 hNatWdr0 hLayWdr0 hM45_E hLt_E hMaWdr0
      hMaExE hMaSgE hMaWrE
      (postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
        envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr)
      postMarkerCell0 hPostOwn hPostLen208 hPostNz hPostMarkerEntry0
  obtain ⟨_, hDblPool, _, _, hDblMagic, hLoadDbl0,
    hPMOwn, _, _, _, hPMLen208, hPMNz, hPMClsNever, _, hPMAlreadyConsumed,
    hDblNeverH, hDblNeverSolana⟩ := hDblAll
  -- Derive Round-3 (`uploadProofsCall`) gated proof-upload post-state (B12-5):
  obtain ⟨hUpComH0, _, hUpVaultH0, hUpProofH0, hUpForgedH0⟩ :=
    devnetExecRunner_upload_post infra rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost (envOf H0) metasOf bodyOf step2H0.2 ((uploadProofsCall infra).run dc lc H0) []
      ⟨hProofOwnPre, hProofDataPre⟩ ⟨hForgedOwnPre, hForgedDataPre⟩
  have hForgedCellLen : (cellBytes1 (dc forgedProofAcc0.data)).val.length = 56503 := by
    change ((cellBytes1 ∘ dc) forgedProofAcc0.data).val.length = 56503
    rw [hForgedProofEntry0]
    change ((stepTx ks.pool runner step2H0.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩).2
      infra.forgedProofKey).copied_data.deref.val.length = 56503
    rw [hUpForgedH0]
    simpa [alloc.vec.Vec.deref] using infra.hForgedProofLen
  have hForgedCellTail : (cellBytes1 (dc forgedProofAcc0.data)).val.drop 688 = forgedProof55815.val := by
    change ((cellBytes1 ∘ dc) forgedProofAcc0.data).val.drop 688 = forgedProof55815.val
    rw [hForgedProofEntry0]
    change ((stepTx ks.pool runner step2H0.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩).2
      infra.forgedProofKey).copied_data.deref.val.drop 688 = forgedProof55815.val
    rw [hUpForgedH0]
    exact infra.hForgedProofTail
  have hFreshLen0 : (postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr freshMarkerAcc0.key).copied_data.deref.val.length = 0 := by
    change ((stepTx pool runner step3H0.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, []⟩).2
      freshMarkerAcc0.key).copied_data.deref.val.length = 0
    rw [hFreshData0]; rfl
  -- Derive Round-6 (`cForged`) B12-2 fresh-marker CPI-reaching rejection (`oracleSpec` & `solanaSpec`):
  obtain ⟨_, _, _, _, ⟨_, _, _, _, prepF0, hClsFreshF0⟩, _,
      hFLen55815, hFTag2, hFParse, hFScan, hFVerNeverAny, hForgedNeverH, hForgedNeverSolana⟩ :=
    forged_call_fresh_marker_reaches_cpi_and_rejected D d0 ContractAny ContractReserve dc lc H0
      cellBytes1 refBytes borrow deref rows.metas rows.clone pool system cWdr cForged hWdrCommitH0
      hForgedPool hForgedMagic inputsF0 layoutF0 readyF0 wpF0 fpF0 crF0 rtF0 lF0 nWdr1 nF0
      maWdr1 freshMarkerAcc0 forgedProofAcc0
      (postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
        envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr)
      hLoadF0 hNullF0 hNullFresh0 hPrepF0 hMaF0 hFreshKeyNe0 hFreshOwn0 hFreshLen0
      hProofF0 hForgedCellLen hForgedCellTail
  -- 1. PROVE `AgaveExecutesPoolEntrypointRow` across ALL 7 rounds and ALL oracles `H`!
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
    have hShape : fullTs H = [step0.1, step1.1, step2.1, step3.1, step4.1, step5.1, step6.1] := hFullTsShape H
    rw [hShape] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact devnetExecRunner_agaveExec_nonTerminal infra
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
        deployState cInit _ [] (not_hasTerminalMagic_of_init cInit.data hInitMagic) hc r hr
    · exact devnetExecRunner_agaveExec_nonTerminal infra
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
        step0.2 cDep _ [] (not_hasTerminalMagic_of_deposit cDep.data hDepMagic) hc r hr
    · exact devnetExecRunner_agaveExec_nonTerminal infra
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
        step1.2 cCkpt _ [] (not_hasTerminalMagic_of_ckpt cCkpt.data hCkptMagic) hc r hr
    · exact devnetExecRunner_agaveExec_upload infra
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
        step2.2 _ [] hc r hr
    · exact devnetExecRunner_agaveExec_terminal_of_solanaSpec infra
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
        step3.2 cWdr _ ownWdr hWdrExec hc r hr
    · have hDblF : step5.1.1.committed = false := by
        dsimp only [step5, stepTx]
        rw [ite_eq_left ⟨hDblPool, hDblMagic⟩]
        exact hDblNeverH H
      exact absurd hc (by rw [hDblF]; decide)
    · have hForgedF : step6.1.1.committed = false := by
        dsimp only [step6, stepTx]
        rw [ite_eq_left ⟨hForgedPool, hForgedMagic⟩]
        exact hForgedNeverH H
      exact absurd hc (by rw [hForgedF]; decide)
  -- 2. PROVE `hNatInit` across ALL oracles `H` directly from Conjunct 11 + Round-3 vault preservation
  --    (ZERO `hFeePayer` on pre-rounds needed — B11-5 repair!):
  have hNatInit : ∀ nv ∈ natives, ∀ H,
      NativeVaultShape pool
        (campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take 4) nv.vaultKey) ∧
      nv.rentMin ≤
        (campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take 4) nv.vaultKey).copied_lamports.val := by
    intro nv hnv H
    simp only [natives, List.mem_singleton] at hnv; subst hnv
    let ev0 : VisibleCall := ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩
    let ev1 : VisibleCall := ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩
    let ev2 : VisibleCall := ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H, []⟩
    let ev3 : VisibleCall := ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H, []⟩
    have hTake : (((eval H driver).2.map ShaFrame.visible).take 4) = [ev0, ev1, ev2, ev3] := by
      rw [sevenRoundSelectCond_frames]; rfl
    rw [hTake]
    let step0 := stepTx pool runner deployState ev0
    let step1 := stepTx pool runner step0.2 ev1
    let step2 := stepTx pool runner step1.2 ev2
    let step3 := stepTx pool runner step2.2 ev3
    have hS0 : step0.2 = step0H0.2 :=
      devnetExecRunner_nonTerminal_after_indep infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf deployState cInit _ _ [] []
        (not_hasTerminalMagic_of_init cInit.data hInitMagic)
    have hS1 : step1.2 = step1H0.2 := by
      change (stepTx pool runner step0.2 ev1).2 = _
      rw [hS0]
      exact devnetExecRunner_nonTerminal_after_indep infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf step0H0.2 cDep _ _ [] []
        (not_hasTerminalMagic_of_deposit cDep.data hDepMagic)
    have hS2 : step2.2 = step2H0.2 := by
      change (stepTx pool runner step1.2 ev2).2 = _
      rw [hS1]
      exact devnetExecRunner_nonTerminal_after_indep infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf step1H0.2 cCkpt _ _ [] []
        (not_hasTerminalMagic_of_ckpt cCkpt.data hCkptMagic)
    have hUpVaultH : step3.2 ks.vault = step2.2 ks.vault := by
      have hUp := devnetExecRunner_upload_post infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step2.2 ((uploadProofsCall infra).run dc lc H) []
        ⟨hS2 ▸ hProofOwnPre, hS2 ▸ hProofDataPre⟩ ⟨hS2 ▸ hForgedOwnPre, hS2 ▸ hForgedDataPre⟩
      exact hUp.2.2.1
    change NativeVaultShape pool (step3.2 ks.vault) ∧ 890880 ≤ (step3.2 ks.vault).copied_lamports.val
    rw [hUpVaultH, hS2]
    exact ⟨hVaultShapeCkpt, hVaultRentCkpt⟩
  -- 3. Concrete 7-round devnet-ordered history at `H0`:
  have hSevenRoundH0 : ∃ txInit txDep txCkpt txUpload txWdr txDbl txForged,
      fullTs H0 = [txInit, txDep, txCkpt, txUpload, txWdr, txDbl, txForged] ∧
      txInit.1.committed = true ∧
      (∃ logInit, processTraceAt7S solanaSpec (envOf H0 cInit.data) pool cInit.accounts cInit.data [] =
          .ok (.Ok (), logInit) ∧
        txInit.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
          (debitFee deployState ks.payer 5000) logInit) ∧
      txDep.1.committed = true ∧
      (∃ logDep, processTraceAt7S solanaSpec (envOf H0 cDep.data) pool cDep.accounts cDep.data [] =
          .ok (.Ok (), logDep) ∧
        2 ≤ logDep.length ∧ (∀ e, logDep ≠ [e]) ∧
        txDep.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
          (debitFee txInit.1.after ks.payer 5000) logDep) ∧
      txCkpt.1.committed = true ∧
      (∃ logCkpt, processTraceAt7S solanaSpec (envOf H0 cCkpt.data) pool cCkpt.accounts cCkpt.data [] =
          .ok (.Ok (), logCkpt) ∧
        txCkpt.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
          (debitFee txDep.1.after ks.payer 5000) logCkpt) ∧
      txUpload.1.committed = true ∧
      txUpload.1.after ks.vault = txCkpt.1.after ks.vault ∧
      (txUpload.1.after infra.proofKey).copied_data = infra.proofData ∧
      (txUpload.1.after infra.forgedProofKey).copied_data = infra.forgedProofData ∧
      txWdr.1.committed = true ∧
      (∃ (logWdr : _) (inputsWdr : _) (nWdr : _) (wplan : vault.NativeWithdrawalTransferPlanV1),
        processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] =
          .ok (.Ok (), logWdr) ∧
        4 ≤ logWdr.length ∧ (∀ e, logWdr ≠ [e]) ∧ verifierRecords logWdr ≠ [] ∧
        pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
        pair_forest.load_terminal_inputs_v1 pool cDbl.accounts cDbl.data = .ok (.Ok inputsWdr) ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputsWdr.request.public = .ok nWdr ∧
        txWdr.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
          (debitFee txUpload.1.after ks.payer 5000) logWdr ∧
        nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool ks.master (fullTs H0) ∧
        0 < wplan.amount.val ∧
        (txWdr.1.after ks.vault).copied_lamports.val + wplan.amount.val = (txUpload.1.after ks.vault).copied_lamports.val ∧
        (txWdr.1.after ks.vault).copied_lamports.val < (txUpload.1.after ks.vault).copied_lamports.val) ∧
      (∃ postMarkerAcc,
        postMarkerAcc.owner = pool ∧
        ((cellBytes1 ∘ dc) postMarkerAcc.data).val.length = 208 ∧
        history.page_bytes_are_zero ((cellBytes1 ∘ dc) postMarkerAcc.data) = .ok false ∧
        (∀ prep, nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc ≠ .ok (.Ok prep)) ∧
        (∀ ref rel s decoded,
          solana_account_info.AccountInfo.try_borrow_data postMarkerAcc = .ok (.Ok ref, rel) →
          core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s →
          aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker s = .ok (.Ok decoded) →
          nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc =
            (do
              let pe ← core.convert.IntoFrom.into
                solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                error.PoolV1ProgramError.NullifierAlreadyConsumed
              ok (core.result.Result.Err pe)))) ∧
      (∀ H, terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = false) ∧
      (∀ env log, processTraceAt7S solanaSpec env pool cDbl.accounts cDbl.data [] ≠ .ok (.Ok (), log)) ∧
      txDbl.1.committed = false ∧
      (txDbl.1.after ks.vault).copied_lamports = (txWdr.1.after ks.vault).copied_lamports ∧
      hasTerminalMagic cForged.data ∧
      (∃ (inputsF : pair_forest.TerminalInputsV1) (nWdr nF : NullifierWords)
         (layoutF : pair_forest.PairForestSpendLayoutV1)
         (maWdr freshMarkerAcc forgedProofAcc : solana_account_info.AccountInfo),
        pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsF) ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputsF.request.public = .ok nF ∧
        nF ≠ nWdr ∧
        Slice.index_usize cForged.accounts layoutF.marker_index = .ok freshMarkerAcc ∧
        freshMarkerAcc.key ≠ maWdr.key ∧
        (txWdr.1.after freshMarkerAcc.key).copied_owner = system ∧
        (txWdr.1.after freshMarkerAcc.key).copied_data.deref.val.length = 0 ∧
        (∃ prepF, nullifier.classify_nullifier_marker_account_v1 pool freshMarkerAcc = .ok (.Ok prepF)) ∧
        Slice.index_usize cForged.accounts layoutF.proof_index = .ok forgedProofAcc ∧
        forgedProofAcc.key = infra.forgedProofKey) ∧
      forgedProof55815.val.length = 55815 ∧
      forgedProof55815.val[8]? = some 2#u8 ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape forgedProof55815 = .ok (.Ok ()) ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan forgedProof55815 = .ok (.Ok ()) ∧
      (∀ (dDig : AspisX1.aspis_core.digest.Digest32 Unit) (pub : AspisRefine.Join.Public),
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
          dDig pub forgedProof55815 () ≠ .ok (.Ok ())) ∧
      (∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false) ∧
      (∀ env log,
        processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc) → False) ∧
      txForged.1.committed = false ∧
      (txForged.1.after ks.vault).copied_lamports = (txDbl.1.after ks.vault).copied_lamports := by
    let step5H0 := stepTx pool runner step4H0.2 ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H0, []⟩
    let step6H0 := stepTx pool runner step5H0.2 ⟨.terminal cForged, (ShaCall.terminal cForged).run dc lc H0, []⟩
    obtain ⟨hInitCom, logInit, _, hTrInit, _, _, _, _, hInitAfter⟩ :=
      devnetExecRunner_init_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf deployState cInit _ _
        hInitPool hInitMagic hInitExec
    obtain ⟨hDepCom, logDep, _, hTrDep, hDepGe2, hDepNeSing, _, _, _, _, hDepAfter⟩ :=
      devnetExecRunner_dep_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf step0H0.2 cDep _ _
        hDepPool hDepMagic hDepExec
    obtain ⟨hCkptCom, logCkpt, _, hTrCkpt, _, _, _, _, hCkptAfter⟩ :=
      devnetExecRunner_ckpt_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf step1H0.2 cCkpt _ _
        hCkptPool hCkptMagic hCkptExec
    obtain ⟨hWdrCom, logWdr, _, inputsWdr, nWdr, wplan, hTrWdr, hWdrGe4, hWdrNeSing, hVerNe,
      hLoadWdr, hNullWdr, _, _, _, _, hWdrAfter, hSingle, hWplanPos, hDebitEq, hDebitLt⟩ :=
      devnetExecRunner_wdr_commits_at_H0_and_debits_vault dc lc H0 cellBytes1 ks cellLamports rows infra
        (envOf H0) metasOf bodyOf step3H0.2 cWdr ownWdrH0 mWdrAcc hWdrPool hWdrMagic hWdrIdx0 hWdrMaster
        hWdrNative hWdrExec hWdrCommitH0 hRootsWdrH0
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
      dsimp only [step5H0, stepTx]
      rw [ite_eq_left ⟨hDblPool, hDblMagic⟩]
      exact hDblNeverH H0
    have hDblVaultEq : (step5H0.1.1.after ks.vault).copied_lamports = (step4H0.1.1.after ks.vault).copied_lamports := by
      change (step5H0.1.1.after ks.vault).copied_lamports = (step4H0.2 ks.vault).copied_lamports
      unfold Transaction21.after
      rw [hDblCom]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [step5H0, stepTx, runner, devnetExecRunner, debitFee, FeeRollback43]
      rw [ite_eq_right ks.hPV.symm]
    have hForgedCom : step6H0.1.1.committed = false := by
      dsimp only [step6H0, stepTx]
      rw [ite_eq_left ⟨hForgedPool, hForgedMagic⟩]
      exact hForgedNeverH H0
    have hForgedVaultEq : (step6H0.1.1.after ks.vault).copied_lamports = (step5H0.1.1.after ks.vault).copied_lamports := by
      change (step6H0.1.1.after ks.vault).copied_lamports = (step5H0.2 ks.vault).copied_lamports
      unfold Transaction21.after
      rw [hForgedCom]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [step6H0, stepTx, runner, devnetExecRunner, debitFee, FeeRollback43]
      rw [ite_eq_right ks.hPV.symm]
    have hStep3After : step3H0.1.1.after = step3H0.2 := by
      have hNePool : infra.proofOwner ≠ pool := infra.hProofOwnNePool
      dsimp only [step3H0, stepTx, uploadProofsCall, uploadProofsIx]
      rw [ite_eq_right hNePool]
    have hUpVaultEq : step3H0.1.1.after ks.vault = step2H0.1.1.after ks.vault := by
      rw [hStep3After]
      exact hUpVaultH0
    have hUpProofData : (step3H0.1.1.after infra.proofKey).copied_data = infra.proofData := by
      rw [hStep3After]
      change ((stepTx ks.pool runner step2H0.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩).2
        infra.proofKey).copied_data = infra.proofData
      rw [hUpProofH0]
    have hUpForgedData : (step3H0.1.1.after infra.forgedProofKey).copied_data = infra.forgedProofData := by
      rw [hStep3After]
      change ((stepTx ks.pool runner step2H0.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩).2
        infra.forgedProofKey).copied_data = infra.forgedProofData
      rw [hUpForgedH0]
    have hWdrAfter' : step4H0.1.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (debitFee step3H0.1.1.after ks.payer 5000) logWdr := by
      rw [hStep3After]; exact hWdrAfter
    have hDebitEq' : (step4H0.1.1.after ks.vault).copied_lamports.val + wplan.amount.val =
        (step3H0.1.1.after ks.vault).copied_lamports.val := by
      rw [hStep3After]; exact hDebitEq
    have hDebitLt' : (step4H0.1.1.after ks.vault).copied_lamports.val <
        (step3H0.1.1.after ks.vault).copied_lamports.val := by
      rw [hStep3After]; exact hDebitLt
    have hStep4AfterEq : step4H0.1.1.after = postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
        envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr := hPostStEq.symm
    have hFreshOwnAfter : (step4H0.1.1.after freshMarkerAcc0.key).copied_owner = system := by
      rw [hStep4AfterEq]; exact hFreshOwn0
    have hFreshLenAfter : (step4H0.1.1.after freshMarkerAcc0.key).copied_data.deref.val.length = 0 := by
      rw [hStep4AfterEq]; exact hFreshLen0
    exact ⟨step0H0.1, step1H0.1, step2H0.1, step3H0.1, step4H0.1, step5H0.1, step6H0.1,
      hFullTsShape H0,
      hInitCom, ⟨logInit, hTrInit, hInitAfter⟩,
      hDepCom, ⟨logDep, hTrDep, hDepGe2, hDepNeSing, hDepAfter⟩,
      hCkptCom, ⟨logCkpt, hTrCkpt, hCkptAfter⟩,
      hUpComH0, hUpVaultEq, hUpProofData, hUpForgedData,
      hWdrCom, ⟨logWdr, inputsWdr, nWdr, wplan, hTrWdr, hWdrGe4, hWdrNeSing, hVerNe,
        hLoadWdr, hLoadDbl0, hNullWdr, hWdrAfter', hNullMem, hWplanPos, hDebitEq', hDebitLt'⟩,
      ⟨_, hPMOwn, hPMLen208, hPMNz, hPMClsNever, hPMAlreadyConsumed⟩,
      hDblNeverH, hDblNeverSolana, hDblCom, hDblVaultEq,
      hForgedMagic,
      ⟨inputsF0, nWdr1, nF0, layoutF0, maWdr1, freshMarkerAcc0, forgedProofAcc0,
        hLoadF0, hNullF0, hNullFresh0, hMaF0, hFreshKeyNe0, hFreshOwnAfter, hFreshLenAfter,
        ⟨prepF0, hClsFreshF0⟩, hProofF0, hForgedAccKey0⟩,
      hFLen55815, hFTag2, hFParse, hFScan, hFVerNeverAny, hForgedNeverH, hForgedNeverSolana,
      hForgedCom, hForgedVaultEq⟩
  exact ⟨hPoolExec, hNatInit, hSevenRoundH0⟩

/-! ## 4. Conditional Non-Vacuity for Theorem A4 (STRICTLY Zero Non-Adopted Binders) -/

/-- **Conditional non-vacuity for `theoremA4` (`nonvacuity_theoremA4_conditional`)**:
Takes **ONLY** `ValidWithdrawalExecutes` and the owner-adopted runtime/crypto rows that `theoremA4`
already uses (**ZERO** extra binders — no `hInfraForgedTail`, no cell binders, no `BoxArrayFromVec8`,
no `hInitBody`, no completeness rows, and `hFeePayer` strictly on `campTxs` only). -/
theorem nonvacuity_theoremA4_conditional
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
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (cInit cDep cCkpt cWdr cForged : TerminalCall Unit)
    -- THE ONE NAMED CONDITIONAL HYPOTHESIS (Owner decision 18 Dec 2026; zero universal quantifiers):
    (hValid : ValidWithdrawalExecutes dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr cForged) :
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    let masterBytes := concreteMasterBytes
    let cDbl := derived208DblCallCond dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr cForged hValid
    let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
    let deployState := s0_devnetDeploy ks infra
    let natives := [trackedVault ks.vault]
    let driver := canonicalShaCampaign dc lc (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged) roundStep6 (4 + 3) 0 []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullTs := fun H => visibleTransactions (campaignTxLog pool runner deployState) (eval H driver).2
    let campTxs := fun H => visibleTransactions (fun str => (campaignTxLog pool runner deployState str).drop 4) (eval H driver).2
    let after := fun H => campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
    let rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7 := fun _ => rootEnvOf6 (envOf H0)
    -- Adopted headline runtime & crypto rows ALREADY used by `theoremA4` (ZERO extra binders!):
    (∀ H, ∀ t ∈ fullTs H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
    (∀ H, ∀ t ∈ campTxs H, t.1.committed = true → PreprocessFeePayerOwnerRow system t.1) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    Bounded.CollisionBound (campaignMassPair (domV D d0 adv 7) H0)
      NotePreimage.commit 3 realisticA5QPExtCond (f1CollisionAllowance 4 3)
      (f1CollisionStrategy D d0 ContractAny adv 7 dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs 4 3) →
    -- Conclusions:
    PreInitClean pool masterBytes deployState ∧
    (deployState ks.vault).copied_owner = ks.system ∧
    (deployState ks.vault).copied_lamports.val = 0 ∧
    (deployState infra.proofKey).copied_owner = ks.system ∧
    (deployState infra.forgedProofKey).copied_owner = ks.system ∧
    0 < campaignMass (domV D d0 adv 7) H0 (fun H _ => H = H0) ∧
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) ∧
    (∀ H, realisticOwnQ9 ≤ (eval H driver).1.length ∧ (eval H driver).1.length ≤ realisticA5QCond) ∧
    (∀ H m, (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass (domV D d0 adv 7) H0
      (TheoremA3Bad D d0 ContractAny adv 7 dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
      ((realisticA5QCond : ℚ) + 7) / (2 : ℚ) ^ 100 + epsP2Coll (realisticA5QPExtCond + f1CollisionAllowance 4 3) := by
  intro ks masterBytes cDbl runner deployState natives driver contexts adv fullTs campTxs after rootEnv
    hAdopted hFeePayerCamp hRetAttr hCopyVis hF1CR
  obtain ⟨hPoolExec, hNatInit, _⟩ :=
    sevenRound_core_cond dc lc H0 D d0 ContractAny ContractReserve cellBytes1 refBytes borrow deref
      padding pool token system cellLamports rows infra envOf metasOf bodyOf cInit cDep cCkpt cWdr cForged
      hValid hAdopted hCopyVis
  have hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin := by
    intro nv hnv; simp only [natives, List.mem_singleton] at hnv; subst hnv; change 0 < 890880; decide
  have hA4 := theoremA4 dc lc D d0 ContractAny cellBytes1 refBytes borrow deref
    (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged) roundStep6 4 3 0 padding realisticA5QCond 7
    pool token system cellLamports rows deployState runner rootEnv natives
    realisticA5QPExtCond H0
    ContractReserve (by decide) (by decide)
    (fun H => (sevenRoundSelectCond_budgets infra dc lc cInit cDep cCkpt cWdr cDbl cForged H).2.2.1)
    (fun H => (sevenRoundSelectCond_budgets infra dc lc cInit cDep cCkpt cWdr cDbl cForged H).2.2.2)
    hAdopted hFeePayerCamp hPoolExec hRetAttr hCopyVis hNatRent hNatInit hF1CR
  have hV0 := s0_devnetDeploy_at_vault ks infra
  have hP0 := s0_devnetDeploy_at_proof_empty ks infra
  have hF0 := s0_devnetDeploy_at_forgedProof_empty ks infra
  exact ⟨s0_devnetDeploy_preInitClean ks infra masterBytes,
    by dsimp only [deployState]; rw [hV0], by dsimp only [deployState]; rw [hV0]; rfl,
    by dsimp only [deployState]; rw [hP0], by dsimp only [deployState]; rw [hF0],
    (H0_in_campaignMass_support_cond (domV D d0 adv 7) H0).2,
    hPoolExec,
    fun H => ⟨(sevenRoundSelectCond_budgets infra dc lc cInit cDep cCkpt cWdr cDbl cForged H).2.1,
              (sevenRoundSelectCond_budgets infra dc lc cInit cDep cCkpt cWdr cDbl cForged H).2.2.1⟩,
    hA4.1, hA4.2.1, hA4.2.2.2.2⟩

/-! ## 5. Conditional Non-Vacuity for Theorem A5 (Zero Unadopted Premises — 19 Dec 2026) -/

/-- Pure deployment-history `SourceStartClean` on `txInit` from `s0_devnetDeploy ks infra`
(ZERO `boxFromVec`, ZERO `hInitBody`, ZERO completeness rows). -/
def devnetExecRunner_sourceStartClean_cond
    (dc : DataCells) (lc : LamportCells)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envH0 : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (cInit : TerminalCall Unit) (ans : (ShaCall.terminal cInit).Answer) (own : ShaHistory)
    (mInitAcc : solana_account_info.AccountInfo)
    (hInitPool : cInit.pool = pool)
    (hInitMagic : cInit.data.val.take 4 = magicAS8I_cond)
    (hInitIdx0 : Slice.index_usize cInit.accounts 0#usize = .ok mInitAcc)
    (hInitMaster : mInitAcc.key = (mkPreGenesisKeys7 pool token system rows.bytesRow).master)
    (hInitExec : ∃ logInit, processTraceAt7S solanaSpec (envH0 cInit.data) pool cInit.accounts cInit.data [] =
      .ok (.Ok (), logInit)) :
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    let deployState := s0_devnetDeploy ks infra
    let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envH0 metasOf bodyOf
    SourceStartClean pool ks.master concreteMasterBytes
      (stepTx pool runner deployState ⟨.terminal cInit, ans, own⟩).1 where
  hMasterBytes := (Classical.choose_spec (rows.bytesRow.2 concreteMasterBytes)).2
  hClean := s0_devnetDeploy_preInitClean (mkPreGenesisKeys7 pool token system rows.bytesRow)
    infra concreteMasterBytes
  initRoot :=
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    let deployState := s0_devnetDeploy ks infra
    let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envH0 metasOf bodyOf
    let txInit := (stepTx pool runner deployState ⟨.terminal cInit, ans, own⟩).1
    .call { program_id := cInit.pool
            accounts := metasOf deployState ⟨.terminal cInit, ans, own⟩
            data := vecOfSlice cInit.data }
      cInit.accounts [ks.payer] (debitFee deployState ks.payer 5000)
      (runner.postState deployState ⟨.terminal cInit, ans, own⟩)
      txInit.1.committed
      (bodyOf deployState ⟨.terminal cInit, ans, own⟩).toExec
  initTail := []
  hInitCommitted := by
    have hNotTerm : ¬ hasTerminalMagic cInit.data := by
      intro hT; unfold hasTerminalMagic at hT; rw [hInitMagic] at hT; exact absurd hT (by unfold magicAS8I_cond; decide)
    dsimp only [stepTx, devnetExecRunner, mkPreGenesisKeys7]
    rw [ite_eq_right (fun h => hNotTerm h.2), ite_eq_left hInitPool, decide_eq_true hInitExec]
  hInitInsts := rfl
  initIx := { program_id := cInit.pool
              accounts := metasOf (s0_devnetDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow) infra)
                ⟨.terminal cInit, ans, own⟩
              data := vecOfSlice cInit.data }
  initInfos := cInit.accounts
  initSg := [(mkPreGenesisKeys7 pool token system rows.bytesRow).payer]
  initB := debitFee (s0_devnetDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow) infra)
    (mkPreGenesisKeys7 pool token system rows.bytesRow).payer 5000
  initA :=
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    (devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envH0 metasOf bodyOf).postState
      (s0_devnetDeploy ks infra) ⟨.terminal cInit, ans, own⟩
  initOk :=
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    (stepTx pool
      (devnetExecRunner infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envH0 metasOf bodyOf)
      (s0_devnetDeploy ks infra) ⟨.terminal cInit, ans, own⟩).1.1.committed
  initBody :=
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    (bodyOf (s0_devnetDeploy ks infra) ⟨.terminal cInit, ans, own⟩).toExec
  hInitEq := rfl
  hInitProg := hInitPool
  hInitMagic := by rw [vecOfSlice_slice]; exact hInitMagic
  hInitMasterKey := ⟨mInitAcc, hInitIdx0, hInitMaster⟩

/-- **Conditional non-vacuity for `theoremA5` (`nonvacuity_theoremA5_conditional`, zero unadopted premises)**:
Takes `ValidWithdrawalExecutes` and ONLY owner-adopted runtime/std/crypto rows (including 19 Dec 2026
adopted V1 `StdBoxArrayFromVec8Preserve Lane12` and V2 `SignedCopyOwnerAndAccountReadbackRow32`).
Zero `BoxArrayFromVec8`, zero `hInitBody`, zero `ProgReadsBounded`. -/
theorem nonvacuity_theoremA5_conditional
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
    (cInit cDep cCkpt cWdr cForged : TerminalCall Unit)
    -- THE ONE NAMED CONDITIONAL HYPOTHESIS (Owner decision 18 Dec 2026; zero universal quantifiers):
    (hValid : ValidWithdrawalExecutes dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr cForged) :
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    let masterBytes := concreteMasterBytes
    let cDbl := derived208DblCallCond dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr cForged hValid
    let runner := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
    let deployState := s0_devnetDeploy ks infra
    let natives := [trackedVault ks.vault]
    let driver := canonicalShaCampaign dc lc (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged) roundStep6 (4 + 3) 0 []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullTs := fun H => visibleTransactions (campaignTxLog pool runner deployState) (eval H driver).2
    let campTxs := fun H => visibleTransactions (fun str => (campaignTxLog pool runner deployState str).drop 4) (eval H driver).2
    let after := fun H => campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
    let rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7 := fun _ => rootEnvOf6 (envOf H0)
    -- Adopted headline runtime & toolchain rows ALREADY used by `theoremA5`:
    (∀ H, ∀ t ∈ fullTs H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
    (∀ H, ∀ t ∈ campTxs H, t.1.committed = true → PreprocessFeePayerOwnerRow system t.1) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- Adopted 19 Dec 2026 (V2): post-CPI owner/lamports/data readback for committed Pool `AS8I` root calls:
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- Adopted Poseidon2 collision-resistance assumption of `theoremA5` at `g := H0`:
    Bounded.CollisionBound (campaignMassPair (domV D d0 adv 7) H0)
      NotePreimage.commit 3 realisticA5QPExtCond (f1CollisionAllowance 4 3)
      (f1CollisionStrategy D d0 ContractAny adv 7 dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs 4 3) →
    -- Conclusions:
    PreInitClean pool masterBytes deployState ∧
    (deployState ks.vault).copied_owner = ks.system ∧
    (deployState ks.vault).copied_lamports.val = 0 ∧
    (deployState infra.proofKey).copied_owner = ks.system ∧
    (deployState infra.forgedProofKey).copied_owner = ks.system ∧
    ((deployState infra.registryKey).copied_data.deref.val.length = 128 ∨
     (deployState infra.registryKey).copied_data.deref.val.length = 256) ∧
    0 < campaignMass (domV D d0 adv 7) H0 (fun H _ => H = H0) ∧
    -- `AgaveExecutesPoolEntrypointRow` PROVED across all 7 rounds and ALL oracles `H`:
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) ∧
    (∀ H, realisticOwnQ9 ≤ (eval H driver).1.length ∧ (eval H driver).1.length ≤ realisticA5QCond) ∧
    -- Concrete 7-round devnet-ordered history at `H0`:
    (∃ txInit txDep txCkpt txUpload txWdr txDbl txForged,
      fullTs H0 = [txInit, txDep, txCkpt, txUpload, txWdr, txDbl, txForged] ∧
      txInit.1.committed = true ∧
      (∃ logInit, processTraceAt7S solanaSpec (envOf H0 cInit.data) pool cInit.accounts cInit.data [] =
          .ok (.Ok (), logInit) ∧
        txInit.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
          (debitFee deployState ks.payer 5000) logInit) ∧
      txDep.1.committed = true ∧
      (∃ logDep, processTraceAt7S solanaSpec (envOf H0 cDep.data) pool cDep.accounts cDep.data [] =
          .ok (.Ok (), logDep) ∧
        2 ≤ logDep.length ∧ (∀ e, logDep ≠ [e]) ∧
        txDep.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
          (debitFee txInit.1.after ks.payer 5000) logDep) ∧
      txCkpt.1.committed = true ∧
      (∃ logCkpt, processTraceAt7S solanaSpec (envOf H0 cCkpt.data) pool cCkpt.accounts cCkpt.data [] =
          .ok (.Ok (), logCkpt) ∧
        txCkpt.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
          (debitFee txDep.1.after ks.payer 5000) logCkpt) ∧
      txUpload.1.committed = true ∧
      txUpload.1.after ks.vault = txCkpt.1.after ks.vault ∧
      (txUpload.1.after infra.proofKey).copied_data = infra.proofData ∧
      (txUpload.1.after infra.forgedProofKey).copied_data = infra.forgedProofData ∧
      txWdr.1.committed = true ∧
      (∃ (logWdr : _) (inputsWdr : _) (nWdr : _) (wplan : vault.NativeWithdrawalTransferPlanV1),
        processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] =
          .ok (.Ok (), logWdr) ∧
        4 ≤ logWdr.length ∧ (∀ e, logWdr ≠ [e]) ∧ verifierRecords logWdr ≠ [] ∧
        pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
        pair_forest.load_terminal_inputs_v1 pool cDbl.accounts cDbl.data = .ok (.Ok inputsWdr) ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputsWdr.request.public = .ok nWdr ∧
        txWdr.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
          (debitFee txUpload.1.after ks.payer 5000) logWdr ∧
        nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool ks.master (fullTs H0) ∧
        0 < wplan.amount.val ∧
        (txWdr.1.after ks.vault).copied_lamports.val + wplan.amount.val = (txUpload.1.after ks.vault).copied_lamports.val ∧
        (txWdr.1.after ks.vault).copied_lamports.val < (txUpload.1.after ks.vault).copied_lamports.val) ∧
      (∃ postMarkerAcc,
        postMarkerAcc.owner = pool ∧
        ((cellBytes1 ∘ dc) postMarkerAcc.data).val.length = 208 ∧
        history.page_bytes_are_zero ((cellBytes1 ∘ dc) postMarkerAcc.data) = .ok false ∧
        (∀ prep, nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc ≠ .ok (.Ok prep)) ∧
        (∀ ref rel s decoded,
          solana_account_info.AccountInfo.try_borrow_data postMarkerAcc = .ok (.Ok ref, rel) →
          core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s →
          aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker s = .ok (.Ok decoded) →
          nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc =
            (do
              let pe ← core.convert.IntoFrom.into
                solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                error.PoolV1ProgramError.NullifierAlreadyConsumed
              ok (core.result.Result.Err pe)))) ∧
      (∀ H, terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = false) ∧
      (∀ env log, processTraceAt7S solanaSpec env pool cDbl.accounts cDbl.data [] ≠ .ok (.Ok (), log)) ∧
      txDbl.1.committed = false ∧
      (txDbl.1.after ks.vault).copied_lamports = (txWdr.1.after ks.vault).copied_lamports ∧
      hasTerminalMagic cForged.data ∧
      (∃ (inputsF : pair_forest.TerminalInputsV1) (nWdr nF : NullifierWords)
         (layoutF : pair_forest.PairForestSpendLayoutV1)
         (maWdr freshMarkerAcc forgedProofAcc : solana_account_info.AccountInfo),
        pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsF) ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputsF.request.public = .ok nF ∧
        nF ≠ nWdr ∧
        Slice.index_usize cForged.accounts layoutF.marker_index = .ok freshMarkerAcc ∧
        freshMarkerAcc.key ≠ maWdr.key ∧
        (txWdr.1.after freshMarkerAcc.key).copied_owner = system ∧
        (txWdr.1.after freshMarkerAcc.key).copied_data.deref.val.length = 0 ∧
        (∃ prepF, nullifier.classify_nullifier_marker_account_v1 pool freshMarkerAcc = .ok (.Ok prepF)) ∧
        Slice.index_usize cForged.accounts layoutF.proof_index = .ok forgedProofAcc ∧
        forgedProofAcc.key = infra.forgedProofKey) ∧
      forgedProof55815.val.length = 55815 ∧
      forgedProof55815.val[8]? = some 2#u8 ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape forgedProof55815 = .ok (.Ok ()) ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan forgedProof55815 = .ok (.Ok ()) ∧
      (∀ (dDig : AspisX1.aspis_core.digest.Digest32 Unit) (pub : AspisRefine.Join.Public),
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
          dDig pub forgedProof55815 () ≠ .ok (.Ok ())) ∧
      (∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false) ∧
      (∀ env log,
        processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc) → False) ∧
      txForged.1.committed = false ∧
      (txForged.1.after ks.vault).copied_lamports = (txDbl.1.after ks.vault).copied_lamports) ∧
    -- Full `theoremA5` conclusions across ALL oracles `H`:
    (∀ H, ∃ initTx rest, fullTs H = initTx :: rest ∧
      Nonempty { L : Reached.PathLedger D d0 adv 7 dc lc cellBytes1 pool token system
          (cellBytes1 ∘ dc) cellLamports H //
        L.master = ks.master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
    (∀ H m, (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass (domV D d0 adv 7) H0
      (TheoremA3Bad D d0 ContractAny adv 7 dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
      ((realisticA5QCond : ℚ) + 7) / (2 : ℚ) ^ 100 + epsP2Coll (realisticA5QPExtCond + f1CollisionAllowance 4 3) := by
  intro ks masterBytes cDbl runner deployState natives driver contexts adv fullTs campTxs after rootEnv
    hAdopted hFeePayerCamp hRetAttr hCopyVis hInitCopyVis hF1CR
  have hInitPool := hValid.1
  have hInitMagic := hValid.2.1
  obtain ⟨mInitAcc, hInitIdx0, hInitMaster⟩ := hValid.2.2.1
  have hInitExec := hValid.2.2.2.1
  obtain ⟨hPoolExec, hNatInit, hSevenRoundH0⟩ :=
    sevenRound_core_cond dc lc H0 D d0 ContractAny ContractReserve cellBytes1 refBytes borrow deref
      padding pool token system cellLamports rows infra envOf metasOf bodyOf cInit cDep cCkpt cWdr cForged
      hValid hAdopted hCopyVis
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
    intro H
    dsimp only [fullTs, visibleTransactions]
    rw [sevenRoundSelectCond_frames]
    rfl
  have hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin := by
    intro nv hnv; simp only [natives, List.mem_singleton] at hnv; subst hnv; change 0 < 890880; decide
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
  have hA5 := theoremA5 dc lc D d0 ContractAny cellBytes1 refBytes borrow deref
    (sevenRoundSelectCond infra cInit cDep cCkpt cWdr cDbl cForged) roundStep6 4 3 0 padding realisticA5QCond 7
    pool token system ks.master masterBytes cellLamports rows deployState runner rootEnv natives
    realisticA5QPExtCond H0
    ContractReserve hBox8 (by decide) (by decide)
    (fun H => (sevenRoundSelectCond_budgets infra dc lc cInit cDep cCkpt cWdr cDbl cForged H).2.2.1)
    (fun H => (sevenRoundSelectCond_budgets infra dc lc cInit cDep cCkpt cWdr cDbl cForged H).2.2.2)
    hAdopted hFeePayerCamp hPoolExec hRetAttr hCopyVis hInitCopyVis hInitEx hNatRent hNatInit hF1CR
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
  have hP0 := s0_devnetDeploy_at_proof_empty ks infra
  have hF0 := s0_devnetDeploy_at_forgedProof_empty ks infra
  exact ⟨s0_devnetDeploy_preInitClean ks infra masterBytes,
    by dsimp only [deployState]; rw [hV0], by dsimp only [deployState]; rw [hV0]; rfl,
    by dsimp only [deployState]; rw [hP0], by dsimp only [deployState]; rw [hF0],
    (s0_devnetDeploy_has_registry_and_blocks_pool_only_sizes ks infra).1,
    (H0_in_campaignMass_support_cond (domV D d0 adv 7) H0).2,
    hPoolExec,
    fun H => ⟨(sevenRoundSelectCond_budgets infra dc lc cInit cDep cCkpt cWdr cDbl cForged H).2.1,
              (sevenRoundSelectCond_budgets infra dc lc cInit cDep cCkpt cWdr cDbl cForged H).2.2.1⟩,
    hSevenRoundH0, hTrackedHead, hA5.1, hA5.2.1, hA5.2.2.2.2.1⟩

#print axioms sevenRoundSelectCond_frames
#print axioms sevenRoundSelectCond_budgets
#print axioms nonvacuity_theoremA4_conditional
#print axioms nonvacuity_theoremA5_conditional
#print axioms AspisE2E.TheoremA.theoremA5

end AspisE2E.TheoremA5ConditionalNonVacuity
