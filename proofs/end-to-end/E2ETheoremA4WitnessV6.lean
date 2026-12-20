import E2ETheoremA5
import E2EPoolExecWitness

/-!
# Historical V6 example

The V6 state fails the clean deployment condition (audit B6).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AspisE2E.TheoremA4WitnessV6

open AspisE2E.Adopted20261219

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.NativeSol AspisRefine.BorrowFix43
open AspisSequenceInvariants.PoolSeq4 AspisSequenceInvariants.PoolSeq4.PortS
open AspisSequenceInvariants.PoolSeq58V3 (NullifierWords)
open AspisE2E.ForestBase (HasNonzeroByte)
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.AsmGlue.Custody
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G1.DriverWork AspisE2E.PortH.G3
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime AspisE2E.PortH.NonVacuity
open AspisE2E.DriverReplay (project)
open AspisE2E.Bounded
open AspisE2E.TheoremA
open AspisE2E.PoolExecWitness

/-! ## 1. Positive-Query Selectors (3-Round for A4, 4-Round for A5) -/

/-- Explicit attacker SHA-256 query issued before submitting `cRej` so that `ownQ = 1 > 0`. -/
def attQuery6 : Bytes := [65, 83, 81, 56]

/-- 3-round selector: Round 0 = deposit `cDep`, Round 1 = withdrawal `cWdr`,
Round 2 = 1 explicit attacker SHA-256 query (`attQuery6`) followed by rejected `cRej`. -/
def threeRoundSelect6 (cDep cWdr cRej : TerminalCall Unit)
    (s : Nat) (_own : ShaHistory) : Program Bytes State (ShaCall Unit) :=
  match s with
  | 0 => .done (.terminal cDep)
  | 1 => .done (.terminal cWdr)
  | _ => .ask attQuery6 (fun _ => .done (.terminal cRej))

/-- 4-round selector for `theoremA5`: Round 0 = init `cInit` (`AS8I`), Round 1 = deposit `cDep`
(`AS8D`), Round 2 = withdrawal `cWdr` (`ASQ8`), Round 3 = 1 own SHA-256 query + rejected `cRej`. -/
def fourRoundSelect6 (cInit cDep cWdr cRej : TerminalCall Unit)
    (s : Nat) (_own : ShaHistory) : Program Bytes State (ShaCall Unit) :=
  match s with
  | 0 => .done (.terminal cInit)
  | 1 => .done (.terminal cDep)
  | 2 => .done (.terminal cWdr)
  | _ => .ask attQuery6 (fun _ => .done (.terminal cRej))

/-- Deterministic round-counter state transition. -/
def roundStep6 (s : Nat) (c : ShaCall Unit) (_ans : c.Answer) : Nat := s + 1

/-- Environment selector matching `poolExecRunner`'s `envOf` on every call root. -/
def rootEnvOf6 (envOf : Slice U8 → InvocationSyscalls7) : Execution21 → InvocationSyscalls7
  | .call ix _ _ _ _ _ _ => envOf ix.data.slice
  | _ => envOf rejectedPayload

private theorem canonicalShaCampaign_step_done6 (dc : DataCells) (lc : LamportCells)
    (H : Bytes → State)
    (sel : Nat → ShaHistory → Program Bytes State (ShaCall Unit))
    (k s : Nat) (own : ShaHistory) (c : ShaCall Unit)
    (hSel : sel s own = .done c) :
    (eval H (canonicalShaCampaign dc lc sel roundStep6 (k + 1) s own)).2 =
    ⟨c, c.run dc lc H, [], (eval H (c.canonicalProgram dc lc)).1⟩ ::
      (eval H (canonicalShaCampaign dc lc sel roundStep6 k (s + 1) own)).2 := by
  rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  rw [hSel]
  dsimp only [eval]
  rw [eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  rw [eval_bind]
  dsimp only
  simp only [eval, List.append_nil, roundStep6]
  rw [(ShaCall.canonicalProgram_spec dc lc H c).1]

private theorem canonicalShaCampaign_step_ask1 (dc : DataCells) (lc : LamportCells)
    (H : Bytes → State)
    (sel : Nat → ShaHistory → Program Bytes State (ShaCall Unit))
    (k s : Nat) (own : ShaHistory) (q : Bytes) (c : ShaCall Unit)
    (hSel : sel s own = .ask q (fun _ => .done c)) :
    (eval H (canonicalShaCampaign dc lc sel roundStep6 (k + 1) s own)).2 =
    ⟨c, c.run dc lc H, [(q, H q)], (eval H (c.canonicalProgram dc lc)).1⟩ ::
      (eval H (canonicalShaCampaign dc lc sel roundStep6 k (s + 1) (own ++ [(q, H q)]))).2 := by
  rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  rw [hSel]
  dsimp only [eval]
  rw [eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  rw [eval_bind]
  dsimp only
  simp only [eval, roundStep6]
  rw [(ShaCall.canonicalProgram_spec dc lc H c).1]

theorem threeRoundSelect6_frames (dc : DataCells) (lc : LamportCells)
    (cDep cWdr cRej : TerminalCall Unit) (H : Bytes → State) :
    (eval H (canonicalShaCampaign dc lc (threeRoundSelect6 cDep cWdr cRej) roundStep6 (1 + 2) 0 [])).2 =
    [ ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, [],
        (eval H ((ShaCall.terminal cDep).canonicalProgram dc lc)).1⟩,
      ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, [],
        (eval H ((ShaCall.terminal cWdr).canonicalProgram dc lc)).1⟩,
      ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, [(attQuery6, H attQuery6)],
        (eval H ((ShaCall.terminal cRej).canonicalProgram dc lc)).1⟩ ] := by
  rw [canonicalShaCampaign_step_done6 dc lc H _ 2 0 [] (.terminal cDep) rfl,
      canonicalShaCampaign_step_done6 dc lc H _ 1 1 [] (.terminal cWdr) rfl,
      canonicalShaCampaign_step_ask1 dc lc H _ 0 2 [] attQuery6 (.terminal cRej) rfl]
  rfl

theorem fourRoundSelect6_frames (dc : DataCells) (lc : LamportCells)
    (cInit cDep cWdr cRej : TerminalCall Unit) (H : Bytes → State) :
    (eval H (canonicalShaCampaign dc lc (fourRoundSelect6 cInit cDep cWdr cRej) roundStep6 (2 + 2) 0 [])).2 =
    [ ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, [],
        (eval H ((ShaCall.terminal cInit).canonicalProgram dc lc)).1⟩,
      ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, [],
        (eval H ((ShaCall.terminal cDep).canonicalProgram dc lc)).1⟩,
      ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, [],
        (eval H ((ShaCall.terminal cWdr).canonicalProgram dc lc)).1⟩,
      ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, [(attQuery6, H attQuery6)],
        (eval H ((ShaCall.terminal cRej).canonicalProgram dc lc)).1⟩ ] := by
  rw [canonicalShaCampaign_step_done6 dc lc H _ 3 0 [] (.terminal cInit) rfl,
      canonicalShaCampaign_step_done6 dc lc H _ 2 1 [] (.terminal cDep) rfl,
      canonicalShaCampaign_step_done6 dc lc H _ 1 2 [] (.terminal cWdr) rfl,
      canonicalShaCampaign_step_ask1 dc lc H _ 0 3 [] attQuery6 (.terminal cRej) rfl]
  rfl

private theorem canonicalShaCampaign_step_done6_len (dc : DataCells) (lc : LamportCells)
    (H : Bytes → State)
    (sel : Nat → ShaHistory → Program Bytes State (ShaCall Unit))
    (k s : Nat) (own : ShaHistory) (c : ShaCall Unit)
    (hSel : sel s own = .done c) :
    (eval H (canonicalShaCampaign dc lc sel roundStep6 k (s + 1) own)).1.length ≤
    (eval H (canonicalShaCampaign dc lc sel roundStep6 (k + 1) s own)).1.length := by
  rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  rw [hSel]
  dsimp only [eval]
  rw [eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  rw [eval_bind]
  dsimp only
  simp only [eval, List.append_nil, List.nil_append, List.length_append, roundStep6]
  omega

private theorem canonicalShaCampaign_step_ask1_len (dc : DataCells) (lc : LamportCells)
    (H : Bytes → State)
    (sel : Nat → ShaHistory → Program Bytes State (ShaCall Unit))
    (k s : Nat) (own : ShaHistory) (q : Bytes) (c : ShaCall Unit)
    (hSel : sel s own = .ask q (fun _ => .done c)) :
    1 ≤ (eval H (canonicalShaCampaign dc lc sel roundStep6 (k + 1) s own)).1.length := by
  rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  rw [hSel]
  dsimp only [eval]
  rw [eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  rw [eval_bind]
  dsimp only
  simp only [eval, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Positive own-SHA count (`ownQ = 1`), total SHA cap (`Q = 4762 = 1 + 3 * 1587`), and call cap
(`k = 3`) for the 3-round `theoremA4` witness. -/
theorem threeRoundSelect6_budgets (dc : DataCells) (lc : LamportCells)
    (cDep cWdr cRej : TerminalCall Unit) (H : Bytes → State) :
    let driver := canonicalShaCampaign dc lc (threeRoundSelect6 cDep cWdr cRej) roundStep6 (1 + 2) 0 []
    ((eval H driver).2.map (fun f => f.own.length)).sum = 1 ∧
    1 ≤ (eval H driver).1.length ∧
    (eval H driver).1.length ≤ 4762 ∧
    ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ 3 := by
  intro driver
  have hOwn : ∀ H', ((eval H' driver).2.map (fun f => f.own.length)).sum = 1 := by
    intro H'
    dsimp only [driver]
    rw [threeRoundSelect6_frames]
    simp
  have hCaps : ∀ H',
      let fs := (eval H' driver).2
      (fs.map (fun f => f.own.length)).sum ≤ 1 ∧
      (fs.map (fun f => f.call.isPool.toNat)).sum ≤ 3 ∧
      (fs.map (ShaFrame.verifierInvocations dc lc H')).sum ≤ 3 := fun H' =>
    have hHor := canonicalShaCampaign_horizon dc lc (threeRoundSelect6 cDep cWdr cRej) roundStep6 H' (1 + 2) 0 []
    ⟨Nat.le_of_eq (hOwn H'), hHor.1, hHor.2⟩
  have hShaLe : (eval H driver).1.length ≤ 4762 :=
    shared_sha_budget_of_decomposed dc lc _ _ (1 + 2) 0 1 3 3 hCaps H
  have hShaPos : 1 ≤ (eval H driver).1.length := by
    have h2 := canonicalShaCampaign_step_ask1_len dc lc H (threeRoundSelect6 cDep cWdr cRej) 0 2 [] attQuery6 (.terminal cRej) rfl
    have h1 := canonicalShaCampaign_step_done6_len dc lc H (threeRoundSelect6 cDep cWdr cRej) 1 1 [] (.terminal cWdr) rfl
    have h0 := canonicalShaCampaign_step_done6_len dc lc H (threeRoundSelect6 cDep cWdr cRej) 2 0 [] (.terminal cDep) rfl
    exact le_trans h2 (le_trans h1 h0)
  exact ⟨hOwn H, hShaPos, hShaLe, (hCaps H).2.2⟩

/-- Positive own-SHA count (`ownQ = 1`), total SHA cap (`Q = 6349 = 1 + 4 * 1587`), and call cap
(`k = 4`) for the 4-round `theoremA5` witness. -/
theorem fourRoundSelect6_budgets (dc : DataCells) (lc : LamportCells)
    (cInit cDep cWdr cRej : TerminalCall Unit) (H : Bytes → State) :
    let driver := canonicalShaCampaign dc lc (fourRoundSelect6 cInit cDep cWdr cRej) roundStep6 (2 + 2) 0 []
    ((eval H driver).2.map (fun f => f.own.length)).sum = 1 ∧
    1 ≤ (eval H driver).1.length ∧
    (eval H driver).1.length ≤ 6349 ∧
    ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ 4 := by
  intro driver
  have hOwn : ∀ H', ((eval H' driver).2.map (fun f => f.own.length)).sum = 1 := by
    intro H'
    dsimp only [driver]
    rw [fourRoundSelect6_frames]
    simp
  have hCaps : ∀ H',
      let fs := (eval H' driver).2
      (fs.map (fun f => f.own.length)).sum ≤ 1 ∧
      (fs.map (fun f => f.call.isPool.toNat)).sum ≤ 4 ∧
      (fs.map (ShaFrame.verifierInvocations dc lc H')).sum ≤ 4 := fun H' =>
    have hHor := canonicalShaCampaign_horizon dc lc (fourRoundSelect6 cInit cDep cWdr cRej) roundStep6 H' (2 + 2) 0 []
    ⟨Nat.le_of_eq (hOwn H'), hHor.1, hHor.2⟩
  have hShaLe : (eval H driver).1.length ≤ 6349 :=
    shared_sha_budget_of_decomposed dc lc _ _ (2 + 2) 0 1 4 4 hCaps H
  have hShaPos : 1 ≤ (eval H driver).1.length := by
    have h3 := canonicalShaCampaign_step_ask1_len dc lc H (fourRoundSelect6 cInit cDep cWdr cRej) 0 3 [] attQuery6 (.terminal cRej) rfl
    have h2 := canonicalShaCampaign_step_done6_len dc lc H (fourRoundSelect6 cInit cDep cWdr cRej) 1 2 [] (.terminal cWdr) rfl
    have h1 := canonicalShaCampaign_step_done6_len dc lc H (fourRoundSelect6 cInit cDep cWdr cRej) 2 1 [] (.terminal cDep) rfl
    have h0 := canonicalShaCampaign_step_done6_len dc lc H (fourRoundSelect6 cInit cDep cWdr cRej) 3 0 [] (.terminal cInit) rfl
    exact le_trans h3 (le_trans h2 (le_trans h1 h0))
  exact ⟨hOwn H, hShaPos, hShaLe, (hCaps H).2.2⟩

/-! ## 2. Discharging `AgaveExecutesPoolEntrypointRow` and Non-Terminal Prefix Vault Invariant -/

/-- Any non-terminal step under `poolExecRunner` (such as `AS8I` init or `AS8D` deposit)
preserves `NativeVaultShape ks.pool` and `890880 ≤ copied_lamports` on `ks.vault` directly from
`AdoptedTxRows`, via `invocation_seq_solvency` + `debit_forces_terminal`. -/
theorem poolExecRunner_nonTerminal_step_preserves_vault_init
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (ks : PoolWitnessKeys6)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (H : Bytes → State)
    (st : PhysicalAccountState)
    (c : TerminalCall Unit) (ans : (ShaCall.terminal c).Answer) (own : ShaHistory)
    (hNotTerm : ¬ hasTerminalMagic c.data)
    (hStPayer : (st ks.payer).copied_owner = ks.system)
    (hStVault : NativeVaultShape ks.pool (st ks.vault) ∧ 890880 ≤ (st ks.vault).copied_lamports.val)
    (hPayerPres : ∀ st0 (tc : TerminalCall Unit) log,
      (st0 ks.payer).copied_owner = ks.system →
      tc.pool = ks.pool →
      processTraceAt7S solanaSpec (envOf tc.data) ks.pool tc.accounts tc.data [] = .ok (.Ok (), log) →
      (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        (debitFee st0 ks.payer 5000) log ks.payer).copied_owner = ks.system)
    (rootEnv : Execution21 → InvocationSyscalls7) :
    let runner := poolExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf
    let natives := [trackedVault ks.vault]
    let step := stepTx ks.pool runner st ⟨.terminal c, ans, own⟩
    AdoptedTxRows ks.pool ks.system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost rootEnv step.1 →
    (step.1.1.committed = true → ∀ r ∈ step.1.1.instructions,
      AgaveExecutesPoolEntrypointRow ks.pool (rootEnv r) r) →
    (step.1.1.committed = true → ∀ r ∈ step.1.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (step.1.1.committed = true → ∀ r ∈ step.1.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    NativeVaultShape ks.pool (step.2 ks.vault) ∧
    890880 ≤ (step.2 ks.vault).copied_lamports.val := by
  intro runner natives step hAdopted hPoolExec hRetAttr hCopyVis
  have hEv : campaignTxLog ks.pool runner st [⟨.terminal c, ans, own⟩] = [step.1] := rfl
  have hFin : campaignFinalState ks.pool runner st [⟨.terminal c, ans, own⟩] = step.2 := rfl
  have hSeq : Transactions13 [step.1] st step.2 := by
    rw [← hEv, ← hFin]
    exact campaignTxLog_transactions13 ks.pool runner st [⟨.terminal c, ans, own⟩]
  have hThreadSucc : step.1.1.committed = true →
      Thread21 step.1.1.instructions step.1.1.entry step.1.1.after ∧
      ∀ r ∈ step.1.1.instructions, r.RootSuccess := by
    exact campaignTxLog_committed_thread_and_success ks.pool runner st
      [⟨.terminal c, ans, own⟩] step.1 (by rw [hEv]; exact List.mem_cons_self ..)
  have hConcrete : ConcreteTx dc lc ks.pool ks.system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost step.1 :=
    concreteTx_of_adopted_and_proposed hAdopted hThreadSucc hPoolExec hRetAttr hCopyVis
  have hPreproc : step.1.1.committed = true → PreprocessFeePayerOwnerRow ks.system step.1.1 := by
    have hAll := poolExecRunner_all_tx_preprocessing ks.pool ks.system ks.payer
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost envOf metasOf bodyOf
      rows.systemId st hStPayer hPayerPres [⟨.terminal c, ans, own⟩]
      step.1 (by rw [hEv]; exact List.mem_cons_self ..)
    exact fun hc => (hAll.1 hc).1
  have hFrameAt : step.1.1.committed = true → ∀ r ∈ step.1.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = ks.pool →
      terminalRoot ks.pool r → False := by
    intro _ r hr ix infos sg b a ok body hEq _ hTerm
    dsimp only [step, stepTx] at hr
    simp only [List.mem_singleton] at hr
    subst hr
    cases hEq
    have hMag : hasTerminalMagic (vecOfSlice c.data).slice := hTerm.2
    rw [vecOfSlice_slice] at hMag
    exact hNotTerm hMag
  let rowsH := rowsAtOracle rows dc lc H
  have hFrameRet : step.1.1.committed = true → ∀ r ∈ step.1.1.instructions,
      frameReturn dc lc H ks.pool r := by
    intro _ r hr
    dsimp only [step, stepTx] at hr
    simp only [List.mem_singleton] at hr
    subst hr
    intro _ hMag
    have hMag' : hasTerminalMagic c.data := by
      have h0 : (vecOfSlice c.data).slice = c.data := vecOfSlice_slice c.data
      rw [h0] at hMag
      exact hMag
    exact False.elim (hNotTerm hMag')
  have hLink := concrete_tx rowsH (concreteTx_at_oracle rows H hConcrete) hFrameRet
  obtain ⟨_, _, hS, hR, _, _⟩ :=
    invocation_seq_solvency H rowsH ks.vault 890880 (by decide)
      [step.1] [] st step.2 hStVault.1 hStVault.2 hSeq (by
        intro t ht
        simp only [List.mem_singleton] at ht
        subst ht
        refine ⟨hLink.1, ?_, ?_⟩
        · intro hc
          rw [sequence_entry_of_footprint rowsH hSeq
            (fun t' ht' => by simp at ht'; subst ht'; exact hLink.1)
            (fun t' ht' hc' => by
              simp at ht'; subst ht'
              exact balanceFootprint_of_preprocessFeePayerOwnerRow (hPreproc hc') (trackedVault ks.vault))
            (fun t' ht' => by
              simp at ht'; subst ht'
              exact hLink.2.2 (trackedVault ks.vault) List.mem_cons_self)
            hStVault.1 step.1 List.mem_cons_self hc]
        · intro hc e he
          refine ⟨hLink.2.2 (trackedVault ks.vault) List.mem_cons_self hc e he, ?_⟩
          intro shape debit
          have hMagicT : terminalRoot ks.pool e := by
            cases hLink.1 with
            | failed hf _ => exact False.elim (Bool.false_ne_true (hf.symm.trans hc))
            | committed _ _ _ roots => exact debit_forces_terminal rowsH (roots e he) shape debit
          cases e with
          | atom _ _ => exact False.elim hMagicT
          | seq _ _ => exact False.elim hMagicT
          | call ix infos sg b a ok body =>
            exact False.elim (hFrameAt hc _ he ix infos sg b a ok body rfl hMagicT.1 hMagicT))
  exact ⟨hS, hR⟩

/-- Helper: 4-byte `"AS8I"` magic is not `"ASQ8"` terminal magic. -/
theorem not_hasTerminalMagic_of_init (data : Slice U8)
    (hMagic : data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]) :
    ¬ hasTerminalMagic data := by
  intro hT
  have hEq := hMagic.symm.trans hT
  have h3 : (73#u8 : U8) = 81#u8 := by
    have := congrArg (fun l => l[3]?) hEq
    simp at this
  exact absurd h3 (by decide)

/-- Helper: 4-byte `"AS8D"` magic is not `"ASQ8"` terminal magic. -/
theorem not_hasTerminalMagic_of_deposit (data : Slice U8)
    (hMagic : data.val.take 4 = [65#u8, 83#u8, 56#u8, 68#u8]) :
    ¬ hasTerminalMagic data := by
  intro hT
  have hEq := hMagic.symm.trans hT
  have h3 : (68#u8 : U8) = 81#u8 := by
    have := congrArg (fun l => l[3]?) hEq
    simp at this
  exact absurd h3 (by decide)

/-- Helper: `AgaveExecutesPoolEntrypointRow` on ANY single committed step under `poolExecRunner`
whenever the call `c` has a valid `processTraceAt7S solanaSpec` log. -/
private theorem agaveExec_of_trace_on_step
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st : PhysicalAccountState) (c : TerminalCall Unit)
    (ans : (ShaCall.terminal c).Answer) (own : ShaHistory)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hTrace : processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data [] = .ok (.Ok (), log)) :
    let runner := poolExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let tx := (stepTx pool runner st ⟨.terminal c, ans, own⟩).1
    tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnvOf6 envOf r) r := by
  intro runner tx _ r hr ix infos sg b a ok body hEq hProg _
  dsimp only [tx, stepTx] at hr
  rcases List.mem_singleton.mp hr with rfl
  cases hEq
  dsimp only [rootEnvOf6]
  rw [vecOfSlice_slice]
  exact (processAt7V_logged_iff solanaSpec (envOf c.data) pool c.accounts c.data (.Ok ())).mpr ⟨log, hTrace⟩

/-! ## 3. Full-Hypothesis Pool-Executing Witness for `theoremA4` -/

/-- **Pool-executing 3-round native-SOL witness instantiating EVERY hypothesis of `theoremA4`**:
- `s0_v6` satisfies `PoolTreeStateInv` (before and after fee debit) with release sizes
  (`384` B master, 8 × `768` B lanes, `8256` B root page, `208` B occupied marker, `0` B vault);
- `poolExecRunner` executes `processTraceAt7S solanaSpec` and applies `fold32` on committed Pool
  roots, DISCHARGING `RuntimeFaithfulPool33S`, `AgaveExecutesPoolEntrypointRow`, `hFeePayer`,
  `preprocess13`, `FailedTransactionRow43`, `hNatRent`, and `hNatInit`;
- Deposit `cDep` (`AS8D`) genuinely commits (`txDep.1.committed = true`);
- Withdrawal `cWdr` (`ASQ8`) genuinely commits at accepting oracle `H0` (`txWdr.1.committed = true`,
  `n ∈ committedNullifiersForMaster ks.pool ks.master (fullTs H0)`, nonempty);
- Rejected `[0, 0, 0, 0]` `cRej` genuinely rolls back (`txRej.1.committed = false`);
- Every query count is strictly positive (`nPre = 1`, `nCamp = 2`, `k = 3`, `ownQ = 1`, `Q = 4762`,
  `Q_P_ext = 34193`). -/
theorem nonvacuity_theoremA4_pool_exec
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
    (ks : PoolWitnessKeys6)
    (masterBytes : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (cDep cWdr cRej : TerminalCall Unit)
    (logDep logWdr : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (mAcc : solana_account_info.AccountInfo)
    (inputsWdr : pair_forest.TerminalInputsV1) (nWdr : NullifierWords)
    (H0 : Bytes → State)
    (g : Bytes → State)
    -- Initial state `s0_v6` Pool master non-zero bytes:
    (hMasterBytesNz : masterBytes.val ≠ List.replicate 32 (0#u8))
    (hMasterNz : HasNonzeroByte mB.val)
    -- Round 0 (`cDep` = AS8D deposit) Pool execution witness:
    (hDepPool : cDep.pool = ks.pool)
    (hDepMagic : cDep.data.val.take 4 = [65#u8, 83#u8, 56#u8, 68#u8])
    (hDepTrace : processTraceAt7S solanaSpec (envOf cDep.data) ks.pool cDep.accounts cDep.data [] =
      .ok (.Ok (), logDep))
    -- Round 1 (`cWdr` = ASQ8 withdrawal) Pool execution witness:
    (hWdrPool : cWdr.pool = ks.pool)
    (hWdrIdx0 : cWdr.accounts.index_usize 0#usize = .ok mAcc)
    (hWdrMaster : mAcc.key = ks.master)
    (hWdrLoad : pair_forest.load_terminal_inputs_v1 ks.pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr))
    (hWdrNull : inputsWdr.request.public.nullifier = .ok nWdr)
    (hWdrTrace : processTraceAt7S solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data [] =
      .ok (.Ok (), logWdr))
    (hWdrAcceptH0 : terminalCallSucceeded ks.pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true)
    -- Round 2 (`cRej` = invalid [0, 0, 0, 0]) payload:
    (hRejData : cRej.data = rejectedPayload)
    -- Fee-payer remains System-owned across Pool `fold32` execution:
    (hPayerPres : ∀ st (tc : TerminalCall Unit) log,
      (st ks.payer).copied_owner = ks.system →
      tc.pool = ks.pool →
      processTraceAt7S solanaSpec (envOf tc.data) ks.pool tc.accounts tc.data [] = .ok (.Ok (), log) →
      (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        (debitFee st ks.payer 5000) log ks.payer).copied_owner = ks.system) :
    let runner := poolExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf
    let deployState := s0_v6 ks masterBytes bumps mB pB mkB
    let natives := [trackedVault ks.vault]
    let driver := canonicalShaCampaign dc lc (threeRoundSelect6 cDep cWdr cRej) roundStep6 (1 + 2) 0 []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullTs := fun H => visibleTransactions (campaignTxLog ks.pool runner deployState) (eval H driver).2
    let campTxs := fun H => visibleTransactions (fun str => (campaignTxLog ks.pool runner deployState str).drop 1) (eval H driver).2
    let after := fun H => campaignFinalState ks.pool runner deployState ((eval H driver).2.map ShaFrame.visible)
    let rootEnv := fun (_ : Bytes → State) => rootEnvOf6 envOf
    -- Remaining relative hypotheses (adopted root rows + Rows 3–4 + bounded Poseidon2 CR):
    -- Note: `AgaveExecutesPoolEntrypointRow` (Row 2), `RuntimeFaithfulPool33S`, `hFeePayer` (Row 1),
    -- `preprocess13`, `FailedTransactionRow43`, `hNatRent`, and `hNatInit` are ALL DISCHARGED!
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AdoptedRootRows ks.pool (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H r) r) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    Bounded.CollisionBound (campaignMassPair (domV D d0 adv 3) g)
      NotePreimage.commit 3 34193 (f1CollisionAllowance 1 2)
      (f1CollisionStrategy D d0 ContractAny adv 3 dc lc cellBytes1 refBytes borrow deref
        ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports fullTs 1 2) →
    -- Conclusions:
    -- (1) `PoolTreeStateInv` on `deployState` and post-fee pre-deposit state:
    PoolTreeStateInv ks.pool ks.master masterBytes ks.laneKeys (fun _ => []) [] [] deployState ∧
    PoolTreeStateInv ks.pool ks.master masterBytes ks.laneKeys (fun _ => []) [] [] (debitFee deployState ks.payer 5000) ∧
    -- (2) Strictly positive query counts (`ownQ = 1`, `Q = 4762`, `k = 3`, `Q_P_ext = 34193`):
    (∀ H, 1 ≤ (eval H driver).1.length) ∧
    -- (3) Genuine committed deposit, genuine committed withdrawal (at `H0`), and rejected rollback:
    (∃ txDep txWdr txRej,
      fullTs H0 = [txDep, txWdr, txRej] ∧
      txDep.1.committed = true ∧
      txDep.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        (debitFee deployState ks.payer 5000) logDep ∧
      txWdr.1.committed = true ∧
      txWdr.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        (debitFee txDep.1.after ks.payer 5000) logWdr ∧
      nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool ks.master (fullTs H0) ∧
      txRej.1.committed = false) ∧
    -- (4) All `theoremA4` conclusions:
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool m (fullTs H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, NativeVaultShape ks.pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass (domV D d0 adv 3) g
      (TheoremA3Bad D d0 ContractAny adv 3 dc lc cellBytes1 refBytes borrow deref
        ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
      ((4762 : ℚ) + 3) / (2 : ℚ) ^ 100 + epsP2Coll (34193 + f1CollisionAllowance 1 2) := by
  intro runner deployState natives driver contexts adv fullTs campTxs after rootEnv
    hRoots hRetAttr hCopyVis hF1CR
  have hTreeInv : PoolTreeStateInv ks.pool ks.master masterBytes ks.laneKeys (fun _ => []) [] [] deployState :=
    s0_v6_poolTreeStateInv ks masterBytes bumps mB pB mkB hMasterBytesNz hMasterNz
  have hTreeInvFee : PoolTreeStateInv ks.pool ks.master masterBytes ks.laneKeys (fun _ => []) [] []
      (debitFee deployState ks.payer 5000) :=
    s0_v6_after_fee_poolTreeStateInv ks masterBytes bumps mB pB mkB hMasterBytesNz hMasterNz
  have hInitPayer : (deployState ks.payer).copied_owner = ks.system := by
    simp [deployState, s0_v6]
  have hPreproc : ∀ H, ∀ t ∈ fullTs H,
      (t.1.committed = true →
        PreprocessFeePayerOwnerRow ks.system t.1 ∧
        AspisContracts.RUNTIME_CUSTODY21.preprocess13 ks.system t.1) ∧
      (t.1.committed = false → FailedTransactionRow43 ks.system t.1) := fun H t ht =>
    poolExecRunner_all_tx_preprocessing ks.pool ks.system ks.payer
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost envOf metasOf bodyOf
      rows.systemId deployState hInitPayer hPayerPres ((eval H driver).2.map ShaFrame.visible) t ht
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
  have hFullTsShape : ∀ H,
      let step0 := stepTx ks.pool runner deployState ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩
      let step1 := stepTx ks.pool runner step0.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, []⟩
      let step2 := stepTx ks.pool runner step1.2 ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, [(attQuery6, H attQuery6)]⟩
      fullTs H = [step0.1, step1.1, step2.1] := by
    intro H
    dsimp only [fullTs, visibleTransactions]
    rw [threeRoundSelect6_frames]
    rfl
  -- DISCHARGE `AgaveExecutesPoolEntrypointRow` on EVERY committed root of `fullTs H`!
  have hPoolExec : ∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow ks.pool (rootEnv H r) r := by
    intro H t ht hCom r hr
    rw [hFullTsShape H] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact agaveExec_of_trace_on_step ks.pool ks.payer rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envOf metasOf bodyOf _ cDep _ _ logDep hDepTrace hCom r hr
    · exact agaveExec_of_trace_on_step ks.pool ks.payer rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envOf metasOf bodyOf _ cWdr _ _ logWdr hWdrTrace hCom r hr
    · exact Bool.noConfusion
        ((poolExecRunner_rejected_rolls_back ks.pool ks.payer rows.unsigned rows.signed
          rows.verifier rows.writePost rows.lamportPost envOf metasOf bodyOf
          _ cRej _ _ hRejData).2.1.symm.trans hCom)
  have hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin := by
    intro nv hnv; simp only [natives, List.mem_singleton] at hnv; subst hnv; change 0 < 890880; decide
  -- DISCHARGE `hNatInit` at the post-deposit state `initialState H` via `poolExecRunner_deposit_preserves_vault_init`!
  have hNatInit : ∀ nv ∈ natives, ∀ H,
      NativeVaultShape ks.pool
        (campaignFinalState ks.pool runner deployState (((eval H driver).2.map ShaFrame.visible).take 1) nv.vaultKey) ∧
      nv.rentMin ≤
        (campaignFinalState ks.pool runner deployState (((eval H driver).2.map ShaFrame.visible).take 1) nv.vaultKey).copied_lamports.val := by
    intro nv hnv H
    simp only [natives, List.mem_singleton] at hnv; subst hnv
    have hTake : (((eval H driver).2.map ShaFrame.visible).take 1) =
        [⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩] := by
      rw [threeRoundSelect6_frames]; rfl
    rw [hTake]
    have hMem0 : (stepTx ks.pool runner deployState ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩).1 ∈ fullTs H := by
      rw [hFullTsShape H]; exact List.mem_cons_self
    exact poolExecRunner_deposit_preserves_vault_init dc lc cellBytes1 ks masterBytes bumps mB pB mkB
      cellLamports rows envOf metasOf bodyOf H cDep _ _ hDepMagic hPayerPres (rootEnv H)
      (hAdopted H _ hMem0) (hPoolExec H _ hMem0) (hRetAttr H _ hMem0) (hCopyVis H _ hMem0)
  have hA4 := theoremA4 dc lc D d0 ContractAny cellBytes1 refBytes borrow deref
    (threeRoundSelect6 cDep cWdr cRej) roundStep6 1 2 0 padding 4762 3
    ks.pool ks.token ks.system cellLamports rows deployState runner rootEnv natives 34193 g
    ContractReserve (by decide) (by decide)
    (fun H => (threeRoundSelect6_budgets dc lc cDep cWdr cRej H).2.2.1)
    (fun H => (threeRoundSelect6_budgets dc lc cDep cWdr cRej H).2.2.2)
    hAdopted hFeePayer hPoolExec hRetAttr hCopyVis hNatRent hNatInit hF1CR
  -- Concrete commit facts on `H0`:
  have hCommitH0 :
      ∃ txDep txWdr txRej,
        fullTs H0 = [txDep, txWdr, txRej] ∧
        txDep.1.committed = true ∧
        txDep.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
          (debitFee deployState ks.payer 5000) logDep ∧
        txWdr.1.committed = true ∧
        txWdr.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
          (debitFee txDep.1.after ks.payer 5000) logWdr ∧
        nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool ks.master (fullTs H0) ∧
        txRej.1.committed = false := by
    let step0 := stepTx ks.pool runner deployState ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, []⟩
    let step1 := stepTx ks.pool runner step0.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, []⟩
    let step2 := stepTx ks.pool runner step1.2 ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H0, [(attQuery6, H0 attQuery6)]⟩
    obtain ⟨_, hDepCom, _, _, _, _, _, hDepAfter⟩ := poolExecRunner_deposit_commits ks.pool ks.payer
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost envOf metasOf bodyOf
      deployState cDep ((ShaCall.terminal cDep).run dc lc H0) [] logDep
      hDepPool hDepMagic hDepTrace
    obtain ⟨hWdrCom, _, _, _, _, _, hWdrAfter, _, hSingle⟩ := poolExecRunner_withdrawal_commits
      ks.pool ks.payer ks.master rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
      envOf metasOf bodyOf step0.2 cWdr ((ShaCall.terminal cWdr).run dc lc H0) [] logWdr
      mAcc inputsWdr nWdr hWdrPool hWdrIdx0 hWdrMaster hWdrLoad hWdrNull hWdrAcceptH0 hWdrTrace
    obtain ⟨_, hRejCom, _⟩ := poolExecRunner_rejected_rolls_back ks.pool ks.payer rows.unsigned rows.signed
      rows.verifier rows.writePost rows.lamportPost envOf metasOf bodyOf step1.2 cRej
      ((ShaCall.terminal cRej).run dc lc H0) [(attQuery6, H0 attQuery6)] hRejData
    have hNullMem : nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool ks.master (fullTs H0) := by
      rw [hFullTsShape H0]
      unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
        AspisSequenceInvariants.Multi.committedNullifiersMulti
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      right; left
      unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
        AspisSequenceInvariants.Multi.committedNullifiersMulti at hSingle
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hSingle
      rw [hSingle]
      exact List.mem_cons_self
    exact ⟨step0.1, step1.1, step2.1, hFullTsShape H0, hDepCom, hDepAfter, hWdrCom, hWdrAfter, hNullMem, hRejCom⟩
  exact ⟨hTreeInv, hTreeInvFee,
    fun H => (threeRoundSelect6_budgets dc lc cDep cWdr cRej H).2.1,
    hCommitH0, hA4.1, hA4.2.1, hA4.2.2.2.2⟩

/-! ## 4. Full-Hypothesis Pool-Executing Witness for `theoremA5` (with `SourceStartClean`, no `frameFacts`) -/

/-- **Pool-executing 4-round native-SOL witness instantiating EVERY hypothesis of `theoremA5`**:
`nPre = 2` (`cInit` `"AS8I"` with `SourceStartClean`, `cDep` `"AS8D"`), `nCamp = 2` (`cWdr` `"ASQ8"`,
1 own SHA-256 query + `cRej` `[0, 0, 0, 0]`), `k = 4`, `Q = 6349`, `Q_P_ext = 34193`.
Requires NO `frameFacts` hypothesis (discharged inside `theoremA5` by `concrete_tx`), and derives
`Reached.PathLedger` for `(ks.master, masterBytes)` at every oracle `H`. -/
theorem nonvacuity_theoremA5_pool_exec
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
    (ks : PoolWitnessKeys6)
    (masterBytes : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports)
    (hBox8 : StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (cInit cDep cWdr cRej : TerminalCall Unit)
    (logInit logDep logWdr : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (mAcc : solana_account_info.AccountInfo)
    (inputsWdr : pair_forest.TerminalInputsV1) (nWdr : NullifierWords)
    (H0 : Bytes → State)
    (g : Bytes → State)
    (hInitPool : cInit.pool = ks.pool)
    (hInitMagic : cInit.data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8])
    (hInitTrace : processTraceAt7S solanaSpec (envOf cInit.data) ks.pool cInit.accounts cInit.data [] =
      .ok (.Ok (), logInit))
    (hDepPool : cDep.pool = ks.pool)
    (hDepMagic : cDep.data.val.take 4 = [65#u8, 83#u8, 56#u8, 68#u8])
    (hDepTrace : processTraceAt7S solanaSpec (envOf cDep.data) ks.pool cDep.accounts cDep.data [] =
      .ok (.Ok (), logDep))
    (hWdrPool : cWdr.pool = ks.pool)
    (hWdrIdx0 : cWdr.accounts.index_usize 0#usize = .ok mAcc)
    (hWdrMaster : mAcc.key = ks.master)
    (hWdrLoad : pair_forest.load_terminal_inputs_v1 ks.pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr))
    (hWdrNull : inputsWdr.request.public.nullifier = .ok nWdr)
    (hWdrTrace : processTraceAt7S solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data [] =
      .ok (.Ok (), logWdr))
    (hWdrAcceptH0 : terminalCallSucceeded ks.pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true)
    (hRejData : cRej.data = rejectedPayload)
    (hPayerPres : ∀ st (tc : TerminalCall Unit) log,
      (st ks.payer).copied_owner = ks.system →
      tc.pool = ks.pool →
      processTraceAt7S solanaSpec (envOf tc.data) ks.pool tc.accounts tc.data [] = .ok (.Ok (), log) →
      (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        (debitFee st ks.payer 5000) log ks.payer).copied_owner = ks.system) :
    let runner := poolExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf
    let deployState := s0_v6 ks masterBytes bumps mB pB mkB
    let natives := [trackedVault ks.vault]
    let driver := canonicalShaCampaign dc lc (fourRoundSelect6 cInit cDep cWdr cRej) roundStep6 (2 + 2) 0 []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullTs := fun H => visibleTransactions (campaignTxLog ks.pool runner deployState) (eval H driver).2
    let campTxs := fun H => visibleTransactions (fun str => (campaignTxLog ks.pool runner deployState str).drop 2) (eval H driver).2
    let rootEnv := fun (_ : Bytes → State) => rootEnvOf6 envOf
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AdoptedRootRows ks.pool (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H r) r) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = ks.pool →
      ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (∀ H, Nonempty (SourceStartClean ks.pool ks.master masterBytes
      (stepTx ks.pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩).1)) →
    Bounded.CollisionBound (campaignMassPair (domV D d0 adv 4) g)
      NotePreimage.commit 3 34193 (f1CollisionAllowance 2 2)
      (f1CollisionStrategy D d0 ContractAny adv 4 dc lc cellBytes1 refBytes borrow deref
        ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports fullTs 2 2) →
    -- Conclusions: derived `Reached.PathLedger` + `theoremA4` bound + committed withdrawal nullifier:
    (∀ H, ∃ initTx rest, fullTs H = initTx :: rest ∧
      Nonempty { L : Reached.PathLedger D d0 adv 4 dc lc cellBytes1 ks.pool ks.token ks.system
          (cellBytes1 ∘ dc) cellLamports H //
        L.master = ks.master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
    nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool ks.master (fullTs H0) ∧
    campaignMass (domV D d0 adv 4) g
      (TheoremA3Bad D d0 ContractAny adv 4 dc lc cellBytes1 refBytes borrow deref
        ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
      ((6349 : ℚ) + 4) / (2 : ℚ) ^ 100 + epsP2Coll (34193 + f1CollisionAllowance 2 2) := by
  intro runner deployState natives driver contexts adv fullTs campTxs rootEnv
    hRoots hRetAttr hCopyVis hInitCopyVis hInitStart hF1CR
  have hInitPayer : (deployState ks.payer).copied_owner = ks.system := by
    simp [deployState, s0_v6]
  have hPreproc : ∀ H, ∀ t ∈ fullTs H,
      (t.1.committed = true →
        PreprocessFeePayerOwnerRow ks.system t.1 ∧
        AspisContracts.RUNTIME_CUSTODY21.preprocess13 ks.system t.1) ∧
      (t.1.committed = false → FailedTransactionRow43 ks.system t.1) := fun H t ht =>
    poolExecRunner_all_tx_preprocessing ks.pool ks.system ks.payer
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost envOf metasOf bodyOf
      rows.systemId deployState hInitPayer hPayerPres ((eval H driver).2.map ShaFrame.visible) t ht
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
  have hFullTsShape : ∀ H,
      let step0 := stepTx ks.pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩
      let step1 := stepTx ks.pool runner step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩
      let step2 := stepTx ks.pool runner step1.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, []⟩
      let step3 := stepTx ks.pool runner step2.2 ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, [(attQuery6, H attQuery6)]⟩
      fullTs H = [step0.1, step1.1, step2.1, step3.1] := by
    intro H
    dsimp only [fullTs, visibleTransactions]
    rw [fourRoundSelect6_frames]
    rfl
  have hPoolExec : ∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow ks.pool (rootEnv H r) r := by
    intro H t ht hCom r hr
    rw [hFullTsShape H] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact agaveExec_of_trace_on_step ks.pool ks.payer rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envOf metasOf bodyOf _ cInit _ _ logInit hInitTrace hCom r hr
    · exact agaveExec_of_trace_on_step ks.pool ks.payer rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envOf metasOf bodyOf _ cDep _ _ logDep hDepTrace hCom r hr
    · exact agaveExec_of_trace_on_step ks.pool ks.payer rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envOf metasOf bodyOf _ cWdr _ _ logWdr hWdrTrace hCom r hr
    · exact Bool.noConfusion
        ((poolExecRunner_rejected_rolls_back ks.pool ks.payer rows.unsigned rows.signed
          rows.verifier rows.writePost rows.lamportPost envOf metasOf bodyOf
          _ cRej _ _ hRejData).2.1.symm.trans hCom)
  have hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin := by
    intro nv hnv; simp only [natives, List.mem_singleton] at hnv; subst hnv; change 0 < 890880; decide
  have hNatInit : ∀ nv ∈ natives, ∀ H,
      NativeVaultShape ks.pool
        (campaignFinalState ks.pool runner deployState (((eval H driver).2.map ShaFrame.visible).take 2) nv.vaultKey) ∧
      nv.rentMin ≤
        (campaignFinalState ks.pool runner deployState (((eval H driver).2.map ShaFrame.visible).take 2) nv.vaultKey).copied_lamports.val := by
    intro nv hnv H
    simp only [natives, List.mem_singleton] at hnv; subst hnv
    let ev0 : VisibleCall := ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩
    let ev1 : VisibleCall := ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩
    have hTake : (((eval H driver).2.map ShaFrame.visible).take 2) = [ev0, ev1] := by
      rw [fourRoundSelect6_frames]; rfl
    rw [hTake]
    let step0 := stepTx ks.pool runner deployState ev0
    let step1 := stepTx ks.pool runner step0.2 ev1
    have hMem0 : step0.1 ∈ fullTs H := by rw [hFullTsShape H]; exact List.mem_cons_self
    have hMem1 : step1.1 ∈ fullTs H := by
      rw [hFullTsShape H]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hVault1 := poolExecRunner_nonTerminal_step_preserves_vault_init dc lc cellBytes1 ks
      cellLamports rows envOf metasOf bodyOf H deployState cInit _ _
      (not_hasTerminalMagic_of_init cInit.data hInitMagic) hInitPayer
      (s0_v6_vault_init ks masterBytes bumps mB pB mkB) hPayerPres (rootEnv H)
      (hAdopted H _ hMem0) (hPoolExec H _ hMem0) (hRetAttr H _ hMem0) (hCopyVis H _ hMem0)
    have hPayer1 : (step0.2 ks.payer).copied_owner = ks.system := by
      have hExInit : ∃ l, processTraceAt7S solanaSpec (envOf cInit.data) ks.pool cInit.accounts cInit.data [] =
          .ok (.Ok (), l) := ⟨logInit, hInitTrace⟩
      dsimp only [step0, ev0, stepTx, runner, poolExecRunner, Transaction21.after]
      rw [ite_eq_right (fun h : cInit.pool = ks.pool ∧ hasTerminalMagic cInit.data =>
            not_hasTerminalMagic_of_init cInit.data hInitMagic h.2),
        ite_eq_left hInitPool, decide_eq_true hExInit, ite_eq_left rfl, ite_eq_left hInitPool,
        dite_eq_left hExInit]
      exact hPayerPres deployState cInit (Classical.choose hExInit) hInitPayer hInitPool
        (Classical.choose_spec hExInit)
    exact poolExecRunner_nonTerminal_step_preserves_vault_init dc lc cellBytes1 ks
      cellLamports rows envOf metasOf bodyOf H step0.2 cDep _ _
      (not_hasTerminalMagic_of_deposit cDep.data hDepMagic) hPayer1 hVault1 hPayerPres (rootEnv H)
      (hAdopted H _ hMem1) (hPoolExec H _ hMem1) (hRetAttr H _ hMem1) (hCopyVis H _ hMem1)
  have hInitEx : ∀ H, ∃ pre initTx rest, fullTs H = pre ++ initTx :: rest ∧
      Nonempty (SourceStartClean ks.pool ks.master masterBytes initTx) := by
    intro H
    let step0 := stepTx ks.pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩
    let step1 := stepTx ks.pool runner step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩
    let step2 := stepTx ks.pool runner step1.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, []⟩
    let step3 := stepTx ks.pool runner step2.2 ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, [(attQuery6, H attQuery6)]⟩
    exact ⟨[], step0.1, [step1.1, step2.1, step3.1], hFullTsShape H, hInitStart H⟩
  have hA5 := theoremA5 dc lc D d0 ContractAny cellBytes1 refBytes borrow deref
    (fourRoundSelect6 cInit cDep cWdr cRej) roundStep6 2 2 0 padding 6349 4
    ks.pool ks.token ks.system ks.master masterBytes cellLamports rows deployState runner rootEnv natives 34193 g
    ContractReserve hBox8 (by decide) (by decide)
    (fun H => (fourRoundSelect6_budgets dc lc cInit cDep cWdr cRej H).2.2.1)
    (fun H => (fourRoundSelect6_budgets dc lc cInit cDep cWdr cRej H).2.2.2)
    hAdopted hFeePayer hPoolExec hRetAttr hCopyVis hInitCopyVis hInitEx hNatRent hNatInit hF1CR
  have hTrackedHead : ∀ H, ∃ initTx rest, fullTs H = initTx :: rest ∧
      Nonempty { L : Reached.PathLedger D d0 adv 4 dc lc cellBytes1 ks.pool ks.token ks.system
          (cellBytes1 ∘ dc) cellLamports H //
        L.master = ks.master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest } := by
    intro H
    let step0 := stepTx ks.pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, []⟩
    let step1 := stepTx ks.pool runner step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩
    let step2 := stepTx ks.pool runner step1.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, []⟩
    let step3 := stepTx ks.pool runner step2.2 ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, [(attQuery6, H attQuery6)]⟩
    obtain ⟨hStart⟩ := hInitStart H
    exact ⟨step0.1, [step1.1, step2.1, step3.1], hFullTsShape H,
      hA5.2.2.2.2.2.2.1 H ks.master masterBytes [] step0.1 [step1.1, step2.1, step3.1] (hFullTsShape H) hStart⟩
  have hNullMem : nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool ks.master (fullTs H0) := by
    let step0 := stepTx ks.pool runner deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, []⟩
    let step1 := stepTx ks.pool runner step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, []⟩
    let step2 := stepTx ks.pool runner step1.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, []⟩
    obtain ⟨_, _, _, _, _, _, _, _, hSingle⟩ := poolExecRunner_withdrawal_commits
      ks.pool ks.payer ks.master rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
      envOf metasOf bodyOf step1.2 cWdr ((ShaCall.terminal cWdr).run dc lc H0) [] logWdr
      mAcc inputsWdr nWdr hWdrPool hWdrIdx0 hWdrMaster hWdrLoad hWdrNull hWdrAcceptH0 hWdrTrace
    rw [hFullTsShape H0]
    unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
      AspisSequenceInvariants.Multi.committedNullifiersMulti
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    right; right; left
    unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
      AspisSequenceInvariants.Multi.committedNullifiersMulti at hSingle
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hSingle
    rw [hSingle]
    exact List.mem_cons_self
  exact ⟨hTrackedHead, hNullMem, hA5.2.2.2.2.1⟩

#print axioms threeRoundSelect6_budgets
#print axioms fourRoundSelect6_budgets
#print axioms nonvacuity_theoremA4_pool_exec
#print axioms nonvacuity_theoremA5_pool_exec

end AspisE2E.TheoremA4WitnessV6
