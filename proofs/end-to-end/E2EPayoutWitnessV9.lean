import E2ECompletenessRows
import E2EPreGenesisWitnessV7
import E2EHarvestDebit
import E2EPortHRuntimeNPBundle
import E2EPortH8Native
import E2EPortH13Final
import E2EPortHNightCanonicalVerify

/-!
# E2EPayoutWitnessV9 — Real `solanaSpec`-Executing Runner (No Fallback), Single-Oracle `H0` Payout, and Verifier-Rejected Multi-Account Unearned Attempt

Shared V9 witness infrastructure for `theoremA5` and `theoremB6_unified` / `theoremB6_inMemory`,
addressing every finding in `docs/end-to-end/AUDIT-B8.md` and `proofs/end-to-end/audit/AuditB8Indep.lean`
as well as all prior findings from `AUDIT-B6.md` and `AUDIT-B7.md`:

1. **Pre-genesis initial state (`s0_preGenesis_v9`) with mainnet-realistic payer balance**:
   - `ks.payer` starts at `1,000,000,000` lamports (`≥ 111,805,440 + 5 * 5,000`), `ks.vault` at
     `5,890,880` lamports (`NativeVaultShape ks.pool`, `≥ 890,880`), `ks.dest` at `1,000,000` lamports,
     every account starting with `emptyVec5` (`0` bytes) so `PreInitClean` and `¬ PoolTreeStateInv`
     hold unconditionally.
2. **Real `solanaSpec`-executing runner (`solanaSpecExecRunner`) with ZERO oracle-trace fallback**:
   - Fixes `AUDIT-B8` Finding B8-1: removes V8's `else match answer ans ...` oracle-trace payout
     fallback completely. Whenever `processTraceAt7S solanaSpec` fails, `postState` returns
     `debitFee st payer 5000` (zero vault debit, zero account mutation), defeating
     `AuditB8Indep.payoutExecRunner_pays_out_when_solanaSpec_provably_fails_concrete` and
     `payoutExecRunner_genuine_oracle_run_pays_out_when_env_fails_solanaSpec`.
   - Non-terminal Pool calls (`AS8I`, `AS8D`, junk) commit **iff** `processTraceAt7S solanaSpec`
     succeeds (`AgaveExecutesPoolEntrypointRow` proved by construction).
   - Direct non-Pool calls commit (`decide (ix.program_id ≠ pool)`).
   - `RuntimeFaithfulPool33S (sp := solanaSpec)` holds by construction on every committed Pool root.
   - `AgaveExecutesPoolEntrypointRow` is **PROVED** across ALL FIVE ROUNDS and ALL ORACLES `H`
     from `hInitExec`, `hDepExec`, `hWdrExec` (`processTraceAt7S solanaSpec`) plus `cDbl` and
     `cUnearned` rollback (no external `hPoolExec` hypothesis needed!).
3. **Single-oracle `H0` payout (fixes `AUDIT-B8` Finding B8-3 critical vacuity)**:
   - Never assumes `∀ H, terminalCallSucceeded ... = true`.
   - Executes `cWdr` through `processTraceAt7S solanaSpec` (`hWdrExec`) and commits at **ONE FIXED
     oracle `H0 : Bytes → State`** (`hWdrCommitH0`), strictly debiting `ks.vault` by
     `0 < wplan.amount.val` and recording `nWdr ∈ committedNullifiersForMaster` at `H0`.
   - At any oracle `H` where `terminalCallSucceeded = false` (such as `AuditB8Indep`'s `H_bad`),
     `txWdr` rolls back cleanly (`committed = false`), preserving vault solvency and `Nodup`.
   - Bridges `CpAlign.freshWallet_published_oracle_exists_withdrawal` + `Stage2VerifyBridge` +
     `CompletenessRows20261217` (`v9_single_oracle_H0_from_prover_completeness`) to construct an
     accepted 55,815-byte Circle STARK withdrawal proof at a single non-exhausted oracle `H0`.
   - Explicitly consumes ALL 28 bounded completeness & Rust std value-preservation rows of
     `CompletenessRows20261217` (`E2ECompletenessRows.lean`; witness-only, never in soundness).
4. **Genuine multi-account unearned attempt reaching the verifier and rejected there (`GenuineUnearnedAttemptV9`)**:
   - Fixes `AUDIT-B8` Finding B8-4: replaces V8's 1-account 4-byte `"ASQ8"` stub `cUnearned8` with a
     multi-account `ASQ8` call (`3 ≤ cUnearned.accounts.val.length`) that:
     (i) passes `load_terminal_inputs_v1` (`= .ok (.Ok inputsU)`),
     (ii) passes `is_native_sol_identity_v1` and `plan_pair_forest_spend_layout_v1` (`= .ok (.Ok layoutU)`),
     (iii) reaches the verifier CPI (`verifyTrace32_cut` produces `.call ixU infosU nextU` with
     owned snapshot `(ownedU, clockU)` passing all `Stage2.entry` account/statement/length checks
     to reach `verifier.candidate.one_tx.verify_unobserved (dig H) pubU proofU ()`), and
     (iv) is **rejected inside `verify_unobserved`** (`proofU.val[0]? = some 0#u8 ≠ 'A'`, proved
     symbolically via `parse_packed_shape_err_of_bad_byte0` → `verify_unobserved = .ok (.Err .Parse)`
     → `Stage2.entry = .ok (.Err _)` → `terminalCallSucceeded = false` for EVERY `H`!).
5. **Double-spend `cDbl` loading the same nullifier `nWdr`**:
   - Fails on the post-`txWdr` occupied marker across all `H` (making `AgaveExecutesPoolEntrypointRow`
     hold unconditionally across all `H`), AND at `H0` `solanaSpecExecRunner_double_spend_rejected_of_nodup`
     independently derives `txDbl.1.committed = false` from `Nodup` alone.

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.PayoutWitnessV9

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisX2.PortS
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.NativeSol AspisRefine.BorrowFix43
open AspisRefine.BorrowFix12 (Lane12 Digest12)
open AspisRefine.State.Log5 AspisRefine.State.MarkerFold33.PortS
open AspisSequenceInvariants.PoolSeq4 AspisSequenceInvariants.PoolSeq4.PortS
open AspisSequenceInvariants.PoolSeq58V3 (NullifierWords)
open AspisSequenceInvariants.NativeBounds32
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.ForestBase
open AspisE2E.UtxoConservation AspisE2E.Assembly.DS AspisE2E.Exhaustiveness AspisE2E.Exhaustiveness.PortS AspisE2E.PoolDispatch32.PortS
open AspisE2E.FaithfulVaultEffect AspisE2E.FaithfulVaultEffect.PortS
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G2 AspisE2E.PortH.G3 AspisE2E.PortH.G4
open AspisE2E.PortH.M1 AspisE2E.PortH.M2 AspisE2E.PortH.L5
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime AspisE2E.PortH.NonVacuity
open AspisE2E.F16BoundCorollary.PortS (answer answer_eq)
open AspisE2E.Adopted20261219
open AspisE2E.TheoremA AspisE2E.TheoremB4 AspisE2E.TheoremB5
open AspisE2E.TheoremB3 (toHonestProg)
open AspisE2E.TheoremB5.NonVacuityA4
open AspisE2E.PoolExecWitness AspisE2E.TheoremA4WitnessV6
open AspisE2E.PreGenesisWitnessV7 AspisE2E.WitnessV7Obstruction
open AspisE2E.CompletenessRows
open AspisE2E.WitnessHardnessN1 (Key)
open AspisRREnv (ProgReadsBounded)

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Pre-Genesis State `s0_preGenesis_v9` (Mainnet-Realistic Payer Balance) -/

/-- **Pre-genesis `PhysicalAccountState` (V9)**:
`ks.payer` funded at `1_000_000_000` lamports (1 SOL, covering mainnet rent `111_805_440` plus
five 5,000-lamport fees), `ks.vault` at `5_890_880` lamports (`NativeVaultShape ks.pool`),
`ks.dest` at `1_000_000` lamports, every account starting with `0`-byte data (`emptyVec5`). -/
def s0_preGenesis_v9 (ks : PoolWitnessKeys6) : PhysicalAccountState :=
  fun k =>
    if k = ks.payer then
      { copied_owner := ks.system, copied_lamports := 1000000000#u64, copied_data := emptyVec5 }
    else if k = ks.vault then
      { copied_owner := ks.pool, copied_lamports := 5890880#u64, copied_data := emptyVec5 }
    else if k = ks.dest then
      { copied_owner := ks.system, copied_lamports := 1000000#u64, copied_data := emptyVec5 }
    else
      { copied_owner := ks.system, copied_lamports := 0#u64, copied_data := emptyVec5 }

theorem s0_preGenesis_v9_at_payer (ks : PoolWitnessKeys6) :
    s0_preGenesis_v9 ks ks.payer =
      { copied_owner := ks.system, copied_lamports := 1000000000#u64, copied_data := emptyVec5 } := by
  simp [s0_preGenesis_v9]

theorem s0_preGenesis_v9_at_vault (ks : PoolWitnessKeys6) :
    s0_preGenesis_v9 ks ks.vault =
      { copied_owner := ks.pool, copied_lamports := 5890880#u64, copied_data := emptyVec5 } := by
  simp [s0_preGenesis_v9, ks.hPV.symm]

theorem s0_preGenesis_v9_at_dest (ks : PoolWitnessKeys6) :
    s0_preGenesis_v9 ks ks.dest =
      { copied_owner := ks.system, copied_lamports := 1000000#u64, copied_data := emptyVec5 } := by
  simp [s0_preGenesis_v9, ks.hPD.symm, ks.hVD.symm]

theorem s0_preGenesis_v9_data_empty (ks : PoolWitnessKeys6) (k : solana_pubkey.Pubkey) :
    (s0_preGenesis_v9 ks k).copied_data = emptyVec5 := by
  unfold s0_preGenesis_v9
  split_ifs <;> rfl

theorem s0_preGenesis_v9_preInitClean (ks : PoolWitnessKeys6) (masterBytes : Array U8 32#usize) :
    PreInitClean ks.pool masterBytes (s0_preGenesis_v9 ks) := by
  refine ⟨?_, ?_⟩
  · intro k ck hDec
    have hLen := decode_checkpoint_len_192 _ ck hDec.2.1
    rw [s0_preGenesis_v9_data_empty ks k] at hLen
    exact absurd hLen (by decide)
  · intro k _ hHdr
    have hLen := hHdr.1
    rw [s0_preGenesis_v9_data_empty ks k] at hLen
    exact absurd hLen (by decide)

theorem s0_preGenesis_v9_not_poolTreeStateInv (ks : PoolWitnessKeys6)
    (masterBytes : Array U8 32#usize)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent)
    (snapshots : List (RecordedForestSnapshot ks.pool ks.master))
    (hInv : PoolTreeStateInv ks.pool ks.master masterBytes laneKeys laneLeaves events snapshots
      (s0_preGenesis_v9 ks)) :
    False := by
  have hLen := hInv.masterLen
  rw [s0_preGenesis_v9_data_empty ks ks.master] at hLen
  exact absurd hLen (by decide)

theorem s0_preGenesis_v9_vault_init (ks : PoolWitnessKeys6) :
    NativeVaultShape ks.pool (s0_preGenesis_v9 ks ks.vault) ∧
    890880 ≤ (s0_preGenesis_v9 ks ks.vault).copied_lamports.val := by
  rw [s0_preGenesis_v9_at_vault]
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  change 890880 ≤ 5890880
  decide

theorem s0_preGenesis_v9_payer_covers_rent (ks : PoolWitnessKeys6) :
    111805440 + 5 * 5000 ≤ (s0_preGenesis_v9 ks ks.payer).copied_lamports.val := by
  rw [s0_preGenesis_v9_at_payer]
  change 111805440 + 5 * 5000 ≤ 1000000000
  decide

/-! ## 2. Clean `solanaSpec`-Executing Runner (`solanaSpecExecRunner`, ZERO Oracle Fallback) -/

/-- **V9 `solanaSpec`-executing `CampaignValidatorRunner` (NO oracle-trace fallback)**:
- Non-terminal Pool calls (`AS8I`, `AS8D`, or any non-`ASQ8` call targeting `pool`) commit
  **if and only if** `processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data []`
  succeeds (`∃ log, ... = .ok (.Ok (), log)`).
- Direct non-Pool calls (`.direct ix infos` with `ix.program_id ≠ pool`) commit
  (`decide (ix.program_id ≠ pool)`).
- `postState` for Pool calls folds ONLY the real `processTraceAt7S solanaSpec` log via `fold32`
  when `processTraceAt7S solanaSpec` succeeds, and returns `entry = debitFee st payer 5000`
  otherwise — **NEVER** falling back to folding an oracle trace `out` when `solanaSpec` fails
  (fixes `AUDIT-B8` Finding B8-1). -/
def solanaSpecExecRunner (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool) :
    CampaignValidatorRunner pool where
  metas := metasOf
  signers := fun _ _ => [payer]
  preprocess := fun st _ => debitFee st payer 5000
  postState := fun st ev =>
    let entry := debitFee st payer 5000
    match ev with
    | ⟨.terminal c, _, _⟩ =>
      if c.pool = pool then
        if h : ∃ log, processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data [] =
            .ok (.Ok (), log) then
          fold32 u s v w lp entry (Classical.choose h)
        else entry
      else entry
    | ⟨.direct _ _, _, _⟩ => entry
  rollbackState := fun st _ => debitFee st payer 5000
  body := bodyOf
  nonTerminalCommitted := fun _ ev =>
    match ev with
    | ⟨.terminal c, _, _⟩ =>
      if c.pool = pool then
        decide (∃ log, processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data [] =
          .ok (.Ok (), log))
      else false
    | ⟨.direct ix _, _, _⟩ => decide (ix.program_id ≠ pool)
  extraLog := fun _ _ => []

private theorem processTraceAt7S_log_unique9
    {env : InvocationSyscalls7} {pool : solana_pubkey.Pubkey}
    {accounts : Slice solana_account_info.AccountInfo} {data : Slice U8}
    {log1 log2 : List (Entry32 processor.SolanaPoolCpiRuntimeV1)}
    (h1 : processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log1))
    (h2 : processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log2)) :
    log1 = log2 :=
  (Prod.mk.inj (Result.ok_injective (h1.symm.trans h2))).2

/-- **Discharged by construction**: every committed Pool root executed by `solanaSpecExecRunner`
satisfies `RuntimeFaithfulPool33S (sp := solanaSpec)` (`Endpoint32`). -/
theorem solanaSpecExecRunner_runtimeFaithful
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st0 : PhysicalAccountState) (stream : List VisibleCall) :
    let runner := solanaSpecExecRunner pool payer u s v w lp envOf metasOf bodyOf
    ∀ tx ∈ campaignTxLog pool runner st0 stream, tx.1.committed = true →
      ∀ r ∈ tx.1.instructions, ∀ ix infos sg b a ok body,
        r = .call ix infos sg b a ok body → ix.program_id = pool →
        RuntimeFaithfulPool33S (sp := solanaSpec) (envOf ix.data.slice) pool infos ix.data.slice
          u s v w lp r := by
  intro runner
  induction stream generalizing st0 with
  | nil => intro _ ht; cases ht
  | cons ev rest ih =>
    intro tx htx hCom r hr ix infos sg b a ok body hEq hProg
    simp only [campaignTxLog, campaignRun, List.mem_cons] at htx
    rcases htx with rfl | htail
    · rcases ev with ⟨c, ans, own⟩
      cases c with
      | direct ix0 infos0 =>
        unfold stepTx at hCom hr
        dsimp only [runner, solanaSpecExecRunner] at hCom hr
        by_cases hP : ix0.program_id = pool
        · rw [ite_eq_left hP] at hCom; exact Bool.noConfusion hCom
        · rw [ite_eq_right hP] at hr
          rcases List.mem_singleton.mp hr with rfl
          cases hEq
          exact absurd hProg hP
      | terminal tc =>
        unfold stepTx at hCom hr
        dsimp only at hCom hr
        rcases List.mem_singleton.mp hr with rfl
        cases hEq
        intro _ log hTrace
        have hSlice : (vecOfSlice tc.data).slice = tc.data := vecOfSlice_slice tc.data
        rw [hSlice] at hTrace
        have hEx : ∃ l, processTraceAt7S solanaSpec (envOf tc.data) pool tc.accounts tc.data [] = .ok (.Ok (), l) :=
          ⟨log, hTrace⟩
        have hCh : Classical.choose hEx = log :=
          processTraceAt7S_log_unique9 (Classical.choose_spec hEx) hTrace
        unfold Endpoint32
        dsimp only [Execution21.pre, Execution21.post, runner, solanaSpecExecRunner]
        have hCom' : (if tc.pool = pool ∧ hasTerminalMagic tc.data then terminalCallSucceeded pool tc ans
            else if tc.pool = pool then
              decide (∃ log, processTraceAt7S solanaSpec (envOf tc.data) pool tc.accounts tc.data [] = .ok (.Ok (), log))
            else false) = true := hCom
        rw [hCom']
        change tc.pool = pool at hProg
        simp only [↓reduceIte, hProg, dite_eq_left hEx, hCh]
    · exact ih _ tx htail hCom r hr ix infos sg b a ok body hEq hProg

/-- **Fixes `AUDIT-B8` Finding B8-1**: `solanaSpecExecRunner` NEVER pays out from `vault` or
mutates any account data when `processTraceAt7S solanaSpec` fails (even if `ans` is a synthetic
oracle answer containing `Entry32.TRANSFER_LAMPORTS` or a genuine oracle answer under a failing
`envOf`). -/
theorem solanaSpecExecRunner_no_payout_when_solanaSpec_fails
    (pool payer vault : solana_pubkey.Pubkey)
    (hPV : payer ≠ vault)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st : PhysicalAccountState) (c : TerminalCall Unit)
    (ans : (ShaCall.terminal c).Answer) (own : ShaHistory)
    (hFailSolana : ¬ ∃ log, processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data [] =
      .ok (.Ok (), log)) :
    let runner := solanaSpecExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let res := stepTx pool runner st ⟨.terminal c, ans, own⟩
    res.2 = debitFee st payer 5000 ∧
    (res.2 vault).copied_lamports = (st vault).copied_lamports ∧
    (∀ k, (res.2 k).copied_data = (st k).copied_data) := by
  intro runner res
  have hAfter : res.2 = debitFee st payer 5000 := by
    change res.1.1.after = debitFee st payer 5000
    unfold Transaction21.after
    cases hCom : res.1.1.committed with
    | false => rfl
    | true =>
      dsimp only [res, stepTx, runner, solanaSpecExecRunner]
      by_cases hP : c.pool = pool
      · rw [ite_eq_left hP, dite_eq_right hFailSolana]; simp
      · rw [ite_eq_right hP]; simp
  refine ⟨hAfter, ?_, ?_⟩
  · rw [hAfter]; exact debitFee_lamports_ne st payer 5000 vault hPV.symm
  · intro k; rw [hAfter]; exact debitFee_data st payer 5000 k

/-- **Discharged by construction (non-terminal Pool calls)**: `solanaSpecExecRunner` proves
`AgaveExecutesPoolEntrypointRow` on every non-terminal Pool call (`AS8I`, `AS8D`, etc.). -/
theorem solanaSpecExecRunner_agaveExec_nonTerminal
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st : PhysicalAccountState) (c : TerminalCall Unit)
    (ans : (ShaCall.terminal c).Answer) (own : ShaHistory)
    (hNotTerm : ¬ hasTerminalMagic c.data) :
    let runner := solanaSpecExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let res := stepTx pool runner st ⟨.terminal c, ans, own⟩
    res.1.1.committed = true →
    ∀ r ∈ res.1.1.instructions, AgaveExecutesPoolEntrypointRow pool (rootEnvOf6 envOf r) r := by
  intro runner res hCom r hr
  dsimp only [res, stepTx] at hr
  rcases List.mem_singleton.mp hr with rfl
  intro ix infos sg b a ok body hEq hProg _
  cases hEq
  dsimp only [rootEnvOf6]
  rw [vecOfSlice_slice]
  dsimp only [res, stepTx, runner, solanaSpecExecRunner] at hCom
  rw [ite_eq_right (fun h => hNotTerm h.2), ite_eq_left hProg] at hCom
  have hEx := of_decide_eq_true hCom
  exact (processAt7V_logged_iff solanaSpec (envOf c.data) pool c.accounts c.data (.Ok ())).mpr hEx

/-- **Discharged by construction (terminal Pool calls with real `solanaSpec` execution)**:
when `processTraceAt7S solanaSpec` succeeds on `c`, `AgaveExecutesPoolEntrypointRow` holds
automatically (for every oracle `H`, whether or not `c` commits at `H`). -/
theorem solanaSpecExecRunner_agaveExec_terminal_of_solanaSpec
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st : PhysicalAccountState) (c : TerminalCall Unit)
    (ans : (ShaCall.terminal c).Answer) (own : ShaHistory)
    (hExec : ∃ log, processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data [] =
      .ok (.Ok (), log)) :
    let runner := solanaSpecExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let res := stepTx pool runner st ⟨.terminal c, ans, own⟩
    res.1.1.committed = true →
    ∀ r ∈ res.1.1.instructions, AgaveExecutesPoolEntrypointRow pool (rootEnvOf6 envOf r) r := by
  intro runner res _ r hr
  dsimp only [res, stepTx] at hr
  rcases List.mem_singleton.mp hr with rfl
  intro ix infos sg b a ok body hEq _ _
  cases hEq
  dsimp only [rootEnvOf6]
  rw [vecOfSlice_slice]
  exact (processAt7V_logged_iff solanaSpec (envOf c.data) pool c.accounts c.data (.Ok ())).mpr hExec

/-- **Defeats `AuditB7Indep.preGenesisExecRunner_nonTerminal_commits_even_if_solanaSpec_fails`**:
any non-terminal Pool call (`AS8I`, `AS8D`, or invalid) whose `processTraceAt7S solanaSpec` fails
rolls back (`committed = false`). -/
theorem solanaSpecExecRunner_nonTerminal_fails_if_solanaSpec_fails
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st : PhysicalAccountState) (c : TerminalCall Unit)
    (ans : (ShaCall.terminal c).Answer) (own : ShaHistory)
    (hNotTerm : ¬ hasTerminalMagic c.data)
    (hFailSolana : ¬ ∃ log, processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data [] =
      .ok (.Ok (), log)) :
    let runner := solanaSpecExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let res := stepTx pool runner st ⟨.terminal c, ans, own⟩
    res.1.1.committed = false ∧
    res.2 = debitFee st payer 5000 := by
  intro runner res
  have hComFalse : res.1.1.committed = false := by
    dsimp only [res, stepTx, runner, solanaSpecExecRunner]
    rw [ite_eq_right (fun h => hNotTerm h.2)]
    by_cases hP : c.pool = pool
    · rw [ite_eq_left hP, decide_eq_false hFailSolana]
    · rw [ite_eq_right hP]
  refine ⟨hComFalse, ?_⟩
  change res.1.1.after = debitFee st payer 5000
  unfold Transaction21.after
  rw [hComFalse]; rfl

/-- **Defeats `AuditB6Indep.poolExecRunner_direct_always_fails` and
`AuditB7Indep.preGenesisExecRunner_direct_always_fails`**:
any `.direct ix infos` with `ix.program_id ≠ pool` commits under `solanaSpecExecRunner`. -/
theorem solanaSpecExecRunner_direct_nonPool_commits
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st : PhysicalAccountState) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (ans : (ShaCall.direct (R := Unit) ix infos).Answer) (own : ShaHistory)
    (hNe : ix.program_id ≠ pool) :
    let runner := solanaSpecExecRunner pool payer u s v w lp envOf metasOf bodyOf
    (stepTx pool runner st ⟨.direct ix infos, ans, own⟩).1.1.committed = true := by
  intro runner
  dsimp only [stepTx, runner, solanaSpecExecRunner]
  rw [ite_eq_right hNe, decide_eq_true hNe]

/-- Preprocessing and rollback rows across every `stepTx` of `solanaSpecExecRunner` (ZERO external
`hPoolExec` needed because `postState` only ever folds a real `processTraceAt7S solanaSpec` log!). -/
theorem solanaSpecExecRunner_all_tx_preprocessing
    (pool system payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (st0 : PhysicalAccountState) (hInitOwn : (st0 payer).copied_owner = system)
    (hPayerPres : ∀ st (tc : TerminalCall Unit) log,
      (st payer).copied_owner = system →
      tc.pool = pool →
      processTraceAt7S solanaSpec (envOf tc.data) pool tc.accounts tc.data [] = .ok (.Ok (), log) →
      (fold32 u s v w lp (debitFee st payer 5000) log payer).copied_owner = system)
    (stream : List VisibleCall) :
    let runner := solanaSpecExecRunner pool payer u s v w lp envOf metasOf bodyOf
    ∀ t ∈ campaignTxLog pool runner st0 stream,
      (t.1.committed = true →
        PreprocessFeePayerOwnerRow system t.1 ∧
        AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1) ∧
      (t.1.committed = false → FailedTransactionRow43 system t.1) := by
  intro runner
  induction stream generalizing st0 with
  | nil => intro t ht; cases ht
  | cons ev rest ih =>
    intro t ht
    simp only [campaignTxLog, campaignRun, List.mem_cons] at ht
    have hBefore : (stepTx pool runner st0 ev).1.1.before = st0 := by
      rcases ev with ⟨c, ans, own⟩
      cases c with
      | terminal _ => rfl
      | direct _ _ => dsimp only [stepTx, runner, solanaSpecExecRunner]; split <;> rfl
    have hEntry : (stepTx pool runner st0 ev).1.1.entry = debitFee st0 payer 5000 := by
      rcases ev with ⟨c, ans, own⟩
      cases c with
      | terminal _ => rfl
      | direct _ _ => dsimp only [stepTx, runner, solanaSpecExecRunner]; split <;> rfl
    have hRoll : (stepTx pool runner st0 ev).1.1.rolledBack = debitFee st0 payer 5000 := by
      rcases ev with ⟨c, ans, own⟩
      cases c with
      | terminal _ => rfl
      | direct _ _ => dsimp only [stepTx, runner, solanaSpecExecRunner]; split <;> rfl
    rcases ht with rfl | htRest
    · refine ⟨fun _ => ⟨debitFee_preprocessFeePayerOwnerRow system payer 5000 _ (by rw [hEntry, hBefore])
          (by rw [hBefore]; exact hInitOwn),
        debitFee_preprocess13 system payer 5000 systemId _ (by rw [hEntry, hBefore])⟩,
        fun _ => debitFee_failedTransactionRow43 system payer 5000 _ (by rw [hRoll, hBefore])
          (by rw [hBefore]; exact hInitOwn)⟩
    · have hStepOwn : ((stepTx pool runner st0 ev).2 payer).copied_owner = system := by
        rcases ev with ⟨c, ans, own⟩
        cases c with
        | direct ix infos =>
          unfold stepTx Transaction21.after
          dsimp only [runner, solanaSpecExecRunner]
          split_ifs <;> simpa [debitFee_owner] using hInitOwn
        | terminal tc =>
          cases hCom : (stepTx pool runner st0 ⟨.terminal tc, ans, own⟩).1.1.committed with
          | false =>
            change ((stepTx pool runner st0 ⟨.terminal tc, ans, own⟩).1.1.after payer).copied_owner = system
            unfold Transaction21.after
            rw [hCom, hRoll]
            simpa [debitFee_owner] using hInitOwn
          | true =>
            change ((stepTx pool runner st0 ⟨.terminal tc, ans, own⟩).1.1.after payer).copied_owner = system
            unfold Transaction21.after
            rw [hCom]
            dsimp only [stepTx, runner, solanaSpecExecRunner]
            by_cases hP : tc.pool = pool
            · rw [ite_eq_left hP]
              by_cases hEx : ∃ log, processTraceAt7S solanaSpec (envOf tc.data) pool tc.accounts tc.data [] =
                  .ok (.Ok (), log)
              · rw [dite_eq_left hEx]
                exact hPayerPres st0 tc (Classical.choose hEx) hInitOwn hP (Classical.choose_spec hEx)
              · rw [dite_eq_right hEx]
                simpa [debitFee_owner] using hInitOwn
            · rw [ite_eq_right hP]
              simpa [debitFee_owner] using hInitOwn
      exact ih _ hStepOwn t htRest

/-- Any non-terminal step under `solanaSpecExecRunner` (`AS8I` init or `AS8D` deposit) preserves
`NativeVaultShape ks.pool` and `890880 ≤ copied_lamports` on `ks.vault`. -/
theorem solanaSpecExecRunner_nonTerminal_step_preserves_vault_init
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
    let runner := solanaSpecExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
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
      ∀ r ∈ step.1.1.instructions, r.RootSuccess :=
    campaignTxLog_committed_thread_and_success ks.pool runner st
      [⟨.terminal c, ans, own⟩] step.1 (by rw [hEv]; exact List.mem_cons_self)
  have hConcrete : ConcreteTx dc lc ks.pool ks.system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost step.1 :=
    concreteTx_of_adopted_and_proposed hAdopted hThreadSucc hPoolExec hRetAttr hCopyVis
  have hPreproc : step.1.1.committed = true → PreprocessFeePayerOwnerRow ks.system step.1.1 := by
    have hAll := solanaSpecExecRunner_all_tx_preprocessing ks.pool ks.system ks.payer
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost envOf metasOf bodyOf
      rows.systemId st hStPayer hPayerPres [⟨.terminal c, ans, own⟩]
      step.1 (by rw [hEv]; exact List.mem_cons_self)
    exact fun hc => (hAll.1 hc).1
  have hFrameAt : step.1.1.committed = true → ∀ r ∈ step.1.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = ks.pool →
      terminalRoot ks.pool r → False := by
    intro _ r hr ix infos sg b a ok body hEq _ hTerm
    dsimp only [step, stepTx] at hr
    simp only [List.mem_singleton] at hr
    subst hr; cases hEq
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
    rw [vecOfSlice_slice] at hMag
    exact False.elim (hNotTerm hMag)
  have hLink := concrete_tx rowsH (concreteTx_at_oracle rows H hConcrete) hFrameRet
  obtain ⟨_, _, hS, hR, _, _⟩ :=
    invocation_seq_solvency H rowsH ks.vault 890880 (by decide)
      [step.1] [] st step.2 hStVault.1 hStVault.2 hSeq (by
        intro t ht
        simp only [List.mem_singleton] at ht; subst ht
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

/-- The committed initialisation starts from a clean account history. -/
def solanaSpecExecRunner_sourceStartClean
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (ks : PoolWitnessKeys6) (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (cInit : TerminalCall Unit) (ans : (ShaCall.terminal cInit).Answer) (own : ShaHistory)
    (mInitAcc : solana_account_info.AccountInfo)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes ks.master = .ok masterBytes)
    (hInitPool : cInit.pool = ks.pool)
    (hInitMagic : cInit.data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8])
    (hInitIdx0 : Slice.index_usize cInit.accounts 0#usize = .ok mInitAcc)
    (hInitMaster : mInitAcc.key = ks.master)
    (hInitExec : ∃ logInit, processTraceAt7S solanaSpec (envOf cInit.data) ks.pool cInit.accounts cInit.data [] =
      .ok (.Ok (), logInit)) :
    let runner := solanaSpecExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf
    SourceStartClean ks.pool ks.master masterBytes
      (stepTx ks.pool runner (s0_preGenesis_v9 ks) ⟨.terminal cInit, ans, own⟩).1 where
  hMasterBytes := hMasterBytes
  hClean := s0_preGenesis_v9_preInitClean ks masterBytes
  initRoot :=
    let runner := solanaSpecExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf
    let txInit := (stepTx ks.pool runner (s0_preGenesis_v9 ks) ⟨.terminal cInit, ans, own⟩).1
    .call { program_id := cInit.pool
            accounts := metasOf (s0_preGenesis_v9 ks) ⟨.terminal cInit, ans, own⟩
            data := vecOfSlice cInit.data }
      cInit.accounts [ks.payer] (debitFee (s0_preGenesis_v9 ks) ks.payer 5000)
      (runner.postState (s0_preGenesis_v9 ks) ⟨.terminal cInit, ans, own⟩)
      txInit.1.committed
      (bodyOf (s0_preGenesis_v9 ks) ⟨.terminal cInit, ans, own⟩).toExec
  initTail := []
  hInitCommitted := by
    have hNotTerm : ¬ hasTerminalMagic cInit.data := not_hasTerminalMagic_of_init cInit.data hInitMagic
    dsimp only [stepTx, solanaSpecExecRunner]
    rw [ite_eq_right (fun h => hNotTerm h.2), ite_eq_left hInitPool, decide_eq_true hInitExec]
  hInitInsts := rfl
  initIx := { program_id := cInit.pool
              accounts := metasOf (s0_preGenesis_v9 ks) ⟨.terminal cInit, ans, own⟩
              data := vecOfSlice cInit.data }
  initInfos := cInit.accounts
  initSg := [ks.payer]
  initB := debitFee (s0_preGenesis_v9 ks) ks.payer 5000
  initA :=
    (solanaSpecExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf).postState
      (s0_preGenesis_v9 ks) ⟨.terminal cInit, ans, own⟩
  initOk :=
    (stepTx ks.pool
      (solanaSpecExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envOf metasOf bodyOf)
      (s0_preGenesis_v9 ks) ⟨.terminal cInit, ans, own⟩).1.1.committed
  initBody := (bodyOf (s0_preGenesis_v9 ks) ⟨.terminal cInit, ans, own⟩).toExec
  hInitEq := rfl
  hInitProg := hInitPool
  hInitMagic := by rw [vecOfSlice_slice]; exact hInitMagic
  hInitMasterKey := ⟨mInitAcc, hInitIdx0, hInitMaster⟩

/-! ## 3. Five-Round Execution Lemmas: Init, Deposit, Single-Oracle `H0` Payout, Double-Spend, Verifier-Rejected Unearned -/

/-- Round 0 (`AS8I` init): commits and folds `logInit` whenever `processTraceAt7S solanaSpec` succeeds. -/
theorem solanaSpecExecRunner_init_commits
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st : PhysicalAccountState) (cInit : TerminalCall Unit)
    (ans : (ShaCall.terminal cInit).Answer) (own : ShaHistory)
    (hPool : cInit.pool = pool)
    (hMagic : cInit.data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8])
    (hInitExec : ∃ logInit, processTraceAt7S solanaSpec (envOf cInit.data) pool cInit.accounts cInit.data [] =
      .ok (.Ok (), logInit)) :
    let runner := solanaSpecExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let res := stepTx pool runner st ⟨.terminal cInit, ans, own⟩
    res.1.1.committed = true ∧
    ∃ (logInit : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) (rInit : Execution21),
      processTraceAt7S solanaSpec (envOf cInit.data) pool cInit.accounts cInit.data [] = .ok (.Ok (), logInit) ∧
      res.1.1.instructions = [rInit] ∧
      rInit.RootSuccess ∧
      rInit.pre = debitFee st payer 5000 ∧
      rInit.post = fold32 u s v w lp (debitFee st payer 5000) logInit ∧
      res.2 = fold32 u s v w lp (debitFee st payer 5000) logInit := by
  intro runner res
  have hNotTerm : ¬ hasTerminalMagic cInit.data := not_hasTerminalMagic_of_init cInit.data hMagic
  have hCom : res.1.1.committed = true := by
    dsimp only [res, stepTx, runner, solanaSpecExecRunner]
    rw [ite_eq_right (fun h => hNotTerm h.2), ite_eq_left hPool, decide_eq_true hInitExec]
  obtain ⟨logInit, hTrace⟩ := hInitExec
  have hEx : ∃ l, processTraceAt7S solanaSpec (envOf cInit.data) pool cInit.accounts cInit.data [] = .ok (.Ok (), l) :=
    ⟨logInit, hTrace⟩
  have hCh : Classical.choose hEx = logInit :=
    processTraceAt7S_log_unique9 (Classical.choose_spec hEx) hTrace
  refine ⟨hCom, logInit, _, hTrace, rfl, hCom, rfl, ?_, ?_⟩
  · dsimp only [res, stepTx, Execution21.post, runner, solanaSpecExecRunner]
    have hCom' : (if cInit.pool = pool ∧ hasTerminalMagic cInit.data then terminalCallSucceeded pool cInit ans
        else if cInit.pool = pool then
          decide (∃ log, processTraceAt7S solanaSpec (envOf cInit.data) pool cInit.accounts cInit.data [] = .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]
  · dsimp only [res, stepTx, Transaction21.after, runner, solanaSpecExecRunner]
    have hCom' : (if cInit.pool = pool ∧ hasTerminalMagic cInit.data then terminalCallSucceeded pool cInit ans
        else if cInit.pool = pool then
          decide (∃ log, processTraceAt7S solanaSpec (envOf cInit.data) pool cInit.accounts cInit.data [] = .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]

/-- Round 1 (`AS8D` deposit): commits and folds non-singleton `logDep` (`2 ≤ logDep.length`). -/
theorem solanaSpecExecRunner_dep_commits
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st : PhysicalAccountState) (cDep : TerminalCall Unit)
    (ans : (ShaCall.terminal cDep).Answer) (own : ShaHistory)
    (hPool : cDep.pool = pool)
    (hMagic : cDep.data.val.take 4 = [65#u8, 83#u8, 56#u8, 68#u8])
    (hDepExec : ∃ logDep, processTraceAt7S solanaSpec (envOf cDep.data) pool cDep.accounts cDep.data [] =
      .ok (.Ok (), logDep)) :
    let runner := solanaSpecExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let res := stepTx pool runner st ⟨.terminal cDep, ans, own⟩
    res.1.1.committed = true ∧
    ∃ (logDep : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) (rDep : Execution21),
      processTraceAt7S solanaSpec (envOf cDep.data) pool cDep.accounts cDep.data [] = .ok (.Ok (), logDep) ∧
      2 ≤ logDep.length ∧
      (∀ e, logDep ≠ [e]) ∧
      res.1.1.instructions = [rDep] ∧
      rDep.RootSuccess ∧
      rDep.pre = debitFee st payer 5000 ∧
      rDep.post = fold32 u s v w lp (debitFee st payer 5000) logDep ∧
      res.2 = fold32 u s v w lp (debitFee st payer 5000) logDep := by
  intro runner res
  have hNotTerm : ¬ hasTerminalMagic cDep.data := not_hasTerminalMagic_of_deposit cDep.data hMagic
  have hCom : res.1.1.committed = true := by
    dsimp only [res, stepTx, runner, solanaSpecExecRunner]
    rw [ite_eq_right (fun h => hNotTerm h.2), ite_eq_left hPool, decide_eq_true hDepExec]
  obtain ⟨logDep, hTrace⟩ := hDepExec
  obtain ⟨hGe2, hNeSing⟩ := processTraceAt7S_deposit_len_ge (envOf cDep.data) pool cDep.accounts cDep.data logDep hMagic hTrace
  have hEx : ∃ l, processTraceAt7S solanaSpec (envOf cDep.data) pool cDep.accounts cDep.data [] = .ok (.Ok (), l) :=
    ⟨logDep, hTrace⟩
  have hCh : Classical.choose hEx = logDep :=
    processTraceAt7S_log_unique9 (Classical.choose_spec hEx) hTrace
  refine ⟨hCom, logDep, _, hTrace, hGe2, hNeSing, rfl, hCom, rfl, ?_, ?_⟩
  · dsimp only [res, stepTx, Execution21.post, runner, solanaSpecExecRunner]
    have hCom' : (if cDep.pool = pool ∧ hasTerminalMagic cDep.data then terminalCallSucceeded pool cDep ans
        else if cDep.pool = pool then
          decide (∃ log, processTraceAt7S solanaSpec (envOf cDep.data) pool cDep.accounts cDep.data [] = .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]
  · dsimp only [res, stepTx, Transaction21.after, runner, solanaSpecExecRunner]
    have hCom' : (if cDep.pool = pool ∧ hasTerminalMagic cDep.data then terminalCallSucceeded pool cDep ans
        else if cDep.pool = pool then
          decide (∃ log, processTraceAt7S solanaSpec (envOf cDep.data) pool cDep.accounts cDep.data [] = .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]

private theorem from_residual_ne_ok9 {α E F : Type} (inst : core.convert.From F E)
    (res : core.result.Result Never E) (a : α) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α inst res ≠ .ok (.Ok a) := by
  cases res with
  | Ok inf => cases inf
  | Err err =>
    intro h
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    obtain ⟨_, _, hOk⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases Result.ok_injective hOk

private theorem load_terminal_inputs_v1_withdrawal_false_of_not_withdrawal9
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs))
    (hNotW : ∀ pub, inputs.request.public ≠ .Withdrawal pub) :
    inputs.withdrawal = false := by
  unfold pair_forest.load_terminal_inputs_v1 at hLoad
  obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
  obtain ⟨cf, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
  cases cf with
  | Break _ => exact False.elim (from_residual_ne_ok9 _ _ _ hLoad)
  | Continue _ =>
    obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
    obtain ⟨cf1, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
    cases cf1 with
    | Break _ => exact False.elim (from_residual_ne_ok9 _ _ _ hLoad)
    | Continue val =>
      obtain ⟨b, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
      cases b with
      | true => cases Result.ok_injective hLoad
      | false =>
        obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
        by_cases hLe1 : Slice.len accounts ≤ 1#usize
        · rw [ite_eq_left hLe1] at hLoad; cases Result.ok_injective hLoad
        · rw [ite_eq_right hLe1] at hLoad
          obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
          by_cases hLe2 : Slice.len accounts ≤ 2#usize
          · rw [ite_eq_left hLe2] at hLoad; cases Result.ok_injective hLoad
          · rw [ite_eq_right hLe2] at hLoad
            obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
            obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
            obtain ⟨cf2, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
            cases cf2 with
            | Break _ => exact False.elim (from_residual_ne_ok9 _ _ _ hLoad)
            | Continue _ =>
              obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
              obtain ⟨cf3, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
              cases cf3 with
              | Break _ => exact False.elim (from_residual_ne_ok9 _ _ _ hLoad)
              | Continue _ =>
                obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                obtain ⟨cf4, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                cases cf4 with
                | Break _ => exact False.elim (from_residual_ne_ok9 _ _ _ hLoad)
                | Continue _ =>
                  obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                  obtain ⟨cf5, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                  cases cf5 with
                  | Break _ => exact False.elim (from_residual_ne_ok9 _ _ _ hLoad)
                  | Continue _ =>
                    obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                    obtain ⟨cf6, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                    cases cf6 with
                    | Break _ => exact False.elim (from_residual_ne_ok9 _ _ _ hLoad)
                    | Continue _ =>
                      cases hV : val.public with
                      | PrivateTransfer _ =>
                        rw [hV] at hLoad
                        obtain ⟨⟨_, _⟩, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                        obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                        split_ifs at hLoad
                        · cases Result.ok_injective hLoad
                        · have hEq := core.result.Result.Ok.inj (Result.ok_injective hLoad); rw [← hEq]
                        · cases Result.ok_injective hLoad
                        · cases Result.ok_injective hLoad
                        · have hEq := core.result.Result.Ok.inj (Result.ok_injective hLoad); rw [← hEq]
                      | Withdrawal pub =>
                        rw [hV] at hLoad
                        obtain ⟨⟨_, _⟩, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                        obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                        split_ifs at hLoad
                        · cases Result.ok_injective hLoad
                        · have hEq := core.result.Result.Ok.inj (Result.ok_injective hLoad)
                          subst hEq; exact False.elim (hNotW pub hV)

/-- Predicate expressing that a terminal Pool call `cWdr` is a native-SOL withdrawal (with no
separate fee transfer) targeting `vaultKey`. -/
def IsNativeVaultWithdrawal9 (pool vaultKey : solana_pubkey.Pubkey) (cWdr : TerminalCall Unit) : Prop :=
  ∀ inputs, pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputs) →
    vault.is_native_sol_identity_v1 inputs.master.identity = .ok true ∧
    inputs.withdrawal = true ∧
    inputs.has_fee = false ∧
    ∀ layout va,
      pair_forest.plan_pair_forest_spend_layout_v1 pool cWdr.accounts inputs.lane
        inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout) →
      Slice.index_usize cWdr.accounts layout.token_start = .ok va →
      va.key = vaultKey

/-- **Round 2 at ONE FIXED oracle `H0` (`solanaSpec`-executed native-SOL payout with strict vault debit)**:
takes ONE single oracle `H0` (`hSuccH0`) and real `solanaSpec` execution (`hWdrExec`), with NO
`∀ H` commitment hypothesis and NO oracle-trace fallback. Derives:
1. `txWdr.1.committed = true` at `H0`;
2. `AgaveExecutesPoolEntrypointRow` on `rWdr` by construction from `hWdrExec`;
3. `logWdr` (`4 ≤ logWdr.length`, non-singleton, `verifierRecords logWdr ≠ []`), `inputsWdr`, `nWdr`,
   `committedNullifiersForMaster ks.pool ks.master [txWdr] = [nWdr]`;
4. `txWdr.1.after = fold32 ... (debitFee st ks.payer 5000) logWdr`;
5. `∃ wplan, 0 < wplan.amount.val ∧ (txWdr.1.after ks.vault).copied_lamports.val + wplan.amount.val = (st ks.vault).copied_lamports.val`. -/
theorem solanaSpecExecRunner_wdr_commits_at_H0_and_debits_vault
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (ks : PoolWitnessKeys6)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (st : PhysicalAccountState) (cWdr : TerminalCall Unit) (own : ShaHistory)
    (mWdrAcc : solana_account_info.AccountInfo)
    (hPool : cWdr.pool = ks.pool)
    (hMagic : hasTerminalMagic cWdr.data)
    (hIdx0 : Slice.index_usize cWdr.accounts 0#usize = .ok mWdrAcc)
    (hMasterKey : mWdrAcc.key = ks.master)
    (hNativeWdr : IsNativeVaultWithdrawal9 ks.pool ks.vault cWdr)
    (hWdrExec : ∃ logWdr, processTraceAt7S solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data [] =
      .ok (.Ok (), logWdr))
    (hSuccH0 : terminalCallSucceeded ks.pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true) :
    let runner := solanaSpecExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf
    let ansH0 := (ShaCall.terminal cWdr).run dc lc H0
    let res := stepTx ks.pool runner st ⟨.terminal cWdr, ansH0, own⟩
    (res.1.1.committed = true → ∀ r ∈ res.1.1.instructions,
      AdoptedRootRows ks.pool (cellBytes1 ∘ dc) cellLamports [trackedVault ks.vault]
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnvOf6 envOf r) r) →
    res.1.1.committed = true ∧
    (∀ r ∈ res.1.1.instructions, AgaveExecutesPoolEntrypointRow ks.pool (rootEnvOf6 envOf r) r) ∧
    ∃ (logWdr : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
      (rWdr : Execution21)
      (inputsWdr : pair_forest.TerminalInputsV1)
      (nWdr : NullifierWords)
      (wplan : vault.NativeWithdrawalTransferPlanV1),
      processTraceAt7S solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr) ∧
      3 ≤ logWdr.length ∧
      (∀ e, logWdr ≠ [e]) ∧
      verifierRecords logWdr ≠ [] ∧
      4 ≤ logWdr.length ∧
      pair_forest.load_terminal_inputs_v1 ks.pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputsWdr.request.public = .ok nWdr ∧
      res.1.1.instructions = [rWdr] ∧
      rWdr.RootSuccess ∧
      rWdr.pre = debitFee st ks.payer 5000 ∧
      rWdr.post = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        (debitFee st ks.payer 5000) logWdr ∧
      res.2 = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        (debitFee st ks.payer 5000) logWdr ∧
      rootNullifierForMaster ks.pool ks.master rWdr = some nWdr ∧
      committedNullifiersForMaster ks.pool ks.master [res.1] = [nWdr] ∧
      0 < wplan.amount.val ∧
      (res.2 ks.vault).copied_lamports.val + wplan.amount.val = (st ks.vault).copied_lamports.val ∧
      (res.2 ks.vault).copied_lamports.val < (st ks.vault).copied_lamports.val := by
  intro runner ansH0 res hAdopted
  have hCom : res.1.1.committed = true := by
    dsimp only [res, stepTx]
    rw [ite_eq_left ⟨hPool, hMagic⟩]
    exact hSuccH0
  have hAgave : ∀ r ∈ res.1.1.instructions, AgaveExecutesPoolEntrypointRow ks.pool (rootEnvOf6 envOf r) r :=
    solanaSpecExecRunner_agaveExec_terminal_of_solanaSpec ks.pool ks.payer rows.unsigned rows.signed
      rows.verifier rows.writePost rows.lamportPost envOf metasOf bodyOf st cWdr ansH0 own hWdrExec hCom
  obtain ⟨logWdr, hTrace⟩ := hWdrExec
  have hProc : processAt7V solanaSpec.host (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data = .ok (.Ok ()) :=
    (processAt7V_logged_iff solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data (.Ok ())).mpr ⟨logWdr, hTrace⟩
  obtain ⟨hGe3, hNeSing, hVerNe, hGe4, inputsWdr, nWdr, hLoad, hNull⟩ :=
    processTraceAt7S_withdrawal_stages rows.metas (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data
      logWdr hMagic hTrace
  have hEx : ∃ l, processTraceAt7S solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data [] = .ok (.Ok (), l) :=
    ⟨logWdr, hTrace⟩
  have hCh : Classical.choose hEx = logWdr :=
    processTraceAt7S_log_unique9 (Classical.choose_spec hEx) hTrace
  let rWdr : Execution21 :=
    .call { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ansH0, own⟩,
            data := vecOfSlice cWdr.data }
      cWdr.accounts [ks.payer] (debitFee st ks.payer 5000)
      (runner.postState st ⟨.terminal cWdr, ansH0, own⟩) res.1.1.committed
      (bodyOf st ⟨.terminal cWdr, ansH0, own⟩).toExec
  have hRootMem : rWdr ∈ res.1.1.instructions := List.mem_cons_self
  have hAdoptedR : AdoptedRootRows ks.pool (cellBytes1 ∘ dc) cellLamports [trackedVault ks.vault]
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnvOf6 envOf rWdr) rWdr :=
    hAdopted hCom rWdr hRootMem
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
  rcases hPoolRoot with ⟨ix, infos, sg, b0, a0, ok0, body0, hEqR, hProgR, hFaithR, _, hOwnerR, hDataR, hLamR, _, hRentR⟩
  dsimp only [rWdr] at hEqR
  injection hEqR with hIxEq hInfosEq hSgEq hB0Eq hA0Eq hOk0Eq hBody0Eq
  subst hIxEq; subst hInfosEq; subst hSgEq; subst hB0Eq; subst hA0Eq; subst hOk0Eq; subst hBody0Eq
  have hSliceEq : (vecOfSlice cWdr.data).slice = cWdr.data := vecOfSlice_slice cWdr.data
  have hEnvEq : rootEnvOf6 envOf rWdr = envOf cWdr.data := by
    dsimp only [rootEnvOf6, rWdr]; rw [hSliceEq]
  rw [hEnvEq] at hFaithR hRentR
  rw [hSliceEq] at hFaithR
  have hTermRoot : terminalRoot ks.pool rWdr := by
    refine ⟨hPool, ?_⟩
    change hasTerminalMagic (vecOfSlice cWdr.data).slice
    rw [hSliceEq]; exact hMagic
  have hRentTracked : ClusterRentMinAt (envOf cWdr.data) 890880 :=
    hRentR hTermRoot (trackedVault ks.vault) List.mem_cons_self
  have hNotDep : ¬ HasPoolMagic cWdr.data 65#u8 83#u8 56#u8 68#u8 := by
    intro hDep
    have hAsq := asq8_magic hMagic
    obtain ⟨s1, hs1Idx, hs1Val⟩ := hAsq
    obtain ⟨s2, hs2Idx, hs2Val⟩ := hDep
    have hEqS : s1 = s2 := Result.ok_injective (hs1Idx.symm.trans hs2Idx)
    have hEqL : [65#u8, 83#u8, 81#u8, 56#u8] = [65#u8, 83#u8, 56#u8, 68#u8] :=
      hs1Val.symm.trans (hEqS ▸ hs2Val)
    have h2 := congrArg (fun l => l[2]?) hEqL
    simp at h2
  let bdl : FaithfulPoolVaultBundleS (sp := solanaSpec) (envOf cWdr.data) ks.pool ks.vault 890880
      cWdr.accounts cWdr.data rWdr :=
    AspisE2E.PortH.RuntimeNP.bundle (AspisE2E.PortH.doubleSpendRows_toS rows) hFaithR hOwnerR hDataR hLamR hRentTracked
      (fun hDep => False.elim (hNotDep hDep))
  obtain ⟨clock, rent, rt, _, hRent, hTerm⟩ :=
    processAt7V_terminal_of_magic _ (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data hProc hMagic
  cases rt
  have hWith := (terminal_v1_to_with_hostS (sp := solanaSpec))
    solana ks.pool cWdr.accounts cWdr.data clock.slot rent () () hTerm
  obtain ⟨hNat0, hIsW0, hNoF0, hVaultKey0⟩ := hNativeWdr inputsWdr hLoad
  have hHasMagic : HasPoolMagic cWdr.data 65#u8 83#u8 81#u8 56#u8 := asq8_magic hMagic
  have hWPlanEx : ∃ (pub : _)
      (ma va da : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (wp : vault.NativeWithdrawalTransferPlanV1),
      Slice.index_usize cWdr.accounts 0#usize = .ok ma ∧
      inputsWdr.request.public = .Withdrawal pub ∧
      pair_forest.plan_pair_forest_spend_layout_v1 ks.pool cWdr.accounts inputsWdr.lane
        inputsWdr.withdrawal inputsWdr.has_fee true inputsWdr.hints = .ok (.Ok layout) ∧
      pair_forest.plan_terminal_withdrawal_v1 ks.pool cWdr.accounts ma inputsWdr.master inputsWdr.request
        layout.token_start inputsWdr.hints true rent = .ok (.Ok (some (.Native wp))) ∧
      Slice.index_usize cWdr.accounts layout.token_start = .ok va ∧
      Slice.index_usize cWdr.accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok da ∧
      va.key = ks.vault ∧
      account_write.transfer_lamports_v1 va da wp.amount = .ok (.Ok ()) := by
    rcases terminal_handler_cases_exhaustive solana solanaSpec.host ks.pool ks.vault
        cWdr.accounts cWdr.data clock.slot rent () () () () hWith with
      ⟨inputs', pub, ma, va, da, layout, wp, hLoad', hM0, _, hPub, _, _, hLay, hWPlan, hVIdx, hDIdx, hVK, hTrW⟩ |
      ⟨inputs', _, _, _, _, _, _, hLoad', _, _, _, hNotW, _, _, _, _, _, _, _⟩ |
      ⟨inputs', _, _, _, _, _, _, _, _, hLoad', _, _, _, _, hFee, _, _, _, _, _, _, _, _, _⟩ |
      ⟨inputs', pub, _, hLoad', _, hPub, _⟩ |
      ⟨inputs', layout, va, hLoad', _, hLay, hVIdx, hVNe⟩ |
      ⟨inputs', _, _, hLoad', hNotNat, _, _⟩
    · have hInEq : inputs' = inputsWdr := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
      subst hInEq
      exact ⟨pub, ma, va, da, layout, wp, hM0, hPub, hLay, hWPlan, hVIdx, hDIdx, hVK, hTrW⟩
    · have hInEq : inputs' = inputsWdr := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
      subst hInEq
      exact False.elim (Bool.false_ne_true (hNotW.symm.trans hIsW0))
    · have hInEq : inputs' = inputsWdr := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
      subst hInEq
      exact False.elim (Bool.false_ne_true (hNoF0.symm.trans hFee))
    · have hInEq : inputs' = inputsWdr := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
      subst inputs'
      have hNotW : inputsWdr.withdrawal = false :=
        load_terminal_inputs_v1_withdrawal_false_of_not_withdrawal9 ks.pool cWdr.accounts cWdr.data inputsWdr hLoad
          (fun pub' hEq => by rw [hPub] at hEq; cases hEq)
      exact False.elim (Bool.false_ne_true (hNotW.symm.trans hIsW0))
    · have hInEq : inputs' = inputsWdr := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
      subst hInEq
      exact False.elim (hVNe (hVaultKey0 layout va hLay hVIdx))
    · have hInEq : inputs' = inputsWdr := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
      subst hInEq
      exact False.elim (Bool.false_ne_true (Result.ok_injective (hNotNat.symm.trans hNat0)))
  obtain ⟨pub, ma, va, da, layout, wplan, hM0, hPub, hLay, hWPlan, hVIdx, hDIdx, hVK, hTrW⟩ := hWPlanEx
  have hPostV : rWdr.post ks.vault = rows.lamportPost va da wplan.amount rWdr.pre ks.vault :=
    faithful33_withdraw_syncS (sp := solanaSpec) (envOf cWdr.data) ks.pool ks.vault 890880
      cWdr.accounts cWdr.data rWdr hCom hProc bdl rent inputsWdr ma va da layout wplan
      hHasMagic hRent hLoad hM0 hNat0 hIsW0 hNoF0 hLay hWPlan hVIdx hDIdx hTrW hVK
  obtain ⟨va', da', dest, vbhv, wp', hWpEq, hVa', hDa', _, _, hPlanW⟩ :=
    plan_terminal_withdrawal_native_spec ks.pool cWdr.accounts ma inputsWdr.master inputsWdr.request
      layout.token_start inputsWdr.hints rent (some (.Native wplan)) pub hPub hWPlan
  have hWp : wp' = wplan := by injection hWpEq with h1; injection h1 with h2; exact h2.symm
  subst wp'
  have hVaEq : va' = va := Result.ok_injective (hVa'.symm.trans hVIdx)
  have hDaEq : da' = da := Result.ok_injective (hDa'.symm.trans hDIdx)
  subst va'; subst da'
  obtain ⟨_, _, hAmtPos, _, _, _, _, _, _, _, _, hNeVD, _, _, _, _, _, _, _, hVLam, hDLam, _, _, hAmtEq, hSubV, _, hAddLt⟩ :=
    plan_native_withdrawal_spec (pkNe_of_eqRow rows.eqRow) (pkEq_of_eqRow rows.eqRow) ks.pool ma.key
      inputsWdr.master.identity va da dest pub.amount (some vbhv) rent wplan hPlanW
  have hWplanPos : 0 < wplan.amount.val := by
    have hUnit : 0 < NATIVE_SOL_UNIT := by unfold NATIVE_SOL_UNIT; decide
    rw [hAmtEq]; exact Nat.mul_pos hAmtPos hUnit
  have hPreV : (rWdr.pre va.key).copied_lamports = wplan.vault_before :=
    faithful33_before_sync hLamR rows.hLamportsCarried _ va _ hVIdx hVLam
  have hPreD : (rWdr.pre da.key).copied_lamports = wplan.destination_before :=
    faithful33_before_sync hLamR rows.hLamportsCarried _ da _ hDIdx hDLam
  have hEff := rows.lamportBoundary va da wplan.amount rWdr.pre hNeVD
    (by rw [hPreV]; omega) (by rw [hPreD]; exact hAddLt) hTrW
  have hPreVaultLam : (rWdr.pre ks.vault).copied_lamports = (st ks.vault).copied_lamports :=
    debitFee_lamports_ne st ks.payer 5000 ks.vault ks.hPV.symm
  have hPostVaultEq : res.2 ks.vault = rWdr.post ks.vault := by
    change res.1.1.after ks.vault = rWdr.post ks.vault
    unfold Transaction21.after
    dsimp only [rWdr, Execution21.post]
    rw [hCom]
    simp only [↓reduceIte]
    rfl
  have hDebitEq : (res.2 ks.vault).copied_lamports.val + wplan.amount.val = (st ks.vault).copied_lamports.val := by
    rw [hPostVaultEq, hPostV]
    have h1 := hEff.1
    rw [hVK, hPreVaultLam] at h1
    exact h1
  have hDebitLt : (res.2 ks.vault).copied_lamports.val < (st ks.vault).copied_lamports.val := by omega
  have hRootNull : rootNullifierForMaster ks.pool ks.master rWdr = some nWdr := by
    unfold rootNullifierForMaster
    have hRM := rootMasterNullifier_of_call (pool := ks.pool)
      (ix := { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ansH0, own⟩,
               data := vecOfSlice cWdr.data })
      (infos := cWdr.accounts)
      (sg := [ks.payer]) (b := debitFee st ks.payer 5000)
      (a := runner.postState st ⟨.terminal cWdr, ansH0, own⟩)
      (s := res.1.1.committed) (body := (bodyOf st ⟨.terminal cWdr, ansH0, own⟩).toExec)
      hPool hIdx0 (by rw [vecOfSlice_slice]; exact hLoad) hNull
    rw [hRM, hMasterKey]; simp
  refine ⟨hCom, hAgave, logWdr, rWdr, inputsWdr, nWdr, wplan, hTrace, hGe3, hNeSing, hVerNe, hGe4,
    hLoad, hNull, rfl, hCom, rfl, ?_, ?_, hRootNull, ?_, hWplanPos, hDebitEq, hDebitLt⟩
  · dsimp only [rWdr, Execution21.post, runner, solanaSpecExecRunner]
    rw [hCom]; simp only [hPool, ↓reduceIte, dite_eq_left hEx, hCh]
  · dsimp only [res, stepTx, Transaction21.after, runner, solanaSpecExecRunner]
    have hCom' : (if cWdr.pool = ks.pool ∧ hasTerminalMagic cWdr.data then terminalCallSucceeded ks.pool cWdr ansH0
        else if cWdr.pool = ks.pool then
          decide (∃ log, processTraceAt7S solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data [] = .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]
  · unfold committedNullifiersForMaster AspisSequenceInvariants.Multi.committedNullifiersMulti
      AspisSequenceInvariants.Multi.rootsNullifiers
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hCom]; simp only [↓reduceIte]
    dsimp only [res, stepTx, runner, solanaSpecExecRunner]
    simp only [List.filterMap_cons, List.filterMap_nil]
    have hRN := hRootNull
    dsimp only [rWdr, res, stepTx, runner, solanaSpecExecRunner] at hRN
    rw [hRN]

/-- **Round 3 (`cDbl`, double-spend of `nWdr`): rejection DERIVED from `Nodup` at `H0`** (even
without assuming marker failure). -/
theorem solanaSpecExecRunner_double_spend_rejected_of_nodup
    (ks : PoolWitnessKeys6)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (txInit txDep txWdr txUnearned : ObservedTransaction13)
    (st : PhysicalAccountState) (cDbl : TerminalCall Unit)
    (ans : (ShaCall.terminal cDbl).Answer) (own : ShaHistory)
    (mDblAcc : solana_account_info.AccountInfo)
    (inputsDbl : pair_forest.TerminalInputsV1)
    (nWdr : NullifierWords)
    (hDblPool : cDbl.pool = ks.pool)
    (hDblIdx0 : Slice.index_usize cDbl.accounts 0#usize = .ok mDblAcc)
    (hDblMaster : mDblAcc.key = ks.master)
    (hDblLoad : pair_forest.load_terminal_inputs_v1 ks.pool cDbl.accounts cDbl.data = .ok (.Ok inputsDbl))
    (hDblNull : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputsDbl.request.public = .ok nWdr)
    (hWdrNull : committedNullifiersForMaster ks.pool ks.master [txWdr] = [nWdr]) :
    let runner := solanaSpecExecRunner ks.pool ks.payer u s v w lp envOf metasOf bodyOf
    let resDbl := stepTx ks.pool runner st ⟨.terminal cDbl, ans, own⟩
    (committedNullifiersForMaster ks.pool ks.master [txInit, txDep, txWdr, resDbl.1, txUnearned]).Nodup →
    resDbl.1.1.committed = false ∧
    resDbl.2 = debitFee st ks.payer 5000 ∧
    (resDbl.2 ks.vault).copied_lamports = (st ks.vault).copied_lamports := by
  intro runner resDbl hNodup
  have hComFalse : resDbl.1.1.committed = false := by
    by_contra hNotF
    have hComT : resDbl.1.1.committed = true := by
      cases hB : resDbl.1.1.committed with
      | true => rfl
      | false => exact absurd hB hNotF
    have hRootDbl : rootNullifierForMaster ks.pool ks.master
        (.call { program_id := cDbl.pool, accounts := metasOf st ⟨.terminal cDbl, ans, own⟩,
                 data := vecOfSlice cDbl.data }
          cDbl.accounts [ks.payer] (debitFee st ks.payer 5000)
          (runner.postState st ⟨.terminal cDbl, ans, own⟩) resDbl.1.1.committed
          (bodyOf st ⟨.terminal cDbl, ans, own⟩).toExec) = some nWdr := by
      unfold rootNullifierForMaster
      have hRM := rootMasterNullifier_of_call (pool := ks.pool)
        (ix := { program_id := cDbl.pool, accounts := metasOf st ⟨.terminal cDbl, ans, own⟩,
                 data := vecOfSlice cDbl.data })
        (infos := cDbl.accounts)
        (sg := [ks.payer]) (b := debitFee st ks.payer 5000)
        (a := runner.postState st ⟨.terminal cDbl, ans, own⟩)
        (s := resDbl.1.1.committed) (body := (bodyOf st ⟨.terminal cDbl, ans, own⟩).toExec)
        hDblPool hDblIdx0 (by rw [vecOfSlice_slice]; exact hDblLoad) hDblNull
      rw [hRM, hDblMaster]; simp
    have hDblList : committedNullifiersForMaster ks.pool ks.master [resDbl.1] = [nWdr] := by
      unfold committedNullifiersForMaster AspisSequenceInvariants.Multi.committedNullifiersMulti
        AspisSequenceInvariants.Multi.rootsNullifiers
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hComT]; simp only [↓reduceIte]
      dsimp only [resDbl, stepTx, runner, solanaSpecExecRunner]
      simp only [List.filterMap_cons, List.filterMap_nil]
      have hRN := hRootDbl
      dsimp only [resDbl, stepTx, runner, solanaSpecExecRunner] at hRN
      rw [hRN]
    have hSplit :
        committedNullifiersForMaster ks.pool ks.master [txInit, txDep, txWdr, resDbl.1, txUnearned] =
        committedNullifiersForMaster ks.pool ks.master [txInit, txDep] ++
        (committedNullifiersForMaster ks.pool ks.master [txWdr] ++
         (committedNullifiersForMaster ks.pool ks.master [resDbl.1] ++
          committedNullifiersForMaster ks.pool ks.master [txUnearned])) := by
      unfold committedNullifiersForMaster AspisSequenceInvariants.Multi.committedNullifiersMulti
      simp [List.append_assoc]
    rw [hSplit, hWdrNull, hDblList] at hNodup
    have hSub : ([nWdr] ++ ([nWdr] ++ committedNullifiersForMaster ks.pool ks.master [txUnearned])).Nodup :=
      (List.nodup_append.mp hNodup).2.1
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, true_or, not_true_eq_false, false_and] at hSub
  have hAfter : resDbl.2 = debitFee st ks.payer 5000 := by
    change resDbl.1.1.after = debitFee st ks.payer 5000
    unfold Transaction21.after
    rw [hComFalse]; rfl
  refine ⟨hComFalse, hAfter, ?_⟩
  rw [hAfter]
  exact debitFee_lamports_ne st ks.payer 5000 ks.vault ks.hPV.symm

/-! ## 4. Genuine Multi-Account Unearned Attempt Reaching the Verifier and Rejected There (Item 4) -/

private theorem fail_ne_ok_v9 {α : Type} {e : Error} {x : α} (h : Result.fail e = .ok x) : False := by
  have he := congrArg Result.match h
  simp at he

private theorem div_ne_ok_v9 {α : Type} {x : α} (h : Result.div = .ok x) : False := by
  have he := congrArg Result.match h
  simp at he

private theorem trace_bind_inv_v9 {α β : Type}
    (digest : Parts → Result DigestBytes) {m : Trace α} {k : α → Trace β} {y : β}
    (h : outcome digest (Trace.bind m k) = .ok y) :
    ∃ a, outcome digest m = .ok a ∧ outcome digest (k a) = .ok y := by
  rw [outcome_bind] at h
  exact AspisRefine.Pool.bind_ok_inv _ _ _ h

private theorem outcome_pure_ok_inv_v9 {α : Type}
    (digest : Parts → Result DigestBytes) {x y : α}
    (h : outcome digest (Trace.lift (.ok x)) = .ok y) : x = y := by
  rw [outcome_lift] at h
  exact Result.ok_injective h

private theorem prepareTrace32Reads_extracts_layout_v9 {R : Type}
    (digest : Parts → Result DigestBytes)
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (runtime runtime1 : R) (initial l1 : List (Entry32 R))
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (wplan fplan : Option pair_forest.TerminalWithdrawalPlanV1)
    (created : Option Usize)
    (hPrep : outcome digest (prepareTrace32Reads inst pool accounts inputs rent runtime initial) =
      .ok ((.Ok (layout, ready, wplan, fplan, created), runtime1), l1)) :
    ∃ is_native : Bool,
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane
        inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok layout) := by
  unfold prepareTrace32Reads at hPrep
  rw [outcome_bind] at hPrep
  obtain ⟨⟨rOut, after, calls⟩, hOut0, hLift⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hPrep
  rw [outcome_lift] at hLift
  have hPair := Result.ok_injective hLift
  have hROut : rOut = .Ok (layout, ready, wplan, fplan, created) := congrArg (fun x => x.1.1) hPair
  subst hROut
  unfold prepareTerminal at hOut0
  simp only [Bind.bind, Pure.pure] at hOut0
  obtain ⟨ai, _, hOut1⟩ := trace_bind_inv_v9 digest hOut0
  obtain ⟨is_native, hNat, hOut2⟩ := trace_bind_inv_v9 digest hOut1
  rw [outcome_lift] at hNat
  obtain ⟨rLay, hLay, hOut3⟩ := trace_bind_inv_v9 digest hOut2
  rw [outcome_lift] at hLay
  obtain ⟨cfLay, hCfLay, hOut4⟩ := trace_bind_inv_v9 digest hOut3
  rw [outcome_lift] at hCfLay
  cases cfLay with
  | Break _ =>
    obtain ⟨rErr, hErr, hEnd⟩ := trace_bind_inv_v9 digest hOut4
    rw [outcome_lift] at hErr
    have hOk : rErr = .Ok (layout, ready, wplan, fplan, created) := congrArg Prod.fst (outcome_pure_ok_inv_v9 digest hEnd)
    subst hOk
    exact False.elim (from_residual_ne_ok9 _ _ _ hErr)
  | Continue val =>
    have hRLayOk : rLay = .Ok val := by
      cases rLay with
      | Ok v => simp [core.result.Result.Insts.CoreOpsTry.branch] at hCfLay; rw [hCfLay]
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hCfLay
    subst hRLayOk
    have hValEq : val = layout := by
      obtain ⟨_, _, h1⟩ := trace_bind_inv_v9 digest hOut4
      obtain ⟨_, _, h2⟩ := trace_bind_inv_v9 digest h1
      obtain ⟨_, _, h3⟩ := trace_bind_inv_v9 digest h2
      obtain ⟨cf1, _, h4⟩ := trace_bind_inv_v9 digest h3
      cases cf1 with
      | Break _ =>
        obtain ⟨rErr, hErr, hEnd⟩ := trace_bind_inv_v9 digest h4
        rw [outcome_lift] at hErr
        have hOk : rErr = .Ok (layout, ready, wplan, fplan, created) := congrArg Prod.fst (outcome_pure_ok_inv_v9 digest hEnd)
        subst hOk; exact False.elim (from_residual_ne_ok9 _ _ _ hErr)
      | Continue _ =>
        obtain ⟨_, _, h5⟩ := trace_bind_inv_v9 digest h4
        obtain ⟨_, _, h6⟩ := trace_bind_inv_v9 digest h5
        obtain ⟨cf2, _, h7⟩ := trace_bind_inv_v9 digest h6
        cases cf2 with
        | Break _ =>
          obtain ⟨rErr, hErr, hEnd⟩ := trace_bind_inv_v9 digest h7
          rw [outcome_lift] at hErr
          have hOk : rErr = .Ok (layout, ready, wplan, fplan, created) := congrArg Prod.fst (outcome_pure_ok_inv_v9 digest hEnd)
          subst hOk; exact False.elim (from_residual_ne_ok9 _ _ _ hErr)
        | Continue _ =>
          obtain ⟨_, _, h8⟩ := trace_bind_inv_v9 digest h7
          obtain ⟨_, _, h9⟩ := trace_bind_inv_v9 digest h8
          obtain ⟨_, _, h10⟩ := trace_bind_inv_v9 digest h9
          obtain ⟨_, _, h11⟩ := trace_bind_inv_v9 digest h10
          obtain ⟨_, _, h12⟩ := trace_bind_inv_v9 digest h11
          obtain ⟨cf3, _, h13⟩ := trace_bind_inv_v9 digest h12
          cases cf3 with
          | Break _ =>
            obtain ⟨rErr, hErr, hEnd⟩ := trace_bind_inv_v9 digest h13
            rw [outcome_lift] at hErr
            have hOk : rErr = .Ok (layout, ready, wplan, fplan, created) := congrArg Prod.fst (outcome_pure_ok_inv_v9 digest hEnd)
            subst hOk; exact False.elim (from_residual_ne_ok9 _ _ _ hErr)
          | Continue _ =>
            obtain ⟨_, _, h14⟩ := trace_bind_inv_v9 digest h13
            obtain ⟨cf4, _, h15⟩ := trace_bind_inv_v9 digest h14
            cases cf4 with
            | Break _ =>
              obtain ⟨rErr, hErr, hEnd⟩ := trace_bind_inv_v9 digest h15
              rw [outcome_lift] at hErr
              have hOk : rErr = .Ok (layout, ready, wplan, fplan, created) := congrArg Prod.fst (outcome_pure_ok_inv_v9 digest hEnd)
              subst hOk; exact False.elim (from_residual_ne_ok9 _ _ _ hErr)
            | Continue _ =>
              obtain ⟨_, _, h16⟩ := trace_bind_inv_v9 digest h15
              obtain ⟨cf5, _, h17⟩ := trace_bind_inv_v9 digest h16
              cases cf5 with
              | Break _ =>
                obtain ⟨rErr, hErr, hEnd⟩ := trace_bind_inv_v9 digest h17
                rw [outcome_lift] at hErr
                have hOk : rErr = .Ok (layout, ready, wplan, fplan, created) := congrArg Prod.fst (outcome_pure_ok_inv_v9 digest hEnd)
                subst hOk; exact False.elim (from_residual_ne_ok9 _ _ _ hErr)
              | Continue _ =>
                obtain ⟨_, _, h18⟩ := trace_bind_inv_v9 digest h17
                obtain ⟨_, _, h19⟩ := trace_bind_inv_v9 digest h18
                obtain ⟨_, _, h20⟩ := trace_bind_inv_v9 digest h19
                obtain ⟨_, _, h21⟩ := trace_bind_inv_v9 digest h20
                obtain ⟨cf6, _, h22⟩ := trace_bind_inv_v9 digest h21
                cases cf6 with
                | Break _ =>
                  obtain ⟨rErr, hErr, hEnd⟩ := trace_bind_inv_v9 digest h22
                  rw [outcome_lift] at hErr
                  have hOk : rErr = .Ok (layout, ready, wplan, fplan, created) := congrArg Prod.fst (outcome_pure_ok_inv_v9 digest hEnd)
                  subst hOk; exact False.elim (from_residual_ne_ok9 _ _ _ hErr)
                | Continue _ =>
                  have hOk := congrArg Prod.fst (outcome_pure_ok_inv_v9 digest h22)
                  have hEqT := core.result.Result.Ok.inj hOk
                  exact congrArg (fun x => x.1) hEqT
    subst hValEq
    exact ⟨is_native, hNat, hLay⟩

/-- Any accepting `terminalCallSucceeded` run extracts `load_terminal_inputs_v1`,
`is_native_sol_identity_v1`, `plan_pair_forest_spend_layout_v1`, and `verify_terminal_v1`. -/
theorem terminalCallSucceeded_extracts_verify_v9
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool : solana_pubkey.Pubkey) (c : TerminalCall Unit)
    (hSucc : terminalCallSucceeded pool c ((ShaCall.terminal c).run dc lc H) = true) :
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (is_native : Bool)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (verified : pair_forest.TerminalVerifiedV1),
      pair_forest.load_terminal_inputs_v1 pool c.accounts c.data = .ok (.Ok inputs) ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool c.accounts inputs.lane
        inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok layout) ∧
      pair_forest.verify_terminal_v1 (oracleSpec dc lc H).host pool c.accounts inputs layout c.slot () =
        .ok (.Ok verified, ()) := by
  unfold terminalCallSucceeded at hSucc
  obtain ⟨hInst, hPool, hInit, hAns⟩ := of_decide_eq_true hSucc
  have hRun : ∃ out, (ShaCall.terminal c).run dc lc H = .ok ((.Ok (), (), ()), out) := by
    cases hOpt : answer ((ShaCall.terminal c).run dc lc H) with
    | none => rw [hOpt] at hAns; cases hAns
    | some p =>
      rw [hOpt] at hAns
      rcases p with ⟨⟨res, rt, host⟩, out⟩
      cases res with
      | Err _ => cases hAns
      | Ok u =>
        cases u; cases rt; cases host
        exact ⟨out, (answer_eq _ ((core.result.Result.Ok (), (), ()), out)).mp hOpt⟩
  obtain ⟨out, hRunEq⟩ := hRun
  change terminalWithDigest (sharedDigest H) (oracleSpec dc lc H)
      c.inst c.pool c.accounts c.data c.slot c.rent c.runtime c.host c.initial =
      .ok ((.Ok (), (), ()), out) at hRunEq
  rw [hInst, hPool, hInit] at hRunEq
  have trace : terminalWithDigest (sharedDigest H) (oracleSpec dc lc H)
      solana pool c.accounts c.data c.slot c.rent () () [] = .ok ((.Ok (), (), ()), out) := by
    cases c.runtime; cases c.host; exact hRunEq
  have raw := trace
  unfold terminalWithDigest at raw
  obtain ⟨loaded, hLoad, raw⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ raw
  cases loaded with
  | Err err =>
    cases Result.ok_injective (show Result.ok ((.Err err, (), ()), ([] : List (Entry32 Unit))) =
      Result.ok ((core.result.Result.Ok (), (), ()), out) from raw)
  | Ok inputs =>
    obtain ⟨⟨⟨prep, rt⟩, l1⟩, hp, later⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ raw
    obtain ⟨⟨⟨status, rt', host⟩, l2⟩, hvp, final⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ later
    obtain ⟨prepared, checked, hp', hvp', _, _⟩ :=
      terminalWithDigest_loaded_returns dc lc H solana pool c.accounts c.data inputs c.slot c.rent
        () () [] out _ hLoad trace
    have eqp := Result.ok_injective (hp'.symm.trans hp)
    subst prepared
    have eqv := Result.ok_injective (hvp'.symm.trans hvp)
    subst checked
    cases prep with
    | Err err =>
      change Result.ok ((core.result.Result.Err err, rt', host), l2) =
        Result.ok ((core.result.Result.Ok (), (), ()), out) at final
      cases Result.ok_injective final
    | Ok fields =>
      rcases fields with ⟨layout, ready, plan, fp, created⟩
      cases status with
      | Err err =>
        change plain32 (Result.ok (core.result.Result.Err err, rt', host)) l2 =
          Result.ok ((core.result.Result.Ok (), (), ()), out) at final
        simp only [plain32, Aeneas.Std.bind_ok] at final
        cases Result.ok_injective final
      | Ok verVal =>
        unfold verifyPrepared at hvp'
        dsimp only at hvp'
        obtain ⟨⟨⟨status', host'⟩, log'⟩, hVerTr, hRest⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hvp'
        have same : ((status', rt, host'), log') = ((.Ok verVal, rt', host), l2) :=
          Result.ok_injective hRest
        have hStEq : status' = .Ok verVal := congrArg (fun x => x.1.1) same
        subst hStEq
        have hVerSim : pair_forest.verify_terminal_v1 (oracleSpec dc lc H).host
            pool c.accounts inputs layout c.slot () = .ok (.Ok verVal, host') := by
          obtain ⟨log30, hVer30, _⟩ := liftTrace30_inv _ l1 log' _ hVerTr
          have hs := verifyTrace_simulationS (sp := oracleSpec dc lc H) (R := Unit)
            pool c.accounts inputs layout c.slot () []
          unfold Projects at hs
          rw [hVer30, bind_ok] at hs
          exact hs.symm
        cases host'
        obtain ⟨is_native, hNat, hLay⟩ :=
          prepareTrace32Reads_extracts_layout_v9 (sharedDigest H) solana pool c.accounts inputs
            c.rent () rt [] l1 layout ready plan fp created hp'
        exact ⟨inputs, is_native, layout, verVal, hLoad, hNat, hLay, hVerSim⟩

/-- **Symbolic verifier rejection for any forged 55,815-byte proof whose byte 0 is `0#u8 ≠ 'A'`**:
proves `parse_packed_shape proof = .ok (.Err .Parse)` and therefore
`verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () = .ok (.Err .Parse)` for EVERY `H`
with zero kernel reduction of the 55,815 bytes. -/
theorem forged_proof_rejected_by_verify_unobserved
    (H : Bytes → State)
    (pub : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8)
    (hLen : proof.val.length = 55815)
    (hByte0 : proof.val[0]? = some 0#u8) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape proof =
      .ok (.Err AspisX1.aspis_r1_cost_probe.verifier.Error.Parse) ∧
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () =
      .ok (.Err AspisX1.aspis_r1_cost_probe.verifier.Error.Parse) := by
  have hParse : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape proof =
      .ok (.Err AspisX1.aspis_r1_cost_probe.verifier.Error.Parse) := by
    unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape
    rw [AspisRefine.Parser.packed_proof_bytes, bind_ok]
    have hEqLen : (Slice.len proof != 55815#usize) = false := by
      have : Slice.len proof = 55815#usize := UScalar.eq_of_val_eq (by simpa [Slice.len] using hLen)
      simp [this]
    rw [hEqLen]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hTake8 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        proof { «end» := 8#usize } = .ok (Slice.from (proof.val.take 8) (by simp [hLen]; scalar_tac)) := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
        UScalar.ofNatCore_val_eq]
      have h8 : 8 ≤ proof.length := by change 8 ≤ proof.val.length; omega
      rw [ite_eq_left h8]
      rfl
    rw [hTake8, bind_ok]
    simp only [Aeneas.Std.lift, bind_ok]
    have hNeMagic : core.cmp.impls.PartialEqShared.ne
        (AspisX1.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
        (Slice.from (proof.val.take 8) (by simp [hLen]; scalar_tac))
        (Array.to_slice AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.MAGIC) = .ok true := by
      have hEqFn : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8
          (Slice.from (proof.val.take 8) (by simp [hLen]; scalar_tac))
          (Array.to_slice AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.MAGIC) = .ok false := by
        simp only [core.slice.cmp.PartialEqSlice.eq, Slice.length, Slice.from_val, Array.to_slice,
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.MAGIC]
        cases hP : proof.val with
        | nil => simp [hP] at hByte0
        | cons b0 rest =>
          simp only [hP, List.getElem?_cons_zero, Option.some.injEq] at hByte0
          subst hByte0
          have hLenTake : (List.take 8 (0#u8 :: rest)).length = 8 := by
            rw [← hP]; simp [hLen]
          rw [hLenTake]
          simp only [List.take, List.zip, List.zipWith_cons_cons, List.allM_cons,
            liftFun2, core.cmp.impls.PartialEqU8.ne,
            Array.make_val, List.length_cons, List.length_nil, ↓reduceIte]
          change (do
            let __do_lift ← (do let b ← ok (decide ¬0#u8 = 65#u8); ok (decide ¬b = true))
            if __do_lift = true then _ else pure false) = ok false
          simp only [bind_ok]
          have h065 : decide (¬(0#u8 = 65#u8)) = true := by decide
          rw [h065]
          rfl
      simp [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default, hEqFn]
    rw [hNeMagic, bind_ok]
    simp only [↓reduceIte]
  refine ⟨hParse, ?_⟩
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked
  rw [hParse, bind_ok]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- **Genuine multi-account unearned attempt reaching the verifier and rejected there (`GenuineUnearnedAttemptV9`)**:
replaces V8's 1-account 4-byte `"ASQ8"` parser stub (`AuditB8Indep.cUnearned8_rejected_at_account_count_before_verifier`)
with a genuine multi-account `ASQ8` call that:
1. has `3 ≤ cU.accounts.val.length` (multi-account, not a 1-account stub);
2. passes `load_terminal_inputs_v1` (`= .ok (.Ok inputsU)`);
3. passes `is_native_sol_identity_v1` and `plan_pair_forest_spend_layout_v1` (`= .ok (.Ok layoutU)`);
4. reaches the verifier CPI (`verifyTrace32_cut` produces `.call ixU infosU nextU` with owned
   snapshot `(ownedU, clockU)`) and passes all `Stage2.entry` account/statement/length checks
   down to `verifier.candidate.one_tx.verify_unobserved (dig H) pubU proofU ()`;
5. supplies a forged 55,815-byte proof `proofU` (`proofU.val[0]? = some 0#u8`) that is **provably
   rejected inside `verify_unobserved`** for every oracle `H`! -/
structure GenuineUnearnedAttemptV9 (dc : DataCells) (lc : LamportCells)
    (pool : solana_pubkey.Pubkey) (cU : TerminalCall Unit) : Type where
  hPool : cU.pool = pool
  hMagic : hasTerminalMagic cU.data
  hMultiAcc : 3 ≤ cU.accounts.val.length
  inputsU : pair_forest.TerminalInputsV1
  is_nativeU : Bool
  layoutU : pair_forest.PairForestSpendLayoutV1
  hLoad : pair_forest.load_terminal_inputs_v1 pool cU.accounts cU.data = .ok (.Ok inputsU)
  hNat : vault.is_native_sol_identity_v1 inputsU.master.identity = .ok is_nativeU
  hLay : pair_forest.plan_pair_forest_spend_layout_v1 pool cU.accounts inputsU.lane
    inputsU.withdrawal inputsU.has_fee is_nativeU inputsU.hints = .ok (.Ok layoutU)
  ixU : solana_instruction.Instruction
  infosU : Slice solana_account_info.AccountInfo
  nextU : AspisE2E.PortH.Night.Sha.Reply →
    Result ((core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError × Unit) ×
      List (Entry32 Unit))
  hCut : ∀ (sp : TerminalSpec),
    verifyTrace32S sp pool cU.accounts inputsU layoutU cU.slot () [] =
      (VerifierCut.call ixU infosU nextU).run sp.vr
  ownedU : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount
  clockU : core.result.Result U64 AspisX1.solana_program_error.ProgramError
  hSnap : paymentOwnedEntry (paymentCpiEntry dc lc infosU) = .ok (ownedU, clockU)
  -- `Stage2.entry` reaches `verify_unobserved` with a forged 55,815-byte proof `proofU` (`proofU[0] = 0#u8`):
  stmtU : AspisRefine.Stage2.Statement
  pubU : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public
  proofU : Slice U8
  hStage2Reaches : ∀ (H : Bytes → State),
    AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (dig H))
      ixU.program_id ownedU ixU.data.slice clockU =
    AspisRefine.Stage2.finish (dig H) stmtU pubU proofU
  hProofLen : proofU.val.length = 55815
  hProofBadMagic : proofU.val[0]? = some 0#u8

/-- **Proved verifier-stage rejection of `GenuineUnearnedAttemptV9` across ALL oracles `H`**:
from `GenuineUnearnedAttemptV9`, proves:
1. `Stage2.entry (Stage2.finish (dig H)) ... = .ok (.Err _)` (rejected inside `verify_unobserved`) for EVERY `H`;
2. `terminalCallSucceeded ks.pool cU ((ShaCall.terminal cU).run dc lc H) = false` for EVERY `H`;
3. `txUnearned.1.committed = false`, `res.2 = debitFee st ks.payer 5000`, and unchanged `ks.vault`
   lamports under `solanaSpecExecRunner` for EVERY `H`! -/
theorem genuine_unearned_rejected_at_verifier
    (dc : DataCells) (lc : LamportCells)
    (ks : PoolWitnessKeys6)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (cU : TerminalCall Unit)
    (hG : GenuineUnearnedAttemptV9 dc lc ks.pool cU)
    (st : PhysicalAccountState) (H : Bytes → State) (own : ShaHistory) :
    let runner := solanaSpecExecRunner ks.pool ks.payer u s v w lp envOf metasOf bodyOf
    let res := stepTx ks.pool runner st ⟨.terminal cU, (ShaCall.terminal cU).run dc lc H, own⟩
    3 ≤ cU.accounts.val.length ∧
    (∃ inputs, pair_forest.load_terminal_inputs_v1 ks.pool cU.accounts cU.data = .ok (.Ok inputs)) ∧
    (∀ rOk, AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (dig H))
        hG.ixU.program_id hG.ownedU hG.ixU.data.slice hG.clockU ≠ .ok (.Ok rOk)) ∧
    (AspisX1.error .Parse = .ok .InvalidInstructionData →
      AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (dig H))
        hG.ixU.program_id hG.ownedU hG.ixU.data.slice hG.clockU = .ok (.Err .InvalidInstructionData)) ∧
    terminalCallSucceeded ks.pool cU ((ShaCall.terminal cU).run dc lc H) = false ∧
    res.1.1.committed = false ∧
    res.2 = debitFee st ks.payer 5000 ∧
    (res.2 ks.vault).copied_lamports = (st ks.vault).copied_lamports := by
  intro runner res
  have hVerRej := (forged_proof_rejected_by_verify_unobserved H hG.pubU hG.proofU hG.hProofLen hG.hProofBadMagic).2
  have hStageShape :
      AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (dig H))
        hG.ixU.program_id hG.ownedU hG.ixU.data.slice hG.clockU =
      (do
        let mapped ← AspisX1.error .Parse
        .ok (.Err mapped)) := by
    rw [hG.hStage2Reaches H]
    unfold AspisRefine.Stage2.finish
    rw [hVerRej, bind_ok]
    simp only [core.result.Result.map_err,
      AspisX1.P.Insts.CoreOpsFunctionFnOnceTupleErrorProgramError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    rcases AspisE2E.PoolCostF.result_trichotomy (AspisX1.error .Parse) with ⟨e, hE⟩ | ⟨f, hE⟩ | hE <;>
      simp [hE, bind_ok, bind_fail, bind_div]
  have hStageNotOk : ∀ rOk, AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (dig H))
      hG.ixU.program_id hG.ownedU hG.ixU.data.slice hG.clockU ≠ .ok (.Ok rOk) := by
    intro rOk hEq
    rw [hStageShape] at hEq
    obtain ⟨mapped, _, hErrOk⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hEq
    cases Result.ok_injective hErrOk
  have hStageErrOfLog : AspisX1.error .Parse = .ok .InvalidInstructionData →
      AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (dig H))
        hG.ixU.program_id hG.ownedU hG.ixU.data.slice hG.clockU = .ok (.Err .InvalidInstructionData) := by
    intro hErr
    rw [hStageShape, hErr, bind_ok]
  have hTermFalse : terminalCallSucceeded ks.pool cU ((ShaCall.terminal cU).run dc lc H) = false := by
    by_contra hNotF
    have hT : terminalCallSucceeded ks.pool cU ((ShaCall.terminal cU).run dc lc H) = true := by
      cases hB : terminalCallSucceeded ks.pool cU ((ShaCall.terminal cU).run dc lc H) with
      | true => rfl
      | false => exact absurd hB hNotF
    obtain ⟨inputsH, is_nativeH, layoutH, verH, hLoadH, hNatH, hLayH, hVerH⟩ :=
      terminalCallSucceeded_extracts_verify_v9 dc lc H ks.pool cU hT
    have hInEq : inputsH = hG.inputsU := core.result.Result.Ok.inj (Result.ok_injective (hLoadH.symm.trans hG.hLoad))
    subst inputsH
    have hNatEq : is_nativeH = hG.is_nativeU := Result.ok_injective (hNatH.symm.trans hG.hNat)
    subst is_nativeH
    have hLayEq : layoutH = hG.layoutU := core.result.Result.Ok.inj (Result.ok_injective (hLayH.symm.trans hG.hLay))
    subst layoutH
    have hSim := verifyTrace_simulationS (sp := oracleSpec dc lc H) (R := Unit)
      ks.pool cU.accounts hG.inputsU hG.layoutU cU.slot () []
    have hLogged : ∃ log : List (Entry32 Unit),
        verifyTrace32S (oracleSpec dc lc H) ks.pool cU.accounts hG.inputsU hG.layoutU cU.slot () [] =
          .ok ((.Ok verH, ()), log) := by
      unfold verifyTrace32S liftTrace30
      rcases AspisE2E.PoolCostF.result_trichotomy
          (verifyTraceS (sp := oracleSpec dc lc H) (R := Unit)
            ks.pool cU.accounts hG.inputsU hG.layoutU cU.slot () []) with
        ⟨⟨resPair, log30⟩, hTr30⟩ | ⟨e, hTr30⟩ | hTr30
      · unfold Projects at hSim; rw [hTr30, bind_ok] at hSim
        have hEq : resPair = (.Ok verH, ()) := Result.ok_injective (hSim.trans hVerH)
        subst hEq
        exact ⟨log30.map liftEntry30, by simp [hTr30, bind_ok]⟩
      · unfold Projects at hSim; rw [hTr30, bind_fail] at hSim
        exact False.elim (fail_ne_ok_v9 (hSim.trans hVerH))
      · unfold Projects at hSim; rw [hTr30, bind_div] at hSim
        exact False.elim (div_ne_ok_v9 (hSim.trans hVerH))
    obtain ⟨log, hLog⟩ := hLogged
    have hCutH := hG.hCut (oracleSpec dc lc H)
    rw [hLog] at hCutH
    have hRunH : (VerifierCut.call hG.ixU hG.infosU hG.nextU).run (oracleSpec dc lc H).vr =
        .ok ((.Ok verH, ()), log) := hCutH.symm
    dsimp only [VerifierCut.run] at hRunH
    obtain ⟨rCall, hCallH, hNextH⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRunH
    dsimp only [oracleSpec, AspisE2E.NativeJoin.oracleVerifierRuntime] at hCallH
    obtain ⟨pH, hpH, hCallH⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCallH
    have hpEq : pH = (hG.ownedU, hG.clockU) := Result.ok_injective (hpH.symm.trans hG.hSnap)
    subst hpEq
    obtain ⟨rStage, hStage, hMatch⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCallH
    cases rStage with
    | Ok rOk => exact False.elim (hStageNotOk rOk hStage)
    | Err errStage =>
      have hErrCall : rCall = (.Err AspisX2.solana_program_error.ProgramError.InvalidInstructionData, ()) :=
        (Result.ok_injective hMatch).symm
      subst hErrCall
      let errSpec : TerminalSpec :=
        ⟨⟨fun _ _ _ => .ok (.Err AspisX2.solana_program_error.ProgramError.InvalidInstructionData, ())⟩,
         fun v _ => .ok v⟩
      have hErrLog : verifyTrace32S errSpec ks.pool cU.accounts hG.inputsU hG.layoutU cU.slot () [] =
          .ok ((.Ok verH, ()), log) := by
        have hH := hG.hCut errSpec
        rw [hH]
        dsimp only [VerifierCut.run, errSpec]
        rw [bind_ok]
        exact hNextH
      have hSimErr := verifyTrace_simulationS (sp := errSpec) (R := Unit)
        ks.pool cU.accounts hG.inputsU hG.layoutU cU.slot () []
      obtain ⟨log30, hTr30, _⟩ := liftTrace30_inv _ [] log _ hErrLog
      unfold Projects at hSimErr
      rw [hTr30, bind_ok] at hSimErr
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hHost, _, _⟩ :=
        AspisRefine.Pool.verify_terminal_calls errSpec.host ks.pool cU.accounts hG.inputsU hG.layoutU
          cU.slot () () verH hSimErr.symm
      dsimp only [TerminalSpec.host] at hHost
      obtain ⟨rDisp, hDisp, hHostRet⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hHost
      have hrDispEq : rDisp = .Ok _ := congrArg Prod.fst (Result.ok_injective hHostRet)
      rw [hrDispEq] at hDisp
      unfold dispatchReadonlyS at hDisp
      obtain ⟨rPlan, _, hDisp⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDisp
      obtain ⟨cfP, _, hDisp⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDisp
      cases cfP with
      | Break _ => exact False.elim (from_residual_ne_ok9 _ _ _ hDisp)
      | Continue plan0 =>
        obtain ⟨⟨rInv, _⟩, hInv, hDisp⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDisp
        have hInvEq : rInv = .Ok _ := Result.ok_injective hDisp
        rw [hInvEq] at hInv
        obtain ⟨_, _, _, _, _, hCallErr, _⟩ :=
          AspisRefine.Pool.runtime_acceptance_call errSpec.vr plan0 _ _ _ _ _ _ _ () () _ hInv
        cases Result.ok_injective hCallErr
  have hComFalse : res.1.1.committed = false := by
    dsimp only [res, stepTx]
    rw [ite_eq_left ⟨hG.hPool, hG.hMagic⟩]
    exact hTermFalse
  have hAfter : res.2 = debitFee st ks.payer 5000 := by
    change res.1.1.after = debitFee st ks.payer 5000
    unfold Transaction21.after
    rw [hComFalse]; rfl
  refine ⟨hG.hMultiAcc, ⟨hG.inputsU, hG.hLoad⟩, hStageNotOk, hStageErrOfLog, hTermFalse, hComFalse, hAfter, ?_⟩
  rw [hAfter]
  exact debitFee_lamports_ne st ks.payer 5000 ks.vault ks.hPV.symm

/-! ## 5. Full Completeness-Row Consumption Check -/

/-- **Full witness-only completeness-row consumption check**:
every single one of the 28 rows in `CompletenessRows20261217` is actively consumed to derive a
concrete verifier or Pool execution obligation (zero unused rows). -/
theorem all_28_completeness_rows_consumed
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (ks : PoolWitnessKeys6)
    (cellBytes : AspisX2.PoolCellBytes) (cellLamports : PoolCellLamports)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (hComp : CompletenessRows20261217 dc lc H0 ks.pool ks.system cellBytes cellLamports)
    (rent : solana_rent.Rent) :
    AspisBlitzRustAlloc.VerifierSevenAllocsOK ∧
    AspisBlitzRustClean.ClaimsBoxOK ∧
    (∃ p reg, AspisE2E.ReleaseIds.Binds p reg) ∧
    BoxArrayFromVec8 Lane12 ∧
    (∀ v : alloc.vec.Vec Lane12, v.val.length = 8 →
      ∃ (s : Slice Lane12) (arr : Array Lane12 8#usize),
        AspisX2.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = .ok s ∧
        AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 8#usize s = .ok (.Ok arr) ∧
        arr.val = v.val) ∧
    (∀ v : alloc.vec.Vec U8, v.val.length ≤ 1024 →
      ∃ s : Slice U8,
        AspisX2.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = .ok s ∧
        s.val = v.val) ∧
    (AspisX2.solana_program.program.set_return_data (Array.to_slice (Std.Array.empty U8)) = .ok ()) ∧
    (AspisX2.processor.require_transaction_level_invocation_v1 1#usize = .ok (.Ok ())) ∧
    (∀ acc, (cellBytes acc.data).val.length ≤ 65536 →
      ∃ g rel, AspisX2.solana_account_info.AccountInfo.try_borrow_data acc = .ok (.Ok g, rel) ∧
        AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (cellBytes acc.data)) ∧
    (∀ acc, AspisX2.solana_account_info.AccountInfo.impl.lamports acc = .ok (cellLamports acc.lamports)) ∧
    (∃ lam0, AspisX2.solana_rent.Rent.minimum_balance rent 0#usize = .ok lam0) ∧
    (∃ lam208, AspisX2.solana_rent.Rent.minimum_balance rent 208#usize = .ok lam208) ∧
    (∀ lam, ∃ b, AspisX2.solana_rent.Rent.is_exempt rent lam 208#usize = .ok b) ∧
    (∃ nl, AspisX2.solana_sdk_ids.native_loader.id = .ok nl) ∧
    SharedSha256HashvCompleteness ∧
    X2HashToBytesCompleteness ∧
    X2FromUtf8Completeness ∧
    X2PubkeyCreateWithSeedCompleteness ks.pool ∧
    X2WriteAccountDataCompleteness cellBytes ∧
    X2TransferLamportsCompleteness cellLamports ∧
    X2PubkeyFindProgramAddressCompleteness ∧
    X2InvokeForReturnDataCompleteness dc lc H0 ∧
    X2InvokeSignedCopyOwnerAndAccountCompleteness ks.system ∧
    X2InvokeCopyTwoCompleteness ks.system := by
  obtain ⟨hBoxLane, hBoxU8⟩ := x2_boxed_lane8_and_return_ok_of_completeness
    hComp.x2IntoBox hComp.x2IntoBoxVal hComp.x2BoxTryFrom hComp.x2BoxTryFromVal
  obtain ⟨hLam0, hLam208, hEx208, hNl⟩ := rent_and_native_loader_of_completeness
    hComp.x2RentMinBalance hComp.x2RentIsExempt hComp.x2NativeLoaderId rent
  obtain ⟨hW, hT, hPda, hInvRet, hInvSign, hInvTwo⟩ := pool_ops_and_cpi_of_completeness
    dc lc H0 ks.pool ks.system cellBytes cellLamports hComp
  exact ⟨verifierSevenAllocsOK_of_completeness hComp.x1TryReserve,
    claimsBoxOK_of_completeness ContractReserve hComp.x1TryReserve hComp.x1IntoBox hComp.x1IntoBoxVal hComp.x1BoxTryFrom,
    binds_of_completeness hComp.x1PoolId hComp.x1RegistryId,
    boxArrayFromVec8_lane12_of_completeness hComp.x2IntoBoxVal hComp.x2BoxTryFromVal,
    hBoxLane, hBoxU8,
    (setReturnData_empty_and_72_of_completeness hComp.x2SetReturnData).1,
    txLevelStackHeight_require_ok_of_completeness hComp.x2TxStackHeight,
    fun acc hLen => borrow_data_carried_of_completeness cellBytes hBorrowCarried hComp.x2TryBorrowData hComp.x2RefDeref acc hLen,
    fun acc => account_lamports_carried_of_completeness cellLamports hLamportsCarried hComp.x2AccountLamports acc,
    hLam0, hLam208, hEx208, hNl,
    hComp.sharedHashv, hComp.x2HashToBytes, hComp.x2FromUtf8, hComp.x2CreateWithSeed,
    hW, hT, hPda, hInvRet, hInvSign, hInvTwo⟩

/-! ## 6. Five-Round Realistic Budgets (Including 1,587 SHA Reads for Multi-Account `cUnearned`) -/

def realisticOwnQ9 : Nat := honestCallShaCap
def realisticB6Work9 : Nat := 2 ^ 25
def realisticB6T9 : Nat := 2 ^ 30
def realisticB6QHkdf9 : Nat := 2 ^ 20
def realisticB6QA9 : Nat := 16
def realisticB6QPAdv9 : Nat := 10000
def realisticB6QPHon9 : Nat := 10000
def realisticA5QPExt9 : Nat := 60320

/-- Distinct KDF probe key indexed by `j : Nat`. -/
def attKdfKey9 (j : Nat) : Key :=
  fun idx => if idx.val = 0 then (j : M31Exact) else 0

/-- Distinct KDF probe point indexed by `j : Nat`. -/
def attKdfPoint9 (j : Nat) : AspisE2E.F2Count.Point :=
  (attKdfKey9 j, none)

theorem attKdfPoint9_injective_lt {j1 j2 : Nat} (h1 : j1 < 2 ^ 31 - 1) (h2 : j2 < 2 ^ 31 - 1)
    (hEq : attKdfPoint9 j1 = attKdfPoint9 j2) : j1 = j2 := by
  have hk : attKdfKey9 j1 = attKdfKey9 j2 := congrArg Prod.fst hEq
  have h0 : attKdfKey9 j1 ⟨0, by decide⟩ = attKdfKey9 j2 ⟨0, by decide⟩ := congrFun hk ⟨0, by decide⟩
  simp only [attKdfKey9, ↓reduceIte] at h0
  have hVal := congrArg ZMod.val h0
  change j1 % (2 ^ 31 - 1) = j2 % (2 ^ 31 - 1) at hVal
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hVal
  exact hVal

/-- Confirms all V9 5-round budgets — including `3 * 1587` SHA reads for `cWdr`, `cDbl`, AND the
multi-account verifier-reaching `cUnearned` (`28,424,750 + 3 * 1,587 = 28,429,511 ≤ 2^25`). -/
theorem realisticBudgets9_valid :
    0 < realisticOwnQ9 ∧
    1585 < realisticOwnQ9 ∧
    realisticOwnQ9 = honestCallShaCap ∧
    realisticOwnQ9 + 1587 + 1587 + 1587 ≤ realisticB6Work9 ∧
    realisticB6Work9 + 1526 * 1 ≤ 2 ^ 100 ∧
    57 ≤ realisticB6QPHon9 ∧
    64 * (2 + 3) + 8000 * (2 + 3) + 57 < realisticA5QPExt9 ∧
    realisticA5QPExt9 ≤ 2 ^ 100 := by
  have hCap : honestCallShaCap = 28424750 := honestCallShaCap_eq
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold realisticOwnQ9; omega
  · unfold realisticOwnQ9; omega
  · unfold realisticOwnQ9 realisticB6Work9; rw [hCap]; decide
  · unfold realisticB6Work9
    exact le_trans (by decide : 2 ^ 25 + 1526 * 1 ≤ 2 ^ 26)
      (Nat.pow_le_pow_right Nat.zero_lt_two (by decide : 26 ≤ 100))
  · unfold realisticB6QPHon9; decide
  · unfold realisticA5QPExt9; decide
  · unfold realisticA5QPExt9
    exact le_trans (by decide : 60320 ≤ 2 ^ 16)
      (Nat.pow_le_pow_right Nat.zero_lt_two (by decide : 16 ≤ 100))

#print axioms s0_preGenesis_v9_preInitClean
#print axioms solanaSpecExecRunner_runtimeFaithful
#print axioms solanaSpecExecRunner_no_payout_when_solanaSpec_fails
#print axioms solanaSpecExecRunner_agaveExec_nonTerminal
#print axioms solanaSpecExecRunner_agaveExec_terminal_of_solanaSpec
#print axioms solanaSpecExecRunner_nonTerminal_fails_if_solanaSpec_fails
#print axioms solanaSpecExecRunner_direct_nonPool_commits
#print axioms solanaSpecExecRunner_all_tx_preprocessing
#print axioms solanaSpecExecRunner_sourceStartClean
#print axioms solanaSpecExecRunner_wdr_commits_at_H0_and_debits_vault
#print axioms solanaSpecExecRunner_double_spend_rejected_of_nodup
#print axioms forged_proof_rejected_by_verify_unobserved
#print axioms genuine_unearned_rejected_at_verifier
#print axioms all_28_completeness_rows_consumed
#print axioms realisticBudgets9_valid

end AspisE2E.PayoutWitnessV9
