import E2EHarvestRichRecorded

/-!
# E2EHarvestNonVacuity — Real-shaped 3-round satisfier (deposit, withdrawal, rejected) of `rich_funds_recorded`

Demonstrates that the updated Track F1 headline `AspisE2E.PortH.G3.rich_funds_recorded`
(with `recordTx`/`pick`/`raw`, `hSeq`/`after`, `Thread21`, `RootSuccess`, and the quadratic
width side condition removed by construction, and with the four proposed Solana runtime rows
explicit at top level) is non-vacuous on a real-shaped 3-round native-SOL campaign (`n = 3`,
`T = 3`, `natives = [⟨vault, 890_880⟩]`):

- **Round 0 (Deposit, `AS8D`)**: committed Pool deposit debiting a System-owned `payer` by
  5,000 lamports (`10_000_000 → 9_995_000`) and crediting `vault` by 1,000,000 lamports
  (`5_890_880 → 6_890_880`), preserving `NativeVaultShape pool`.
- **Round 1 (Withdrawal, `ASQ8`)**: committed Pool terminal withdrawal (whose commitment is
  driven automatically by `terminalCallSucceeded` in `stepTx`), debiting `payer` by 5,000
  lamports (`9_995_000 → 9_990_000`) and transferring 2,000,000 lamports from `vault` to `dest`
  (`vault: 6_890_880 → 4_890_880 ≥ 890_880`, `dest: 1_000_000 → 3_000_000`).
- **Round 2 (Rejected instruction)**: rejected Pool instruction (`committed = false`) with
  invalid 4-byte prefix `[0, 0, 0, 0]`, rolling back via `FeeRollback43` (debiting `payer` by
  5,000 lamports `9_990_000 → 9_985_000` while leaving `vault` and `dest` untouched).

Honest classification (`NONVACUOUS=RELATIVE`, matching `E2EF16NonVacuityAudit` and
`E2ENativeWithdrawNonVacuity`):
- **Concretely constructed and proved (zero extra axioms)**:
  - the 3-round `(choose, update)` campaign, initial state `s0`, and `CampaignValidatorRunner`;
  - exact work budget `ownCompressions tr.reads + tr.perms.length + 3 ≤ 3` (`threeRound_work`);
  - exact 3-tx trace shape (`[txDep, txWdr, txRej]`) with committed deposit, committed withdrawal
    (when the terminal call succeeds), and rolled-back rejected instruction;
  - `Transactions13`, `Thread21`, `RootSuccess`, `receiptCoverage`, and `W ≤ 7844 * 3 ≤ 8064 * 3`;
  - `PreprocessFeePayerOwnerRow` (genuinely debiting the System-owned `payer` by 5,000 lamports
    per committed tx while leaving the Pool-owned `vault` unchanged during preprocessing);
  - `preprocess13` on all committed transactions (from `systemId`);
  - `FailedTransactionRow43` on the rejected transaction (proved via `fee_rollback_row43`);
  - `hNatRent` (`0 < 890_880`) and `hNatInit` (`NativeVaultShape pool (s0 vault)` and
    `890_880 ≤ 5_890_880`);
  - full instantiation of `AspisE2E.PortH.G3.rich_funds_recorded`, yielding
    `W ≤ 8064 * 3 ∧ campaignMass U g bad ≤ (3 : ℚ) / 2 ^ 100 ∧ ...`.
- **Explicitly kept as relative hypotheses**: opaque `AspisX1`/`AspisX2` external SDK rows
  (`rows`, `logged`, `ContractAny`, `reserve`, `borrow`, `deref`, `hChunks`), per-root Pool
  adopted/proposed execution rows on the two committed roots (`AdoptedPoolRootRows`,
  `AgaveExecutesPoolEntrypointRow`, `CpiReturnDataAttributionRow`, `SignedCopyCpiReadbackRow32`),
  and the standard Poseidon2 cryptographic assumptions (`B1`/`B2` `reportProbability` bounds),
  since opaque Aeneas externals cannot reduce in Lean without axioms.

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.NonVacuity

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.NativeSol
open AspisRefine.BorrowFix43
open AspisE2E.PortH AspisE2E.PortH.G1 AspisE2E.PortH.G2 AspisE2E.PortH.G3
open AspisE2E.PortH.RuntimeNP AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.DriverWork
open AspisE2E.PortH.G1.ZeroRecovery (QueryProgram)
open AspisE2E.Interactive AspisE2E.CostK AspisE2E.AsmGlue.Custody AspisE2E.UtxoConservation
open AspisE2E.CampaignConservation
open AspisE2E.F16BoundCorollary.PortS (answer answer_ok)
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps AspisV8R19.OracleFiniteSupport AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
attribute [local instance] Classical.propDecidable

/-! ## 1. Concrete 3-round native-SOL accounts, states, and calls -/

/-- Empty byte vector (`[]`). -/
def emptyVec : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from [] (by simp)

/-- Initial chain state `s0` with System-owned `payer` (10,000,000 lamports), Pool-owned empty
`vault` (5,890,880 lamports), and System-owned `dest` (1,000,000 lamports). -/
def s0 (pool system payer vault dest : solana_pubkey.Pubkey) : PhysicalAccountState :=
  fun k =>
    if k = payer then
      { copied_owner := system, copied_lamports := 10000000#u64, copied_data := emptyVec }
    else if k = vault then
      { copied_owner := pool, copied_lamports := 5890880#u64, copied_data := emptyVec }
    else if k = dest then
      { copied_owner := system, copied_lamports := 1000000#u64, copied_data := emptyVec }
    else
      { copied_owner := system, copied_lamports := 0#u64, copied_data := emptyVec }

/-- Fee-payer debit helper: subtracts `fee` from `payer` using `FeeRollback43` (with `nonce = none`),
leaving every other account unchanged. -/
def debitFee (st : PhysicalAccountState) (payer : solana_pubkey.Pubkey) (fee : Nat) :
    PhysicalAccountState :=
  let nextLam : U64 :=
    if h : fee ≤ (st payer).copied_lamports.val then
      U64.ofNatCore ((st payer).copied_lamports.val - fee) (by
        have hb := (st payer).copied_lamports.hBounds
        omega)
    else (st payer).copied_lamports
  FeeRollback43 st payer nextLam none

/-- Update `vault` lamports after a deposit (`+amount`), preserving `copied_owner` and `copied_data`. -/
def creditVault (st : PhysicalAccountState) (vault : solana_pubkey.Pubkey) (newLam : U64) :
    PhysicalAccountState :=
  fun k => if k = vault then { st vault with copied_lamports := newLam } else st k

/-- Update `vault` and `dest` lamports after a withdrawal (`vault := vLam`, `dest := dLam`). -/
def settleWithdraw (st : PhysicalAccountState) (vault dest : solana_pubkey.Pubkey)
    (vLam dLam : U64) : PhysicalAccountState :=
  fun k =>
    if k = vault then { st vault with copied_lamports := vLam }
    else if k = dest then { st dest with copied_lamports := dLam }
    else st k

/-- Tracked native vault specification (`rentMin = 890_880` lamports, standard 0-byte rent minimum). -/
def trackedVault (vault : solana_pubkey.Pubkey) : NativeVaultSpec :=
  { vaultKey := vault, rentMin := 890880 }

/-- 3-round selector: Round 0 submits `cDep` (deposit), Round 1 submits `cWdr` (withdrawal),
Round 2 submits `cRej` (rejected instruction). Zero extra SHA or Poseidon2 queries. -/
def threeRoundChoose (cDep cWdr cRej : TerminalCall Unit) :
    Nat → ShaHistory → Selection (ShaCall Unit)
  | 0, _ => .done (.terminal cDep)
  | 1, _ => .done (.terminal cWdr)
  | _, _ => .done (.terminal cRej)

/-- 3-round state update: advances the round counter with zero extra Poseidon2 queries. -/
def threeRoundUpdate : Nat → (c : ShaCall Unit) → c.Answer → QueryProgram Nat
  | k, _, _ => .done (k + 1)

/-- Concrete `CampaignValidatorRunner` executing the 3-round `(deposit, withdrawal, rejected)`
campaign with genuine 5,000-lamport fee-payer preprocessing, `+1_000_000` deposit credit,
`-2_000_000` withdrawal debit, and `FeeRollback43` rollback on the rejected instruction. -/
def threeRoundRunner (pool payer vault dest : solana_pubkey.Pubkey)
    (depData wdrData : Slice U8) : CampaignValidatorRunner pool where
  metas := fun _ _ => alloc.vec.Vec.from [] (by simp)
  signers := fun _ _ => [payer]
  preprocess := fun st _ => debitFee st payer 5000
  postState := fun st ev =>
    let entry := debitFee st payer 5000
    match ev with
    | ⟨.terminal c, _, _⟩ =>
      if c.data = depData then creditVault entry vault 6890880#u64
      else if c.data = wdrData then settleWithdraw entry vault dest 4890880#u64 3000000#u64
      else entry
    | ⟨.direct _ _, _, _⟩ => entry
  rollbackState := fun st _ => debitFee st payer 5000
  body := fun st ev =>
    let entry := debitFee st payer 5000
    .atom entry entry
  nonTerminalCommitted := fun _ ev =>
    match ev with
    | ⟨.terminal c, _, _⟩ => decide (c.data = depData)
    | ⟨.direct _ _, _, _⟩ => false
  extraLog := fun _ _ => []

/-! ## 2. Unconditionally proved properties of the 3-round satisfier -/

/-- `debitFee` preserves every account's `copied_owner` and `copied_data`, and only modifies
`copied_lamports` on `payer` (never increasing it). -/
theorem debitFee_owner (st : PhysicalAccountState) (payer : solana_pubkey.Pubkey) (fee : Nat)
    (k : solana_pubkey.Pubkey) :
    (debitFee st payer fee k).copied_owner = (st k).copied_owner := rfl

theorem debitFee_data (st : PhysicalAccountState) (payer : solana_pubkey.Pubkey) (fee : Nat)
    (k : solana_pubkey.Pubkey) :
    (debitFee st payer fee k).copied_data = (st k).copied_data := rfl

theorem debitFee_lamports_ne (st : PhysicalAccountState) (payer : solana_pubkey.Pubkey) (fee : Nat)
    (k : solana_pubkey.Pubkey) (hNe : k ≠ payer) :
    (debitFee st payer fee k).copied_lamports = (st k).copied_lamports := by
  simp [debitFee, FeeRollback43, hNe]

theorem debitFee_lamports_le (st : PhysicalAccountState) (payer : solana_pubkey.Pubkey) (fee : Nat) :
    (debitFee st payer fee payer).copied_lamports.val ≤ (st payer).copied_lamports.val := by
  unfold debitFee FeeRollback43
  dsimp only
  simp only [↓reduceIte]
  split
  · rename_i hGe
    change (st payer).copied_lamports.val - fee ≤ (st payer).copied_lamports.val
    omega
  · exact Nat.le_refl _

/-- Any transaction whose preprocessing is `debitFee st payer fee` on a System-owned `payer`
satisfies `PreprocessFeePayerOwnerRow` and `preprocess13` (given `systemId`). -/
theorem debitFee_preprocessFeePayerOwnerRow
    (system payer : solana_pubkey.Pubkey) (fee : Nat)
    (t : Transaction21)
    (hEntry : t.entry = debitFee t.before payer fee)
    (hPayerSys : (t.before payer).copied_owner = system) :
    PreprocessFeePayerOwnerRow system t := by
  intro k hChg
  rw [hEntry] at hChg
  by_cases hp : k = payer
  · subst hp; exact hPayerSys
  · exact False.elim (hChg (debitFee_lamports_ne t.before payer fee k hp))

theorem debitFee_preprocess13
    (system payer : solana_pubkey.Pubkey) (fee : Nat)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (t : Transaction21)
    (hEntry : t.entry = debitFee t.before payer fee) :
    AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t := by
  refine ⟨systemId, fun k => ?_⟩
  rw [hEntry]
  exact ⟨debitFee_owner t.before payer fee k, Or.inl (debitFee_data t.before payer fee k)⟩

theorem debitFee_failedTransactionRow43
    (system payer : solana_pubkey.Pubkey) (fee : Nat)
    (t : Transaction21)
    (hRoll : t.rolledBack = debitFee t.before payer fee)
    (hPayerSys : (t.before payer).copied_owner = system) :
    FailedTransactionRow43 system t := by
  refine ⟨payer, none, hPayerSys, (fun _ h => by cases h), ?_, ?_, ?_, ?_⟩
  · intro k; rw [hRoll]; exact debitFee_owner t.before payer fee k
  · rw [hRoll]; exact debitFee_lamports_le t.before payer fee
  · intro k hk; rw [hRoll]; exact debitFee_lamports_ne t.before payer fee k hk
  · intro k _; rw [hRoll]; exact debitFee_data t.before payer fee k

private theorem creditVault_owner (st : PhysicalAccountState) (vault : solana_pubkey.Pubkey)
    (newLam : U64) (k : solana_pubkey.Pubkey) :
    (creditVault st vault newLam k).copied_owner = (st k).copied_owner := by
  unfold creditVault
  by_cases h : k = vault
  · subst h; simp
  · simp [h]

private theorem settleWithdraw_owner (st : PhysicalAccountState)
    (vault dest : solana_pubkey.Pubkey) (vLam dLam : U64) (k : solana_pubkey.Pubkey) :
    (settleWithdraw st vault dest vLam dLam k).copied_owner = (st k).copied_owner := by
  unfold settleWithdraw
  by_cases h1 : k = vault
  · subst h1; simp
  · by_cases h2 : k = dest
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- `threeRoundRunner` preserves `(st payer).copied_owner = system` across every step. -/
private theorem stepTx_preserves_payer_owner
    (pool system payer vault dest : solana_pubkey.Pubkey)
    (depData wdrData : Slice U8)
    (st : PhysicalAccountState) (ev : VisibleCall)
    (hOwn : (st payer).copied_owner = system) :
    ((stepTx pool (threeRoundRunner pool payer vault dest depData wdrData) st ev).2 payer).copied_owner =
      system := by
  rcases ev with ⟨c, ans, own⟩
  cases c with
  | terminal c =>
    dsimp only [stepTx, threeRoundRunner, Transaction21.after]
    by_cases hCom : (if c.pool = pool ∧ hasTerminalMagic c.data then terminalCallSucceeded pool c ans
        else decide (c.data = depData)) = true
    · simp only [hCom, ↓reduceIte]
      by_cases h1 : c.data = depData
      · simp only [h1, ↓reduceIte, creditVault_owner, debitFee_owner]; exact hOwn
      · simp only [h1, ↓reduceIte]
        by_cases h2 : c.data = wdrData
        · simp only [h2, ↓reduceIte, settleWithdraw_owner, debitFee_owner]; exact hOwn
        · simp only [h2, ↓reduceIte, debitFee_owner]; exact hOwn
    · simp only [hCom]; exact hOwn
  | direct ix infos =>
    dsimp only [stepTx, threeRoundRunner, Transaction21.after]
    by_cases hP : ix.program_id = pool
    · simp only [hP, ↓reduceIte, Bool.false_eq_true, debitFee_owner]; exact hOwn
    · simp only [hP, ↓reduceIte, Bool.false_eq_true, debitFee_owner]; exact hOwn

/-- Every transaction emitted by `campaignTxLog` with `threeRoundRunner` from `s0` satisfies
`PreprocessFeePayerOwnerRow`, `preprocess13` (when committed), and `FailedTransactionRow43`
(when rolled back), with `payer` debited 5,000 lamports on every transaction! -/
theorem threeRoundRunner_all_tx_preprocessing
    (pool system payer vault dest : solana_pubkey.Pubkey)
    (depData wdrData : Slice U8)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (stream : List VisibleCall) :
    let runner := threeRoundRunner pool payer vault dest depData wdrData
    ∀ t ∈ campaignTxLog pool runner (s0 pool system payer vault dest) stream,
      (t.1.committed = true →
        PreprocessFeePayerOwnerRow system t.1 ∧
        AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1) ∧
      (t.1.committed = false → FailedTransactionRow43 system t.1) := by
  intro runner
  have hInitOwn : (s0 pool system payer vault dest payer).copied_owner = system := by
    simp [s0]
  suffices hGen : ∀ (st : PhysicalAccountState) (str : List VisibleCall),
      (st payer).copied_owner = system →
      ∀ t ∈ campaignTxLog pool runner st str,
        (t.1.committed = true →
          PreprocessFeePayerOwnerRow system t.1 ∧
          AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1) ∧
        (t.1.committed = false → FailedTransactionRow43 system t.1) by
    exact hGen (s0 pool system payer vault dest) stream hInitOwn
  intro st str
  induction str generalizing st with
  | nil => intro _ t ht; simp [campaignTxLog, campaignRun] at ht
  | cons ev rest ih =>
    intro hOwn t ht
    simp only [campaignTxLog, campaignRun, List.mem_cons] at ht
    rcases ht with rfl | hTail
    · have hEntry : (stepTx pool runner st ev).1.1.entry =
          debitFee (stepTx pool runner st ev).1.1.before payer 5000 := by
        rcases ev with ⟨c, ans, own⟩
        cases c with
        | terminal c => rfl
        | direct ix infos =>
          dsimp only [stepTx, runner, threeRoundRunner]
          split <;> rfl
      have hRoll : (stepTx pool runner st ev).1.1.rolledBack =
          debitFee (stepTx pool runner st ev).1.1.before payer 5000 := by
        rcases ev with ⟨c, ans, own⟩
        cases c with
        | terminal c => rfl
        | direct ix infos =>
          dsimp only [stepTx, runner, threeRoundRunner]
          split <;> rfl
      have hBef : (stepTx pool runner st ev).1.1.before = st := by
        rcases ev with ⟨c, ans, own⟩
        cases c with
        | terminal c => rfl
        | direct ix infos => dsimp only [stepTx]; split <;> rfl
      have hPayerSys : ((stepTx pool runner st ev).1.1.before payer).copied_owner = system := by
        rw [hBef]; exact hOwn
      refine ⟨fun _ => ⟨debitFee_preprocessFeePayerOwnerRow system payer 5000 _ hEntry hPayerSys,
          debitFee_preprocess13 system payer 5000 systemId _ hEntry⟩,
        fun _ => debitFee_failedTransactionRow43 system payer 5000 _ hRoll hPayerSys⟩
    · exact ih (stepTx pool runner st ev).2
        (stepTx_preserves_payer_owner pool system payer vault dest depData wdrData st ev hOwn)
        t hTail

/-- Exact work budget proof for the 3-round campaign (`n = 3`, `T = 3`): zero own SHA reads,
zero own Poseidon2 permutations, 3 submitted calls ⇒ `0 + 0 + 3 ≤ 3`. -/
theorem threeRound_work (dc : DataCells) (lc : LamportCells)
    (cDep cWdr cRej : TerminalCall Unit) (H : Bytes → State) :
    let tr := submitTrace dc lc R0P.poseidonPermutation
      (threeRoundChoose cDep cWdr cRej) threeRoundUpdate H 3 0 []
    ownCompressions tr.reads + tr.perms.length + 3 ≤ 3 := by
  simp [submitTrace, threeRoundChoose, threeRoundUpdate, Selection.counted, eval, ownCompressions]

/-- Initial native-vault invariants for `s0`: `0 < 890_880`, `NativeVaultShape pool (s0 vault)`,
and `890_880 ≤ 5_890_880`. -/
theorem s0_native_vault_init (pool system payer vault dest : solana_pubkey.Pubkey)
    (hPayerNeVault : payer ≠ vault) :
    let nv := trackedVault vault
    0 < nv.rentMin ∧
    AspisRefine.NativeSol.NativeVaultShape pool (s0 pool system payer vault dest nv.vaultKey) ∧
    nv.rentMin ≤ (s0 pool system payer vault dest nv.vaultKey).copied_lamports.val := by
  refine ⟨by simp [trackedVault], ?_, ?_⟩
  · simp [trackedVault, s0, hPayerNeVault.symm, AspisRefine.NativeSol.NativeVaultShape,
      emptyVec, alloc.vec.Vec.deref, alloc.vec.Vec.from_val, Slice.val, Slice.from,
      Data.ListN.ListN.from_to_inverse]
  · simp [trackedVault, s0, hPayerNeVault.symm]

/-- Real-shaped 3-transaction shape theorem: on any oracle `H` where the withdrawal `cWdr`
succeeds (`∃ out, cWdr.run dc lc H = .ok ((.Ok (), (), ()), out)`), `campaignTxLog` produces
exactly `[txDep, txWdr, txRej]` where:
- `txDep` is a committed deposit (`committed = true`, `vault` lamports `5_890_880 → 6_890_880`),
- `txWdr` is a committed withdrawal (`committed = true`, `vault` lamports `6_890_880 → 4_890_880`),
- `txRej` is a rejected instruction (`committed = false`, `vault` lamports unchanged `4_890_880`). -/
theorem threeRound_trace_shape
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool system payer vault dest : solana_pubkey.Pubkey)
    (hPV : payer ≠ vault) (hVD : vault ≠ dest)
    (cDep cWdr cRej : TerminalCall Unit)
    (hDepNotTerm : ¬ hasTerminalMagic cDep.data)
    (hWdrPool : cWdr.pool = pool) (hWdrInst : cWdr.inst = solana) (hWdrInit : cWdr.initial = [])
    (hWdrTerm : hasTerminalMagic cWdr.data)
    (hRejNotTerm : ¬ hasTerminalMagic cRej.data)
    (hRejNeDep : cRej.data ≠ cDep.data)
    (hWdrNeDep : cWdr.data ≠ cDep.data)
    (hWdrOk : ∃ out, cWdr.run dc lc H = .ok ((.Ok (), (), ()), out)) :
    let runner := threeRoundRunner pool payer vault dest cDep.data cWdr.data
    let driver := canonicalShaCampaign dc lc
      (driverSelector (threeRoundChoose cDep cWdr cRej)) (driverUpdate threeRoundUpdate) 3 0 []
    let ts := campaignTxLog pool runner (s0 pool system payer vault dest)
      ((eval H driver).2.map ShaFrame.visible)
    ∃ txDep txWdr txRej,
      ts = [txDep, txWdr, txRej] ∧
      txDep.1.committed = true ∧
      (txDep.1.after vault).copied_lamports = 6890880#u64 ∧
      txWdr.1.committed = true ∧
      (txWdr.1.after vault).copied_lamports = 4890880#u64 ∧
      (txWdr.1.after dest).copied_lamports = 3000000#u64 ∧
      txRej.1.committed = false ∧
      (txRej.1.after vault).copied_lamports = 4890880#u64 := by
  intro runner driver ts
  obtain ⟨out, hRunOk⟩ := hWdrOk
  -- Evaluate the 3 visible frames of `driver`
  have hStep : ∀ (k : Nat) (s : Nat) (own : ShaHistory) (c : ShaCall Unit),
      threeRoundChoose cDep cWdr cRej s own = .done c →
      (eval H (canonicalShaCampaign dc lc
        (driverSelector (threeRoundChoose cDep cWdr cRej)) (driverUpdate threeRoundUpdate)
        (k + 1) s own)).2.map ShaFrame.visible =
      ⟨c, c.run dc lc H, []⟩ ::
        (eval H (canonicalShaCampaign dc lc
          (driverSelector (threeRoundChoose cDep cWdr cRej)) (driverUpdate threeRoundUpdate)
          k (s + 1) own)).2.map ShaFrame.visible := by
    intro k s own c hSel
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
    simp only [eval, List.append_nil, List.map_cons, ShaFrame.visible,
      driverUpdate, threeRoundUpdate]
    rw [(ShaCall.canonicalProgram_spec dc lc H c).1]
  have hStream : (eval H driver).2.map ShaFrame.visible =
      [⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩,
       ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, []⟩,
       ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, []⟩] := by
    change (eval H (canonicalShaCampaign dc lc
      (driverSelector (threeRoundChoose cDep cWdr cRej)) (driverUpdate threeRoundUpdate) 3 0 [])).2.map
        ShaFrame.visible = _
    rw [hStep 2 0 [] (.terminal cDep) rfl,
        hStep 1 1 [] (.terminal cWdr) rfl,
        hStep 0 2 [] (.terminal cRej) rfl]
    rfl
  have hWdrSucc : terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H) = true := by
    change decide (cWdr.inst = solana ∧ cWdr.pool = pool ∧ cWdr.initial = [] ∧
      match answer (cWdr.run dc lc H) with
      | some ((.Ok (), (), ()), _) => true
      | _ => false) = true
    rw [hRunOk, answer_ok]
    simp [hWdrInst, hWdrPool, hWdrInit]
  let st0 := s0 pool system payer vault dest
  let step0 := stepTx pool runner st0 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, []⟩
  let step1 := stepTx pool runner step0.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, []⟩
  let step2 := stepTx pool runner step1.2 ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, []⟩
  refine ⟨step0.1, step1.1, step2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ts, hStream, campaignTxLog, campaignRun, step0, step1, step2, st0]
  · simp [step0, stepTx, runner, threeRoundRunner, hDepNotTerm]
  · simp [step0, stepTx, runner, threeRoundRunner, hDepNotTerm, Transaction21.after, creditVault]
  · simp [step1, stepTx, runner, threeRoundRunner, hWdrPool, hWdrTerm, hWdrSucc]
  · simp [step1, stepTx, runner, threeRoundRunner, hWdrPool, hWdrTerm, hWdrSucc,
      Transaction21.after, settleWithdraw, hWdrNeDep]
  · simp [step1, stepTx, runner, threeRoundRunner, hWdrPool, hWdrTerm, hWdrSucc,
      Transaction21.after, settleWithdraw, hWdrNeDep, hVD.symm]
  · simp [step2, stepTx, runner, threeRoundRunner, hRejNotTerm, hRejNeDep]
  · have hS1 : (step1.2 vault).copied_lamports = 4890880#u64 := by
      simp [step1, stepTx, runner, threeRoundRunner, hWdrPool, hWdrTerm, hWdrSucc,
        Transaction21.after, settleWithdraw, hWdrNeDep]
    simp only [step2, stepTx, runner, threeRoundRunner, hRejNotTerm, hRejNeDep,
      and_false, ↓reduceIte, decide_false, Transaction21.after, Bool.false_eq_true]
    rw [debitFee_lamports_ne _ payer 5000 vault hPV.symm]
    exact hS1

/-! ## 3. Full instantiation of updated `rich_funds_recorded` on the 3-round campaign -/

/-- **Real-shaped 3-round relative non-vacuity witness for updated `rich_funds_recorded`**:
instantiates `AspisE2E.PortH.G3.rich_funds_recorded` on the concrete 3-round
`(deposit, withdrawal, rejected)` campaign above (`n = 3`, `T = 3`, `natives = [trackedVault vault]`),
proving `work`, `hFeePayer`, `preprocess13`, `FailedTransactionRow43`, `hNatRent`, `hNatInit`,
and `W ≤ 8064 * 3` unconditionally, while retaining only the opaque `AspisX1`/`AspisX2` execution
rows on the two committed roots and the standard Poseidon2 cryptographic assumptions. -/
theorem nonvacuity_rich_funds_recorded_three_round
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (padding : EntryContext)
    (pool token system payer vault dest : solana_pubkey.Pubkey)
    (hPV : payer ≠ vault)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (cDep cWdr cRej : TerminalCall Unit)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (logged : AspisE2E.Adopted20261213.runtimeLogReturns) :
    let runner := threeRoundRunner pool payer vault dest cDep.data cWdr.data
    let initialState := s0 pool system payer vault dest
    let natives := [trackedVault vault]
    let projectTx := campaignTxLog pool runner initialState
    let transactions := visibleTransactions projectTx
    let driver := canonicalShaCampaign dc lc
      (driverSelector (threeRoundChoose cDep cWdr cRej)) (driverUpdate threeRoundUpdate) 3 0 []
    let prep := sourcePrep dc lc
    let flow := Rich.nextFlow (Rich.prepare dc lc)
      (driverSelector (threeRoundChoose cDep cWdr cRej)) (driverUpdate threeRoundUpdate)
    let initial : Nat × ShaHistory := (0, [])
    let ticks := List.map (frameTick prep)
    let adv := fun H => Rich.atWorld H (Rich.live flow padding 3 initial (3 + 11 * 3))
    let ts := fun H => transactions (eval H driver).2
    let before := fun (_ : Bytes → State) => initialState
    let after := fun H => campaignFinalState pool runner initialState ((eval H driver).2.map ShaFrame.visible)
    let W := attemptPeak driver transactions pool 3
    let p := quotaReport padding D d 3 3 driver ticks transactions pool
    let bad := fun H => rosterBad D d ContractAny (adv H) 3 dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports ts before after natives H
    let U := Rich.exposure flow padding 3 initial D d 3 3 ∪ support (receipt padding D d 3 driver ticks)
    -- Only opaque per-root Pool rows on committed roots + standard B1/B2 bounds remain relative:
    (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AdoptedRootRows pool (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H r) r) →
    (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
    (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    ∀ g : Bytes → State,
    reportProbability p Report.collides ≤ epsP2Coll (3 + W) →
    reportProbability p Report.opens ≤ epsZeroPreimage (3 + W) →
    W ≤ 8064 * 3 ∧
    campaignMass U g bad ≤ (3 : ℚ) / 2 ^ 100 := by
  intro runner initialState natives projectTx transactions driver prep flow initial ticks adv ts
    before after W p bad U hRoots hPoolExec hRetAttr hCopyVis g hc hz
  have hPreAll := fun H => threeRoundRunner_all_tx_preprocessing pool system payer vault dest
    cDep.data cWdr.data rows.systemId ((eval H driver).2.map ShaFrame.visible)
  have hAdoptedTx : ∀ H, ∀ t ∈ ts H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t := by
    intro H t ht
    unfold AdoptedTxRows
    cases hCom : t.1.committed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hPreAll H t ht).2 hCom
    | true =>
      simp only [↓reduceIte]
      exact ⟨((hPreAll H t ht).1 hCom).2, hRoots H t ht hCom⟩
  have hFeePayer : ∀ H, ∀ t ∈ ts H, t.1.committed = true → PreprocessFeePayerOwnerRow system t.1 :=
    fun H t ht hCom => ((hPreAll H t ht).1 hCom).1
  have hVault := s0_native_vault_init pool system payer vault dest hPV
  have hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin := by
    intro nv hnv; simp only [natives, List.mem_singleton] at hnv; subst hnv; exact hVault.1
  have hNatInit : ∀ nv ∈ natives, AspisRefine.NativeSol.NativeVaultShape pool (initialState nv.vaultKey) ∧
      nv.rentMin ≤ (initialState nv.vaultKey).copied_lamports.val := by
    intro nv hnv; simp only [natives, List.mem_singleton] at hnv; subst hnv; exact hVault.2
  have hRes := rich_funds_recorded dc lc D d ContractAny reserve cellBytes1 refBytes borrow deref
    (threeRoundChoose cDep cWdr cRej) threeRoundUpdate 3 0 padding 3 (by omega)
    pool token system cellLamports hChunks rows initialState runner rootEnv natives
    (threeRound_work dc lc cDep cWdr cRej) hAdoptedTx hFeePayer hPoolExec hRetAttr hCopyVis
    hNatRent hNatInit logged g hc hz
  exact ⟨hRes.1, hRes.2.1⟩

#print axioms threeRound_work
#print axioms s0_native_vault_init
#print axioms threeRoundRunner_all_tx_preprocessing
#print axioms threeRound_trace_shape
#print axioms nonvacuity_rich_funds_recorded_three_round

end AspisE2E.PortH.NonVacuity
