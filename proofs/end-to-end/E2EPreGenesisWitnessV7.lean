import E2ETheoremB6
import E2ETheoremA4WitnessV6
import E2EWitnessV7Obstruction
import E2EPortHNightVerifierOccurrence

/-!
# E2EPreGenesisWitnessV7 — Pre-Genesis State, Derived-Trace Runner, and Realistic Symbolic Budgets

Provides the shared non-vacuous pre-genesis witness infrastructure for Theorems A5 and B6,
addressing every finding in `docs/end-to-end/AUDIT-B6.md` and `proofs/end-to-end/audit/AuditB6Indep.lean`:

1. **Master magic fix (`concreteMaster384_v7`) and key-bundle constructor (`mkPreGenesisKeys7`)**:
   - `concreteMaster384_v7` starts with `"ASM8"` (`[65, 83, 77, 56]`), proved equal to
     `POOL_V1_PAIR_FOREST_MASTER_MAGIC.val` (fixing V6's `"AS8M"`).
   - `mkPreGenesisKeys7` constructs all 14 pairwise-distinct account keys of `PoolWitnessKeys6`
     directly from adopted `AspisContracts.SdkTypeModels.poolPubkeyBytes`, with
     `Pubkey.to_bytes ks.master = .ok concreteMasterBytes` proved unconditionally.
2. **Pre-genesis initial state (`s0_preGenesis`)**:
   - Every account starts with `0` bytes (`emptyVec5`): `payer` (System-owned, 10,000,000 lamports),
     `vault` (Pool-owned, 5,890,880 lamports, `NativeVaultShape`), `dest` (System-owned, 1,000,000
     lamports), and all other accounts (including `master`, `laneKeys 0..7`, `rootPage`,
     `priorMarker`) System-owned with `0` lamports and `0` bytes.
   - Proves `s0_preGenesis_preInitClean` (`PreInitClean ks.pool masterBytes (s0_preGenesis ks)`)
     unconditionally (defeating `AuditB6Indep.s0_v6_not_preInitClean` and
     `nonvacuity_A5_B6_sourceStart_false`), proves `s0_preGenesis_not_poolTreeStateInv`, and proves
     `s0_preGenesis_vault_init`.
3. **Pre-genesis Pool-executing runner (`preGenesisExecRunner`) with derived traces**:
   - Non-terminal Pool calls (`AS8I` init and `AS8D` deposit targeting `pool`) commit deterministically;
     invalid calls (`[0, 0, 0, 0]`) roll back; `ASQ8` terminal calls follow `stepTx`'s
     `terminalCallSucceeded`.
   - Every committed Pool root applies `fold32` to the log of `processTraceAt7S solanaSpec`,
     discharging `RuntimeFaithfulPool33S`, `PreprocessFeePayerOwnerRow`, `preprocess13`, and
     `FailedTransactionRow43` by construction.
   - **Zero free trace/load/nullifier hypotheses**: from the already-adopted headline premise
     `AgaveExecutesPoolEntrypointRow`, every trace fact is **derived** via
     `processAt7_success_loggedS` and symbolic `processTraceAt7S` shape lemmas:
     - `AS8I` (`cInit`): derives `∃ logInit, processTraceAt7S ... = .ok (.Ok (), logInit)` and
       `rInit.post = fold32 ... logInit`, and builds `SourceStartClean` directly on `txInit`.
     - `AS8D` (`cDep`): derives `∃ logDep, processTraceAt7S ... = .ok (.Ok (), logDep) ∧ 2 ≤ logDep.length ∧ ∀ e, logDep ≠ [e]`
       (defeating `AuditB6Indep.processTraceAt7S_deposit_singleton_false`) and `rDep.post = fold32 ... logDep`.
     - `ASQ8` (`cWdr`): whenever `txWdr.1.committed = true`, derives
       `∃ logWdr inputsWdr nWdr` with `processTraceAt7S ... = .ok (.Ok (), logWdr)`,
       `3 ≤ logWdr.length`, `∀ e, logWdr ≠ [e]`, `verifierRecords logWdr ≠ []`, `4 ≤ logWdr.length`
       (under adopted `rows.metas`), `load_terminal_inputs_v1 = .ok (.Ok inputsWdr)`,
       `inputsWdr.request.public.nullifier = .ok nWdr`, `rWdr.post = fold32 ... logWdr`, and
       `nWdr ∈ committedNullifiersForMaster` (defeating
       `AuditB6Indep.processTraceAt7S_withdrawal_singleton_false` and
       `poolExecRunner_terminal_commits_even_if_solanaSpec_fails`).
4. **Realistic symbolic query combinators (`askShaN`) and realistic budgets**:
   - `askShaN m x` issues `m` distinct SHA-256 queries; its trace length `= m` and return value `= x`
     are proved by induction on `m` with zero kernel evaluation of large numerals.
   - Budgets exceed real per-verification (`1,585`), per-honest-call (`honestCallShaCap = 28,424,750`),
     and per-payment (`57` Poseidon2 permutations) counts.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.PreGenesisWitnessV7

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
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.ForestBase
open AspisE2E.UtxoConservation AspisE2E.Assembly.DS
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G2 AspisE2E.PortH.G3 AspisE2E.PortH.G4
open AspisE2E.PortH.M1 AspisE2E.PortH.M2 AspisE2E.PortH.L5
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime AspisE2E.PortH.NonVacuity
open AspisE2E.Adopted20261219
open AspisE2E.TheoremA AspisE2E.TheoremB4 AspisE2E.TheoremB5 AspisE2E.PoolExecWitness AspisE2E.TheoremA4WitnessV6
open AspisE2E.TheoremB5.NonVacuityA4
open PTOP.R2L.Fix32Core (pubFinishQueriesCore pubFinishQueriesCore_eq)

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Fixed Master Magic (`"ASM8"`) and `poolPubkeyBytes`-Derived Keys -/

private def mkPrefixedArray7 (n : Usize) (pref : List U8) (h : pref.length ≤ n.val) :
    Array U8 n :=
  Array.make n (pref ++ List.replicate (n.val - pref.length) 0#u8) (by
    simp only [List.length_append, List.length_replicate]
    omega)

/-- Concrete 384-byte nonzero master account image with the real frozen-release magic `"ASM8"`
(`POOL_V1_PAIR_FOREST_MASTER_MAGIC = [65, 83, 77, 56]`), fixing V6's `"AS8M"`. -/
def concreteMaster384_v7 : Array U8 384#usize :=
  mkPrefixedArray7 384#usize [65#u8, 83#u8, 77#u8, 56#u8] (by decide)

theorem concreteMaster384_v7_magic :
    concreteMaster384_v7.val.take 4 =
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC.val := by
  unfold concreteMaster384_v7 mkPrefixedArray7
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC
  rw [Array.make_val, Array.make_val, List.take_append_of_le_length (by decide)]
  rfl

theorem concreteMaster384_v7_nz : HasNonzeroByte concreteMaster384_v7.val :=
  ⟨65#u8, by
    unfold concreteMaster384_v7 mkPrefixedArray7
    simp only [Array.make_val, List.mem_append, List.mem_cons, true_or], by decide⟩

private def keyOfTag7 (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) (tag : U8) :
    solana_pubkey.Pubkey :=
  Classical.choose (bytesRow.2 (mkPrefixedArray7 32#usize [tag] (by simp)))

private theorem keyOfTag7_to_bytes (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) (tag : U8) :
    solana_pubkey.Pubkey.to_bytes (keyOfTag7 bytesRow tag) =
      .ok (mkPrefixedArray7 32#usize [tag] (by simp)) :=
  (Classical.choose_spec (bytesRow.2 (mkPrefixedArray7 32#usize [tag] (by simp)))).2

private theorem keyOfTag7_ne (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    {t1 t2 : U8} (hne : t1 ≠ t2) :
    keyOfTag7 bytesRow t1 ≠ keyOfTag7 bytesRow t2 := by
  intro hEq
  have hb := Result.ok_injective ((keyOfTag7_to_bytes bytesRow t1).symm.trans
    (hEq ▸ keyOfTag7_to_bytes bytesRow t2))
  have h0 := congrArg (fun a : Array U8 32#usize => a.val[0]?) hb
  simp [mkPrefixedArray7] at h0
  exact hne h0

private theorem masterKey7_ne_tag (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (tag : U8) (hne : (65#u8 : U8) ≠ tag) :
    Classical.choose (bytesRow.2 concreteMasterBytes) ≠ keyOfTag7 bytesRow tag := by
  intro hEq
  have h1 := (Classical.choose_spec (bytesRow.2 concreteMasterBytes)).2
  have h2 := keyOfTag7_to_bytes bytesRow tag
  have hb := Result.ok_injective (h1.symm.trans (hEq ▸ h2))
  have h0 := congrArg (fun a : Array U8 32#usize => a.val[0]?) hb
  simp [concreteMasterBytes, mkPrefixedArray7] at h0
  exact hne h0

/-- Constructs a concrete 14-account `PoolWitnessKeys6` directly from adopted
`AspisContracts.SdkTypeModels.poolPubkeyBytes`, with
`Pubkey.to_bytes ks.master = .ok concreteMasterBytes` proved unconditionally. -/
def mkPreGenesisKeys7 (pool token system : solana_pubkey.Pubkey)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) : PoolWitnessKeys6 where
  pool := pool
  token := token
  system := system
  master := Classical.choose (bytesRow.2 concreteMasterBytes)
  laneKeys := fun i => keyOfTag7 bytesRow (UScalar.ofNatCore (i.val + 1) (by have := i.isLt; scalar_tac))
  rootPage := keyOfTag7 bytesRow 10#u8
  priorMarker := keyOfTag7 bytesRow 11#u8
  payer := keyOfTag7 bytesRow 12#u8
  vault := keyOfTag7 bytesRow 13#u8
  dest := keyOfTag7 bytesRow 14#u8
  hLanesInj := by
    intro i j hEq
    by_contra hne
    apply keyOfTag7_ne bytesRow _ hEq
    intro hU
    have hVal := congrArg UScalar.val hU
    simp only [UScalar.ofNatCore_val_eq] at hVal
    exact hne (Fin.ext (by omega))
  hLaneNeMaster := fun i => (masterKey7_ne_tag bytesRow _ (by
    intro hU
    have hVal := congrArg UScalar.val hU
    simp only [UScalar.ofNatCore_val_eq] at hVal
    have := i.isLt; omega)).symm
  hLaneNePage := fun i => keyOfTag7_ne bytesRow (by
    intro hU; have hVal := congrArg UScalar.val hU
    simp only [UScalar.ofNatCore_val_eq] at hVal; have := i.isLt; omega)
  hLaneNeMarker := fun i => keyOfTag7_ne bytesRow (by
    intro hU; have hVal := congrArg UScalar.val hU
    simp only [UScalar.ofNatCore_val_eq] at hVal; have := i.isLt; omega)
  hLaneNePayer := fun i => keyOfTag7_ne bytesRow (by
    intro hU; have hVal := congrArg UScalar.val hU
    simp only [UScalar.ofNatCore_val_eq] at hVal; have := i.isLt; omega)
  hLaneNeVault := fun i => keyOfTag7_ne bytesRow (by
    intro hU; have hVal := congrArg UScalar.val hU
    simp only [UScalar.ofNatCore_val_eq] at hVal; have := i.isLt; omega)
  hLaneNeDest := fun i => keyOfTag7_ne bytesRow (by
    intro hU; have hVal := congrArg UScalar.val hU
    simp only [UScalar.ofNatCore_val_eq] at hVal; have := i.isLt; omega)
  hMP := masterKey7_ne_tag bytesRow 12#u8 (by decide)
  hMV := masterKey7_ne_tag bytesRow 13#u8 (by decide)
  hMR := masterKey7_ne_tag bytesRow 10#u8 (by decide)
  hMMk := masterKey7_ne_tag bytesRow 11#u8 (by decide)
  hMD := masterKey7_ne_tag bytesRow 14#u8 (by decide)
  hRP := keyOfTag7_ne bytesRow (by decide)
  hRV := keyOfTag7_ne bytesRow (by decide)
  hRMk := keyOfTag7_ne bytesRow (by decide)
  hRD := keyOfTag7_ne bytesRow (by decide)
  hMkP := keyOfTag7_ne bytesRow (by decide)
  hMkV := keyOfTag7_ne bytesRow (by decide)
  hMkD := keyOfTag7_ne bytesRow (by decide)
  hPV := keyOfTag7_ne bytesRow (by decide)
  hPD := keyOfTag7_ne bytesRow (by decide)
  hVD := keyOfTag7_ne bytesRow (by decide)

theorem mkPreGenesisKeys7_masterBytes (pool token system : solana_pubkey.Pubkey)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    solana_pubkey.Pubkey.to_bytes (mkPreGenesisKeys7 pool token system bytesRow).master =
      .ok concreteMasterBytes :=
  (Classical.choose_spec (bytesRow.2 concreteMasterBytes)).2

/-! ## 2. Pre-Genesis Initial State (`s0_preGenesis`) Satisfying `PreInitClean` -/

/-- **Pre-genesis `PhysicalAccountState`**:
before pool initialization (`AS8I`), no master, lane, checkpoint, root-page, or marker account is
populated. `payer` (System-owned, `10_000_000` lamports), `vault` (Pool-owned, `5_890_880`
lamports, `0` bytes — `NativeVaultShape`), and `dest` (System-owned, `1_000_000` lamports) all
carry empty `0`-byte data; every other key is System-owned with `0` lamports and `0` bytes. -/
def s0_preGenesis (ks : PoolWitnessKeys6) : PhysicalAccountState :=
  fun k =>
    if k = ks.payer then
      { copied_owner := ks.system, copied_lamports := 10000000#u64, copied_data := emptyVec5 }
    else if k = ks.vault then
      { copied_owner := ks.pool, copied_lamports := 5890880#u64, copied_data := emptyVec5 }
    else if k = ks.dest then
      { copied_owner := ks.system, copied_lamports := 1000000#u64, copied_data := emptyVec5 }
    else
      { copied_owner := ks.system, copied_lamports := 0#u64, copied_data := emptyVec5 }

theorem s0_preGenesis_at_payer (ks : PoolWitnessKeys6) :
    s0_preGenesis ks ks.payer =
      { copied_owner := ks.system, copied_lamports := 10000000#u64, copied_data := emptyVec5 } := by
  simp [s0_preGenesis]

theorem s0_preGenesis_at_vault (ks : PoolWitnessKeys6) :
    s0_preGenesis ks ks.vault =
      { copied_owner := ks.pool, copied_lamports := 5890880#u64, copied_data := emptyVec5 } := by
  simp [s0_preGenesis, ks.hPV.symm]

theorem s0_preGenesis_at_dest (ks : PoolWitnessKeys6) :
    s0_preGenesis ks ks.dest =
      { copied_owner := ks.system, copied_lamports := 1000000#u64, copied_data := emptyVec5 } := by
  simp [s0_preGenesis, ks.hPD.symm, ks.hVD.symm]

theorem s0_preGenesis_data_empty (ks : PoolWitnessKeys6) (k : solana_pubkey.Pubkey) :
    (s0_preGenesis ks k).copied_data = emptyVec5 := by
  unfold s0_preGenesis
  split_ifs <;> rfl

private theorem emptyVec5_deref_len : emptyVec5.deref.val.length = 0 := by
  rfl

/-- **Unconditional `PreInitClean` on `s0_preGenesis`** (direct refutation of
`AuditB6Indep.s0_v6_not_preInitClean` for the V7 pre-genesis state): every account has `0`-byte
data, so neither a `192`-byte `ASC8` checkpoint nor a `768`-byte `ASL8` lane header exists. -/
theorem s0_preGenesis_preInitClean (ks : PoolWitnessKeys6) (masterBytes : Array U8 32#usize) :
    PreInitClean ks.pool masterBytes (s0_preGenesis ks) := by
  refine ⟨?_, ?_⟩
  · intro k ck hDec
    have hLen := decode_checkpoint_len_192 _ ck hDec.2.1
    rw [s0_preGenesis_data_empty ks k, emptyVec5_deref_len] at hLen
    exact absurd hLen (by decide)
  · intro k _ hHdr
    have hLen := hHdr.1
    rw [s0_preGenesis_data_empty ks k, emptyVec5_deref_len] at hLen
    exact absurd hLen (by decide)

/-- `s0_preGenesis` is genuinely pre-genesis: it does NOT satisfy `PoolTreeStateInv`
(because `master` has `0`-byte data, not `384` bytes). -/
theorem s0_preGenesis_not_poolTreeStateInv (ks : PoolWitnessKeys6)
    (masterBytes : Array U8 32#usize)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent)
    (snapshots : List (RecordedForestSnapshot ks.pool ks.master))
    (hInv : PoolTreeStateInv ks.pool ks.master masterBytes laneKeys laneLeaves events snapshots
      (s0_preGenesis ks)) :
    False := by
  have hLen := hInv.masterLen
  rw [s0_preGenesis_data_empty ks ks.master, emptyVec5_deref_len] at hLen
  exact absurd hLen (by decide)

theorem s0_preGenesis_vault_init (ks : PoolWitnessKeys6) :
    NativeVaultShape ks.pool (s0_preGenesis ks ks.vault) ∧
    890880 ≤ (s0_preGenesis ks ks.vault).copied_lamports.val := by
  rw [s0_preGenesis_at_vault]
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  change 890880 ≤ 5890880
  decide

/-! ## 3. Symbolic `processTraceAt7S` Shape & Length Lemmas (No Kernel Evaluation) -/

private theorem from_residual_not_ok7 {α E F : Type} (inst : core.convert.From F E)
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

private theorem plain32_ok_inv7 {R α : Type} {m : Result α} {l0 l1 : List (Entry32 R)} {a : α}
    (h : plain32 m l0 = .ok (a, l1)) : m = .ok a ∧ l1 = l0 := by
  unfold plain32 at h
  obtain ⟨a0, hm, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨hm, rfl⟩

private theorem trace32_lift_bind_inv7 {R α β : Type} {m : Result α}
    {f : α → Trace32 R β} {l0 l1 : List (Entry32 R)} {b : β}
    (h : (do let x ← liftM m; f x) l0 = .ok (b, l1)) :
    ∃ a, m = .ok a ∧ f a l0 = .ok (b, l1) := by
  change (do let (a, l') ← plain32 m l0; f a l') = .ok (b, l1) at h
  obtain ⟨⟨a, l'⟩, hp, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨hm, rfl⟩ := plain32_ok_inv7 hp
  exact ⟨a, hm, hf⟩

private theorem trace32_bind_inv7 {R α β : Type} {m : Trace32 R α}
    {f : α → Trace32 R β} {l0 l2 : List (Entry32 R)} {b : β}
    (h : (do let x ← m; f x) l0 = .ok (b, l2)) :
    ∃ a l1, m l0 = .ok (a, l1) ∧ f a l1 = .ok (b, l2) := by
  change (do let (a, l1) ← m l0; f a l1) = .ok (b, l2) at h
  obtain ⟨⟨a, l1⟩, hm, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  exact ⟨a, l1, hm, hf⟩

private theorem plain_ok_inv7 {R α : Type} {m : Result α} {l0 l1 : List (Entry R)} {a : α}
    (h : plain m l0 = .ok (a, l1)) : m = .ok a ∧ l1 = l0 := by
  unfold plain at h
  obtain ⟨a0, hm, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨hm, rfl⟩

private theorem trace_lift_bind_inv7 {R α β : Type} {m : Result α}
    {f : α → Trace R β} {l0 l1 : List (Entry R)} {b : β}
    (h : (do let x ← liftM m; f x) l0 = .ok (b, l1)) :
    ∃ a, m = .ok a ∧ f a l0 = .ok (b, l1) := by
  change (do let (a, l') ← plain m l0; f a l') = .ok (b, l1) at h
  obtain ⟨⟨a, l'⟩, hp, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨hm, rfl⟩ := plain_ok_inv7 hp
  exact ⟨a, hm, hf⟩

private theorem trace_bind_inv7 {R α β : Type} {m : Trace R α}
    {f : α → Trace R β} {l0 l2 : List (Entry R)} {b : β}
    (h : (do let x ← m; f x) l0 = .ok (b, l2)) :
    ∃ a l1, m l0 = .ok (a, l1) ∧ f a l1 = .ok (b, l2) := by
  change (do let (a, l1) ← m l0; f a l1) = .ok (b, l2) at h
  obtain ⟨⟨a, l1⟩, hm, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  exact ⟨a, l1, hm, hf⟩

private theorem write_len_succ7 {R : Type}
    (acc : solana_account_info.AccountInfo) (lo hi : Usize) (s : Slice U8)
    (init out : List (Entry R)) (ans : core.result.Result Unit solana_program_error.ProgramError)
    (h : AspisRefine.Pool.Combined30.write acc lo hi s init = .ok (ans, out)) :
    out.length = init.length + 1 := by
  unfold AspisRefine.Pool.Combined30.write emit at h
  obtain ⟨a, _, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨_, rfl⟩
  simp

private theorem rootWrites_len_ge7 {R : Type}
    (page : solana_account_info.AccountInfo) (pw : pair_forest.RootPageWriteV1)
    (init out : List (Entry R))
    (h : rootWrites page pw init = .ok (.Ok (), out)) :
    init.length + 1 ≤ out.length := by
  cases pw with
  | TwoRootPrefix p =>
    unfold rootWrites at h
    obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
    obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
    have hl := write_len_succ7 _ _ _ _ init out _ h
    omega
  | OneRootPrefix p =>
    unfold rootWrites at h
    obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
    obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
    have hl := write_len_succ7 _ _ _ _ init out _ h
    omega
  | AppendOne app =>
    unfold rootWrites at h
    obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
    obtain ⟨r, l1, hw1, h⟩ := trace_bind_inv7 h
    have hl1 := write_len_succ7 _ _ _ _ init l1 r hw1
    cases r with
    | Err _ => have ⟨hErr, _⟩ := plain_ok_inv7 h; cases Result.ok_injective hErr
    | Ok _ =>
      obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
      have hl2 := write_len_succ7 _ _ _ _ l1 out _ h
      omega

private theorem depositWrites_len_ge7 {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (writable_page_index : Usize) (created_page_data_len : Option Usize)
    (mode : pair_forest.PairForestDepositPageModeV1) (inputs : pair_forest.DepositInputsV1)
    (init out : List (Entry R))
    (h : depositWrites accounts writable_page_index created_page_data_len mode inputs init =
      .ok (.Ok (), out)) :
    init.length + 2 ≤ out.length := by
  unfold depositWrites at h
  obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
  obtain ⟨⟨_, pw, _⟩, _, h⟩ := trace_lift_bind_inv7 h
  obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
  obtain ⟨r, _, h⟩ := trace_lift_bind_inv7 h
  cases r with
  | Err _ => have ⟨hE, _⟩ := plain_ok_inv7 h; cases Result.ok_injective hE
  | Ok _ =>
    obtain ⟨r1, _, h⟩ := trace_lift_bind_inv7 h
    cases r1 with
    | Err _ => have ⟨hE, _⟩ := plain_ok_inv7 h; cases Result.ok_injective hE
    | Ok _ =>
      obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
      obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
      obtain ⟨b, _, h⟩ := trace_lift_bind_inv7 h
      cases b with
      | false =>
        obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
        have ⟨hE, _⟩ := plain_ok_inv7 h; cases Result.ok_injective hE
      | true =>
        obtain ⟨b1, _, h⟩ := trace_lift_bind_inv7 h
        cases b1 with
        | false =>
          obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
          have ⟨hE, _⟩ := plain_ok_inv7 h; cases Result.ok_injective hE
        | true =>
          obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
          obtain ⟨r2, l1, hw1, h⟩ := trace_bind_inv7 h
          have hl1 := write_len_succ7 _ _ _ _ init l1 r2 hw1
          cases r2 with
          | Err _ => have ⟨hE, _⟩ := plain_ok_inv7 h; cases Result.ok_injective hE
          | Ok _ =>
            have hl2 := rootWrites_len_ge7 _ pw l1 out h
            omega

private theorem terminalWrites_len_ge7 {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (marker_image : Array U8 208#usize) (created_marker_data_len : Option Usize)
    (init out : List (Entry R))
    (h : terminalWrites accounts layout lane verified marker_image created_marker_data_len init =
      .ok (.Ok (), out)) :
    init.length + 3 ≤ out.length := by
  unfold terminalWrites at h
  obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
  obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
  obtain ⟨⟨_, pw, _⟩, _, h⟩ := trace_lift_bind_inv7 h
  obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
  obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
  obtain ⟨r, _, h⟩ := trace_lift_bind_inv7 h
  cases r with
  | Err _ => have ⟨hE, _⟩ := plain_ok_inv7 h; cases Result.ok_injective hE
  | Ok _ =>
    obtain ⟨r1, _, h⟩ := trace_lift_bind_inv7 h
    cases r1 with
    | Err _ => have ⟨hE, _⟩ := plain_ok_inv7 h; cases Result.ok_injective hE
    | Ok _ =>
      obtain ⟨r2, _, h⟩ := trace_lift_bind_inv7 h
      cases r2 with
      | Err _ => have ⟨hE, _⟩ := plain_ok_inv7 h; cases Result.ok_injective hE
      | Ok _ =>
        obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
        obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
        obtain ⟨b, _, h⟩ := trace_lift_bind_inv7 h
        cases b with
        | false =>
          obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
          have ⟨hE, _⟩ := plain_ok_inv7 h; cases Result.ok_injective hE
        | true =>
          obtain ⟨b1, _, h⟩ := trace_lift_bind_inv7 h
          cases b1 with
          | false =>
            obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
            have ⟨hE, _⟩ := plain_ok_inv7 h; cases Result.ok_injective hE
          | true =>
            obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
            obtain ⟨b2, _, h⟩ := trace_lift_bind_inv7 h
            cases b2 with
            | false =>
              obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
              have ⟨hE, _⟩ := plain_ok_inv7 h; cases Result.ok_injective hE
            | true =>
              obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
              obtain ⟨r3, l1, hw1, h⟩ := trace_bind_inv7 h
              have hl1 := write_len_succ7 _ _ _ _ init l1 r3 hw1
              cases r3 with
              | Err _ => have ⟨hE, _⟩ := plain_ok_inv7 h; cases Result.ok_injective hE
              | Ok _ =>
                obtain ⟨r4, l2, hw2, h⟩ := trace_bind_inv7 h
                cases r4 with
                | Err _ => have ⟨hE, _⟩ := plain_ok_inv7 h; cases Result.ok_injective hE
                | Ok _ =>
                  have hl2 := rootWrites_len_ge7 _ pw l1 l2 hw2
                  obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
                  have hl3 := write_len_succ7 _ _ _ _ l2 out _ h
                  omega

private theorem collect_len_le7 {R A S : Type}
    {f : Result (A × (S × List (CallRecord R)))} {init out : List (Entry R)} {a : A} {s : S}
    (h : collect f Entry.pool init = .ok ((a, s), out)) :
    init.length ≤ out.length := by
  obtain ⟨_, _, rfl⟩ := collect_inv f Entry.pool init out a s h
  simp

private theorem depositTrace_len_ge7 {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (init out : List (Entry R))
    (h : depositTrace inst pool accounts data rent r init = .ok ((.Ok (), s), out)) :
    init.length + 2 ≤ out.length := by
  unfold depositTrace at h
  obtain ⟨r0, _, h⟩ := trace_lift_bind_inv7 h
  cases r0 with
  | Err _ => have ⟨hE, _⟩ := plain_ok_inv7 h; cases congrArg Prod.fst (Result.ok_injective hE)
  | Ok _ =>
    obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
    obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
    obtain ⟨_, _, h⟩ := trace_lift_bind_inv7 h
    obtain ⟨r1, _, h⟩ := trace_lift_bind_inv7 h
    cases r1 with
    | Err _ => have ⟨hE, _⟩ := plain_ok_inv7 h; cases congrArg Prod.fst (Result.ok_injective hE)
    | Ok sel =>
      rcases sel with ⟨mode, tokStart, expAcc⟩
      obtain ⟨r2, _, h⟩ := trace_lift_bind_inv7 h
      cases r2 with
      | Err _ => have ⟨hE, _⟩ := plain_ok_inv7 h; cases congrArg Prod.fst (Result.ok_injective hE)
      | Ok _ =>
        obtain ⟨⟨r3, rt1⟩, l1, hPrep, h⟩ := trace_bind_inv7 h
        have h1 : init.length ≤ l1.length := collect_len_le7 hPrep
        cases r3 with
        | Err _ => have ⟨hE, _⟩ := plain_ok_inv7 h; cases congrArg Prod.fst (Result.ok_injective hE)
        | Ok prep =>
          rcases prep with ⟨wpi, cpdl, _⟩
          obtain ⟨r4, _, h⟩ := trace_lift_bind_inv7 h
          cases r4 with
          | Err _ => have ⟨hE, _⟩ := plain_ok_inv7 h; cases congrArg Prod.fst (Result.ok_injective hE)
          | Ok _ =>
            obtain ⟨⟨r5, rt2⟩, l2, hSet, h⟩ := trace_bind_inv7 h
            have h2 : l1.length ≤ l2.length := collect_len_le7 hSet
            cases r5 with
            | Err _ => have ⟨hE, _⟩ := plain_ok_inv7 h; cases congrArg Prod.fst (Result.ok_injective hE)
            | Ok _ =>
              obtain ⟨r6, l3, hW, h⟩ := trace_bind_inv7 h
              have ⟨hOk, hEqL⟩ := plain_ok_inv7 h
              subst hEqL
              have hr6 : r6 = .Ok () := congrArg Prod.fst (Result.ok_injective hOk)
              subst hr6
              have h3 := depositWrites_len_ge7 accounts wpi cpdl mode _ l2 out hW
              omega

private theorem slice_take4_eq_iff7 (data : Slice U8) (bs : List U8) (hbs : bs.length = 4)
    (hTake : data.val.take 4 = bs) :
    4 ≤ data.val.length ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := 4#usize } =
      .ok (Array.to_slice (Array.make 4#usize bs hbs)) := by
  have hLen4 : 4 ≤ data.val.length := by
    have h1 := congrArg List.length hTake
    rw [List.length_take, hbs] at h1
    omega
  refine ⟨hLen4, ?_⟩
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    UScalar.ofNatCore_val_eq]
  have hLen' : 4 ≤ data.length := hLen4
  rw [ite_eq_left hLen']
  apply congrArg Result.ok
  apply Slice.ext
  simp [Array.to_slice, hTake]

private theorem slice_eq_of_val7 (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = .ok (decide (a = b)) :=
  AspisRefine.PoolHash3.byte_slice_eq3 a b

private theorem transferLamports32_len_succ7 {R : Type}
    (fromAcc toAcc : solana_account_info.AccountInfo) (amount : U64)
    (init out : List (Entry32 R))
    (ans : core.result.Result Unit solana_program_error.ProgramError)
    (h : transferLamports32 fromAcc toAcc amount init = .ok (ans, out)) :
    out.length = init.length + 1 := by
  unfold transferLamports32 emit32 at h
  obtain ⟨_, _, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨_, rfl⟩
  simp

private theorem settleTrace32_len_le7 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r1 r2 : R) (accounts : Slice solana_account_info.AccountInfo)
    {master token_start plan}
    (init out : List (Entry32 R))
    (h : settleTrace32 inst r1 accounts master token_start plan init = .ok ((.Ok (), r2), out)) :
    init.length ≤ out.length := by
  unfold settleTrace32 at h
  cases plan with
  | none =>
    have ⟨_, hEq⟩ := plain32_ok_inv7 h
    subst hEq; omega
  | some p =>
    cases p with
    | Spl sp =>
      obtain ⟨log30, _, hEq⟩ := liftTrace30_inv _ init out _ h
      rw [hEq]; simp
    | Native np =>
      obtain ⟨_, _, h⟩ := trace32_lift_bind_inv7 h
      obtain ⟨_, _, h⟩ := trace32_lift_bind_inv7 h
      obtain ⟨_, _, h⟩ := trace32_lift_bind_inv7 h
      obtain ⟨_, l1, hTr, h⟩ := trace32_bind_inv7 h
      have h1 := transferLamports32_len_succ7 _ _ _ init l1 _ hTr
      have ⟨_, hEq⟩ := plain32_ok_inv7 h
      subst hEq; omega

private theorem feeTrace32_len_le7 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r1 r2 : R) (accounts : Slice solana_account_info.AccountInfo)
    {master token_start withdrawal payment}
    (init out : List (Entry32 R))
    (h : feeTrace32 inst r1 accounts master token_start withdrawal payment init =
      .ok ((.Ok (), r2), out)) :
    init.length ≤ out.length := by
  unfold feeTrace32 at h
  cases payment with
  | Spl sp =>
    obtain ⟨log30, _, hEq⟩ := liftTrace30_inv _ init out _ h
    rw [hEq]; simp
  | Native np =>
    obtain ⟨_, _, h⟩ := trace32_lift_bind_inv7 h
    by_cases hw : withdrawal = true
    · rw [ite_eq_left hw] at h
      obtain ⟨_, _, h⟩ := trace32_lift_bind_inv7 h
      obtain ⟨_, _, h⟩ := trace32_lift_bind_inv7 h
      obtain ⟨_, l1, hTr, h⟩ := trace32_bind_inv7 h
      have h1 := transferLamports32_len_succ7 _ _ _ init l1 _ hTr
      have ⟨_, hEq⟩ := plain32_ok_inv7 h
      subst hEq; omega
    · rw [ite_eq_right hw] at h
      obtain ⟨_, _, h⟩ := trace32_lift_bind_inv7 h
      obtain ⟨_, _, h⟩ := trace32_lift_bind_inv7 h
      obtain ⟨_, l1, hTr, h⟩ := trace32_bind_inv7 h
      have h1 := transferLamports32_len_succ7 _ _ _ init l1 _ hTr
      have ⟨_, hEq⟩ := plain32_ok_inv7 h
      subst hEq; omega

/-- Symbolic shape lemma for any successful `AS8D` execution of `processTraceAt7S solanaSpec`:
every log has at least `2` entries (lane write + root-page write(s)), hence is never a singleton. -/
theorem processTraceAt7S_deposit_len_ge
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hMagic : data.val.take 4 = [65#u8, 83#u8, 56#u8, 68#u8])
    (hTrace : processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log)) :
    2 ≤ log.length ∧ ∀ e, log ≠ [e] := by
  unfold processTraceAt7S at hTrace
  obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv7 hTrace
  obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv7 hTrace
  obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv7 hTrace
  obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv7 hTrace
  obtain ⟨cf, _, hTrace⟩ := trace32_lift_bind_inv7 hTrace
  cases cf with
  | Break _ =>
    have ⟨hF, _⟩ := plain32_ok_inv7 hTrace
    exact False.elim (from_residual_not_ok7 _ _ _ hF)
  | Continue _ =>
    obtain ⟨hLen4, hCut⟩ := slice_take4_eq_iff7 data [65#u8, 83#u8, 56#u8, 68#u8] rfl hMagic
    have hNotLt : ¬ Slice.len data < 4#usize := by change ¬ data.val.length < 4; omega
    rw [ite_eq_right hNotLt] at hTrace
    obtain ⟨r1, l1, hDisp, hTrace⟩ := trace32_bind_inv7 hTrace
    have hL1Eq : l1 = log ∧ r1 = .Ok (.Ok ()) := by
      cases r1 with
      | Err _ => have ⟨hE, _⟩ := plain32_ok_inv7 hTrace; cases Result.ok_injective hE
      | Ok res =>
        cases res with
        | Ok u => cases u; have ⟨_, hEq⟩ := plain32_ok_inv7 hTrace; exact ⟨hEq.symm, rfl⟩
        | Err _ =>
          obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv7 hTrace
          obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv7 hTrace
          have ⟨hE, _⟩ := plain32_ok_inv7 hTrace; cases Result.ok_injective hE
    rcases hL1Eq with ⟨rfl, rfl⟩
    unfold dispatchTraceAt7S at hDisp
    obtain ⟨m, hm, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hmEq : m = Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 56#u8, 68#u8]) :=
      Result.ok_injective (hm.symm.trans hCut)
    subst hmEq
    obtain ⟨s0, hs0, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hs0Eq : s0 = (Array.make 4#usize [65#u8, 83#u8, 56#u8, 73#u8]).to_slice :=
      Result.ok_injective hs0.symm
    subst hs0Eq
    obtain ⟨b0, hb0, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hb0F : b0 = false := by
      have h := Result.ok_injective (hb0.symm.trans (slice_eq_of_val7 _ _)); rw [h]; decide
    subst hb0F; simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
    obtain ⟨s1, hs1, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hs1Eq : s1 = (Array.make 4#usize [65#u8, 83#u8, 56#u8, 67#u8]).to_slice :=
      Result.ok_injective hs1.symm
    subst hs1Eq
    obtain ⟨b1, hb1, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hb1F : b1 = false := by
      have h := Result.ok_injective (hb1.symm.trans (slice_eq_of_val7 _ _)); rw [h]; decide
    subst hb1F; simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
    obtain ⟨s2, hs2, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hs2Eq : s2 = (Array.make 4#usize [65#u8, 83#u8, 56#u8, 68#u8]).to_slice :=
      Result.ok_injective hs2.symm
    subst hs2Eq
    obtain ⟨b2, hb2, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hb2T : b2 = true := by
      have h := Result.ok_injective (hb2.symm.trans (slice_eq_of_val7 _ _)); rw [h]; decide
    subst hb2T; simp only [↓reduceIte] at hDisp
    obtain ⟨_, _, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    obtain ⟨cfR, _, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    cases cfR with
    | Break _ =>
      have ⟨hF, _⟩ := plain32_ok_inv7 hDisp
      exact False.elim (from_residual_not_ok7 _ _ _ hF)
    | Continue rent =>
      obtain ⟨⟨rd, rt⟩, lDep, hDep, hDisp⟩ := trace32_bind_inv7 hDisp
      have ⟨hOk, hEqL⟩ := plain32_ok_inv7 hDisp
      have hrd : rd = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
      subst hrd
      unfold depositTrace32 at hDep
      obtain ⟨log30, hDep30, hMapEq⟩ := liftTrace30_inv _ [] lDep _ hDep
      have hGe2 := depositTrace_len_ge7 solana pool accounts data rent () rt [] log30 hDep30
      have hLenEq : lDep.length = log30.length := by
        have h := congrArg List.length hMapEq; simpa using h
      rw [hEqL]
      refine ⟨by omega, fun e hSing => by
        have := congrArg List.length hSing; simp at this; omega⟩

/-- Every `PoolV1PairForestTerminalPaymentV1` has a well-defined `nullifier` result (total). -/
theorem terminalPayment_nullifier_ok
    (pub : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1) :
    ∃ n : NullifierWords,
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier pub = .ok n := by
  cases pub with
  | PrivateTransfer p => exact ⟨p.nullifier, rfl⟩
  | Withdrawal p => exact ⟨p.nullifier, rfl⟩

/-- Symbolic shape lemma for any successful `ASQ8` execution of `processTraceAt7S solanaSpec`:
derives `3 ≤ log.length`, `∀ e, log ≠ [e]`, `load_terminal_inputs_v1 = .ok (.Ok inputs)`,
`inputs.request.public.nullifier = .ok n`, and (under adopted `poolAccountMeta`)
`verifierRecords log ≠ []` and `4 ≤ log.length`. -/
theorem processTraceAt7S_withdrawal_stages
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hMagic : hasTerminalMagic data)
    (hTrace : processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log)) :
    3 ≤ log.length ∧
    (∀ e, log ≠ [e]) ∧
    verifierRecords log ≠ [] ∧
    4 ≤ log.length ∧
    ∃ (inputs : pair_forest.TerminalInputsV1) (n : NullifierWords),
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok n := by
  unfold processTraceAt7S at hTrace
  obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv7 hTrace
  obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv7 hTrace
  obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv7 hTrace
  obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv7 hTrace
  obtain ⟨cf, _, hTrace⟩ := trace32_lift_bind_inv7 hTrace
  cases cf with
  | Break _ =>
    have ⟨hF, _⟩ := plain32_ok_inv7 hTrace
    exact False.elim (from_residual_not_ok7 _ _ _ hF)
  | Continue _ =>
    obtain ⟨hLen4, hCut⟩ := slice_take4_eq_iff7 data [65#u8, 83#u8, 81#u8, 56#u8] rfl hMagic
    have hNotLt : ¬ Slice.len data < 4#usize := by change ¬ data.val.length < 4; omega
    rw [ite_eq_right hNotLt] at hTrace
    obtain ⟨r1, l1, hDisp, hTrace⟩ := trace32_bind_inv7 hTrace
    have hL1Eq : l1 = log ∧ r1 = .Ok (.Ok ()) := by
      cases r1 with
      | Err _ => have ⟨hE, _⟩ := plain32_ok_inv7 hTrace; cases Result.ok_injective hE
      | Ok res =>
        cases res with
        | Ok u => cases u; have ⟨_, hEq⟩ := plain32_ok_inv7 hTrace; exact ⟨hEq.symm, rfl⟩
        | Err _ =>
          obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv7 hTrace
          obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv7 hTrace
          have ⟨hE, _⟩ := plain32_ok_inv7 hTrace; cases Result.ok_injective hE
    rcases hL1Eq with ⟨rfl, rfl⟩
    unfold dispatchTraceAt7S at hDisp
    obtain ⟨m, hm, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hmEq : m = Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 81#u8, 56#u8]) :=
      Result.ok_injective (hm.symm.trans hCut)
    subst hmEq
    obtain ⟨s0, hs0, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hs0Eq : s0 = (Array.make 4#usize [65#u8, 83#u8, 56#u8, 73#u8]).to_slice :=
      Result.ok_injective hs0.symm
    subst hs0Eq
    obtain ⟨b0, hb0, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hb0F : b0 = false := by
      have h := Result.ok_injective (hb0.symm.trans (slice_eq_of_val7 _ _)); rw [h]; decide
    subst hb0F; simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
    obtain ⟨s1, hs1, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hs1Eq : s1 = (Array.make 4#usize [65#u8, 83#u8, 56#u8, 67#u8]).to_slice :=
      Result.ok_injective hs1.symm
    subst hs1Eq
    obtain ⟨b1, hb1, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hb1F : b1 = false := by
      have h := Result.ok_injective (hb1.symm.trans (slice_eq_of_val7 _ _)); rw [h]; decide
    subst hb1F; simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
    obtain ⟨s2, hs2, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hs2Eq : s2 = (Array.make 4#usize [65#u8, 83#u8, 56#u8, 68#u8]).to_slice :=
      Result.ok_injective hs2.symm
    subst hs2Eq
    obtain ⟨b2, hb2, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hb2F : b2 = false := by
      have h := Result.ok_injective (hb2.symm.trans (slice_eq_of_val7 _ _)); rw [h]; decide
    subst hb2F; simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
    obtain ⟨s3, hs3, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hs3Eq : s3 = (Array.make 4#usize [65#u8, 83#u8, 81#u8, 56#u8]).to_slice :=
      Result.ok_injective hs3.symm
    subst hs3Eq
    obtain ⟨b3, hb3, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    have hb3T : b3 = true := by
      have h := Result.ok_injective (hb3.symm.trans (slice_eq_of_val7 _ _)); rw [h]; decide
    subst hb3T; simp only [↓reduceIte] at hDisp
    obtain ⟨_, _, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    obtain ⟨cfC, _, hDisp⟩ := trace32_lift_bind_inv7 hDisp
    cases cfC with
    | Break _ =>
      have ⟨hF, _⟩ := plain32_ok_inv7 hDisp
      exact False.elim (from_residual_not_ok7 _ _ _ hF)
    | Continue clk =>
      obtain ⟨_, _, hDisp⟩ := trace32_lift_bind_inv7 hDisp
      obtain ⟨cfR, _, hDisp⟩ := trace32_lift_bind_inv7 hDisp
      cases cfR with
      | Break _ =>
        have ⟨hF, _⟩ := plain32_ok_inv7 hDisp
        exact False.elim (from_residual_not_ok7 _ _ _ hF)
      | Continue rent =>
        obtain ⟨⟨rw2, rt⟩, lWdr, hRun, hDisp⟩ := trace32_bind_inv7 hDisp
        have ⟨hOk, hEqL⟩ := plain32_ok_inv7 hDisp
        subst hEqL
        have hrw : rw2 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
        subst hrw
        unfold run32S at hRun
        obtain ⟨⟨ans, st', hOut⟩, lT, hTerm, hPure⟩ := trace32_bind_inv7 hRun
        have hEqPure := Result.ok_injective hPure
        rcases Prod.mk.inj hEqPure with ⟨hPair, hLT⟩
        subst hLT
        have hAns : ans = .Ok () := congrArg Prod.fst hPair
        subst hAns
        obtain ⟨inputs, layout, ready, plan, feePlan, created, r1, r2, verified, host1, master,
          image, lPrep, lVer, lSet, lFee, hLoad, _, hVer, _, hSet, hFee, _, hWr⟩ :=
          terminalTrace32_stagesS solana pool accounts data clk.slot rent () st' () hOut [] lT hTerm
        -- Verifier CPI entry exists and adds 1 to log length:
        obtain ⟨ixV, infosV, progV, bytesV, _, hVerEq, _⟩ :=
          verifyTrace32S_call metas pool accounts inputs layout clk.slot () host1 verified lPrep lVer hVer
        have hVerLen : 1 ≤ lVer.length := by rw [hVerEq]; simp
        have hSetLen : lVer.length ≤ lSet.length :=
          settleTrace32_len_le7 solana r1 r2 accounts lVer lSet hSet
        have hFeeLen : lSet.length ≤ lFee.length := by
          cases feePlan with
          | none => exact le_of_eq (congrArg List.length hFee.2)
          | some pay =>
            exact feeTrace32_len_le7 solana r2 st' accounts lSet lFee hFee
        unfold terminalWrites32 at hWr
        obtain ⟨log30, hWr30, hMapEq⟩ := liftTrace30_inv _ lFee lT _ hWr
        have hGe3 := terminalWrites_len_ge7 accounts layout inputs.lane verified image created [] log30 hWr30
        have hOutLen : lT.length = lFee.length + log30.length := by
          have h := congrArg List.length hMapEq; simpa using h
        -- Verifier record list is nonempty via `terminalTrace32Reads_verifier_call`:
        have hReads : outcome sdkDigest
            (terminalTrace32Reads solanaSpec solana pool accounts data clk.slot rent () () []) =
            .ok ((.Ok (), st', hOut), lT) := by
          rw [terminalTrace32Reads_outcome]
          exact hTerm
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVerRec⟩ :=
          terminalTrace32Reads_verifier_call metas solana pool accounts data clk.slot rent () st' () hOut [] lT hReads
        have hVerNe : verifierRecords lT ≠ [] := by
          rw [hVerRec]; simp
        obtain ⟨n, hNull⟩ := terminalPayment_nullifier_ok inputs.request.public
        refine ⟨by omega, fun e hSing => by
            have := congrArg List.length hSing; simp at this; omega,
          hVerNe, by omega, inputs, n, hLoad, hNull⟩

/-! ## 4. Pre-Genesis Pool-Executing Runner (`preGenesisExecRunner`) with Derived Traces -/

/-- Decidable check for non-terminal `"AS8I"` (init) or `"AS8D"` (deposit) magic. -/
def isInitOrDepositMagic (data : Slice U8) : Bool :=
  decide (data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] ∨
          data.val.take 4 = [65#u8, 83#u8, 56#u8, 68#u8])

/-- **Pre-genesis Pool-executing `CampaignValidatorRunner`**:
- Non-terminal `"AS8I"` (init) and `"AS8D"` (deposit) instructions targeting `pool` commit;
  all other non-terminal instructions (including `[0, 0, 0, 0]`) and `.direct` calls roll back;
  `"ASQ8"` terminal instructions follow `stepTx`'s `terminalCallSucceeded`.
- `postState` executes `processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data []` and
  folds the log via `fold32 u s v w lp (debitFee st payer 5000) log`.
- No trace is ever assumed: `RuntimeFaithfulPool33S` holds by construction, and every trace fact
  (`logInit`, `logDep`, `logWdr`, `inputsWdr`, `nWdr`) is **derived** from the headline theorem's
  already-adopted `AgaveExecutesPoolEntrypointRow` premise + `processAt7_success_loggedS`. -/
def preGenesisExecRunner (pool payer : solana_pubkey.Pubkey)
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
    | ⟨.terminal c, _, _⟩ => decide (c.pool = pool) && isInitOrDepositMagic c.data
    | ⟨.direct _ _, _, _⟩ => false
  extraLog := fun _ _ => []

private theorem processTraceAt7S_log_unique7
    {env : InvocationSyscalls7} {pool : solana_pubkey.Pubkey}
    {accounts : Slice solana_account_info.AccountInfo} {data : Slice U8}
    {log1 log2 : List (Entry32 processor.SolanaPoolCpiRuntimeV1)}
    (h1 : processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log1))
    (h2 : processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log2)) :
    log1 = log2 :=
  (Prod.mk.inj (Result.ok_injective (h1.symm.trans h2))).2

/-- **Discharged by construction**: every committed Pool root executed by `preGenesisExecRunner`
satisfies `RuntimeFaithfulPool33S (sp := solanaSpec)` (`Endpoint32`). -/
theorem preGenesisExecRunner_runtimeFaithful
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st0 : PhysicalAccountState) (stream : List VisibleCall) :
    let runner := preGenesisExecRunner pool payer u s v w lp envOf metasOf bodyOf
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
        dsimp only [runner, preGenesisExecRunner] at hCom hr
        by_cases hP : ix0.program_id = pool
        · rw [ite_eq_left hP] at hCom; exact Bool.noConfusion hCom
        · rw [ite_eq_right hP] at hCom; exact Bool.noConfusion hCom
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
          processTraceAt7S_log_unique7 (Classical.choose_spec hEx) hTrace
        unfold Endpoint32
        dsimp only [Execution21.pre, Execution21.post, runner, preGenesisExecRunner]
        have hCom' : (if tc.pool = pool ∧ hasTerminalMagic tc.data then terminalCallSucceeded pool tc ans
            else decide (tc.pool = pool) && isInitOrDepositMagic tc.data) = true := hCom
        rw [hCom']
        change tc.pool = pool at hProg
        simp only [↓reduceIte, hProg, dite_eq_left hEx, hCh]
    · exact ih _ tx htail hCom r hr ix infos sg b a ok body hEq hProg

/-- Preprocessing and rollback rows across every `stepTx` of `preGenesisExecRunner`. -/
theorem preGenesisExecRunner_all_tx_preprocessing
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
    let runner := preGenesisExecRunner pool payer u s v w lp envOf metasOf bodyOf
    ∀ t ∈ campaignTxLog pool runner st0 stream,
      (t.1.committed = true →
        PreprocessFeePayerOwnerRow system t.1 ∧
        AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1) ∧
      (t.1.committed = false → FailedTransactionRow43 system t.1) := by
  intro runner
  have hStepOwn : ∀ st ev, (st payer).copied_owner = system →
      ((stepTx pool runner st ev).2 payer).copied_owner = system := by
    intro st ev hOwn
    rcases ev with ⟨c, ans, own⟩
    cases c with
    | direct ix infos =>
      unfold stepTx Transaction21.after
      dsimp only [runner, preGenesisExecRunner]
      split_ifs <;> simpa [debitFee_owner] using hOwn
    | terminal tc =>
      unfold stepTx Transaction21.after
      dsimp only [runner, preGenesisExecRunner]
      by_cases hCom : (if tc.pool = pool ∧ hasTerminalMagic tc.data then terminalCallSucceeded pool tc ans
          else decide (tc.pool = pool) && isInitOrDepositMagic tc.data) = true
      · rw [ite_eq_left hCom]
        by_cases hP : tc.pool = pool
        · rw [ite_eq_left hP]
          by_cases hEx : ∃ log, processTraceAt7S solanaSpec (envOf tc.data) pool tc.accounts tc.data [] =
              .ok (.Ok (), log)
          · rw [dite_eq_left hEx]
            exact hPayerPres st tc (Classical.choose hEx) hOwn hP (Classical.choose_spec hEx)
          · rw [dite_eq_right hEx]; simpa [debitFee_owner] using hOwn
        · rw [ite_eq_right hP]; simpa [debitFee_owner] using hOwn
      · rw [ite_eq_right hCom]; simpa [debitFee_owner] using hOwn
  induction stream generalizing st0 with
  | nil => intro t ht; cases ht
  | cons ev rest ih =>
    intro t ht
    simp only [campaignTxLog, campaignRun, List.mem_cons] at ht
    rcases ht with rfl | htRest
    · have hBefore : (stepTx pool runner st0 ev).1.1.before = st0 := by
        rcases ev with ⟨c, ans, own⟩
        cases c with
        | terminal _ => rfl
        | direct _ _ => dsimp only [stepTx, runner, preGenesisExecRunner]; split <;> rfl
      have hEntry : (stepTx pool runner st0 ev).1.1.entry = debitFee st0 payer 5000 := by
        rcases ev with ⟨c, ans, own⟩
        cases c with
        | terminal _ => rfl
        | direct _ _ => dsimp only [stepTx, runner, preGenesisExecRunner]; split <;> rfl
      have hRoll : (stepTx pool runner st0 ev).1.1.rolledBack = debitFee st0 payer 5000 := by
        rcases ev with ⟨c, ans, own⟩
        cases c with
        | terminal _ => rfl
        | direct _ _ => dsimp only [stepTx, runner, preGenesisExecRunner]; split <;> rfl
      refine ⟨fun _ => ⟨debitFee_preprocessFeePayerOwnerRow system payer 5000 _ (by rw [hEntry, hBefore])
          (by rw [hBefore]; exact hInitOwn),
        debitFee_preprocess13 system payer 5000 systemId _ (by rw [hEntry, hBefore])⟩,
        fun _ => debitFee_failedTransactionRow43 system payer 5000 _ (by rw [hRoll, hBefore])
          (by rw [hBefore]; exact hInitOwn)⟩
    · exact ih _ (hStepOwn st0 ev hInitOwn) t htRest

/-- Unconditional rollback of `[0, 0, 0, 0]` (`rejectedPayload`) under `preGenesisExecRunner`. -/
theorem preGenesisExecRunner_rejected_rolls_back
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st : PhysicalAccountState) (cRej : TerminalCall Unit)
    (ans : (ShaCall.terminal cRej).Answer) (own : ShaHistory)
    (hData : cRej.data = rejectedPayload) :
    let runner := preGenesisExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let res := stepTx pool runner st ⟨.terminal cRej, ans, own⟩
    (¬ ∃ inputs, pair_forest.load_terminal_inputs_v1 cRej.pool cRej.accounts cRej.data = .ok (.Ok inputs)) ∧
    res.1.1.committed = false ∧
    res.2 = debitFee st payer 5000 := by
  intro runner res
  have hNotTerm : ¬ hasTerminalMagic cRej.data := by
    rw [hData]; intro hT
    have h0 : (0#u8 : U8) = 65#u8 := by
      have := congrArg (fun l => l[0]?) hT; simp [rejectedPayload] at this
    exact absurd h0 (by decide)
  have hNoLoad : ¬ ∃ inputs, pair_forest.load_terminal_inputs_v1 cRej.pool cRej.accounts cRej.data = .ok (.Ok inputs) := by
    rintro ⟨inputs, hL⟩
    exact hNotTerm (AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hL)
  have hNotID : isInitOrDepositMagic cRej.data = false := by
    rw [hData]; unfold isInitOrDepositMagic
    rw [decide_eq_false_iff_not]
    rintro (h1 | h2)
    · have h0 : (0#u8 : U8) = 65#u8 := by
        have := congrArg (fun l => l[0]?) h1; simp [rejectedPayload] at this
      exact absurd h0 (by decide)
    · have h0 : (0#u8 : U8) = 65#u8 := by
        have := congrArg (fun l => l[0]?) h2; simp [rejectedPayload] at this
      exact absurd h0 (by decide)
  have hComFalse : res.1.1.committed = false := by
    dsimp only [res, stepTx, runner, preGenesisExecRunner]
    rw [ite_eq_right (fun h => hNotTerm h.2), hNotID, Bool.and_false]
  refine ⟨hNoLoad, hComFalse, ?_⟩
  change res.1.1.after = debitFee st payer 5000
  unfold Transaction21.after
  rw [hComFalse]; rfl

/-- **Derived `AS8I` init commit and trace**:
From adopted `AgaveExecutesPoolEntrypointRow` on `txInit`, derives `txInit.1.committed = true`,
`∃ logInit, processTraceAt7S solanaSpec ... = .ok (.Ok (), logInit)`, and
`rInit.post = fold32 ... logInit` (zero free `hInitTrace` hypothesis!). -/
theorem preGenesisExecRunner_init_derived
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
    (hMagic : cInit.data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]) :
    let runner := preGenesisExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let res := stepTx pool runner st ⟨.terminal cInit, ans, own⟩
    (res.1.1.committed = true → ∀ r ∈ res.1.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnvOf6 envOf r) r) →
    (¬ ∃ inputs, pair_forest.load_terminal_inputs_v1 cInit.pool cInit.accounts cInit.data = .ok (.Ok inputs)) ∧
    res.1.1.committed = true ∧
    ∃ (logInit : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) (rInit : Execution21),
      processTraceAt7S solanaSpec (envOf cInit.data) pool cInit.accounts cInit.data [] = .ok (.Ok (), logInit) ∧
      res.1.1.instructions = [rInit] ∧
      rInit.RootSuccess ∧
      rInit.pre = debitFee st payer 5000 ∧
      rInit.post = fold32 u s v w lp (debitFee st payer 5000) logInit ∧
      res.2 = fold32 u s v w lp (debitFee st payer 5000) logInit := by
  intro runner res hAgave
  have hNotTerm : ¬ hasTerminalMagic cInit.data := not_hasTerminalMagic_of_init cInit.data hMagic
  have hNoLoad : ¬ ∃ inputs, pair_forest.load_terminal_inputs_v1 cInit.pool cInit.accounts cInit.data = .ok (.Ok inputs) := by
    rintro ⟨inputs, hL⟩
    exact hNotTerm (AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hL)
  have hID : isInitOrDepositMagic cInit.data = true := by
    unfold isInitOrDepositMagic; exact decide_eq_true (Or.inl hMagic)
  have hCom : res.1.1.committed = true := by
    dsimp only [res, stepTx, runner, preGenesisExecRunner]
    rw [ite_eq_right (fun h => hNotTerm h.2), decide_eq_true hPool, hID]; rfl
  have hProc : processAt7 (envOf cInit.data) pool cInit.accounts cInit.data = .ok (.Ok ()) := by
    have hRow := hAgave hCom _ (List.mem_cons_self)
    have hA := hRow _ cInit.accounts [payer] (debitFee st payer 5000)
      (runner.postState st ⟨.terminal cInit, ans, own⟩) res.1.1.committed
      (bodyOf st ⟨.terminal cInit, ans, own⟩).toExec rfl hPool hCom
    dsimp only [rootEnvOf6] at hA
    rwa [vecOfSlice_slice] at hA
  obtain ⟨logInit, hTrace⟩ := processAt7_success_loggedS (sp := solanaSpec)
    (envOf cInit.data) pool cInit.accounts cInit.data hProc
  have hEx : ∃ l, processTraceAt7S solanaSpec (envOf cInit.data) pool cInit.accounts cInit.data [] = .ok (.Ok (), l) :=
    ⟨logInit, hTrace⟩
  have hCh : Classical.choose hEx = logInit :=
    processTraceAt7S_log_unique7 (Classical.choose_spec hEx) hTrace
  refine ⟨hNoLoad, hCom, logInit, _, hTrace, rfl, hCom, rfl, ?_, ?_⟩
  · dsimp only [res, stepTx, Execution21.post, runner, preGenesisExecRunner]
    have hCom' : (if cInit.pool = pool ∧ hasTerminalMagic cInit.data then terminalCallSucceeded pool cInit ans
        else decide (cInit.pool = pool) && isInitOrDepositMagic cInit.data) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]
  · dsimp only [res, stepTx, Transaction21.after, runner, preGenesisExecRunner]
    have hCom' : (if cInit.pool = pool ∧ hasTerminalMagic cInit.data then terminalCallSucceeded pool cInit ans
        else decide (cInit.pool = pool) && isInitOrDepositMagic cInit.data) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]

/-- **Derived `AS8D` deposit commit and non-singleton trace**:
From adopted `AgaveExecutesPoolEntrypointRow` on `txDep`, derives `txDep.1.committed = true`,
`∃ logDep, processTraceAt7S solanaSpec ... = .ok (.Ok (), logDep) ∧ 2 ≤ logDep.length ∧ ∀ e, logDep ≠ [e]`,
and `rDep.post = fold32 ... logDep` (zero free `hDepTrace` hypothesis!). -/
theorem preGenesisExecRunner_dep_derived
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
    (hMagic : cDep.data.val.take 4 = [65#u8, 83#u8, 56#u8, 68#u8]) :
    let runner := preGenesisExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let res := stepTx pool runner st ⟨.terminal cDep, ans, own⟩
    (res.1.1.committed = true → ∀ r ∈ res.1.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnvOf6 envOf r) r) →
    (¬ ∃ inputs, pair_forest.load_terminal_inputs_v1 cDep.pool cDep.accounts cDep.data = .ok (.Ok inputs)) ∧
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
  intro runner res hAgave
  have hNotTerm : ¬ hasTerminalMagic cDep.data := not_hasTerminalMagic_of_deposit cDep.data hMagic
  have hNoLoad : ¬ ∃ inputs, pair_forest.load_terminal_inputs_v1 cDep.pool cDep.accounts cDep.data = .ok (.Ok inputs) := by
    rintro ⟨inputs, hL⟩
    exact hNotTerm (AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hL)
  have hID : isInitOrDepositMagic cDep.data = true := by
    unfold isInitOrDepositMagic; exact decide_eq_true (Or.inr hMagic)
  have hCom : res.1.1.committed = true := by
    dsimp only [res, stepTx, runner, preGenesisExecRunner]
    rw [ite_eq_right (fun h => hNotTerm h.2), decide_eq_true hPool, hID]; rfl
  have hProc : processAt7 (envOf cDep.data) pool cDep.accounts cDep.data = .ok (.Ok ()) := by
    have hRow := hAgave hCom _ (List.mem_cons_self)
    have hA := hRow _ cDep.accounts [payer] (debitFee st payer 5000)
      (runner.postState st ⟨.terminal cDep, ans, own⟩) res.1.1.committed
      (bodyOf st ⟨.terminal cDep, ans, own⟩).toExec rfl hPool hCom
    dsimp only [rootEnvOf6] at hA
    rwa [vecOfSlice_slice] at hA
  obtain ⟨logDep, hTrace⟩ := processAt7_success_loggedS (sp := solanaSpec)
    (envOf cDep.data) pool cDep.accounts cDep.data hProc
  obtain ⟨hGe2, hNeSing⟩ := processTraceAt7S_deposit_len_ge (envOf cDep.data) pool cDep.accounts cDep.data logDep hMagic hTrace
  have hEx : ∃ l, processTraceAt7S solanaSpec (envOf cDep.data) pool cDep.accounts cDep.data [] = .ok (.Ok (), l) :=
    ⟨logDep, hTrace⟩
  have hCh : Classical.choose hEx = logDep :=
    processTraceAt7S_log_unique7 (Classical.choose_spec hEx) hTrace
  refine ⟨hNoLoad, hCom, logDep, _, hTrace, hGe2, hNeSing, rfl, hCom, rfl, ?_, ?_⟩
  · dsimp only [res, stepTx, Execution21.post, runner, preGenesisExecRunner]
    have hCom' : (if cDep.pool = pool ∧ hasTerminalMagic cDep.data then terminalCallSucceeded pool cDep ans
        else decide (cDep.pool = pool) && isInitOrDepositMagic cDep.data) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]
  · dsimp only [res, stepTx, Transaction21.after, runner, preGenesisExecRunner]
    have hCom' : (if cDep.pool = pool ∧ hasTerminalMagic cDep.data then terminalCallSucceeded pool cDep ans
        else decide (cDep.pool = pool) && isInitOrDepositMagic cDep.data) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]

/-- **Derived `ASQ8` withdrawal trace, verifier CPI record, inputs, nullifier, and `fold32` post-state**:
Whenever `txWdr.1.committed = true` (equivalently `terminalCallSucceeded = true`), derives every
trace/load/nullifier fact from adopted `AgaveExecutesPoolEntrypointRow` + adopted `poolAccountMeta`
with ZERO free `hWdrTrace`, `hWdrLoad`, or `hWdrNull` hypotheses. -/
theorem preGenesisExecRunner_wdr_derived_of_committed
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (pool payer master : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st : PhysicalAccountState) (cWdr : TerminalCall Unit)
    (ans : (ShaCall.terminal cWdr).Answer) (own : ShaHistory)
    (mAcc : solana_account_info.AccountInfo)
    (hPool : cWdr.pool = pool)
    (hMagic : hasTerminalMagic cWdr.data)
    (hIdx0 : Slice.index_usize cWdr.accounts 0#usize = .ok mAcc)
    (hMasterKey : mAcc.key = master) :
    let runner := preGenesisExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let res := stepTx pool runner st ⟨.terminal cWdr, ans, own⟩
    res.1.1.committed = true →
    (res.1.1.committed = true → ∀ r ∈ res.1.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnvOf6 envOf r) r) →
    ∃ (logWdr : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
      (rWdr : Execution21)
      (inputsWdr : pair_forest.TerminalInputsV1)
      (nWdr : NullifierWords),
      processTraceAt7S solanaSpec (envOf cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr) ∧
      3 ≤ logWdr.length ∧
      (∀ e, logWdr ≠ [e]) ∧
      verifierRecords logWdr ≠ [] ∧
      4 ≤ logWdr.length ∧
      pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputsWdr.request.public = .ok nWdr ∧
      res.1.1.instructions = [rWdr] ∧
      rWdr.RootSuccess ∧
      rWdr.pre = debitFee st payer 5000 ∧
      rWdr.post = fold32 u s v w lp (debitFee st payer 5000) logWdr ∧
      res.2 = fold32 u s v w lp (debitFee st payer 5000) logWdr ∧
      rootNullifierForMaster pool master rWdr = some nWdr ∧
      committedNullifiersForMaster pool master [res.1] = [nWdr] := by
  intro runner res hCom hAgave
  have hProc : processAt7 (envOf cWdr.data) pool cWdr.accounts cWdr.data = .ok (.Ok ()) := by
    have hRow := hAgave hCom _ (List.mem_cons_self)
    have hA := hRow _ cWdr.accounts [payer] (debitFee st payer 5000)
      (runner.postState st ⟨.terminal cWdr, ans, own⟩) res.1.1.committed
      (bodyOf st ⟨.terminal cWdr, ans, own⟩).toExec rfl hPool hCom
    dsimp only [rootEnvOf6] at hA
    rwa [vecOfSlice_slice] at hA
  obtain ⟨logWdr, hTrace⟩ := processAt7_success_loggedS (sp := solanaSpec)
    (envOf cWdr.data) pool cWdr.accounts cWdr.data hProc
  obtain ⟨hGe3, hNeSing, hVerNe, hGe4, inputsWdr, nWdr, hLoad, hNull⟩ :=
    processTraceAt7S_withdrawal_stages metas (envOf cWdr.data) pool cWdr.accounts cWdr.data logWdr hMagic hTrace
  have hEx : ∃ l, processTraceAt7S solanaSpec (envOf cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), l) :=
    ⟨logWdr, hTrace⟩
  have hCh : Classical.choose hEx = logWdr :=
    processTraceAt7S_log_unique7 (Classical.choose_spec hEx) hTrace
  have hRootNull : rootNullifierForMaster pool master
      (.call { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ans, own⟩,
               data := vecOfSlice cWdr.data }
        cWdr.accounts [payer] (debitFee st payer 5000)
        (runner.postState st ⟨.terminal cWdr, ans, own⟩) res.1.1.committed
        (bodyOf st ⟨.terminal cWdr, ans, own⟩).toExec) = some nWdr := by
    unfold rootNullifierForMaster
    have hRM := rootMasterNullifier_of_call (pool := pool)
      (ix := { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ans, own⟩,
               data := vecOfSlice cWdr.data })
      (infos := cWdr.accounts)
      (sg := [payer]) (b := debitFee st payer 5000)
      (a := runner.postState st ⟨.terminal cWdr, ans, own⟩)
      (s := res.1.1.committed) (body := (bodyOf st ⟨.terminal cWdr, ans, own⟩).toExec)
      hPool hIdx0 (by rw [vecOfSlice_slice]; exact hLoad) hNull
    rw [hRM, hMasterKey]; simp
  refine ⟨logWdr, _, inputsWdr, nWdr, hTrace, hGe3, hNeSing, hVerNe, hGe4, hLoad, hNull, rfl, hCom, rfl, ?_, ?_, hRootNull, ?_⟩
  · dsimp only [res, stepTx, Execution21.post, runner, preGenesisExecRunner]
    have hCom' : (if cWdr.pool = pool ∧ hasTerminalMagic cWdr.data then terminalCallSucceeded pool cWdr ans
        else decide (cWdr.pool = pool) && isInitOrDepositMagic cWdr.data) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]
  · dsimp only [res, stepTx, Transaction21.after, runner, preGenesisExecRunner]
    have hCom' : (if cWdr.pool = pool ∧ hasTerminalMagic cWdr.data then terminalCallSucceeded pool cWdr ans
        else decide (cWdr.pool = pool) && isInitOrDepositMagic cWdr.data) = true := hCom
    rw [hCom']; simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]
  · unfold committedNullifiersForMaster AspisSequenceInvariants.Multi.committedNullifiersMulti
      AspisSequenceInvariants.Multi.rootsNullifiers
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hCom]; simp only [↓reduceIte]
    dsimp only [res, stepTx, runner, preGenesisExecRunner]
    simp only [List.filterMap_cons, List.filterMap_nil]
    have hRN := hRootNull
    dsimp only [res, stepTx, runner, preGenesisExecRunner] at hRN
    rw [hRN]

/-- Any non-terminal step under `preGenesisExecRunner` (`AS8I` init or `AS8D` deposit) preserves
`NativeVaultShape ks.pool` and `890880 ≤ copied_lamports` on `ks.vault` directly from
`AdoptedTxRows` + adopted `AgaveExecutesPoolEntrypointRow` + Rows 2–3. -/
theorem preGenesisExecRunner_nonTerminal_step_preserves_vault_init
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
    let runner := preGenesisExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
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
    have hAll := preGenesisExecRunner_all_tx_preprocessing ks.pool ks.system ks.payer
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
def preGenesisExecRunner_sourceStartClean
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
    (hInitMaster : mInitAcc.key = ks.master) :
    let runner := preGenesisExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf
    SourceStartClean ks.pool ks.master masterBytes
      (stepTx ks.pool runner (s0_preGenesis ks) ⟨.terminal cInit, ans, own⟩).1 where
  hMasterBytes := hMasterBytes
  hClean := s0_preGenesis_preInitClean ks masterBytes
  initRoot :=
    let runner := preGenesisExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf
    let txInit := (stepTx ks.pool runner (s0_preGenesis ks) ⟨.terminal cInit, ans, own⟩).1
    .call { program_id := cInit.pool
            accounts := metasOf (s0_preGenesis ks) ⟨.terminal cInit, ans, own⟩
            data := vecOfSlice cInit.data }
      cInit.accounts [ks.payer] (debitFee (s0_preGenesis ks) ks.payer 5000)
      (runner.postState (s0_preGenesis ks) ⟨.terminal cInit, ans, own⟩)
      txInit.1.committed
      (bodyOf (s0_preGenesis ks) ⟨.terminal cInit, ans, own⟩).toExec
  initTail := []
  hInitCommitted := by
    have hNotTerm : ¬ hasTerminalMagic cInit.data := not_hasTerminalMagic_of_init cInit.data hInitMagic
    have hID : isInitOrDepositMagic cInit.data = true := by
      unfold isInitOrDepositMagic; exact decide_eq_true (Or.inl hInitMagic)
    dsimp only [stepTx, preGenesisExecRunner]
    rw [ite_eq_right (fun h => hNotTerm h.2), decide_eq_true hInitPool, hID]; rfl
  hInitInsts := rfl
  initIx := { program_id := cInit.pool
              accounts := metasOf (s0_preGenesis ks) ⟨.terminal cInit, ans, own⟩
              data := vecOfSlice cInit.data }
  initInfos := cInit.accounts
  initSg := [ks.payer]
  initB := debitFee (s0_preGenesis ks) ks.payer 5000
  initA :=
    (preGenesisExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf).postState
      (s0_preGenesis ks) ⟨.terminal cInit, ans, own⟩
  initOk :=
    (stepTx ks.pool
      (preGenesisExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envOf metasOf bodyOf)
      (s0_preGenesis ks) ⟨.terminal cInit, ans, own⟩).1.1.committed
  initBody := (bodyOf (s0_preGenesis ks) ⟨.terminal cInit, ans, own⟩).toExec
  hInitEq := rfl
  hInitProg := hInitPool
  hInitMagic := by rw [vecOfSlice_slice]; exact hInitMagic
  hInitMasterKey := ⟨mInitAcc, hInitIdx0, hInitMaster⟩

/-! ## 5. Symbolic Realistic-Query Combinators and Realistic Budget Constants -/

/-- Distinct 8-byte attacker SHA-256 query indexed by `j : Nat` (no kernel evaluation). -/
def attQuery7 (j : Nat) : Bytes :=
  [65, 83, 81, 56,
   ⟨j % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(j / 256) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(j / 65536) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(j / 16777216) % 256, Nat.mod_lt _ (by decide)⟩]

/-- Symbolic `m`-query SHA-256 oracle program returning `x` after asking `attQuery7 (m-1), ..., attQuery7 0`. -/
def askShaN {α : Type} : Nat → α → Program Bytes State α
  | 0, x => .done x
  | m + 1, x => .ask (attQuery7 m) (fun _ => askShaN m x)

/-- Symbolic induction: `eval H (askShaN m x)` records exactly `m` SHA-256 queries (never evaluated). -/
theorem eval_askShaN_len {α : Type} (H : Bytes → State) (m : Nat) (x : α) :
    (eval H (askShaN m x)).1.length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [askShaN, eval, List.length_cons, ih]

/-- Symbolic induction: `eval H (askShaN m x)` returns `x` (never evaluated). -/
theorem eval_askShaN_val {α : Type} (H : Bytes → State) (m : Nat) (x : α) :
    (eval H (askShaN m x)).2 = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [askShaN, eval, ih]

/-- Realistic symbolic budget constants (all exceeding real per-verification, per-honest-call,
and per-payment counts; NEVER kernel-evaluated on programs). -/
def realisticOwnQ7 : Nat := honestCallShaCap
def realisticA5Q7 : Nat := honestCallShaCap + 4 * 1587
def realisticA5QPExt7 : Nat := 10000 + 10000 + 8064 * 4
def realisticB6Work7 : Nat := 2 ^ 25
def realisticB6T7 : Nat := 2 ^ 30
def realisticB6QHkdf7 : Nat := 2 ^ 20
def realisticB6QA7 : Nat := 16
def realisticB6QPAdv7 : Nat := 10000
def realisticB6QPHon7 : Nat := 10000

/-- Symbolic verification of all realistic budget orderings (defeating `AuditB6Indep.witness_budgets_and_magic_check`). -/
theorem realisticBudgets7_valid :
    1585 < realisticOwnQ7 ∧
    pubFinishQueriesCore < realisticOwnQ7 ∧
    realisticOwnQ7 = honestCallShaCap ∧
    realisticOwnQ7 + 4 * 1587 < realisticB6Work7 ∧
    realisticB6Work7 + 1526 * 1 ≤ 2 ^ 100 ∧
    realisticB6Work7 + realisticOwnQ7 + 4 * 1587 < realisticB6T7 ∧
    1585 < realisticB6T7 ∧
    honestCallShaCap < realisticB6T7 ∧
    57 ≤ realisticB6QPHon7 ∧
    realisticA5QPExt7 = 52256 ∧
    concreteMaster384_v7.val.take 4 =
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC.val := by
  unfold realisticOwnQ7 realisticA5QPExt7 realisticB6Work7 realisticB6T7 realisticB6QPHon7
  rw [pubFinishQueriesCore_eq, honestCallShaCap_eq]
  refine ⟨by decide, by decide, rfl, by decide,
    le_trans (by decide : 2 ^ 25 + 1526 * 1 ≤ 2 ^ 26) (Nat.pow_le_pow_right Nat.zero_lt_two (by decide)),
    by decide, by decide, by decide, by decide, rfl, concreteMaster384_v7_magic⟩

#print axioms concreteMaster384_v7_magic
#print axioms mkPreGenesisKeys7_masterBytes
#print axioms s0_preGenesis_preInitClean
#print axioms s0_preGenesis_not_poolTreeStateInv
#print axioms processTraceAt7S_deposit_len_ge
#print axioms processTraceAt7S_withdrawal_stages
#print axioms preGenesisExecRunner_runtimeFaithful
#print axioms preGenesisExecRunner_init_derived
#print axioms preGenesisExecRunner_dep_derived
#print axioms preGenesisExecRunner_wdr_derived_of_committed
#print axioms preGenesisExecRunner_sourceStartClean
#print axioms eval_askShaN_len
#print axioms realisticBudgets7_valid

end AspisE2E.PreGenesisWitnessV7
