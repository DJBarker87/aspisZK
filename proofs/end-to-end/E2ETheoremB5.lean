import E2ETheoremA4
import E2ETheoremB5Run
import E2ETheoremB5Theft

/-!
# End-to-End Theorem B5: Bounded-Collision Single-Experiment Composed F1+F2 Soundness

Extends `E2ETheoremB4` (kept untouched) to close every finding of `docs/end-to-end/AUDIT-B4.md`:

1. **Bounded Poseidon2 collision assumptions with explicit reductions (AUDIT-B4 Finding 1)**:
   - **F2 theft**: replaces the unrestricted `∃ salt : Key` in `E2EPoolHonestNoteTheft4` and the
     absorbing predicate `observeTheftPacketCollisionFor` with explicit protected honest-note pairs
     `protectedInputs (sched i) (extra i)` (`≤ nNotes`) and `Bounded.CollisionBound` on
     `observeTheftCollisionStrategy5` at `Q_P_theft_b5 = Q_P_adv + Q_P_hon + 8000 * b.submissions +
     theftCollisionAllowance NU nNotes b.submissions` (`NU + 2 * nNotes + 204 * b.submissions`).
     Every simulated theft either breaks KDF-ROM (`epsB4`) or yields a concrete collision FOUND
     by deterministic search over finite query transcripts (`Bounded.wins`).
   - **F1 same-note double-spend**: replaces the free `collFoundA` predicate and `hReduceColl`
     premise with `Bounded.CollisionBound` on `f1CollisionStrategy` (`E2ETheoremA4`) at
     `Q_P_tot_b5 = Q_P_adv + Q_P_hon + 64 * b.submissions + 8000 * b.submissions +
     f1CollisionAllowance nPre nCamp` (`4 * (nPre + nCamp)`), with the reduction proved explicitly
     in `theoremA4_imp_badExtract_or_boundedWins`.
2. **Harmlessness of `calls = []` and nontriviality for submitting adversaries (AUDIT-B4 Finding 3)**:
   - `empty_calls_no_theft_b5`: `calls = [] → ¬ E2EPoolHonestNoteTheft5 keys calls L`.
   - Combined with `stopped_adversary_calls_empty_b5`, `submitting_adversary_emits_terminal_b5`
     (`E2ETheoremB5Run`), and `theoremA4_no_pool_debits_harmless` (`E2ETheoremA4`), stopped
     adversaries are proved harmless while any submitting adversary produces nonempty `calls` and
     nonempty `f1ReceiptVerdicts`.
3. **Ordered receipt-list synchronisation suffices for probability transfer (AUDIT-B4 Finding 4)**:
   - `receipt_sublist_suffices_for_theft_transfer` proves explicitly that ordered receipt-verdict
     `List.Sublist` (`f1ReceiptVerdicts ... frames` a sublist of `HonestCall.visible f2Log`,
     proved on `KeysFresh ∧ AllBatchNonZeroTape0` by `driver5_sync_sublist_of_fresh_nz`) is
     sufficient to transfer `E2EPoolHonestNoteTheft5` to `HonestNoteTheftContractFor` on
     `unifiedSeedMass`, without requiring identical whole traces or internal store equality.
4. **Pre-existing pools with arbitrary reachable history (AUDIT-B4 Finding 5)**:
   - `theoremB5_derives_pathLedger` derives `Reached.PathLedger` directly from any committed
     `AS8I` initialization transaction anywhere in `fullTs i seeds rc H` (including inside `nPre`)
     via `E2ETheoremA4.pathLedger_of_deployed_history`.
5. **Explicit metering (AUDIT-B4 Finding 6)**:
   - `Q := b.work + honestCallShaCap * b.calls` (`honestCallShaCap = 8 + 8 * 3,552,902 + (136 + 1,390) = 28,424,750`)
     and `kV := b.submissions` are discharged automatically from `OwnInClass`.
   - `Q_P_adv`, `Q_P_hon`, `t`, `Q_hkdf` remain explicit resource inputs of the theorem, while
     the reduction's internal Poseidon2 search queries (`f1CollisionAllowance`,
     `theftCollisionAllowance`) are explicitly added into `Q_P_tot_b5` and `Q_P_theft_b5`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AspisE2E.TheoremB5

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std
open AspisX2
open ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.NativeSol
open AspisRefine.Pool.Combined30 (VerifierRecord)
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.AsmGlue.Custody
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP AspisE2E.PortH.G3
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime
open AspisE2E.DriverReplay (project)
open AspisE2E.Bounded
open AspisE2E.TheoremA
open AspisE2E.TheoremB2Repair
open AspisE2E.TheoremB3 (extractedPoolCalls extractedPoolCalls_committed_and_frame callReceiptContext)
open AspisE2E.TheoremB4
open AspisE2E.WitnessHardnessN1 (Key epsB4)
open AspisE2E.F2WitnessIdeal (KDFRandomOracle realKDF)
open AspisE2E.F2Keyed
open AspisE2E.HKDFKeyIndep (HKDFKeyIndependence epsSha256Prf epsHKDFKeyIndepSha256
  idealKeyProduct pushLaw)
open AspisE2E.PoolRR (PoolTerminalCall PoolStatementImage poolRequestNullifier
  verifier_call_statement image_nullifier)
open AspisE2E.F2Average AspisE2E.F2Morning AspisE2E.F2Morning.Driver AspisE2E.F2Law
open AspisE2E.F2Morning.Probe
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure
open PTOP.R2L.FixWrap PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.Satisfier (walletMu walletNu wallet_product)
open PTOP.AspisPrivacyCertificate50P (PC50)
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem
open ManySpend.RrFinalM2 ManySpend.RrFix
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement
open AspisRREnv AspisRROwnFree AspisRRIdxGame AspisRRIdxFinal
open AspisRRPage AspisRRFastDec AspisRRPageOut AspisRRPageOut2Call AspisRRPageOut3Call AspisRRPageOut3Final7
open AspisE2E.F2Night (traceInputKey)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal compiledRow
  compactProofVecOfPublication Finset.univ Fintype.card
  realModelEarlyGuard realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
  MultiTable.provider MultiRpl.provider restoreView witnessPacket
  campaignEscapes Law.sigmaD AspisE2E.HKDFKeyIndep.uniformKeys idealKeyProduct pushLaw
  observeTheftPkProbeQAlg5 observeTheftCollisionStrategy5 observeCommonLaw

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Bounded Pool Theft Event, Exact Budgets, and Numeric Bounds -/

def emptyModelStore5 (hist : AspisRR.History) : WalletStore :=
  { nonces := [], history := hist }

theorem emptyModelStore5_nonces (hist : AspisRR.History) :
    (emptyModelStore5 hist).nonces = [] := rfl

theorem emptyModelStore5_nonces_length_le (hist : AspisRR.History) :
    (emptyModelStore5 hist).nonces.length ≤ 2 ^ 32 := Nat.zero_le _

def fullAttemptAvail5 : Nat → Fin 16 → Bool := fun _ _ => true

def rngCapOf5 (avail : Nat → Fin 8 → Fin 16 → Bool) (idx : Nat) : Nat :=
  firstFalseFrom (fun k => if h : k < 8 then avail idx ⟨k, h⟩ 0 else false) 8 0

theorem havBelow_rngCapOf5 (avail : Nat → Fin 8 → Fin 16 → Bool) :
    ∀ idx (k : Fin 8), k.val < rngCapOf5 avail idx →
      avail idx k 0 = fullAttemptAvail5 k.val 0 := by
  intro idx k hk
  have h := firstFalseFrom_true
    (fun j => if hj : j < 8 then avail idx ⟨j, hj⟩ 0 else false) 8 0 k.val (Nat.zero_le k.val) hk
  simp only [k.isLt, ↓reduceDIte] at h
  exact h

theorem havFail_rngCapOf5 (avail : Nat → Fin 8 → Fin 16 → Bool) :
    ∀ idx (h : rngCapOf5 avail idx < 8),
      avail idx ⟨rngCapOf5 avail idx, h⟩ 0 = false := by
  intro idx h
  have hf := firstFalseFrom_false
    (fun j => if hj : j < 8 then avail idx ⟨j, hj⟩ 0 else false) 8 0 (by simpa [rngCapOf5] using h)
  change (if h' : rngCapOf5 avail idx < 8 then avail idx ⟨rngCapOf5 avail idx, h'⟩ 0 else false) = false at hf
  simp only [h, ↓reduceDIte] at hf
  exact hf

theorem pairStoreSeen_nil_card_le5 : (pairStoreSeen []).card ≤ 2 ^ 80 := by
  simp [pairStoreSeen]

/-- **Unified Pool honest-note theft event (Theorem B5, closing AUDIT-B4 Finding 1)**:
There exists a committed Pool terminal call `t ∈ calls` whose loaded Pool request `inputs`
spends a nullifier belonging to an honest user — either matching an honest payment in
`honestBook L`, OR equal to `R0P.nullifierHash k salt` for an honest key `k ∈ keys.1` and a
finite listed protected honest note `(k, salt) ∈ keys.2` (covering both scheduled notes and
any finite list `extra i` of unspent honest notes, including theft by secret-key recovery, with
NO unrestricted `∃ salt : Key`).
Its Pool statement image is NOT an honest payment in `honestBook L`. -/
def E2EPoolHonestNoteTheft5
    (keys : List Key × List (Key × Key))
    (calls : List (PoolTerminalCall Unit))
    (L : List (HonestCall.Entry AspisRR.Public ManySpend.Request WireI Bytes State Unit)) : Prop :=
  ∃ t ∈ calls, ∃ (inputs : AspisX2.pair_forest.TerminalInputsV1),
    AspisX2.pair_forest.load_terminal_inputs_v1 t.program_id t.accounts t.data = .ok (.Ok inputs) ∧
    (∀ s, PoolStatementImage inputs.request s →
      s ∉ honestBook AspisRREnv.realSourceParser L) ∧
    ((∃ u ∈ honestBook AspisRREnv.realSourceParser L,
        absDigest (poolRequestNullifier inputs.request) = u.nullifier) ∨
     (∃ key ∈ keys.1, ∃ salt : Key, (key, salt) ∈ keys.2 ∧
        absDigest (poolRequestNullifier inputs.request) = R0P.nullifierHash key salt))

/-- Any execution with `calls = []` (in particular a stopped or non-submitting adversary)
cannot trigger `E2EPoolHonestNoteTheft5` (Requirement 3). -/
theorem empty_calls_no_theft_b5
    (keys : List Key × List (Key × Key))
    (L : List (HonestCall.Entry AspisRR.Public ManySpend.Request WireI Bytes State Unit)) :
    ¬ E2EPoolHonestNoteTheft5 keys [] L := by
  rintro ⟨_, ht, _⟩
  exact List.not_mem_nil ht

/-- Total Poseidon2 permutation budget for F1 same-note double-spend collision finding
in Theorem B5: external campaign/extraction calls (`Q_P_adv + Q_P_hon + 64 * kP + 8000 * kV`)
plus the explicit F1 search allowance `f1CollisionAllowance nPre nCamp = 4 * (nPre + nCamp)`. -/
def poseidonBudgetF1B5 (Q_P_adv Q_P_hon nPre nCamp : Nat) : Nat :=
  (Q_P_adv + Q_P_hon + 64 * (nPre + nCamp) + 8000 * (nPre + nCamp)) + f1CollisionAllowance nPre nCamp

/-- Total Poseidon2 permutation budget for F2 honest-note theft collision finding in Theorem B5:
external campaign/extraction calls (`Q_P_adv + Q_P_hon + 8000 * kSub`) plus the explicit F2
search allowance `theftCollisionAllowance NU nNotes kSub = NU + 2 * nNotes + 204 * kSub`. -/
def poseidonBudgetTheftB5 (Q_P_adv Q_P_hon NU nNotes kSub : Nat) : Nat :=
  (Q_P_adv + Q_P_hon + 8000 * kSub) + theftCollisionAllowance NU nNotes kSub

/-- Exact unified F1+F2 soundness bound for Theorem B5. -/
def b5ExactBound (NU Q kV Q_P_f1 QA Q_P_theft t Q_hkdf seenCard : Nat) (b : Budget) : ℚ :=
  (((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100 + epsP2Coll Q_P_f1) +
  ((((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100) +
    (epsB4 NU (QA + 101 * b.submissions) + epsP2Coll Q_P_theft) +
    epsHKDFKeyIndepSha256 NU t Q_hkdf) +
   freshNzFailBound b.calls seenCard)

/-- Simplified D4 unified F1+F2 soundness bound for Theorem B5 (`NU ≤ 2^20`, `Q_P_theft ≤ 2^114`). -/
def b5D4Bound (NU Q kV Q_P_f1 QA Q_P_theft t Q_hkdf : Nat) (b : Budget) : ℚ :=
  (((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100 + epsP2Coll Q_P_f1) +
  (((((b.work + b.submissions + b.calls : ℚ) +
    ((((QA + 101 * b.submissions : Nat) : ℚ) + 1) / (2 : ℚ) ^ 115 +
      3 * (Q_P_theft : ℚ) / (2 : ℚ) ^ 34)) / (2 : ℚ) ^ 100) +
    epsHKDFKeyIndepSha256 NU t Q_hkdf) +
   ((7814 : ℚ) / 10 ^ 6 * (b.calls : ℚ)) / (2 : ℚ) ^ 100)

/-! ## 2. Proof That Ordered Receipt Sublist Suffices for the Probability Transfer (Requirement 4) -/

private theorem frame_returnedRecords_singleton5 {R S : Type}
    (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Bytes → State) (n : Nat) (state : S) (f : ShaFrame R)
    (hf : f ∈ (eval H (canonicalShaCampaign dc lc select step n state [])).2)
    (rec : VerifierRecord Unit) (hrec : rec ∈ f.returnedRecords) :
    f.returnedRecords = [rec] := by
  obtain ⟨i, atFrame⟩ := List.mem_iff_getElem?.mp hf
  cases h : f.returnedRecords with
  | nil => rw [h] at hrec; cases hrec
  | cons hd tl =>
    cases tl with
    | nil =>
      rw [h] at hrec
      simp only [List.mem_singleton] at hrec
      rw [hrec]
    | cons next rest =>
      cases next with
      | invoke_for_return_data _ _ ix infos ret =>
        have atSecond : f.returnedRecords[1]? = some (.invoke_for_return_data () () ix infos ret) := by
          rw [h]; rfl
        have hImp := (canonicalShaCampaign_frame_record dc lc select step H n i 1 state []
          f atFrame ix infos ret atSecond).1
        omega

/-- **Sufficiency of ordered receipt-verdict correspondence (`receipt_sublist_suffices_for_theft_transfer`)**:
For ANY `canonicalShaCampaign` frame list `frames` and ANY F2 log `f2Log`, the ordered receipt
sublist relation
`(f1ReceiptVerdicts dc lc d0 padding otherProgId H frames).Sublist (HonestCall.visible f2Log)`
— without whole-trace equality or internal store equality — is sufficient to transfer
`E2EPoolHonestNoteTheft5` on `extractedPoolCalls pool (frames.map ShaFrame.visible)` into
`HonestNoteTheftContractFor wireIStatement keys f2Log`. -/
theorem receipt_sublist_suffices_for_theft_transfer {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 : Input) (padding : EntryContext)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (pool otherProgId : solana_pubkey.Pubkey)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (select : S → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (H : Bytes → State)
    (keys : List Key × List (Key × Key))
    (f2Log : List (HonestCall.Entry AspisRR.Public ManySpend.Request WireI Bytes State Unit))
    (hSub : (f1ReceiptVerdicts dc lc d0 padding otherProgId H
      (eval H (canonicalShaCampaign dc lc select step n state [])).2).Sublist
      (HonestCall.visible f2Log)) :
    let frames := (eval H (canonicalShaCampaign dc lc select step n state [])).2
    E2EPoolHonestNoteTheft5 keys (extractedPoolCalls pool (frames.map ShaFrame.visible)) f2Log →
      HonestNoteTheftContractFor wireIStatement keys f2Log := by
  intro frames hTheft
  obtain ⟨t, htMem, inputs, hLoad, hFreshStmt, hNull⟩ := hTheft
  obtain ⟨hProg, _, hFrame⟩ := extractedPoolCalls_committed_and_frame dc lc pool
    select step n state H t htMem
  obtain ⟨slot, rent, out, ownH, histH, hfMem⟩ := hFrame
  let f : ShaFrame Unit :=
    ⟨.terminal (terminalInput pool t.accounts t.data slot rent),
      Result.ok ((core.result.Result.Ok (), (), ()), out), ownH, histH⟩
  have hVal : Result.ok ((core.result.Result.Ok (), (), ()), out) =
      (ShaCall.terminal (terminalInput pool t.accounts t.data slot rent)).run dc lc H :=
    ((canonicalShaCampaign_trace dc lc select step H n state []).2.2 f hfMem).1
  obtain ⟨ctx, hCtxMem, hCtxCall⟩ := shared_receipt (dc := dc) (lc := lc) (H := H)
    (pool := pool) (accounts := t.accounts) (data := t.data) metas clone padding slot rent out hVal.symm
  obtain ⟨rec0, hRecMem, hRecCtx⟩ := List.mem_map.mp hCtxMem
  have hFRecs : f.returnedRecords = verifierRecords out := rfl
  have hSing : f.returnedRecords = [rec0] :=
    frame_returnedRecords_singleton5 dc lc _ _ H n state f hfMem rec0 (by rw [hFRecs]; exact hRecMem)
  have hCtxEq : callReceiptContext dc lc padding f.call f.answer = ctx := by
    unfold callReceiptContext
    have hSameRecs : (ShaFrame.mk f.call f.answer [] []).returnedRecords = f.returnedRecords := rfl
    rw [hSameRecs, hSing]
    exact hRecCtx
  have hfNe : f.call ≠ idleNoopCall otherProgId := fun hEq => by cases hEq
  have hInF1 : HonestCall.Seen.verdict
      (pubOfIdx d0 (callReceiptContext dc lc padding f.call f.answer))
      (rustVerdict H (callReceiptContext dc lc padding f.call f.answer)) ∈
      f1ReceiptVerdicts dc lc d0 padding otherProgId H frames := by
    unfold f1ReceiptVerdicts
    exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hfMem, decide_eq_true hfNe⟩, rfl⟩
  have hInF2 : HonestCall.Seen.verdict (pubOfIdx d0 ctx) (rustVerdict H ctx) ∈ HonestCall.visible f2Log := by
    rw [hCtxEq] at hInF1
    exact hSub.subset hInF1
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hInF2
  obtain ⟨inputs', s, hLoad', hV, hParse, hImg⟩ :=
    verifier_call_statement D d0 ContractAny H pool t.accounts t.data ctx hCtxCall
  rw [hProg] at hLoad
  have hInEq : inputs' = inputs :=
    core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
  subst hInEq
  rw [hV] at hk
  have hNf : s.nullifier = absDigest (poolRequestNullifier inputs'.request) :=
    image_nullifier inputs'.request s hImg
  refine ⟨k, pubOfIdx d0 ctx, s, hk, hParse, hFreshStmt s hImg, ?_⟩
  rcases hNull with ⟨u, hu, hEq⟩ | ⟨key0, hKey0, salt, hPair, hEq⟩
  · exact Or.inl ⟨u, hu, hNf.trans hEq⟩
  · exact Or.inr ⟨key0, hKey0, salt, hPair, hNf.trans hEq⟩

/-- Synchronised Pool→F2 theft bridge for Theorem B5, directly composing
`driver5_sync_sublist_of_fresh_nz` with `receipt_sublist_suffices_for_theft_transfer`. -/
theorem e2e_pool_honest_note_theft5_imp_contract {S UA W : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 : Input) (padding : EntryContext)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (pool : solana_pubkey.Pubkey)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (side : Multi.ScheduleSide (compiledRows schedule) (fixedFallback schedule.length hnonempty)
      (fixedEntry schedule.length hnonempty) walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (dom : Finset Bytes) (b : HonestCall.Budget)
    (base program : Fin b.calls → State)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (fullAdv : UnifiedAdversary4 W)
    (hC : OwnInClass own b ((fullAdv.toOwnDriver4 dc lc padding).project realKDF))
    (keys : List Key × List (Key × Key))
    (H : Bytes → State) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50)
    (hFresh : KeysFresh (seen s0) (uploadKeys H base program seeds))
    (hNz : AllBatchNonZeroTape0 (uploadKeys H base program seeds) rc) :
    let rows := compiledRows schedule
    let fb := fixedFallback schedule.length hnonempty
    let en := fixedEntry schedule.length hnonempty
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fb en side initial simInitial cost charges serialize exposed
    let K := uploadKeys H base program seeds
    let d := drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc
    let frames := (eval H (UnifiedAdversary4.driver4 dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext
      base program seeds rc own otherProgId (availState s0) b.submissions fullAdv)).2
    let f2Log := fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
      (fun sd : MultiTable.Seed rows => sd.realCoins)
      (Fwallet schedule fb stStore avail failure dupAbort)
      (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) ()
      ((fullAdv.toOwnDriver4 dc lc padding).project realKDF) d
    E2EPoolHonestNoteTheft5 keys (extractedPoolCalls pool (frames.map ShaFrame.visible)) f2Log →
      HonestNoteTheftContractFor wireIStatement keys f2Log := by
  intro rows fb en serialize RP K d frames f2Log
  have hSub := driver5_sync_sublist_of_fresh_nz dc lc d0 padding
    schedule hnonempty distinct stStore seen availState ioOk ioNext wc s0
    contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter
    zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
    A hA haw hae returned htg hg4 side initial simInitial cost charges exposed
    rngCap avail havBelow havFail failure dupAbort rest dom b base program own otherProgId fullAdv
    hC H seeds rc hFresh hNz
  exact receipt_sublist_suffices_for_theft_transfer dc lc D d0 padding ContractAny pool otherProgId
    metas clone
    (UnifiedAdversary4.select4 schedule hnonempty rngCap (aCap A) ioOk ioNext
      base program seeds rc own otherProgId (availState s0) fullAdv)
    UnifiedAdversary4.step4 b.submissions [] H keys f2Log hSub

private theorem listExpect_mono_b5 {T : Type} (ws : List (T × ℚ))
    (hnn : ∀ p ∈ ws, 0 ≤ p.2) (f g : T → ℚ) (h : ∀ x, f x ≤ g x) :
    (ws.map fun p => p.2 * f p.1).sum ≤ (ws.map fun p => p.2 * g p.1).sum := by
  induction ws with
  | nil => exact le_rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (h p.1) (hnn p List.mem_cons_self))
      (ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq)))

private theorem expectation_mono_b5 {T : Type} (L : Law T) (f g : T → ℚ) (h : ∀ x, f x ≤ g x) :
    expectation L f ≤ expectation L g :=
  listExpect_mono_b5 L.weights (fun p hp => L.nonnegative p hp) f g h

private theorem law_mass_eq_expectation_b5 {T : Type} (L : Law T) (P : T → Prop) :
    L.mass P = expectation L (fun x => if P x then (1 : ℚ) else 0) := by
  have hsum : ∀ ws : List (T × ℚ),
      (ws.map fun p => if P p.1 then p.2 else 0).sum =
      (ws.map fun p => p.2 * if P p.1 then (1 : ℚ) else 0).sum := by
    intro ws
    induction ws with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases hP : P p.1 <;> simp [hP]
  exact hsum L.weights

private theorem uploadSeedLaw_mass_mono_on_real5
    {F E_f : Type} [Field F] [Field E_f] [Fintype F] [Fintype E_f]
    {pivot : Fin 10 → Bool} {m : Nat}
    {P : Fin m → V1Close.PublicProtocol pivot F E_f}
    {D : Finset Bytes} {n : Nat}
    {rest : MultiCampaign.Rest P} {base program : Fin n → State}
    {E1 E2 : UploadSeedSample n (MultiRpl.Seed P) → Prop}
    (h : ∀ (seeds : Fin n → Fin 8 → Seed32) (H : Bytes → State) (rc : Fin n → PC50),
      E1 (seeds, rc, drawWithUploadKeys P D n rest H (uploadKeys H base program seeds) rc) →
      E2 (seeds, rc, drawWithUploadKeys P D n rest H (uploadKeys H base program seeds) rc)) :
    (uploadSeedLaw P D n rest base program).mass E1 ≤
      (uploadSeedLaw P D n rest base program).mass E2 := by
  rw [law_mass_eq_expectation_b5, law_mass_eq_expectation_b5]
  unfold uploadSeedLaw
  rw [expectation_bind, expectation_bind]
  apply expectation_mono_b5
  intro seeds
  rw [expectation_bind, expectation_bind]
  apply expectation_mono_b5
  intro H
  rw [expectation_push, expectation_push]
  apply expectation_mono_b5
  intro rc
  by_cases h1 : E1 (seeds, rc, drawWithUploadKeys P D n rest H (uploadKeys H base program seeds) rc)
  · simp [h1, h seeds H rc h1]
  · by_cases h2 : E2 (seeds, rc, drawWithUploadKeys P D n rest H (uploadKeys H base program seeds) rc)
    · simp [h1, h2]
    · simp [h1, h2]

private theorem mean_mono_b5 {α : Type} [Fintype α] (f g : α → ℚ) (h : ∀ a, f a ≤ g a) :
    AspisV8R19.OracleResampling.mean f ≤ AspisV8R19.OracleResampling.mean g := by
  unfold AspisV8R19.OracleResampling.mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

private theorem tableLawExp_mono_b5_top {T : Type} (law : Law T) (f g : T → ℚ)
    (h : ∀ x ∈ law.weights.map Prod.fst, f x ≤ g x) :
    tableLawExp law f ≤ tableLawExp law g := by
  have hsum : ∀ ws : List (T × ℚ), (∀ p ∈ ws, 0 ≤ p.2) → (∀ p ∈ ws, f p.1 ≤ g p.1) →
      (ws.map fun p => p.2 * f p.1).sum ≤ (ws.map fun p => p.2 * g p.1).sum := by
    intro ws
    induction ws with
    | nil => intro _ _; exact le_rfl
    | cons p rest ih =>
      intro hnn hfg
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hfg p List.mem_cons_self) (hnn p List.mem_cons_self))
        (ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
            (fun q hq => hfg q (List.mem_cons_of_mem _ hq)))
  exact hsum law.weights (fun p hp => law.nonnegative p hp)
    (fun p hp => h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))

/-! ## 3. Theorem B5: Bounded-Collision Single-Experiment Composed F1+F2 Soundness -/

/-- **Theorem B5 (Single-Experiment Composed F1+F2 Soundness, Bounded Collision Assumptions,
Generic Nonce Store)**.

Replaces every free/absorbing collision predicate and unrestricted salt existential in Theorem B4
with explicit bounded collision-search strategies (`Bounded.CollisionBound`):
- F1 same-note double spend: `f1CollisionStrategy` on `NotePreimage.commit` (width 3, allowance
  `4 * (nPre + nCamp)`), total budget `poseidonBudgetF1B5 Q_P_adv Q_P_hon nPre nCamp`;
- F2 honest-note theft: `observeTheftCollisionStrategy5` on `nullifierPair` (width 2, allowance
  `NU + 2 * nNotes + 204 * b.submissions`), total budget
  `poseidonBudgetTheftB5 Q_P_adv Q_P_hon NU nNotes b.submissions`. -/
theorem theoremB5_unified
    {Base I S_pre S_st UA W ViewAux Aux : Type}
    (NU : Nat)
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (Phi_real : Law I) (baseLaw : Law Base)
    (mkI : Base × (Fin NU → Key) → I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (ownerOf : ∀ i : I, Fin (sched i).length → Fin NU)
    (key : I → Fin NU → Key)
    (extra : I → List (Key × Key))
    (nNotes : Nat)
    (view : Fin NU → I → ViewAux)
    (saltsOf : ViewAux → List Key)
    (planOf : ViewAux → Key → PreparedWalletPlan)
    (aux : I → Aux)
    -- Prior chain history (`nPre` rounds from `deployState` to `initialState`, visible to BOTH F1 and F2)
    (preSelect : I → S_pre → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (preStep : I → S_pre → (c : ShaCall Unit) → c.Answer → S_pre)
    (sPre0 : I → S_pre)
    (nPre nCamp : Nat) (padding : EntryContext)
    (runner : I → CampaignValidatorRunner pool)
    (rootEnv : I → (Bytes → State) → Execution21 → InvocationSyscalls7)
    -- Real wallet nonce store (generic; instantiated to `inMemoryPairKeyStore` in `theoremB5_inMemory`)
    (stStore : StateOnlyMaskNonceStore S_st) (seen : S_st → Finset State)
    (availState : S_st → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S_st) (hseen0 : (seen s0).card ≤ 2 ^ 80)
    -- Prover / library / allocator rows (adopted)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initHist simInitHist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (AspisWideTower.WideExact × AspisWideTower.WideExact) →
      Option (CompPoly.CBivariate AspisWideTower.WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    -- ONE unified interactive adversary (compiled deterministically to BOTH F1 and F2)
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (uadv : List TypedPublic → Aux → UnifiedAdversary4 W)
    -- Unified budgets and explicit crypto resource parameters
    (b : Budget) (dom : Finset Bytes) (outside : Bytes → State)
    (base program : I → Fin b.calls → State)
    (t Q_hkdf QA Q_P_adv Q_P_hon : Nat) :
    let Q_P_f1_ext : Nat := Q_P_adv + Q_P_hon + 64 * (nPre + nCamp) + 8000 * (nPre + nCamp)
    let Q_P_f1 : Nat := poseidonBudgetF1B5 Q_P_adv Q_P_hon nPre nCamp
    let Q_P_theft_ext : Nat := Q_P_adv + Q_P_hon + 8000 * b.submissions
    let Q_P_theft : Nat := poseidonBudgetTheftB5 Q_P_adv Q_P_hon NU nNotes b.submissions
    let Q : Nat := b.work + honestCallShaCap * b.calls
    let kV : Nat := b.submissions
    let Phi_ideal := pushLaw (idealKeyProduct baseLaw NU) mkI
    let inSupp := fun i : I => i ∈ Phi_ideal.weights.map Prod.fst ∨ i ∈ Phi_real.weights.map Prod.fst
    let own := fun xs a o c x w => (ownDrv xs a o c x w).sha realKDF
    let fullAdv : I → UnifiedAdversary4 W := fun i =>
      UnifiedAdversary4.withPreHistory (preSelect i) (preStep i) nPre (sPre0 i) []
        (uadv (publicSchedule (sched i)) (aux i))
    let fullDrv : I → OwnDriver W EntryContext Unit := fun i =>
      (fullAdv i).toOwnDriver4 dc lc padding
    let rngCap := rngCapOf5 avail
    let select := fun (i : I) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      UnifiedAdversary4.select4 (sched i) (hnonempty i) rngCap (aCap fullAttemptAvail5)
        ioOk ioNext (base i) (program i) seeds rc (own (publicSchedule (sched i)) (aux i))
        system (availState s0) (fullAdv i)
    let driver := fun (i : I) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      canonicalShaCampaign dc lc (select i seeds rc) UnifiedAdversary4.step4 (nPre + nCamp) [] []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := fun (i : I) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      replayAdversary (project (driver i seeds rc) contexts) padding
    let fullProject := fun i => campaignTxLog pool (runner i) deployState
    let campProject := fun i stream => (campaignTxLog pool (runner i) deployState stream).drop nPre
    let fullTs := fun i seeds rc H => visibleTransactions (fullProject i) (eval H (driver i seeds rc)).2
    let campTxs := fun i seeds rc H => visibleTransactions (campProject i) (eval H (driver i seeds rc)).2
    let initialState := fun i seeds rc H =>
      campaignFinalState pool (runner i) deployState
        (((eval H (driver i seeds rc)).2.map ShaFrame.visible).take nPre)
    let after := fun i seeds rc H =>
      campaignFinalState pool (runner i) deployState
        ((eval H (driver i seeds rc)).2.map ShaFrame.visible)
    let calls := fun i seeds rc H =>
      extractedPoolCalls pool ((eval H (driver i seeds rc)).2.map ShaFrame.visible)
    let protectedKeys := fun i => ((List.finRange NU).map (key i), protectedInputs (sched i) (extra i))
    let serialize := payloadSerializer compactProofVecOfPublication
    let initial := emptyModelStore5 initHist
    let simInitial := emptyModelStore5 simInitHist
    let lawPage := fun i : I =>
      uploadLawInd (MultiTable.protocols (compiledRows (sched i))) dom b.calls (rest i) (base i) (program i)
    let lawSeed := fun i : I =>
      uploadSeedLaw (MultiTable.protocols (compiledRows (sched i))) dom b.calls (rest i) (base i) (program i)
    let f1Strat : I × ((Fin b.calls → Fin 8 → Seed32) × (Fin b.calls → PC50) × CampaignSample) →
        Bounded.Queries NotePreimage :=
      fun z => f1CollisionStrategy D d0 ContractAny (adv z.1 z.2.1 z.2.2.1) kV dc lc
        cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
        (fullTs z.1 z.2.1 z.2.2.1) nPre nCamp z.2.2.2
    -- Non-vacuity and exact round/budget constraints:
    1 ≤ NU →
    1 ≤ nCamp →
    b.submissions = nPre + nCamp →
    b.work + 1526 * b.calls ≤ 2 ^ 100 →
    b.submissions ≤ 2 ^ 100 →
    b.calls ≤ 2 ^ 20 →
    ∀ (hc1 : 1 ≤ b.calls)
      (hNotesCap : ∀ i ∈ Phi_ideal.weights.map Prod.fst, (protectedInputs (sched i) (extra i)).length ≤ nNotes)
      (fullDrvFn : List TypedPublic → Aux → OwnDriver W EntryContext Unit),
    (∀ i, inSupp i → fullDrv i = fullDrvFn (publicSchedule (sched i)) (aux i)) →
    -- Unified oracle domain containment (zero extra F1 oracle error on `unifiedSeedMass`):
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds,
      ∀ rc ∈ (tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) b.calls).weights.map Prod.fst,
      domV D d0 (adv i seeds rc) kV ⊆ dom ∪ cwsSet (base i) (program i) seeds) →
    -- F1 Solana runtime & native-vault premises (adopted rows, across `fullTs` / `campTxs`):
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H) tx) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ campTxs i seeds rc H,
      tx.1.committed = true → PreprocessFeePayerOwnerRow system tx.1) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions, AgaveExecutesPoolEntrypointRow pool (rootEnv i H r) r) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (∀ nv ∈ natives, 0 < nv.rentMin) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc, ∀ nv ∈ natives, ∀ H,
      NativeVaultShape pool (initialState i seeds rc H nv.vaultKey) ∧
      nv.rentMin ≤ (initialState i seeds rc H nv.vaultKey).copied_lamports.val) →
    -- Explicit bounded Poseidon2 collision assumption for F1 same-note double-spend
    -- (NO free `collFoundA`, NO `hReduceColl`):
    Bounded.CollisionBound
      (fun E => unifiedSeedMass b.calls Phi_real lawSeed
        (fun i x coins => E (i, (x.1, x.2.1, x.2.2.oracle, coins))))
      NotePreimage.commit 3 Q_P_f1_ext (f1CollisionAllowance nPre nCamp) f1Strat →
    -- F2 + synchronised real-wallet invariants across `inSupp`:
    ∀ (hA_avail : ∀ i, inSupp i → ∀ (j : Fin (sched i).length) (k : Fin 8),
        (((sched i)[j.val]'j.isLt).effects.data k.val).available = fullAttemptAvail5 k.val)
      (hdistinct : ∀ i, inSupp i →
        Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
      (hreturned : ∀ i, inSupp i → ∀ j : Fin (sched i).length,
        I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
      (hwt : ∀ i, inSupp i → ∀ (j : Fin (sched i).length) m k,
        ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
      (het : ∀ i, inSupp i → ∀ (j : Fin (sched i).length) q,
        ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
      (hmu : ∀ i, inSupp i → ∀ j : Fin (sched i).length,
        ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
      (hnu : ∀ i, inSupp i → ∀ j : Fin (sched i).length,
        ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
      (hguards : ∀ i, inSupp i → ∀ j : Fin (sched i).length,
        ((sched i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
        ((sched i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
        ((sched i)[j.val]'j.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
      (hC : ∀ i, inSupp i →
        OwnInClass (own (publicSchedule (sched i)) (aux i)) b
          ((fullDrvFn (publicSchedule (sched i)) (aux i)).project realKDF))
      (hdom : ∀ i (hi : i ∈ Phi_ideal.weights.map Prod.fst),
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i (Or.inl hi))
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i (Or.inl hi)) (hwt i (Or.inl hi)) (het i (Or.inl hi)) walletMu walletNu
          (hmu i (Or.inl hi)) (hnu i (Or.inl hi)) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        idxTableCarrier rows_i fb en side0 initial simInitial cost charges serialize exposed D d0 pad (rest i)
          (own (publicSchedule (sched i)) (aux i)) (pageOutBudget b)
          (pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
            rngCap (aCap fullAttemptAvail5) ioOk ioNext
            ((fullDrvFn (publicSchedule (sched i)) (aux i)).project realKDF) 0 (availState s0)) ⊆ dom)
      (hWithin : ∀ i ∈ Phi_ideal.weights.map Prod.fst,
        OwnDriver.Within (ownDrv (publicSchedule (sched i)) (aux i))
          (fullDrvFn (publicSchedule (sched i)) (aux i)) QA)
      (hKey : ∀ u b0 ks, key (mkI (b0, ks)) u = ks u)
      (hRowKey : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ row : Fin (sched i).length,
        traceInputKey (sched i)[row].compiled = key i (ownerOf i row))
      (hViewIndep : ∀ u b0 (ks ks' : Fin NU → Key), (∀ v, v ≠ u → ks v = ks' v) →
        (view u (mkI (b0, ks)), aux (mkI (b0, ks))) =
        (view u (mkI (b0, ks')), aux (mkI (b0, ks'))))
      (hPlanOf : ∀ u, ∀ i ∈ Phi_ideal.weights.map Prod.fst,
        planOf (view u i) (R0P.ownerKey (key i u)) = userMaskPlan sched hnonempty ownerOf u i)
      (hSaltsOf : ∀ u, ∀ i ∈ Phi_ideal.weights.map Prod.fst,
        saltsOf (view u i) = traceMaskSalts (sched i)),
    let theftContractWin := fun (i : I)
        (d : Draw Unit Bytes State (MultiTable.Seed (compiledRows (sched i)))) =>
      if hi : inSupp i then
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        HonestNoteTheftContractFor wireIStatement (protectedKeys i)
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows_i => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            ((fullDrvFn (publicSchedule (sched i)) (aux i)).project realKDF) d)
      else False
    let poolTheftWin := fun (i : I)
        (x : UploadSeedSample b.calls (MultiTable.Seed (compiledRows (sched i)))) =>
      if hi : inSupp i then
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        E2EPoolHonestNoteTheft5 (protectedKeys i) (calls i x.1 x.2.1 x.2.2.oracle)
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows_i => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            ((fullDrvFn (publicSchedule (sched i)) (aux i)).project realKDF) x.2.2)
      else False
    let unifiedBad5 := fun (i : I)
        (x : UploadSeedSample b.calls (MultiTable.Seed (compiledRows (sched i))))
        (coins : GSConcreteByteDecoderBank.RawCoins) =>
      TheoremA3Bad D d0 ContractAny (adv i x.1 x.2.1) kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports
        (fullTs i x.1 x.2.1) (campTxs i x.1 x.2.1) natives x.2.2.oracle coins ∨
      poolTheftWin i x
    -- Adopted F2 cryptographic assumptions (HKDF-SHA256 PRF, KDF-ROM, and explicit bounded
    -- Poseidon2 collision search via `Bounded.CollisionBound`):
    HKDFKeyIndependence (Law.sigmaD Phi_real lawPage) (Law.sigmaD Phi_ideal lawPage)
      epsSha256Prf NU t Q_hkdf (fun z => theftContractWin z.1 z.2) →
    (∀ s c' u,
      KDFRandomOracle (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s))
        (fun z => key z.1 u)
        (fun z => ((view u z.1, aux z.1), z.2))
        (observeTheftPkProbeQAlg5 Phi_ideal sched saltsOf planOf availState ioOk ioNext s0 fullAttemptAvail5 rngCap
          initial simInitial D d0 x0 interp hok ownDrv fullDrvFn b hc1 dom outside s c' QA)) →
    (∀ s c',
      Bounded.CollisionBound
        (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s)).mass
        nullifierPair 2 Q_P_theft_ext (theftCollisionAllowance NU nNotes b.submissions)
        (observeTheftCollisionStrategy5 Phi_ideal sched hnonempty key extra aux availState ioOk ioNext s0
          contents_exact htz fullAttemptAvail5 rngCap initial simInitial cost charges exposed
          D d0 x0 interp hok rest ownDrv fullDrvFn b dom outside
          (fun i hi => hdistinct i (Or.inl hi)) (fun i hi => hreturned i (Or.inl hi))
          (fun i hi => hwt i (Or.inl hi)) (fun i hi => het i (Or.inl hi))
          (fun i hi => hmu i (Or.inl hi)) (fun i hi => hnu i (Or.inl hi)) s c')) →
    -- Unified conclusions on ONE synchronised experiment:
    let badMass5 : ℚ :=
      unifiedSeedMass b.calls Phi_real lawSeed unifiedBad5
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs i seeds rc H)).Nodup) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc, ∀ nv ∈ natives, ∀ H,
      NativeVaultShape pool (after i seeds rc H nv.vaultKey) ∧
      nv.rentMin ≤ (after i seeds rc H nv.vaultKey).copied_lamports.val) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true →
      ∀ r ∈ tx.1.instructions, ∀ env ix accounts sg b0 a0 ok body log,
        r = .call ix accounts sg b0 a0 ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
    badMass5 ≤ b5ExactBound NU Q kV Q_P_f1 QA Q_P_theft t Q_hkdf (seen s0).card b ∧
    (NU ≤ 2 ^ 20 → Q_P_theft ≤ 2 ^ 114 →
      badMass5 ≤ b5D4Bound NU Q kV Q_P_f1 QA Q_P_theft t Q_hkdf b) := by
  intro Q_P_f1_ext Q_P_f1 Q_P_theft_ext Q_P_theft Q kV Phi_ideal inSupp own fullAdv fullDrv rngCap
    select driver contexts adv fullProject campProject fullTs campTxs initialState after calls
    protectedKeys serialize initial simInitial lawPage lawSeed f1Strat
    hNU1 hnCamp1 hSubEq hw hs hc hc1 hNotesCap
    fullDrvFn hFullDrvEq hDomV adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis hNatRent hNatInit
    hF1CR hA_avail hdistinct hreturned hwt het hmu hnu hguards hC hdom hWithin
    hKey hRowKey hViewIndep hPlanOf hSaltsOf theftContractWin poolTheftWin unifiedBad5 hHKDF hROM hCR badMass5
  have hkV1 : 1 ≤ kV := by
    dsimp only [kV]
    omega
  -- Step 1: Discharge F1 deterministic invariants + explicit bounded reduction `TheoremA3Bad → BadExtractV ∨ Bounded.wins`.
  have hF1Per : ∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc,
      (∀ H, ∀ m : solana_pubkey.Pubkey,
        (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs i seeds rc H)).Nodup) ∧
      (∀ nv ∈ natives, ∀ H, NativeVaultShape pool (after i seeds rc H nv.vaultKey) ∧
        nv.rentMin ≤ (after i seeds rc H nv.vaultKey).copied_lamports.val) ∧
      (∀ H, ∀ tx ∈ fullTs i seeds rc H, tx.1.committed = true → ∀ r ∈ tx.1.instructions,
        ∀ env ix accounts sg b0 a0 ok body log,
          r = .call ix accounts sg b0 a0 ok body → ix.program_id = pool →
          processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
          OnReplies log (fun _ infos' _ =>
            (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
            (AspisE2E.ReleaseIds.ReturnedIds →
              AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
              AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
      (∀ H coins,
        TheoremA3Bad D d0 ContractAny (adv i seeds rc) kV dc lc cellBytes1 refBytes borrow deref
          pool token system (cellBytes1 ∘ dc) cellLamports
          (fullTs i seeds rc) (campTxs i seeds rc) natives H coins →
        BadExtractV D d0 (adv i seeds rc) kV H coins ∨
        Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
          (f1Strat (i, (seeds, rc, H, coins)))) ∧
      (∀ g : Bytes → State,
        campaignMass (domV D d0 (adv i seeds rc) kV) g (BadExtractV D d0 (adv i seeds rc) kV) ≤
          ((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100) := by
    intro i hi seeds rc
    have hCi : OwnInClass (own (publicSchedule (sched i)) (aux i)) b
        (((fullAdv i).toOwnDriver4 dc lc padding).project realKDF) := by
      have hEq := hFullDrvEq i (Or.inr hi)
      dsimp only [fullDrv] at hEq
      rw [hEq]
      exact hC i (Or.inr hi)
    have hBud : ∀ H, (eval H (driver i seeds rc)).1.length ≤ Q ∧
        ((eval H (driver i seeds rc)).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV := by
      intro H
      have hb := UnifiedAdversary4.driver4_sha_budget_le dc lc padding
        (sched i) (hnonempty i) rngCap (aCap fullAttemptAvail5) ioOk ioNext
        (base i) (program i) seeds rc (own (publicSchedule (sched i)) (aux i))
        system (availState s0) b (fullAdv i) hCi H
      dsimp only [UnifiedAdversary4.driver4] at hb
      dsimp only [driver, select, Q, kV]
      rw [← hSubEq]
      exact hb
    have hCore := theoremA4_imp_badExtract_or_boundedWins dc lc D d0 ContractAny cellBytes1 refBytes
      borrow deref (select i seeds rc) UnifiedAdversary4.step4 nPre nCamp [] padding kV
      pool token system cellLamports rows deployState (runner i) (rootEnv i) natives
      (fun H => (hBud H).2)
      (adoptedTx i hi seeds rc) (hFeePayer i hi seeds rc) (hPoolExec i hi seeds rc)
      (hRetAttr i hi seeds rc) (hCopyVis i hi seeds rc) hNatRent (hNatInit i hi seeds rc)
    have hExt : ∀ g : Bytes → State,
        campaignMass (domV D d0 (adv i seeds rc) kV) g (BadExtractV D d0 (adv i seeds rc) kV) ≤
          ((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100 := by
      intro g
      exact badExtract_bound_d4_of_shared_sha dc lc D d0 ContractAny ContractReserve
        (select i seeds rc) UnifiedAdversary4.step4 (nPre + nCamp) [] padding Q kV hkV1
        (fun H => (hBud H).1) g
    exact ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2, hExt⟩
  -- Step 2: Apply bounded-collision real-wallet F2 theft bound `honest_note_theft_b5_bounded`.
  have hF2 := honest_note_theft_b5_bounded NU Phi_real baseLaw mkI sched hnonempty ownerOf key extra nNotes
    view saltsOf planOf aux stStore seen availState ioOk ioNext wc s0 hseen0
    contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter
    zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
    fullAttemptAvail5 rngCap avail (havBelow_rngCapOf5 avail) (havFail_rngCapOf5 avail) failure dupAbort
    initial simInitial (emptyModelStore5_nonces initHist) cost charges exposed D d0 pad x0 interp hok
    rest ownDrv fullDrvFn b dom outside base program ContractAny ContractReserve hw hs hc
    (emptyModelStore5_nonces_length_le simInitHist) hc1 t Q_hkdf QA Q_P_adv Q_P_hon
    hNotesCap (fun i hi => hA_avail i (Or.inl hi)) hdistinct hreturned hwt het hmu hnu
    (fun i hi => hguards i (Or.inl hi)) (fun i hi => hC i (Or.inl hi)) hdom hWithin
    hKey hRowKey hViewIndep hPlanOf hSaltsOf hHKDF hROM hCR
  -- Step 3: Split `unifiedBad5` on the SINGLE unified measure `unifiedSeedMass`.
  have hBadSplit :
      badMass5 ≤
        unifiedSeedMass b.calls Phi_real lawSeed
          (fun i x coins =>
            BadExtractV D d0 (adv i x.1 x.2.1) kV x.2.2.oracle coins ∨
            Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
              (f1Strat (i, (x.1, x.2.1, x.2.2.oracle, coins)))) +
        unifiedSeedMass b.calls Phi_real lawSeed (fun i x _ => poolTheftWin i x) := by
    refine (unifiedSeedMass_mono Phi_real lawSeed unifiedBad5
      (fun i x coins =>
        (BadExtractV D d0 (adv i x.1 x.2.1) kV x.2.2.oracle coins ∨
          Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
            (f1Strat (i, (x.1, x.2.1, x.2.2.oracle, coins)))) ∨
        poolTheftWin i x) ?_).trans (unifiedSeedMass_union_le Phi_real lawSeed _ _)
    intro i hi x coins hBad
    rcases hBad with hA3 | hTheft
    · exact Or.inl ((hF1Per i hi x.1 x.2.1).2.2.2.1 x.2.2.oracle coins hA3)
    · exact Or.inr hTheft
  -- Step 4: Bound F1 component (`BadExtractV ∨ Bounded.wins`) on `unifiedSeedMass`.
  have hA4Mass :
      unifiedSeedMass b.calls Phi_real lawSeed
        (fun i x coins =>
          BadExtractV D d0 (adv i x.1 x.2.1) kV x.2.2.oracle coins ∨
          Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
            (f1Strat (i, (x.1, x.2.1, x.2.2.oracle, coins)))) ≤
        ((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100 + epsP2Coll Q_P_f1 := by
    refine (unifiedSeedMass_union_le Phi_real lawSeed _ _).trans ?_
    refine add_le_add ?_ hF1CR
    exact unifiedSeedMass_f1_param_le Phi_real sched dom b.calls rest base program
      (fun i seeds rc => domV D d0 (adv i seeds rc) kV)
      (fun i seeds rc => BadExtractV D d0 (adv i seeds rc) kV)
      (((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100)
      hDomV (fun i hi seeds rc _ => (hF1Per i hi seeds rc).2.2.2.2)
  -- Step 5: Bound `poolTheftWin` via ordered receipt-list sync (`driver5_sync_sublist_of_fresh_nz`)
  -- on `KeysFresh ∧ AllBatchNonZeroTape0`, plus `freshNzFailBound` on its complement.
  have hPoolTheftLe :
      unifiedSeedMass b.calls Phi_real lawSeed (fun i x _ => poolTheftWin i x) ≤
        unifiedSeedMass b.calls Phi_real lawSeed (fun i x _ => theftContractWin i x.2.2) +
        unifiedSeedMass b.calls Phi_real lawSeed
          (fun i x _ => ¬ (KeysFresh (seen s0) (uploadKeys x.2.2.oracle (base i) (program i) x.1) ∧
            AllBatchNonZeroTape0 (uploadKeys x.2.2.oracle (base i) (program i) x.1) x.2.1)) := by
    refine le_trans ?_ (unifiedSeedMass_union_le Phi_real lawSeed _ _)
    unfold unifiedSeedMass
    apply tableLawExp_mono_b5_top Phi_real
    intro i hi
    apply mean_mono_b5
    intro _coins
    apply uploadSeedLaw_mass_mono_on_real5
    intro seeds H rc hPT
    by_cases hFN : KeysFresh (seen s0) (uploadKeys H (base i) (program i) seeds) ∧
        AllBatchNonZeroTape0 (uploadKeys H (base i) (program i) seeds) rc
    · left
      have hS : inSupp i := Or.inr hi
      dsimp only [poolTheftWin, theftContractWin] at hPT ⊢
      rw [dite_eq_left hS] at hPT ⊢
      have hCi : OwnInClass (own (publicSchedule (sched i)) (aux i)) b
          (((fullAdv i).toOwnDriver4 dc lc padding).project realKDF) := by
        have hEq := hFullDrvEq i hS
        dsimp only [fullDrv] at hEq
        rw [hEq]
        exact hC i hS
      have hEqDrv : fullDrvFn (publicSchedule (sched i)) (aux i) = (fullAdv i).toOwnDriver4 dc lc padding :=
        (hFullDrvEq i hS).symm
      have hDrawOr : (drawWithUploadKeys (MultiTable.protocols (compiledRows (sched i))) dom b.calls
          (rest i) H (uploadKeys H (base i) (program i) seeds) rc).oracle = H := rfl
      rw [hEqDrv] at hPT ⊢
      rw [hDrawOr] at hPT
      dsimp only [calls, driver, select] at hPT
      rw [← hSubEq] at hPT
      exact e2e_pool_honest_note_theft5_imp_contract dc lc D d0 padding ContractAny pool
        rows.metas rows.clone (sched i) (hnonempty i) (hdistinct i hS)
        stStore seen availState ioOk ioNext wc s0
        contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter
        zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
        fullAttemptAvail5 (hA_avail i hS) (hwt i hS) (het i hS) (hreturned i hS)
        (fun j => (hguards i hS j).2.1) (fun j => (hguards i hS j).2.2)
        (finite_compiled_schedule_side (sched i) (fixedFallback (sched i).length (hnonempty i))
          (fixedEntry (sched i).length (hnonempty i)) (hdistinct i hS)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i hS) (hwt i hS) (het i hS) walletMu walletNu
          (hmu i hS) (hnu i hS) wallet_product 0 (le_refl 0))
        initial simInitial cost charges exposed rngCap avail (havBelow_rngCapOf5 avail)
        (havFail_rngCapOf5 avail) (failure i) dupAbort (rest i) dom b (base i) (program i)
        (own (publicSchedule (sched i)) (aux i)) system (fullAdv i) hCi (protectedKeys i)
        H seeds rc hFN.1 hFN.2 hPT
    · right
      have hDrawOr : (drawWithUploadKeys (MultiTable.protocols (compiledRows (sched i))) dom b.calls
          (rest i) H (uploadKeys H (base i) (program i) seeds) rc).oracle = H := rfl
      rw [hDrawOr]
      exact hFN
  have hF2Eq :
      unifiedSeedMass b.calls Phi_real lawSeed (fun i x _ => theftContractWin i x.2.2) =
        tableLawExp Phi_real (fun i => (lawPage i).mass (theftContractWin i)) :=
    unifiedSeedMass_f2_eq Phi_real sched dom b.calls rest base program theftContractWin
  have hFreshFail := unifiedSeedMass_not_fresh_nz_le Phi_real sched dom b.calls rest base program (seen s0)
  refine ⟨fun i hi seeds rc => (hF1Per i hi seeds rc).1,
    fun i hi seeds rc => (hF1Per i hi seeds rc).2.1,
    fun i hi seeds rc => (hF1Per i hi seeds rc).2.2.1, ?_, ?_⟩
  · unfold b5ExactBound
    rw [hF2Eq] at hPoolTheftLe
    have hPoolBound := hPoolTheftLe.trans (add_le_add hF2.1 hFreshFail)
    exact hBadSplit.trans (add_le_add hA4Mass hPoolBound)
  · intro hNU hP2
    unfold b5D4Bound
    rw [hF2Eq] at hPoolTheftLe
    have hLin := freshNzFailBound_linear_le b.calls (seen s0).card hc hseen0
    have hPoolBound := hPoolTheftLe.trans (add_le_add (hF2.2 hNU hP2) (hFreshFail.trans hLin))
    exact hBadSplit.trans (add_le_add hA4Mass hPoolBound)

/-- **Theorem B5 (In-Memory Nonce Store — Zero Browser/JS Environment Rows)**.
Instantiates `theoremB5_unified` with the translated Rust `inMemoryPairKeyStore`. -/
abbrev theoremB5_inMemory
    {Base I S_pre W ViewAux Aux : Type}
    (NU : Nat)
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (Phi_real : Law I) (baseLaw : Law Base)
    (mkI : Base × (Fin NU → Key) → I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (ownerOf : ∀ i : I, Fin (sched i).length → Fin NU)
    (key : I → Fin NU → Key)
    (extra : I → List (Key × Key))
    (nNotes : Nat)
    (view : Fin NU → I → ViewAux)
    (saltsOf : ViewAux → List Key)
    (planOf : ViewAux → Key → PreparedWalletPlan)
    (aux : I → Aux)
    (preSelect : I → S_pre → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (preStep : I → S_pre → (c : ShaCall Unit) → c.Answer → S_pre)
    (sPre0 : I → S_pre)
    (nPre nCamp : Nat) (padding : EntryContext)
    (runner : I → CampaignValidatorRunner pool)
    (rootEnv : I → (Bytes → State) → Execution21 → InvocationSyscalls7)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initHist simInitHist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (AspisWideTower.WideExact × AspisWideTower.WideExact) →
      Option (CompPoly.CBivariate AspisWideTower.WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (uadv : List TypedPublic → Aux → UnifiedAdversary4 W)
    (b : Budget) (dom : Finset Bytes) (outside : Bytes → State)
    (base program : I → Fin b.calls → State)
    (t Q_hkdf QA Q_P_adv Q_P_hon : Nat) :=
  theoremB5_unified NU dc lc D d0 pad ContractAny ContractReserve cellBytes1 refBytes borrow deref
    pool token system cellLamports rows deployState natives Phi_real baseLaw mkI sched hnonempty
    ownerOf key extra nNotes view saltsOf planOf aux preSelect preStep sPre0 nPre nCamp padding
    runner rootEnv
    inMemoryPairKeyStore pairStoreSeen (fun _ : List (State × State) => ()) (fun _ => true) (fun _ => ())
    inMemoryPairKeyStore_contractLive ([] : List (State × State)) pairStoreSeen_nil_card_le5
    contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter
    zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
    avail failure dupAbort initHist simInitHist cost charges exposed x0 interp hok rest
    ownDrv uadv b dom outside base program t Q_hkdf QA Q_P_adv Q_P_hon

/-- **Pre-existing pool corollary for Theorem B5 (`theoremB5_derives_pathLedger`)**:
For ANY Pool master initialized by a committed `AS8I` transaction `initTx` anywhere in the
deployment-to-end history `fullTs H = pre ++ initTx :: rest` (including inside `nPre` prior
rounds before `initialState`), `pathLedger_of_deployed_history` derives its `Reached.PathLedger`
from the history rather than assuming it. -/
abbrev theoremB5_derives_pathLedger := @AspisE2E.TheoremA.pathLedger_of_deployed_history

#print axioms empty_calls_no_theft_b5
#print axioms receipt_sublist_suffices_for_theft_transfer
#print axioms e2e_pool_honest_note_theft5_imp_contract
#print axioms theoremB5_unified
#print axioms theoremB5_inMemory
#print axioms theoremB5_derives_pathLedger

end AspisE2E.TheoremB5
