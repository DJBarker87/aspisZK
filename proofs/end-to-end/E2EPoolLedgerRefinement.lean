import E2EUtxoConservation
import E2EPoolPoseidonBridge
import E2EPoolDecodeCanon
import E2EF16BoundCorollary
import DoubleSpendInductionMulti

/-!
# E2EPoolLedgerRefinement — M-F1-7 Phase C Pool-Side Refinement (`ObservedTransaction13` → `LedgerEvent`)

Defines the deterministic Pool-side map `projectTxSeq` from a committed sequence of the real
Solana transaction model (`ObservedTransaction13` / `Transactions13`, as used by M-F1-5
`codex/ds-inv-20261208` `7f7ddd1594d` and M-F1-6 `codex/e2e-f16-20261209` `b1151deb739`) to
`List LedgerEvent` (`E2EUtxoConservation.LedgerEvent`), and proves the **complete Pool-side half**
of `E2EUtxoConservation.LedgerHypotheses` with **ZERO unproved Pool bridges** and **ZERO unadopted
Pool library rows**:

1. **`hNullifiersNodup` from M-F1-5 (`pool_nullifiers_nodup_refines`)**:
   Follows **unconditionally** from M-F1-5's exact verbatim conclusion
   `(committedNullifiers pool ts).Nodup` (`PoolDoubleSpendSeq4.lean`), via
   `load_terminal_inputs_nullifier_canon` + `digest12ToM31_inj` (`E2EPoolPoseidonBridge.lean`).
   Zero extra hypotheses beyond M-F1-5.

2. **`hAuthenticAnchors` from M-F1-6 (`pool_authentic_anchors_refines`) — Phase C Closure**:
   - **Item (a) CLOSED**: replaces Phase B's `LeafEventFromRootBound` / `M_F1_6_BoundConclusion` /
     `TerminalRootExecutes` bridge by deriving all 5 root-call binding equalities, snapshot leaf
     canonicality, concrete checkpoint snapshot table `f16CheckpointTable`, and terminal anchor
     lookup directly from M-F1-6's exact premises (`F16SequenceHyps`) via
     `E2EF16BoundCorollary.checkpoint_tree_sequence_invariant_bound`, plus unconditional decoder
     canonicality (`E2EPoolDecodeCanon.load_deposit_inputs_asset_id_canon` and
     `load_terminal_inputs_commitments_canon`).
   - **Item (b) CLOSED (`FP2=ADOPTED`)**: discharges `FieldProjection2` directly from the
     **ADOPTED** Rust core library row `AspisContracts.CoreSliceIteratorModel.poolChunksM31_12`
     (adopted by the owner on 18 November 2026, `history/research/future-version/OWNER-DECISIONS-20261118.md` §11:
     "agree with rec"; via `E2EPoolDecodeCanon.poolChunksM31_12_implies_fieldProjection2`).

3. **`hSpendValid` (Verifier side, M-F1-3)**:
   Left explicitly as a named hypothesis citing M-F1-3 (`codex/e2e-f13-20261209` `871688573d4`:
   `native_debits_backed_unaided` / `spl_debits_backed_unaided` + `GSByteJointSpendExtractor.returned_valid`).
   Waits for the HVZK root replay (`codex/hvzk-pin-20261209` `e2463e06235`).

4. **Combined Pool-side refinement (`pool_ledger_refinement_to_conservation`)**:
   Assembles `LedgerHypotheses (projectF16Seq ...) extW` from M-F1-5 + M-F1-6 (`F16SequenceHyps`) +
   adopted `poolChunksM31_12` + verifier-side `hSpendValid`, and applies
   `utxo_conservation_dichotomy_split` (`E2EUtxoConservation.lean`), keeping
   `SeqNoteCommitmentZeroPreimage` separate and unadopted.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PoolLedgerRefinement

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert
open AspisSequenceInvariants.Multi
open AspisE2E.MerkleForest AspisE2E.UtxoConservation AspisE2E.PoolPoseidonBridge
open AspisE2E.PoolDecodeCanon
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary

attribute [local instance] Classical.propDecidable

/-! ## 1. Verbatim M-F1-5 Nullifier Extraction (`PoolDoubleSpendSeq4.lean:78-100`) -/

/-- Verbatim alias matching `PoolDoubleSpendSeq4.lean` (`NullifierWords := Digest12`). -/
abbrev NullifierWords := Digest12

/-- Verbatim from `PoolDoubleSpendSeq4.lean:78-88` (`codex/ds-inv-20261208` `7f7ddd1594d`). -/
def rootNullifier (pool : solana_pubkey.Pubkey) : Execution21 → Option NullifierWords
  | .call ix infos _ _ _ _ _ =>
    if ix.program_id = pool then
      if h : ∃ (inputs : pair_forest.TerminalInputsV1) (n : NullifierWords),
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputs.request.public = .ok n then
        some (Classical.choose (Classical.choose_spec h))
      else none
    else none
  | _ => none

/-- Verbatim from `PoolDoubleSpendSeq4.lean:92-94`. -/
def txNullifiers (pool : solana_pubkey.Pubkey) (t : ObservedTransaction13) :
    List NullifierWords :=
  rootsNullifiers (rootNullifier pool) t.1.instructions

/-- Verbatim from `PoolDoubleSpendSeq4.lean:97-100`.
M-F1-5 (`PoolSeq4.pool_sequence_no_double_spend`) concludes `(committedNullifiers pool ts).Nodup`. -/
def committedNullifiers (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    List NullifierWords :=
  committedNullifiersMulti (fun t : ObservedTransaction13 => t.1.committed)
    (fun t : ObservedTransaction13 => t.1.instructions) (rootNullifier pool) ts

theorem rootNullifier_of_call
    {pool : solana_pubkey.Pubkey}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {s : Bool} {body : Execution21}
    {inputs : pair_forest.TerminalInputsV1} {n : NullifierWords}
    (hProg : ix.program_id = pool)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs))
    (hNull : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok n) :
    rootNullifier pool (.call ix infos sg b a s body) = some n := by
  unfold rootNullifier
  have hex : ∃ (inputs' : pair_forest.TerminalInputsV1) (n' : NullifierWords),
      pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs') ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs'.request.public = .ok n' := ⟨inputs, n, hLoad, hNull⟩
  simp only [hProg, ↓reduceIte, hex, ↓reduceDIte]
  have hSpec := Classical.choose_spec (Classical.choose_spec hex)
  have hInEq : Classical.choose hex = inputs :=
    core.result.Result.Ok.inj (Result.ok_injective (hSpec.1.symm.trans hLoad))
  have hN1 : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok (Classical.choose (Classical.choose_spec hex)) :=
    hInEq ▸ hSpec.2
  exact congrArg some (Result.ok_injective (hN1.symm.trans hNull))

theorem rootNullifier_canon {pool : solana_pubkey.Pubkey} {r : Execution21} {n : NullifierWords}
    (h : rootNullifier pool r = some n) : CanonicalWords11 n := by
  cases r with
  | atom _ _ => simp [rootNullifier] at h
  | seq _ _ => simp [rootNullifier] at h
  | call ix infos sg b a ok body =>
    unfold rootNullifier at h
    by_cases hP : ix.program_id = pool
    · simp only [hP, ↓reduceIte] at h
      by_cases hex : ∃ (inputs : pair_forest.TerminalInputsV1) (n' : NullifierWords),
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputs.request.public = .ok n'
      · simp only [hex, ↓reduceDIte, Option.some.injEq] at h
        subst h
        have hSpec := Classical.choose_spec (Classical.choose_spec hex)
        exact (load_terminal_inputs_nullifier_canon hSpec.1 hSpec.2).1
      · simp only [hex, ↓reduceDIte] at h; cases h
    · simp only [hP, ↓reduceIte] at h; cases h

theorem committedNullifiers_canon {pool : solana_pubkey.Pubkey} {ts : List ObservedTransaction13}
    {n : NullifierWords} (hn : n ∈ committedNullifiers pool ts) : CanonicalWords11 n := by
  unfold committedNullifiers committedNullifiersMulti at hn
  rw [List.mem_flatMap] at hn
  obtain ⟨t, _, ht⟩ := hn
  by_cases hc : t.1.committed = true
  · simp only [hc, ↓reduceIte, rootsNullifiers, List.mem_filterMap] at ht
    obtain ⟨r, _, hr⟩ := ht
    exact rootNullifier_canon hr
  · simp [hc] at ht

theorem terminal_nullifier_eq (p : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1) :
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier p =
      .ok (match p with | .PrivateTransfer pt => pt.nullifier | .Withdrawal wd => wd.nullifier) := by
  cases p <;> rfl

/-! ## 2. Deterministic Pool-to-`LedgerEvent` Projection (`projectTxSeq`, `projectF16Seq`) -/

private def bytes32ToList (a : Array U8 32#usize) : List (Fin 256) :=
  a.val.map fun b => ⟨b.val, b.hBounds⟩

private def bytes32ToFn (a : Array U8 32#usize) : Fin 32 → Fin 256 :=
  fun i => ⟨(a.val[i.val]'(by simp)).val, (a.val[i.val]'(by simp)).hBounds⟩

private def frontierToM31 (f : Array Digest12 20#usize) : Fin 20 → DigestM31 :=
  fun i => digest12ToM31 (f.val[i.val]'(by simp))

/-- Deterministic map from decoded Pool `pair_forest.TerminalInputsV1` (`AspisX2`) to
the semantic public statement `R0P.Public M31` (`E2EUtxoConservation`). -/
def terminalInputsToPublic (inputs : pair_forest.TerminalInputsV1) : R0P.Public M31 :=
  match inputs.request.public with
  | .PrivateTransfer p =>
      { variant := .privateTransfer
        anchor := digest12ToM31 p.anchor_root
        nullifier := digest12ToM31 p.nullifier
        assetId := m31ToExact p.asset_id
        recipient := some (digest12ToM31 p.recipient_commitment)
        change := digest12ToM31 p.change_commitment
        withdrawalAmount := none
        nextPairIndex := inputs.lane.tree.next_leaf_index.val
        snapshotFrontier := frontierToM31 inputs.lane.tree.frontier
        nextRoot := digest12ToM31 inputs.lane.tree.root
        nextFrontier := frontierToM31 inputs.lane.tree.frontier
        pool := bytes32ToList p.pool
        deploymentDomain := bytes32ToList p.deployment_domain
        destination := none
        fee_amount := ⟨p.fee_amount.val, p.fee_amount.hBounds⟩
        fee_payout_token_account := bytes32ToFn p.fee_payout_token_account
        delivery_digest := bytes32ToFn p.delivery_digest
        anchor_sequence := ⟨p.anchor_sequence.val, p.anchor_sequence.hBounds⟩ }
  | .Withdrawal w =>
      { variant := .withdrawal
        anchor := digest12ToM31 w.anchor_root
        nullifier := digest12ToM31 w.nullifier
        assetId := m31ToExact w.asset_id
        recipient := none
        change := digest12ToM31 w.change_commitment
        withdrawalAmount := some (m31ToExact w.amount)
        nextPairIndex := inputs.lane.tree.next_leaf_index.val
        snapshotFrontier := frontierToM31 inputs.lane.tree.frontier
        nextRoot := digest12ToM31 inputs.lane.tree.root
        nextFrontier := frontierToM31 inputs.lane.tree.frontier
        pool := bytes32ToList w.pool
        deploymentDomain := bytes32ToList w.deployment_domain
        destination := some (bytes32ToList w.destination_token_account)
        fee_amount := ⟨w.fee_amount.val, w.fee_amount.hBounds⟩
        fee_payout_token_account := bytes32ToFn w.fee_payout_token_account
        delivery_digest := bytes32ToFn w.delivery_digest
        anchor_sequence := ⟨w.anchor_sequence.val, w.anchor_sequence.hBounds⟩ }

theorem terminalInputsToPublic_anchor (inputs : pair_forest.TerminalInputsV1) :
    (terminalInputsToPublic inputs).anchor = digest12ToM31 (terminalAnchorRoot inputs.request) := by
  unfold terminalInputsToPublic terminalAnchorRoot
  cases inputs.request.public <;> rfl

theorem terminalInputsToPublic_nullifier {inputs : pair_forest.TerminalInputsV1} {n : Digest12}
    (hNull : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok n) :
    (terminalInputsToPublic inputs).nullifier = digest12ToM31 n := by
  have hEq := terminal_nullifier_eq inputs.request.public
  have hn := Result.ok_injective (hNull.symm.trans hEq)
  subst hn
  unfold terminalInputsToPublic
  cases inputs.request.public <;> rfl

theorem terminalInputsToPublic_pairLeaf_transfer
    {inputs : pair_forest.TerminalInputsV1}
    {pt : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1}
    (hPub : inputs.request.public = .PrivateTransfer pt)
    (hRec : CanonicalWords11 pt.recipient_commitment)
    (hChg : CanonicalWords11 pt.change_commitment) :
    terminalPairLeaf (terminalInputsToPublic inputs) =
      some (digest12ToM31 (poolCompress pt.recipient_commitment pt.change_commitment)) := by
  unfold terminalPairLeaf terminalInputsToPublic
  rw [hPub]
  simp only [Option.map_some]
  congr 1
  exact (poolCompress_toM31 pt.recipient_commitment pt.change_commitment hRec hChg).symm

theorem terminalInputsToPublic_pairLeaf_withdrawal
    {inputs : pair_forest.TerminalInputsV1}
    {wd : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1}
    (hPub : inputs.request.public = .Withdrawal wd)
    (hChg : CanonicalWords11 wd.change_commitment) :
    terminalPairLeaf (terminalInputsToPublic inputs) =
      some (digest12ToM31 (poolCompress wd.change_commitment AspisRefine.PoolHash2.zeroDigest)) := by
  unfold terminalPairLeaf terminalInputsToPublic
  rw [hPub]
  rw [poolCompress_toM31 wd.change_commitment AspisRefine.PoolHash2.zeroDigest hChg zero_canonical,
      digest12ToM31_zeroDigest]

/-- Predicate that a Pool root call `(infos, data)` is a single-master deposit targeting `master`. -/
def RootDepositWitness (pool master : solana_pubkey.Pubkey)
    (infos : Slice solana_account_info.AccountInfo) (data : Slice U8) : Prop :=
  ∃ (dInputs : pair_forest.DepositInputsV1) (drv : deposit.DepositRequestV1)
    (a0 : solana_account_info.AccountInfo) (comm : Digest12) (lane : U8),
    pair_forest.load_deposit_inputs_v1 pool infos data = .ok (.Ok dInputs) ∧
    pair_forest.decode_pair_forest_deposit_instruction_v1 data = .ok (.Ok drv) ∧
    Slice.index_usize infos 0#usize = .ok a0 ∧ a0.key = master ∧
    aspis_statement.pool_v1.format.pool_v1_note_commitment
      drv.owner_key drv.amount dInputs.master.identity.asset_id drv.salt = .ok comm ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 comm = .ok (.Ok lane) ∧
    lane.val < 8

/-- Predicate that a Pool root call `(infos, data)` is a single-master terminal targeting `masterBytes`. -/
def RootTerminalWitness (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (infos : Slice solana_account_info.AccountInfo) (data : Slice U8) : Prop :=
  ∃ (tInputs : pair_forest.TerminalInputsV1) (n : Digest12),
    pair_forest.load_terminal_inputs_v1 pool infos data = .ok (.Ok tInputs) ∧
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      tInputs.request.public = .ok n ∧
    terminalPoolBytes tInputs.request = masterBytes

/-- Deterministic projection of a single root `Execution21` to `Option LedgerEvent`
(single-master deposits `AS8D` and single-master terminals `ASQ8`; mutually disjoint by
`load_deposit_vs_terminal_disjoint`). -/
def rootToEvent (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize) :
    Execution21 → Option LedgerEvent
  | .call ix infos _ _ _ _ _ =>
    if ix.program_id = pool then
      if hDep : RootDepositWitness pool master infos ix.data.slice then
        let dInputs := Classical.choose hDep
        let h1 := Classical.choose_spec hDep
        let drv := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let _a0 := Classical.choose h2
        let h3 := Classical.choose_spec h2
        let _comm := Classical.choose h3
        let h4 := Classical.choose_spec h3
        let lane := Classical.choose h4
        let hSpec := Classical.choose_spec h4
        some (.deposit
          ⟨lane.val, hSpec.2.2.2.2.2.2⟩
          (digest12ToM31 drv.owner_key)
          ⟨drv.amount.val, (decode_deposit_canon_and_lt hSpec.2.1).2.2.1⟩
          (m31ToExact dInputs.master.identity.asset_id)
          (digest12ToM31 drv.salt))
      else if hTerm : RootTerminalWitness pool masterBytes infos ix.data.slice then
        let tInputs := Classical.choose hTerm
        let h1 := Classical.choose_spec hTerm
        let _n := Classical.choose h1
        let hSpec := Classical.choose_spec h1
        some (.terminal
          ⟨tInputs.output_lane.val, (load_terminal_inputs_nullifier_canon hSpec.1 hSpec.2.1).2⟩
          (terminalInputsToPublic tInputs))
      else none
    else none
  | _ => none

theorem rootToEvent_of_deposit
    {pool master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    {dInputs : pair_forest.DepositInputsV1} {drv : deposit.DepositRequestV1}
    {a0 : solana_account_info.AccountInfo} {comm : Digest12} {lane : U8} (hLaneLt : lane.val < 8)
    (hProg : ix.program_id = pool)
    (hLoad : pair_forest.load_deposit_inputs_v1 pool infos ix.data.slice = .ok (.Ok dInputs))
    (hDrv : pair_forest.decode_pair_forest_deposit_instruction_v1 ix.data.slice = .ok (.Ok drv))
    (hA0 : Slice.index_usize infos 0#usize = .ok a0) (hMaster : a0.key = master)
    (hComm : aspis_statement.pool_v1.format.pool_v1_note_commitment
      drv.owner_key drv.amount dInputs.master.identity.asset_id drv.salt = .ok comm)
    (hLane : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 comm = .ok (.Ok lane)) :
    rootToEvent pool master masterBytes (.call ix infos sg b a ok body) =
      some (.deposit ⟨lane.val, hLaneLt⟩ (digest12ToM31 drv.owner_key)
        ⟨drv.amount.val, (decode_deposit_canon_and_lt hDrv).2.2.1⟩
        (m31ToExact dInputs.master.identity.asset_id) (digest12ToM31 drv.salt)) := by
  have hDep : RootDepositWitness pool master infos ix.data.slice :=
    ⟨dInputs, drv, a0, comm, lane, hLoad, hDrv, hA0, hMaster, hComm, hLane, hLaneLt⟩
  unfold rootToEvent
  simp only [hProg, ↓reduceIte, hDep, ↓reduceDIte]
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hDep))))
  have hdEq : Classical.choose hDep = dInputs :=
    core.result.Result.Ok.inj (Result.ok_injective (hSpec.1.symm.trans hLoad))
  have hDrvEq : Classical.choose (Classical.choose_spec hDep) = drv :=
    core.result.Result.Ok.inj (Result.ok_injective (hSpec.2.1.symm.trans hDrv))
  have hCommEq : Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hDep))) = comm := by
    have hEqLhs :
        aspis_statement.pool_v1.format.pool_v1_note_commitment
          (Classical.choose (Classical.choose_spec hDep)).owner_key
          (Classical.choose (Classical.choose_spec hDep)).amount
          (Classical.choose hDep).master.identity.asset_id
          (Classical.choose (Classical.choose_spec hDep)).salt =
        aspis_statement.pool_v1.format.pool_v1_note_commitment
          drv.owner_key drv.amount dInputs.master.identity.asset_id drv.salt :=
      congrArg (fun p : deposit.DepositRequestV1 × pair_forest.DepositInputsV1 =>
        aspis_statement.pool_v1.format.pool_v1_note_commitment
          p.1.owner_key p.1.amount p.2.master.identity.asset_id p.1.salt)
        (show (Classical.choose (Classical.choose_spec hDep), Classical.choose hDep) = (drv, dInputs) from
          Prod.ext hDrvEq hdEq)
    exact Result.ok_injective ((hSpec.2.2.2.2.1.symm.trans hEqLhs).trans hComm)
  have hLaneEq : Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hDep)))) = lane := by
    have hEqLhs := congrArg aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 hCommEq
    exact core.result.Result.Ok.inj (Result.ok_injective ((hSpec.2.2.2.2.2.1.symm.trans hEqLhs).trans hLane))
  refine congrArg some ?_
  congr 1
  · exact Fin.ext (congrArg UScalar.val hLaneEq)
  · exact congrArg (fun d => digest12ToM31 d.owner_key) hDrvEq
  · exact Fin.ext (congrArg (fun d => d.amount.val) hDrvEq)
  · exact congrArg (fun d => m31ToExact d.master.identity.asset_id) hdEq
  · exact congrArg (fun d => digest12ToM31 d.salt) hDrvEq

theorem rootToEvent_of_terminal
    {pool master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    {tInputs : pair_forest.TerminalInputsV1} {n : Digest12}
    (hProg : ix.program_id = pool)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok tInputs))
    (hNull : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      tInputs.request.public = .ok n)
    (hMaster : terminalPoolBytes tInputs.request = masterBytes) :
    rootToEvent pool master masterBytes (.call ix infos sg b a ok body) =
      some (.terminal ⟨tInputs.output_lane.val, (load_terminal_inputs_nullifier_canon hLoad hNull).2⟩
        (terminalInputsToPublic tInputs)) := by
  have hNoDep : ¬ RootDepositWitness pool master infos ix.data.slice := by
    rintro ⟨dInputs, _, _, _, _, hDepLoad, _⟩
    exact load_deposit_vs_terminal_disjoint hDepLoad hLoad
  have hTerm : RootTerminalWitness pool masterBytes infos ix.data.slice :=
    ⟨tInputs, n, hLoad, hNull, hMaster⟩
  unfold rootToEvent
  simp only [hProg, ↓reduceIte, hNoDep, hTerm, ↓reduceDIte]
  have hSpec := Classical.choose_spec (Classical.choose_spec hTerm)
  have htEq : Classical.choose hTerm = tInputs :=
    core.result.Result.Ok.inj (Result.ok_injective (hSpec.1.symm.trans hLoad))
  refine congrArg some ?_
  congr 1
  · exact Fin.ext (congrArg (fun x => x.output_lane.val) htEq)
  · exact congrArg terminalInputsToPublic htEq

/-- Events emitted for root `(i, j)` in a committed transaction: the root's deposit/terminal event
(if any) followed by any checkpoint snapshots recorded at `(i, j)`. -/
def rootEvents (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (i j : Nat) (r : Execution21) : List LedgerEvent :=
  (rootToEvent pool master masterBytes r).toList ++
    (ckAt i j).map (fun ll => LedgerEvent.checkpoint (fun l => (ll l).map digest12ToM31))

/-- Events emitted for transaction `i`: empty if uncommitted, otherwise the flat concatenation of
`rootEvents` over `j = 0 .. t.1.instructions.length - 1`. -/
def txEvents (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (i : Nat) (t : ObservedTransaction13) : List LedgerEvent :=
  if t.1.committed = true then
    (List.range t.1.instructions.length).flatMap fun j =>
      match t.1.instructions[j]? with
      | some r => rootEvents pool master masterBytes ckAt i j r
      | none => []
  else []

/-- **Deterministic Pool-side Ledger Map (`projectTxSeq`)**:
maps a sequence `ts : List ObservedTransaction13` (and checkpoint snapshot table `ckAt`) to a
chronologically ordered `List LedgerEvent`. -/
def projectTxSeq (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) : List LedgerEvent :=
  (List.range ts.length).flatMap fun i =>
    match ts[i]? with
    | some t => txEvents pool master masterBytes ckAt i t
    | none => []

/-- Canonical M-F1-6 checkpoint table extracted directly from `checkpoint_tree_sequence_invariant_bound`. -/
def f16CheckpointTable
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hF16 : F16SequenceHyps pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    Nat → Nat → List (Fin 8 → List Digest12) :=
  Classical.choose (checkpoint_tree_sequence_invariant_bound hF16)

/-- Canonical projected ledger event list for an M-F1-6 Pool sequence `initTx :: rest`. -/
def projectF16Seq
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hF16 : F16SequenceHyps pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    List LedgerEvent :=
  projectTxSeq pool master masterBytes (f16CheckpointTable hF16) (initTx :: rest)

/-! ## 3. Invariance of On-Chain Deposit, Withdrawal, and Fee Totals Under `ckAt` -/

private theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_map_ck_zero (l : List (Fin 8 → List Digest12)) (g : LedgerEvent → Nat)
    (hZero : ∀ ll, g (.checkpoint ll) = 0) :
    ((l.map fun ll => LedgerEvent.checkpoint (fun k => (ll k).map digest12ToM31)).map g).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, hZero, zero_add]; exact ih

private theorem projectTxSeq_sum_ckAt_indep
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ck1 ck2 : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13)
    (g : LedgerEvent → Nat) (hZero : ∀ ll, g (.checkpoint ll) = 0) :
    ((projectTxSeq pool master masterBytes ck1 ts).map g).sum =
      ((projectTxSeq pool master masterBytes ck2 ts).map g).sum := by
  unfold projectTxSeq
  rw [sum_map_flatMap, sum_map_flatMap]
  congr 1
  apply List.map_congr_left
  intro i _
  cases ts[i]? with
  | none => rfl
  | some t =>
    dsimp only
    unfold txEvents
    split_ifs
    · rw [sum_map_flatMap, sum_map_flatMap]
      congr 1
      apply List.map_congr_left
      intro j _
      cases t.1.instructions[j]? with
      | none => rfl
      | some r =>
        dsimp only
        unfold rootEvents
        rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
        rw [sum_map_ck_zero (ck1 i j) g hZero, sum_map_ck_zero (ck2 i j) g hZero]
    · rfl

theorem totalDeposited_ckAt_indep
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ck1 ck2 : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) :
    totalDeposited (projectTxSeq pool master masterBytes ck1 ts) =
      totalDeposited (projectTxSeq pool master masterBytes ck2 ts) :=
  projectTxSeq_sum_ckAt_indep pool master masterBytes ck1 ck2 ts
    (fun | .deposit _ _ amount _ _ => amount.val | _ => 0) (fun _ => rfl)

theorem totalWithdrawn_ckAt_indep
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ck1 ck2 : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) :
    totalWithdrawn (projectTxSeq pool master masterBytes ck1 ts) =
      totalWithdrawn (projectTxSeq pool master masterBytes ck2 ts) :=
  projectTxSeq_sum_ckAt_indep pool master masterBytes ck1 ck2 ts
    (fun | .terminal _ pub => pubWithdrawnAmount pub | _ => 0) (fun _ => rfl)

theorem totalFees_ckAt_indep
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ck1 ck2 : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) :
    totalFees (projectTxSeq pool master masterBytes ck1 ts) =
      totalFees (projectTxSeq pool master masterBytes ck2 ts) :=
  projectTxSeq_sum_ckAt_indep pool master masterBytes ck1 ck2 ts
    (fun | .terminal _ pub => pubFeeAmount pub | _ => 0) (fun _ => rfl)

/-! ## 4. Proof 1: `hNullifiersNodup` Unconditionally from M-F1-5 (`PoolDoubleSpendSeq4`) -/

private theorem flatMap_sublist_of_pointwise {α β : Type} (f g : α → List β) (l : List α)
    (h : ∀ x ∈ l, (f x).Sublist (g x)) :
    (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact List.Sublist.append (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem rootEvents_nullifiers_sublist
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (i j : Nat) (r : Execution21) :
    ((rootEvents pool master masterBytes ckAt i j r).filterMap LedgerEvent.nullifier?).Sublist
      ((rootNullifier pool r).toList.map digest12ToM31) := by
  unfold rootEvents
  rw [List.filterMap_append]
  have hCkNil : ((ckAt i j).map (fun ll => LedgerEvent.checkpoint (fun l => (ll l).map digest12ToM31))).filterMap
      LedgerEvent.nullifier? = [] := by
    induction (ckAt i j) with
    | nil => rfl
    | cons _ _ _ => simp [LedgerEvent.nullifier?]
  rw [hCkNil, List.append_nil]
  cases r with
  | atom _ _ => simp [rootToEvent, rootNullifier]
  | seq _ _ => simp [rootToEvent, rootNullifier]
  | call ix infos sg b a ok body =>
    unfold rootToEvent
    by_cases hP : ix.program_id = pool
    · simp only [hP, ↓reduceIte]
      by_cases hDep : RootDepositWitness pool master infos ix.data.slice
      · simp only [hDep, ↓reduceDIte, Option.toList_some, List.filterMap_cons,
          LedgerEvent.nullifier?, List.filterMap_nil]
        exact List.nil_sublist _
      · simp only [hDep, ↓reduceDIte]
        by_cases hTerm : RootTerminalWitness pool masterBytes infos ix.data.slice
        · simp only [hTerm, ↓reduceDIte, Option.toList_some, List.filterMap_cons,
            LedgerEvent.nullifier?, List.filterMap_nil]
          have hSpec := Classical.choose_spec (Classical.choose_spec hTerm)
          have hRN : rootNullifier pool (.call ix infos sg b a ok body) =
              some (Classical.choose (Classical.choose_spec hTerm)) :=
            rootNullifier_of_call hP hSpec.1 hSpec.2.1
          rw [hRN, terminalInputsToPublic_nullifier hSpec.2.1]
          exact List.Sublist.refl _
        · simp only [hTerm, ↓reduceDIte, Option.toList_none, List.filterMap_nil]
          exact List.nil_sublist _
    · simp only [hP, ↓reduceIte, Option.toList_none, List.filterMap_nil]
      exact List.nil_sublist _

private theorem filterMap_range_getElem? {α : Type} (l : List α) :
    (List.range l.length).filterMap (fun k => l[k]?) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
    simp only [List.getElem?_cons_zero, List.filterMap_map]
    congr 1

private theorem flatMap_range_sublist_flatMap {α β : Type} (l : List α) (f : Nat → List β)
    (g : α → List β) (hfg : ∀ (k : Nat) (hk : k < l.length), (f k).Sublist (g (l[k]'hk))) :
    ((List.range l.length).flatMap f).Sublist (l.flatMap g) := by
  have hMap := filterMap_range_getElem? l
  have hRight : l.flatMap g = (List.range l.length).flatMap
      (fun k => match l[k]? with | some x => g x | none => []) := by
    conv_lhs => rw [← hMap]
    clear hfg f hMap
    induction (List.range l.length) with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.filterMap_cons, List.flatMap_cons]
      cases l[k]? with
      | none => simpa using ih
      | some x => simp [ih]
  rw [hRight]
  apply flatMap_sublist_of_pointwise
  intro k hk
  rw [List.mem_range] at hk
  rw [List.getElem?_eq_getElem hk]
  exact hfg k hk

theorem ledgerNullifiers_sublist_committed
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) :
    (ledgerNullifiers (projectTxSeq pool master masterBytes ckAt ts)).Sublist
      ((committedNullifiers pool ts).map digest12ToM31) := by
  unfold ledgerNullifiers projectTxSeq committedNullifiers committedNullifiersMulti
  rw [List.filterMap_flatMap, List.map_flatMap]
  apply flatMap_range_sublist_flatMap ts
  intro i hi
  rw [List.getElem?_eq_getElem hi]
  dsimp only
  unfold txEvents
  by_cases hc : (ts[i]'hi).1.committed = true
  · simp only [hc, ↓reduceIte, rootsNullifiers, List.filterMap_flatMap]
    have hMapF : ((ts[i]'hi).1.instructions.filterMap (rootNullifier pool)).map digest12ToM31 =
        (ts[i]'hi).1.instructions.flatMap (fun r => (rootNullifier pool r).toList.map digest12ToM31) := by
      induction (ts[i]'hi).1.instructions with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.filterMap_cons, List.flatMap_cons]
        cases rootNullifier pool r with
        | none => simpa using ih
        | some n => simp [ih]
    rw [hMapF]
    apply flatMap_range_sublist_flatMap (ts[i]'hi).1.instructions
    intro j hj
    rw [List.getElem?_eq_getElem hj]
    exact rootEvents_nullifiers_sublist pool master masterBytes ckAt i j _
  · simp [hc]

/-- **HEADLINE REFINEMENT 1 (`pool_nullifiers_nodup_refines`)**:
`E2EUtxoConservation.LedgerHypotheses.hNullifiersNodup` follows **unconditionally** from M-F1-5's
exact verbatim conclusion `(committedNullifiers pool ts).Nodup` (`PoolDoubleSpendSeq4.lean`). -/
theorem pool_nullifiers_nodup_refines
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13)
    (hF15 : (committedNullifiers pool ts).Nodup) :
    (ledgerNullifiers (projectTxSeq pool master masterBytes ckAt ts)).Nodup := by
  have hMapNodup : ((committedNullifiers pool ts).map digest12ToM31).Nodup := by
    rw [List.nodup_map_iff_inj_on hF15]
    intro a ha b hb hEq
    exact digest12ToM31_inj (committedNullifiers_canon ha) (committedNullifiers_canon hb) hEq
  exact hMapNodup.sublist (ledgerNullifiers_sublist_committed pool master masterBytes ckAt ts)

/-! ## 5. Flat-Index Lemmas for Lexicographic Order Preservation -/

private def flatPos {α : Type} (f : Nat → List α) (idx offset : Nat) : Nat :=
  ((List.range idx).map (fun k => (f k).length)).sum + offset

private theorem flatMap_range_length {α : Type} (f : Nat → List α) (n : Nat) :
    ((List.range n).flatMap f).length = ((List.range n).map (fun k => (f k).length)).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, List.length_append]
    simp [ih]

private theorem flatPos_lt_length {α : Type} (f : Nat → List α) {n idx offset : Nat}
    (hIdx : idx < n) (hOff : offset < (f idx).length) :
    flatPos f idx offset < ((List.range n).flatMap f).length := by
  rw [flatMap_range_length]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hEq : idx = n
    · subst hEq; unfold flatPos; omega
    · have hLt := ih (by omega)
      omega

private theorem flatMap_range_getElem {α : Type} (f : Nat → List α) {n idx offset : Nat}
    (hIdx : idx < n) (hOff : offset < (f idx).length) :
    ((List.range n).flatMap f)[flatPos f idx offset]'(flatPos_lt_length f hIdx hOff) =
      (f idx)[offset]'hOff := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hApp : (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
      rw [List.range_succ, List.flatMap_append]; simp
    by_cases hEq : idx = n
    · subst hEq
      have hLen : ((List.range idx).flatMap f).length = ((List.range idx).map (fun k => (f k).length)).sum :=
        flatMap_range_length f idx
      have hGe : ((List.range idx).flatMap f).length ≤ flatPos f idx offset := by
        unfold flatPos; omega
      simp only [hApp]
      rw [List.getElem_append_right hGe]
      have hSub : flatPos f idx offset - ((List.range idx).flatMap f).length = offset := by
        unfold flatPos; omega
      simp only [hSub]
    · have hLt : idx < n := by omega
      have hPosLt : flatPos f idx offset < ((List.range n).flatMap f).length :=
        flatPos_lt_length f hLt hOff
      simp only [hApp]
      rw [List.getElem_append_left hPosLt]
      exact ih hLt

private theorem flatPos_lt_of_idx_lt {α : Type} (f : Nat → List α)
    {i1 i2 off1 off2 : Nat} (hLt : i1 < i2) (hOff1 : off1 < (f i1).length) :
    flatPos f i1 off1 < flatPos f i2 off2 := by
  unfold flatPos
  have hSplit : List.range i2 = List.range (i1 + 1) ++ (List.range (i2 - (i1 + 1))).map (· + (i1 + 1)) := by
    have hLen : i1 + 1 ≤ i2 := by omega
    apply List.ext_getElem
    · simp; omega
    · intro k h1 h2
      by_cases hk : k < i1 + 1
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hSplit, List.map_append, List.sum_append, List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

private theorem flatMap_range_elem_origin {α : Type} (f : Nat → List α) (n pos : Nat)
    (hPos : pos < ((List.range n).flatMap f).length) :
    ∃ (idx : Nat) (_hIdx : idx < n) (off : Nat) (hOff : off < (f idx).length),
      pos = flatPos f idx off ∧
      ((List.range n).flatMap f)[pos]'hPos = (f idx)[off]'hOff := by
  induction n generalizing pos with
  | zero => simp at hPos
  | succ n ih =>
    have hApp : (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
      rw [List.range_succ, List.flatMap_append]; simp
    by_cases hLeft : pos < ((List.range n).flatMap f).length
    · obtain ⟨idx, hIdx, off, hOff, hEq, hGet⟩ := ih pos hLeft
      refine ⟨idx, Nat.lt_succ_of_lt hIdx, off, hOff, hEq, ?_⟩
      simp only [hApp]
      rw [List.getElem_append_left hLeft]
      exact hGet
    · have hGe : ((List.range n).flatMap f).length ≤ pos := Nat.le_of_not_lt hLeft
      have hOff : pos - ((List.range n).flatMap f).length < (f n).length := by
        rw [hApp, List.length_append] at hPos; omega
      refine ⟨n, Nat.lt_succ_self n, pos - ((List.range n).flatMap f).length, hOff, ?_, ?_⟩
      · unfold flatPos
        rw [← flatMap_range_length f n]
        omega
      · simp only [hApp]
        rw [List.getElem_append_right hGe]

/-! ## 6. Proof 2: `hAuthenticAnchors` Directly From M-F1-6 (`F16SequenceHyps`) + Adopted `poolChunksM31_12` -/

private def txFn (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) (i : Nat) : List LedgerEvent :=
  match ts[i]? with
  | some t => txEvents pool master masterBytes ckAt i t
  | none => []

private def rootFn (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (t : ObservedTransaction13) (i j : Nat) : List LedgerEvent :=
  match t.1.instructions[j]? with
  | some r => rootEvents pool master masterBytes ckAt i j r
  | none => []

private theorem txFn_of_committed (pool master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) {i : Nat} (hi : i < ts.length)
    (hComm : (ts[i]'hi).1.committed = true) :
    txFn pool master masterBytes ckAt ts i =
      (List.range (ts[i]'hi).1.instructions.length).flatMap
        (rootFn pool master masterBytes ckAt (ts[i]'hi) i) := by
  unfold txFn txEvents rootFn
  rw [List.getElem?_eq_getElem hi]
  simp only [hComm, ↓reduceIte]

private theorem rootFn_at (pool master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (t : ObservedTransaction13) (i : Nat) {j : Nat} (hj : j < t.1.instructions.length) :
    rootFn pool master masterBytes ckAt t i j =
      rootEvents pool master masterBytes ckAt i j (t.1.instructions[j]'hj) := by
  unfold rootFn
  rw [List.getElem?_eq_getElem hj]

private def seqFlatPos (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) (i j off : Nat) : Nat :=
  match ts[i]? with
  | some t => flatPos (txFn pool master masterBytes ckAt ts) i
      (flatPos (rootFn pool master masterBytes ckAt t i) j off)
  | none => 0

private theorem seqFlatPos_lt_and_getElem
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) {i j off : Nat}
    (hi : i < ts.length) (hComm : (ts[i]'hi).1.committed = true)
    (hj : j < (ts[i]'hi).1.instructions.length)
    (hOff : off < (rootEvents pool master masterBytes ckAt i j ((ts[i]'hi).1.instructions[j]'hj)).length) :
    ∃ (hPos : seqFlatPos pool master masterBytes ckAt ts i j off <
        (projectTxSeq pool master masterBytes ckAt ts).length),
      (projectTxSeq pool master masterBytes ckAt ts)[seqFlatPos pool master masterBytes ckAt ts i j off]'hPos =
        (rootEvents pool master masterBytes ckAt i j ((ts[i]'hi).1.instructions[j]'hj))[off]'hOff := by
  have hTxEq := txFn_of_committed pool master masterBytes ckAt ts hi hComm
  have hRootEq := rootFn_at pool master masterBytes ckAt (ts[i]'hi) i hj
  have hOffR : off < (rootFn pool master masterBytes ckAt (ts[i]'hi) i j).length := by
    rwa [hRootEq]
  have hInnerLt : flatPos (rootFn pool master masterBytes ckAt (ts[i]'hi) i) j off <
      (txFn pool master masterBytes ckAt ts i).length := by
    rw [hTxEq]
    exact flatPos_lt_length _ hj hOffR
  have hOuterLt : flatPos (txFn pool master masterBytes ckAt ts) i
      (flatPos (rootFn pool master masterBytes ckAt (ts[i]'hi) i) j off) <
      (projectTxSeq pool master masterBytes ckAt ts).length :=
    flatPos_lt_length _ hi hInnerLt
  have hPosEq : seqFlatPos pool master masterBytes ckAt ts i j off =
      flatPos (txFn pool master masterBytes ckAt ts) i
        (flatPos (rootFn pool master masterBytes ckAt (ts[i]'hi) i) j off) := by
    unfold seqFlatPos
    rw [List.getElem?_eq_getElem hi]
  refine ⟨hPosEq ▸ hOuterLt, ?_⟩
  have h1 := flatMap_range_getElem (txFn pool master masterBytes ckAt ts) hi hInnerLt
  have h2 := flatMap_range_getElem (rootFn pool master masterBytes ckAt (ts[i]'hi) i) hj hOffR
  have hGet1 : (projectTxSeq pool master masterBytes ckAt ts)[
      flatPos (txFn pool master masterBytes ckAt ts) i
        (flatPos (rootFn pool master masterBytes ckAt (ts[i]'hi) i) j off)]'hOuterLt =
      (txFn pool master masterBytes ckAt ts i)[
        flatPos (rootFn pool master masterBytes ckAt (ts[i]'hi) i) j off]'hInnerLt := h1
  have hGet2 : (txFn pool master masterBytes ckAt ts i)[
        flatPos (rootFn pool master masterBytes ckAt (ts[i]'hi) i) j off]'hInnerLt =
      (rootFn pool master masterBytes ckAt (ts[i]'hi) i j)[off]'hOffR := by
    simpa only [hTxEq] using h2
  have hGet3 : (rootFn pool master masterBytes ckAt (ts[i]'hi) i j)[off]'hOffR =
      (rootEvents pool master masterBytes ckAt i j ((ts[i]'hi).1.instructions[j]'hj))[off]'hOff := by
    simp only [hRootEq]
  simpa only [hPosEq] using hGet1.trans (hGet2.trans hGet3)

private theorem seqFlatPos_lt_of_lex
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13)
    {i1 j1 off1 i2 j2 off2 : Nat}
    (hi1 : i1 < ts.length) (hComm1 : (ts[i1]'hi1).1.committed = true)
    (hj1 : j1 < (ts[i1]'hi1).1.instructions.length)
    (hOff1 : off1 < (rootEvents pool master masterBytes ckAt i1 j1 ((ts[i1]'hi1).1.instructions[j1]'hj1)).length)
    (hi2 : i2 < ts.length)
    (hLex : i1 < i2 ∨ (i1 = i2 ∧ j1 < j2)) :
    seqFlatPos pool master masterBytes ckAt ts i1 j1 off1 <
      seqFlatPos pool master masterBytes ckAt ts i2 j2 off2 := by
  have hP1 : seqFlatPos pool master masterBytes ckAt ts i1 j1 off1 =
      flatPos (txFn pool master masterBytes ckAt ts) i1
        (flatPos (rootFn pool master masterBytes ckAt (ts[i1]'hi1) i1) j1 off1) := by
    unfold seqFlatPos; rw [List.getElem?_eq_getElem hi1]
  have hP2 : seqFlatPos pool master masterBytes ckAt ts i2 j2 off2 =
      flatPos (txFn pool master masterBytes ckAt ts) i2
        (flatPos (rootFn pool master masterBytes ckAt (ts[i2]'hi2) i2) j2 off2) := by
    unfold seqFlatPos; rw [List.getElem?_eq_getElem hi2]
  rw [hP1, hP2]
  have hRootEq1 := rootFn_at pool master masterBytes ckAt (ts[i1]'hi1) i1 hj1
  have hOffR1 : off1 < (rootFn pool master masterBytes ckAt (ts[i1]'hi1) i1 j1).length := by
    rwa [hRootEq1]
  rcases hLex with hLtI | ⟨rfl, hLtJ⟩
  · have hInnerLt1 : flatPos (rootFn pool master masterBytes ckAt (ts[i1]'hi1) i1) j1 off1 <
        (txFn pool master masterBytes ckAt ts i1).length := by
      rw [txFn_of_committed pool master masterBytes ckAt ts hi1 hComm1]
      exact flatPos_lt_length _ hj1 hOffR1
    exact flatPos_lt_of_idx_lt _ hLtI hInnerLt1
  · unfold flatPos
    have hInner := flatPos_lt_of_idx_lt (rootFn pool master masterBytes ckAt (ts[i1]'hi1) i1) (off2 := off2) hLtJ hOffR1
    unfold flatPos at hInner
    omega

private theorem fin8_u8_val (l : Fin 8) (h : l.val < 2 ^ UScalarTy.U8.numBits) :
    (UScalar.ofNatCore l.val h : U8).val < 8 := by
  simp [UScalar.ofNatCore_val_eq]

/-- **HEADLINE REFINEMENT 2 (`pool_authentic_anchors_refines`) — Phase C Closure (Items (a) & (b) CLOSED)**:
Proves `E2EUtxoConservation.LedgerHypotheses.hAuthenticAnchors` for `projectF16Seq hF16` directly
from:
- M-F1-6's exact premises `F16SequenceHyps` (via `E2EF16BoundCorollary.checkpoint_tree_sequence_invariant_bound`,
  eliminating the Phase B `LeafEventFromRootBound`, `M_F1_6_BoundConclusion`, and `TerminalRootExecutes` bridges),
- ADOPTED `AspisContracts.CoreSliceIteratorModel.poolChunksM31_12` (18 Nov 2026, `OWNER-DECISIONS-20261118.md` §11). -/
theorem pool_authentic_anchors_refines
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (hF16 : F16SequenceHyps pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    ∀ (pos : Nat) (hPos : pos < (projectF16Seq hF16).length)
      (laneId : Fin 8) (pub : R0P.Public M31),
      (projectF16Seq hF16)[pos]'hPos = .terminal laneId pub →
      ∃ (cIdx : Nat) (hc : cIdx < pos) (laneLeaves : Fin 8 → List DigestM31),
        (projectF16Seq hF16)[cIdx]'(Nat.lt_trans hc hPos) = .checkpoint laneLeaves ∧
        pub.anchor = forestGlobalRoot nodeCompress emptyLeaf laneLeaves ∧
        ∀ (lane : Fin 8) (leaf : DigestM31), leaf ∈ laneLeaves lane →
          ∃ (eIdx : Nat) (he : eIdx < cIdx),
            ((projectF16Seq hF16)[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hPos))).pairLeaf = some leaf := by
  obtain ⟨view, proj⟩ := poolChunksM31_12_implies_fieldProjection2 hChunks
  unfold projectF16Seq
  set ts : List ObservedTransaction13 := initTx :: rest
  set ckAt := f16CheckpointTable hF16
  have hF16Spec := Classical.choose_spec (checkpoint_tree_sequence_invariant_bound hF16)
  intro pos hPos laneId pub hEvAt
  -- Step 1: Locate exact `(i, j)` of the terminal event at `pos`
  obtain ⟨i, hi, offTx, hOffTx, hPosEq, hGetTx⟩ :=
    flatMap_range_elem_origin (txFn pool master masterBytes ckAt ts) ts.length pos hPos
  have hTxComm : (ts[i]'hi).1.committed = true := by
    by_contra hNc
    have hEmpty : txFn pool master masterBytes ckAt ts i = [] := by
      unfold txFn txEvents; rw [List.getElem?_eq_getElem hi]; simp [hNc]
    rw [hEmpty] at hOffTx; simp at hOffTx
  have hTxEq := txFn_of_committed pool master masterBytes ckAt ts hi hTxComm
  have hOffTx' : offTx < ((List.range (ts[i]'hi).1.instructions.length).flatMap
      (rootFn pool master masterBytes ckAt (ts[i]'hi) i)).length := by
    rwa [← hTxEq]
  obtain ⟨j, hj, offRoot, hOffRoot, hOffTxEq, hGetRoot⟩ :=
    flatMap_range_elem_origin (rootFn pool master masterBytes ckAt (ts[i]'hi) i)
      (ts[i]'hi).1.instructions.length offTx hOffTx'
  have hRootEq := rootFn_at pool master masterBytes ckAt (ts[i]'hi) i hj
  have hPosSeq : pos = seqFlatPos pool master masterBytes ckAt ts i j offRoot := by
    unfold seqFlatPos; rw [List.getElem?_eq_getElem hi]; dsimp only; rw [← hOffTxEq, hPosEq]
  have hRootEv : (rootEvents pool master masterBytes ckAt i j ((ts[i]'hi).1.instructions[j]'hj))[offRoot]'(by rwa [← hRootEq]) =
      .terminal laneId pub := by
    have h1 : (txFn pool master masterBytes ckAt ts i)[offTx]'hOffTx = .terminal laneId pub :=
      hGetTx.symm.trans hEvAt
    have h2 : (rootFn pool master masterBytes ckAt (ts[i]'hi) i j)[offRoot]'hOffRoot = .terminal laneId pub := by
      have hSame : ((List.range (ts[i]'hi).1.instructions.length).flatMap
          (rootFn pool master masterBytes ckAt (ts[i]'hi) i))[offTx]'hOffTx' =
          (txFn pool master masterBytes ckAt ts i)[offTx]'hOffTx := by
        simp only [hTxEq]
      exact hGetRoot.symm.trans (hSame.trans h1)
    simpa only [hRootEq] using h2
  -- Step 2: Recover `rootToEvent = some (.terminal laneId pub)`
  have hRootToEv : rootToEvent pool master masterBytes ((ts[i]'hi).1.instructions[j]'hj) =
      some (.terminal laneId pub) := by
    unfold rootEvents at hRootEv
    cases hOpt : rootToEvent pool master masterBytes ((ts[i]'hi).1.instructions[j]'hj) with
    | none =>
      simp only [hOpt, Option.toList_none, List.nil_append, List.getElem_map] at hRootEv
      cases hRootEv
    | some ev =>
      cases offRoot with
      | zero =>
        simp only [hOpt, Option.toList_some, List.cons_append, List.getElem_cons_zero] at hRootEv
        exact congrArg some hRootEv
      | succ k =>
        simp only [hOpt, Option.toList_some, List.cons_append, List.nil_append,
          List.getElem_cons_succ, List.getElem_map] at hRootEv
        cases hRootEv
  -- Step 3: Unpack `rootToEvent = some (.terminal laneId pub)` to recover `(ix, infos, inputs)`
  cases hRCall : (ts[i]'hi).1.instructions[j]'hj with
  | atom _ _ => simp [hRCall, rootToEvent] at hRootToEv
  | seq _ _ => simp [hRCall, rootToEvent] at hRootToEv
  | call ix infos sg b a ok body =>
    rw [hRCall] at hRootToEv
    unfold rootToEvent at hRootToEv
    by_cases hProg : ix.program_id = pool
    · simp only [hProg, ↓reduceIte] at hRootToEv
      by_cases hDep : RootDepositWitness pool master infos ix.data.slice
      · simp only [hDep, ↓reduceDIte, Option.some.injEq] at hRootToEv
        cases hRootToEv
      · simp only [hDep, ↓reduceDIte] at hRootToEv
        by_cases hTerm : RootTerminalWitness pool masterBytes infos ix.data.slice
        · simp only [hTerm, ↓reduceDIte, Option.some.injEq, LedgerEvent.terminal.injEq] at hRootToEv
          rcases hRootToEv with ⟨_, hPubEq⟩
          set tInputs := Classical.choose hTerm
          set h1 := Classical.choose_spec hTerm
          have hSpec := Classical.choose_spec h1
          -- Step 4: Invoke strengthened M-F1-6 corollary directly!
          obtain ⟨snap, hSnapOrd, hSnapInCk, hSnapRoot, _⟩ :=
            hF16Spec i hi hTxComm j hj ix infos sg b a ok body tInputs hRCall hProg hSpec.1 hSpec.2.2
          change snap.snap.laneLeaves ∈ ckAt snap.txIdx snap.rootIdx at hSnapInCk
          -- Step 5: Locate the checkpoint event in `projectF16Seq hF16` at `(snap.txIdx, snap.rootIdx)`
          obtain ⟨ckOff, hCkOffLt, hCkAt⟩ := List.getElem_of_mem hSnapInCk
          set rCk := (ts[snap.txIdx]'snap.txLt).1.instructions[snap.rootIdx]'snap.rootLt
          set offCk := (rootToEvent pool master masterBytes rCk).toList.length + ckOff
          have hOffCkLt : offCk < (rootEvents pool master masterBytes ckAt snap.txIdx snap.rootIdx rCk).length := by
            unfold rootEvents; simp only [List.length_append, List.length_map, offCk]; omega
          obtain ⟨hCkPosLt, hCkPosGet⟩ := seqFlatPos_lt_and_getElem pool master masterBytes ckAt ts
            snap.txLt snap.txCommitted snap.rootLt hOffCkLt
          have hCkPosLtPos : seqFlatPos pool master masterBytes ckAt ts snap.txIdx snap.rootIdx offCk < pos := by
            rw [hPosSeq]
            exact seqFlatPos_lt_of_lex pool master masterBytes ckAt ts
              snap.txLt snap.txCommitted snap.rootLt hOffCkLt hi hSnapOrd
          have hCkEvEq : (projectTxSeq pool master masterBytes ckAt ts)[
              seqFlatPos pool master masterBytes ckAt ts snap.txIdx snap.rootIdx offCk]'hCkPosLt =
              .checkpoint (fun l => (snap.snap.laneLeaves l).map digest12ToM31) := by
            rw [hCkPosGet]
            unfold rootEvents
            have hGe : (rootToEvent pool master masterBytes rCk).toList.length ≤ offCk := by
              dsimp only [offCk]; omega
            rw [List.getElem_append_right hGe]
            have hSub : offCk - (rootToEvent pool master masterBytes rCk).toList.length = ckOff := by
              dsimp only [offCk]; omega
            simp only [List.getElem_map, hSub, hCkAt]
          -- Step 6: Prove `pub.anchor = forestGlobalRoot nodeCompress emptyLeaf ...`
          have hAnchorEq : pub.anchor =
              forestGlobalRoot nodeCompress emptyLeaf (fun l => (snap.snap.laneLeaves l).map digest12ToM31) := by
            rw [← hPubEq, terminalInputsToPublic_anchor, ← hSnapRoot, snap.snap.hGlobal]
            exact forestGlobalRoot_pool_toM31 snap.snap.laneLeaves snap.hLeavesCanon
          -- Step 7: Prove every leaf in `snap.snap.laneLeaves` comes from a strictly earlier event `eIdx < cIdx`
          refine ⟨seqFlatPos pool master masterBytes ckAt ts snap.txIdx snap.rootIdx offCk,
            hCkPosLtPos, (fun l => (snap.snap.laneLeaves l).map digest12ToM31), hCkEvEq, hAnchorEq, ?_⟩
          intro lane leafM hMemM
          rw [List.mem_map] at hMemM
          obtain ⟨leaf, hLeafMem, rfl⟩ := hMemM
          obtain ⟨evProv, hEvOrd, _, hEvPair⟩ := snap.hLeavesProvenance lane leaf hLeafMem
          let rEv := (ts[evProv.txIdx]'evProv.txLt).1.instructions[evProv.rootIdx]'evProv.rootLt
          have hEvMatch : ∃ evL : LedgerEvent,
              rootToEvent pool master masterBytes rEv = some evL ∧
              evL.pairLeaf = some (digest12ToM31 leaf) := by
            rcases evProv.hFromRoot with ⟨_, ixE, infosE, sgE, bE, aE, okE, bodyE, hREq, hP_E, hBody⟩
            cases hEvKind : evProv.ev with
            | deposit lD ownerKey amount assetId salt commitment pLeaf hComm0 hLane0 hPair0 =>
              rw [hEvKind] at hBody hEvPair
              dsimp only [InsertedLeafEvent.pairLeaf] at hEvPair
              subst hEvPair
              rcases hBody with ⟨rentE, r0E, r1E, logE, dInE, drvE, a0E, _, hLoadD, hDrvD,
                hA0D, hMD, hOw, hAmt, hAs, hSa, hCommD, hLaneD, ⟨wD, hSwD, hLwD⟩⟩
              have hL256 : lD.val < 2 ^ UScalarTy.U8.numBits := by
                have := lD.isLt; change lD.val < 2 ^ 8; omega
              have hLaneLt := fin8_u8_val lD hL256
              have hR2E : rootToEvent pool master masterBytes rEv =
                  some (.deposit ⟨(UScalar.ofNatCore lD.val hL256 : U8).val, hLaneLt⟩
                    (digest12ToM31 drvE.owner_key)
                    ⟨drvE.amount.val, (decode_deposit_canon_and_lt hDrvD).2.2.1⟩
                    (m31ToExact dInE.master.identity.asset_id)
                    (digest12ToM31 drvE.salt)) := by
                dsimp only [rEv]; rw [hREq]
                exact rootToEvent_of_deposit hLaneLt hP_E hLoadD hDrvD hA0D hMD hCommD hLaneD
              refine ⟨_, hR2E, ?_⟩
              have ⟨hOwCan, hSaCan, hAmtLt, _⟩ := decode_deposit_canon_and_lt hDrvD
              have hAmtCan : Canon drvE.amount := by unfold Canon; omega
              have hAsCan' : Canon dInE.master.identity.asset_id := load_deposit_inputs_asset_id_canon hLoadD
              have ⟨hCommCan, hCommM31⟩ :=
                pool_v1_note_commitment_toM31 view proj drvE.owner_key drvE.salt commitment
                  drvE.amount dInE.master.identity.asset_id hOwCan hSaCan hAmtCan hAsCan' hCommD
              have ⟨_, hLeafM31⟩ :=
                single_output_leaf_digest_toM31 commitment pLeaf wD hCommCan hSwD hLwD
              unfold LedgerEvent.pairLeaf
              rw [hLeafM31, hCommM31]
              rfl
            | terminalTransfer lT pubT pLeaf hPairT =>
              rw [hEvKind] at hBody hEvPair
              dsimp only [InsertedLeafEvent.pairLeaf] at hEvPair
              subst hEvPair
              rcases hBody with ⟨slotE, rentE, r0E, r1E, logE, tInE, _, hLoadT, hMT, hPubT, _⟩
              have ⟨hRecCan, hChgCan⟩ := (load_terminal_inputs_commitments_canon hLoadT).1 pubT hPubT
              have hNullT : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
                  tInE.request.public = .ok pubT.nullifier := by
                rw [hPubT]; rfl
              have hR2E : rootToEvent pool master masterBytes rEv =
                  some (.terminal ⟨tInE.output_lane.val, (load_terminal_inputs_nullifier_canon hLoadT hNullT).2⟩
                    (terminalInputsToPublic tInE)) := by
                dsimp only [rEv]; rw [hREq]
                exact rootToEvent_of_terminal hP_E hLoadT hNullT hMT
              refine ⟨_, hR2E, ?_⟩
              unfold LedgerEvent.pairLeaf
              rw [hPairT]
              exact terminalInputsToPublic_pairLeaf_transfer hPubT hRecCan hChgCan
            | terminalWithdrawal lW pubW pLeaf hPairW =>
              rw [hEvKind] at hBody hEvPair
              dsimp only [InsertedLeafEvent.pairLeaf] at hEvPair
              subst hEvPair
              rcases hBody with ⟨slotE, rentE, r0E, r1E, logE, tInE, _, hLoadT, hMT, hPubW, _⟩
              have hChgCan := (load_terminal_inputs_commitments_canon hLoadT).2 pubW hPubW
              have hNullW : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
                  tInE.request.public = .ok pubW.nullifier := by
                rw [hPubW]; rfl
              have hR2E : rootToEvent pool master masterBytes rEv =
                  some (.terminal ⟨tInE.output_lane.val, (load_terminal_inputs_nullifier_canon hLoadT hNullW).2⟩
                    (terminalInputsToPublic tInE)) := by
                dsimp only [rEv]; rw [hREq]
                exact rootToEvent_of_terminal hP_E hLoadT hNullW hMT
              refine ⟨_, hR2E, ?_⟩
              unfold LedgerEvent.pairLeaf
              rw [hPairW]
              exact terminalInputsToPublic_pairLeaf_withdrawal hPubW hChgCan
          obtain ⟨evL, hR2E, hPairEq⟩ := hEvMatch
          have hZeroLt : 0 < (rootEvents pool master masterBytes ckAt evProv.txIdx evProv.rootIdx rEv).length := by
            unfold rootEvents; rw [hR2E]; simp
          obtain ⟨hEvPosLt, hEvPosGet⟩ := seqFlatPos_lt_and_getElem pool master masterBytes ckAt ts
            evProv.txLt evProv.txCommitted evProv.rootLt hZeroLt
          have hEvPosLtCk : seqFlatPos pool master masterBytes ckAt ts evProv.txIdx evProv.rootIdx 0 <
              seqFlatPos pool master masterBytes ckAt ts snap.txIdx snap.rootIdx offCk :=
            seqFlatPos_lt_of_lex pool master masterBytes ckAt ts
              evProv.txLt evProv.txCommitted evProv.rootLt hZeroLt snap.txLt hEvOrd
          refine ⟨seqFlatPos pool master masterBytes ckAt ts evProv.txIdx evProv.rootIdx 0, hEvPosLtCk, ?_⟩
          have hAt0 : (projectTxSeq pool master masterBytes ckAt ts)[
              seqFlatPos pool master masterBytes ckAt ts evProv.txIdx evProv.rootIdx 0]'hEvPosLt = evL := by
            rw [hEvPosGet]
            dsimp only [rEv] at hR2E hZeroLt
            unfold rootEvents
            simp only [hR2E, Option.toList_some, List.cons_append, List.getElem_cons_zero]
          rw [hAt0, hPairEq]
        · simp only [hTerm, ↓reduceDIte] at hRootToEv; cases hRootToEv
    · simp only [hProg, ↓reduceIte] at hRootToEv; cases hRootToEv

/-! ## 7. Combined Pool-Side Refinement Package (Items (a) & (b) CLOSED; Verifier `hSpendValid` Waits for HVZK) -/

/-- **Combined Pool-Side Refinement (`pool_ledger_refinement_to_conservation`)**:
Given ONLY:
- **M-F1-5** (`PoolSeq4.pool_sequence_no_double_spend`, `codex/ds-inv-20261208` `7f7ddd1594d`):
  `(committedNullifiers pool (initTx :: rest)).Nodup`,
- **M-F1-6** (`F16SequenceHyps`, exact premises of `checkpoint_tree_sequence_invariant`,
  `codex/e2e-f16-20261209` `b1151deb739`),
- **ADOPTED** `AspisContracts.CoreSliceIteratorModel.poolChunksM31_12` (18 Nov 2026,
  `OWNER-DECISIONS-20261118.md` §11),
- **M-F1-3** (`hSpendValid`, verifier side — waits for HVZK root replay on `codex/hvzk-pin-20261209`
  `e2463e06235`; pin3 reference `codex/e2e-f13-20261209` `871688573d4`),

constructs `LedgerHypotheses (projectF16Seq hF16) extW` and proves the exact 3-way conservation
dichotomy (`utxo_conservation_dichotomy_split`), keeping `SeqNoteCommitmentZeroPreimage` separate
and unadopted. -/
theorem pool_ledger_refinement_to_conservation
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (hF15 : (committedNullifiers pool (initTx :: rest)).Nodup)
    (hF16 : F16SequenceHyps pool token system master masterBytes cellBytes cellLamports initTx rest before after)
    (extW : Nat → Option SpendWitness)
    (hSpendValid : ∀ (i : Nat) (hi : i < (projectF16Seq hF16).length)
        (laneId : Fin 8) (pub : R0P.Public M31),
      (projectF16Seq hF16)[i]'hi = .terminal laneId pub →
      ∃ w, extW i = some w ∧ SpendRelationCore pub w) :
    let events := projectF16Seq hF16
    (totalWithdrawn events + totalFees events + unspentValue events extW = totalDeposited events ∧
     totalWithdrawn events + totalFees events + unspentValue events extW ≤ totalDeposited events ∧
     totalWithdrawn events + totalFees events + unspentDistinctValue events extW ≤ totalDeposited events ∧
     totalWithdrawn events + totalFees events ≤ totalDeposited events) ∨
    SeqPoseidon2Collision events extW ∨
    SeqNoteCommitmentZeroPreimage events extW := by
  let events := projectF16Seq hF16
  have hHyp : LedgerHypotheses events extW := {
    hSpendValid := hSpendValid
    hNullifiersNodup := pool_nullifiers_nodup_refines pool master masterBytes (f16CheckpointTable hF16) (initTx :: rest) hF15
    hAuthenticAnchors := pool_authentic_anchors_refines hChunks hF16
  }
  exact utxo_conservation_dichotomy_split events extW hHyp

#print axioms totalDeposited_ckAt_indep
#print axioms totalWithdrawn_ckAt_indep
#print axioms totalFees_ckAt_indep
#print axioms pool_nullifiers_nodup_refines
#print axioms pool_authentic_anchors_refines
#print axioms pool_ledger_refinement_to_conservation

end AspisE2E.PoolLedgerRefinement
end
