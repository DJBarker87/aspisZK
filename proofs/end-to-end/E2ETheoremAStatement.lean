import E2EHarvestConcreteTx
import E2EHarvestOnPath
import E2EHarvestReceiptCoverage
import E2EHarvestConcreteIds
import E2EPortHRuntimeNPPublic
import E2EPortHNightCanonicalBudget

/-!
# E2ETheoremAStatement — Exact definitions and Lean statement of Theorem A ("no unearned payout")

Scope (owner decision 13 December 2026):
- Soundness only, native SOL vaults only, unaided attacker (no honest users yet).
- Frozen HVZK release pin (`1b85fbcc301`, pole-free verifier, opaque
  `r1_pool_adapter.pool_program_id` and `r1_pool_adapter.registry_program_id`).
- Duplicate-salt (Faerie Gold) remains in scope of the covered code: an attacker can create fake
  payments that cannot be spent, but cannot steal funds or double-spend a note.

This module defines the exact failure events and headline `Prop` statements for Theorem A with
every premise explicit (no new wrapper structure hiding premises):

1. `BoundNativePayoutWitness`: for a committed Pool instruction root debiting a native SOL vault,
   there exists an accepted campaign submission from which the extractor recovers a spend witness
   `w : Wspend` satisfying `SpendRelation.Rspend decoded w`, with exact M-F2-7 payout binding:
   physical destination account, withdrawal amount, fee payout account, fee amount, exact vault
   debit, exact integer conservation `< 2^30`, Pool program ID, master pool address, deployment
   domain, asset ID, retained checkpoint anchor root, and nullifier all match the statement
   `decoded` accepted by the verifier.
2. `TerminalAnchorInRootHistory`: for every cleanly initialized master (`PathLedger`) observed on
   the execution trace, every committed terminal spend targeting that master has its `anchor_root`
   authenticated in the Pool's historical checkpoint table (`L.ckTable`).
3. `UnearnedNativePayout`, `UnauthenticatedRootHistory`, `DuplicateNullifier`,
   `SameNoteDoubleSpend`, `TheoremABadCore`, and `TheoremABad`.
4. `TheoremAShaBudget`: one shared SHA-256 query counter `Q` covering the adversary's own queries,
   the Pool's SHA-256 queries on adversary-chosen inputs (`markerSeed` + `requireDelivery`), and
   the verifier's SHA-256 queries.
5. `TheoremACoreStatement` (no Poseidon2 assumption) and `TheoremAStatement` (full Theorem A with
   Poseidon2 collision bound `epsP2Coll` for same-note double-spend across distinct `(sk, salt)`).

The proofs live in `E2ETheoremAPayoutBinding.lean`, `E2ETheoremAShaAccounting.lean`, and
`E2ETheoremA.lean`. Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.TheoremA

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.NativeSol
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.PoolPoseidonBridge AspisE2E.AsmGlue.Custody
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
open AspisE2E.F16BoundCorollary.PortS
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.PoolLedgerRefinement AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G3
open AspisE2E.DriverReplay (project)

attribute [local instance] Classical.propDecidable

/-! ## 1. Request field extractors (both `PrivateTransfer` and `Withdrawal`) -/

/-- Extract the 32-byte deployment domain from a Pool terminal request. -/
def terminalDeploymentDomain
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) :
    Array U8 32#usize :=
  match req.public with
  | .PrivateTransfer p => p.deployment_domain
  | .Withdrawal w => w.deployment_domain

/-- Extract the M31 asset ID from a Pool terminal request. -/
def terminalAssetId
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) :
    aspis_core.field.M31 :=
  match req.public with
  | .PrivateTransfer p => p.asset_id
  | .Withdrawal w => w.asset_id

/-- Extract the 8-limb nullifier digest from a Pool terminal request. -/
def terminalNullifier
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) :
    Digest12 :=
  match req.public with
  | .PrivateTransfer p => p.nullifier
  | .Withdrawal w => w.nullifier

/-- Byte-list projection matching `R0P.Public.pool`, `deploymentDomain`, and `destination`. -/
def bytes32List (a : Array U8 32#usize) : List (Fin 256) :=
  a.val.map fun b => ⟨b.val, b.hBounds⟩

/-- Byte-function projection matching `R0P.Public.fee_payout_token_account`. -/
def bytes32Fn (a : Array U8 32#usize) : Fin 32 → Fin 256 :=
  fun i => ⟨(a.val[i.val]'(by simp)).val, (a.val[i.val]'(by simp)).hBounds⟩

/-! ## 2. Payout-bound extracted spend witness (M-F2-7) -/

/-- Exact M-F2-7 payout binding between a physical native-SOL Pool debit on `root` and an
extracted valid spend witness `(decoded, w)` from an accepted campaign submission `r ∈ runs`:
1. The extractor recovers `(decoded, w)` from `r` at `coins` with `SpendRelation.Rspend decoded w`
   (note commitment under `decoded.anchor`, owner key `R0P.ownerKey w.sk`, nullifier
   `R0P.nullifierHash w.sk w.salt = decoded.nullifier`, integer bounds `< 2^30`, exact integer
   balance `w.inputValue.val = w.outputValue.val + w.changeValue.val + decoded.fee_amount.val`).
2. `root` is a Pool terminal spend loading `inputs` on a native SOL master, with Pool program ID,
   master pool address, deployment domain, asset ID, retained checkpoint anchor root, and nullifier
   matching between the Pool accounts and `decoded`.
3. Every physical lamport debit from `vaultKey` and every physical credit to the withdrawal
   destination account and/or fee payout account matches `decoded` and `w` exactly. -/
def BoundNativePayoutWitness
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (pool vaultKey : solana_pubkey.Pubkey)
    (runs : List (Submission Bytes State EntryContext Bool))
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (root : Execution21) : Prop :=
  match root with
  | .call ix accounts _ _ _ _ _ =>
    ix.program_id = pool ∧
    ∃ (r : Submission Bytes State EntryContext Bool)
      (inputs : pair_forest.TerminalInputsV1)
      (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
      (w : Wspend),
      r ∈ runs ∧
      r.reply = true ∧
      SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes = some decoded ∧
      AspisRR.RoundKS83.extractWords (view (rustRunView d r)).2.1.1
        (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d r)))
        coins = some w ∧
      SpendRelation.Rspend decoded w ∧
      pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok true ∧
      (∃ ma ca,
        Slice.index_usize accounts 0#usize = .ok ma ∧
        Slice.index_usize accounts 1#usize = .ok ca ∧
        pair_forest.decode_terminal_checkpoint_box_v1 pool ma.key ca = .ok (.Ok inputs.checkpoint) ∧
        solana_pubkey.Pubkey.to_bytes ma.key = .ok inputs.master.identity.pool) ∧
      solana_pubkey.Pubkey.to_bytes pool = .ok inputs.request.pool_program ∧
      inputs.master.identity.pool = terminalPoolBytes inputs.request ∧
      inputs.master.identity.deployment_domain = terminalDeploymentDomain inputs.request ∧
      inputs.master.identity.asset_id = terminalAssetId inputs.request ∧
      inputs.checkpoint.master = inputs.master.identity.pool ∧
      inputs.checkpoint.deployment_domain = inputs.master.identity.deployment_domain ∧
      inputs.checkpoint.checkpoint_sequence = terminalAnchorSeq inputs.request ∧
      inputs.checkpoint.global_root = terminalAnchorRoot inputs.request ∧
      decoded.pool = bytes32List inputs.master.identity.pool ∧
      decoded.deploymentDomain = bytes32List inputs.master.identity.deployment_domain ∧
      decoded.assetId = m31ToExact inputs.master.identity.asset_id ∧
      decoded.anchor = digest12ToM31 inputs.checkpoint.global_root ∧
      decoded.nullifier = digest12ToM31 (terminalNullifier inputs.request) ∧
      ((∃ pub dest,
          inputs.request.public = .Withdrawal pub ∧
          decoded.variant = .withdrawal ∧
          exactDebit root vaultKey (w.outputValue.val + decoded.fee_amount.val) ∧
          credited root vaultKey dest pub.destination_token_account pub.amount ∧
          decoded.destination = some (bytes32List pub.destination_token_account) ∧
          w.outputValue.val = pub.amount.val ∧
          decoded.fee_amount.val = pub.fee_amount.val ∧
          decoded.fee_payout_token_account = bytes32Fn pub.fee_payout_token_account ∧
          (pub.fee_amount = 0#u32 ∨
            ∃ payout, dest ≠ payout ∧
              credited root vaultKey payout pub.fee_payout_token_account pub.fee_amount) ∧
          w.inputValue.val = pub.amount.val + w.changeValue.val + pub.fee_amount.val) ∨
       (∃ pub payout,
          inputs.request.public = .PrivateTransfer pub ∧
          decoded.variant = .privateTransfer ∧
          decoded.destination = none ∧
          decoded.withdrawalAmount = none ∧
          exactDebit root vaultKey decoded.fee_amount.val ∧
          credited root vaultKey payout pub.fee_payout_token_account pub.fee_amount ∧
          decoded.fee_amount.val = pub.fee_amount.val ∧
          decoded.fee_payout_token_account = bytes32Fn pub.fee_payout_token_account ∧
          w.inputValue.val = w.outputValue.val + w.changeValue.val + pub.fee_amount.val))
  | _ => False

/-! ## 3. Root-history membership on cleanly initialized masters (`PathLedger`) -/

/-- Every committed Pool terminal spend targeting a cleanly initialized master `L` uses an
`anchor_root` recorded in an earlier checkpoint snapshot of `L`'s Pool root history (`L.ckTable`). -/
def AllTerminalAnchorsInRootHistory
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (H : Bytes → State)
    (L : Reached.PathLedger D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports H) :
    Prop :=
  ∀ (i : Nat) (hi : i < (L.initTx :: L.rest).length),
    ((L.initTx :: L.rest)[i]'hi).1.committed = true →
    ∀ (j : Nat) (hj : j < ((L.initTx :: L.rest)[i]'hi).1.instructions.length)
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (inputs : pair_forest.TerminalInputsV1),
      ((L.initTx :: L.rest)[i]'hi).1.instructions[j]'hj = .call ix infos sg b a ok body →
      ix.program_id = pool →
      pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
      terminalPoolBytes inputs.request = L.masterBytes →
      ∃ (snap : LeafProvenanceSnapshotBoundS (sp := oracleSpec dc lc H)
            pool L.master L.masterBytes (L.initTx :: L.rest)),
        (snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)) ∧
        snap.snap.laneLeaves ∈ L.ckTable ContractAny borrow deref H snap.txIdx snap.rootIdx ∧
        snap.snap.globalRoot = terminalAnchorRoot inputs.request ∧
        snap.snap.checkpointSeq = terminalAnchorSeq inputs.request

/-! ## 4. Failure events of Theorem A -/

/-- Event A1 (Unearned or unbound native SOL payout): some committed instruction root debits a
tracked native SOL vault without an extracted valid spend witness bound to that exact payout's
destination, amount, fee, pool, deployment domain, asset, nullifier, and anchor root. -/
def UnearnedNativePayout
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (pool : solana_pubkey.Pubkey)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (natives : List NativeVaultSpec)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ∃ nv ∈ natives, ∃ t ∈ ts H, t.1.committed = true ∧
    ∃ e ∈ t.1.instructions,
      (e.post nv.vaultKey).copied_lamports.val < (e.pre nv.vaultKey).copied_lamports.val ∧
      ¬ BoundNativePayoutWitness D d pool nv.vaultKey (campaignRunsV D d adv kV H) coins e

/-- Event A2 (Unauthenticated root history): some cleanly initialized master observed on `ts H`
has a committed terminal spend whose `anchor_root` is not in the Pool's root history (`ckTable`),
or whose projected ledger terminal lacks an extracted valid `SpendRelationCore` witness. -/
def UnauthenticatedRootHistory
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ∃ L : Reached.PathLedger D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports H,
    (∃ pre, ts H = pre ++ (L.initTx :: L.rest)) ∧
    (¬ AllTerminalAnchorsInRootHistory D d ContractAny adv kV dc lc cellBytes1 refBytes
        borrow deref pool token system cellBytes cellLamports H L ∨
     ∃ (pos : Nat) (hPos : pos < (L.events ContractAny borrow deref H).length)
       (laneId : Fin 8) (pub : R0P.Public M31),
       (L.events ContractAny borrow deref H)[pos]'hPos = .terminal laneId pub ∧
       ¬ ∃ w, extWOf D d adv kV (L.events ContractAny borrow deref) H coins pos = some w ∧
           SpendRelationCore pub w)

/-- Event A3a (Duplicate nullifier): two committed Pool spends under some master emit the same
nullifier. (Discharged deterministically to `False` by M-F1-5 `DoubleSpendRowsE2E.nodup`.) -/
def DuplicateNullifier
    (pool : solana_pubkey.Pubkey)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (H : Bytes → State) : Prop :=
  ∃ m : solana_pubkey.Pubkey,
    ¬ (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup

/-- Event A3b (Same-note double spend): on some cleanly initialized master observed on `ts H`,
two distinct committed spends consume the same note commitment (requiring either a duplicate
nullifier or a Poseidon2 `noteCommitment`/`ownerKey` collision). -/
def SameNoteDoubleSpend
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ∃ L : Reached.PathLedger D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports H,
    (∃ pre, ts H = pre ++ (L.initTx :: L.rest)) ∧
    let events := L.events ContractAny borrow deref
    ¬ (AspisE2E.UtxoConservation.spentNotesList (events H) (extWOf D d adv kV events H coins)).Nodup

/-- Core failure event (no Poseidon2 assumption required): unearned/unbound native SOL payout,
unauthenticated root history on a tracked master, or duplicate nullifier. -/
def TheoremABadCore
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (natives : List NativeVaultSpec)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  UnearnedNativePayout D d adv kV pool ts natives H coins ∨
  UnauthenticatedRootHistory D d ContractAny adv kV dc lc cellBytes1 refBytes
    borrow deref pool token system cellBytes cellLamports ts H coins ∨
  DuplicateNullifier pool ts H

/-- Full Theorem A failure event ("no unearned payout or same-note double spend"):
`TheoremABadCore` OR two distinct committed spends consume the same note commitment. -/
def TheoremABad
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (natives : List NativeVaultSpec)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  TheoremABadCore D d ContractAny adv kV dc lc cellBytes1 refBytes
    borrow deref pool token system cellBytes cellLamports ts natives H coins ∨
  SameNoteDoubleSpend D d ContractAny adv kV dc lc cellBytes1 refBytes
    borrow deref pool token system cellBytes cellLamports ts H coins

/-! ## 5. Exact Lean statements of Theorem A (every premise explicit) -/

/-- Exact Lean statement of Theorem A Core (no Poseidon2 assumption):
For every adaptive interactive campaign `(select, step, n, state)` whose single shared SHA-256
counter covering the adversary's own queries, the Pool's SHA-256 queries (`markerSeed` +
`requireDelivery`), and the verifier's SHA-256 queries is at most `Q`, and which reaches at most
`k` verifier invocations (`1 ≤ k`):
1. Deterministically at every oracle `H`: no master has duplicate committed nullifiers (M-F1-5),
   every tracked native SOL vault preserves `NativeVaultShape` and `rentMin`, and every logged
   verifier CPI reply in every committed Pool root binds `r1_pool_adapter.pool_program_id` and
   `registry_program_id` (and the concrete pinned IDs under `ReleaseIds.ReturnedIds`).
2. The probability of `TheoremABadCore` (any unearned/unbound native SOL payout, unauthenticated
   root history, or duplicate nullifier) is at most BOTH the released Rust verifier bound
   `(Q + k) / 2^100 + 6 * (Q + 1111 * k)^2 / 2^256` (`rust_campaign_soundness_final`) AND the
   absorbed-kappa bound `(Q + k) / 2^100` (`rust_campaign_soundness_strict_d4`). -/
def TheoremACoreStatement {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (padding : EntryContext)
    (projectTx : List VisibleCall → List ObservedTransaction13)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (g : Bytes → State) : Prop :=
  let driver := canonicalShaCampaign dc lc select step n state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let ts := fun H => visibleTransactions projectTx (eval H driver).2
  -- Verifier allocator row and positive submission budget.
  AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
  1 ≤ k →
  -- Shared SHA-256 query budget (own + Pool + verifier ≤ Q) and verifier invocation budget (≤ k).
  (∀ H, (eval H driver).1.length ≤ Q) →
  (∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k) →
  -- Validator transaction threading, concrete Pool/non-Pool root execution, causal receipt coverage,
  -- fee-payer footprint, and initial native vault shape/rent.
  (∀ H, Transactions13 (ts H) (before H) (after H)) →
  (∀ H, ∀ t ∈ ts H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
    rows.createExecute rows.unsigned rows.signed rows.verifier
    rows.writePost rows.lamportPost t) →
  (∀ H, receiptCoverage pool (ts H) ((eval H driver).2.map ShaFrame.visible)) →
  (∀ H, ∀ nv ∈ natives, ∀ t ∈ ts H, t.1.committed = true →
    balanceFootprint system nv.vaultKey t) →
  (∀ nv ∈ natives, 0 < nv.rentMin) →
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
    nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val) →
  -- Conclusions:
  (∀ H, ∀ m : solana_pubkey.Pubkey,
    (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
    nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
  (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ env ix accounts sg b a ok body log,
      r = .call ix accounts sg b a ok body → ix.program_id = pool →
      processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (fun _ infos' _ =>
        (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
        (AspisE2E.ReleaseIds.ReturnedIds →
          AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
          AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
  campaignMass (domV D d adv k) g
    (TheoremABadCore D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    BinCombinedMerkleCollision.kappa (Q + k * 1111) ∧
  campaignMass (domV D d adv k) g
    (TheoremABadCore D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100

/-- Exact Lean statement of full Theorem A ("no unearned payout or same-note double spend",
native SOL, attacker only): extends `TheoremACoreStatement` with `SameNoteDoubleSpend` under
the adopted Poseidon2 collision-resistance assumption `Poseidon2CR3Bound` (`epsP2Coll Q_P_tot`). -/
def TheoremAStatement {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (padding : EntryContext)
    (projectTx : List VisibleCall → List ObservedTransaction13)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (Q_P_tot : Nat) (collFound : CampaignSample → Prop)
    (g : Bytes → State) : Prop :=
  let driver := canonicalShaCampaign dc lc select step n state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let ts := fun H => visibleTransactions projectTx (eval H driver).2
  -- Verifier allocator row and positive submission budget.
  AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
  1 ≤ k →
  -- Shared SHA-256 query budget (own + Pool + verifier ≤ Q) and verifier invocation budget (≤ k).
  (∀ H, (eval H driver).1.length ≤ Q) →
  (∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k) →
  -- Validator transaction threading, concrete Pool/non-Pool root execution, causal receipt coverage,
  -- fee-payer footprint, and initial native vault shape/rent.
  (∀ H, Transactions13 (ts H) (before H) (after H)) →
  (∀ H, ∀ t ∈ ts H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
    rows.createExecute rows.unsigned rows.signed rows.verifier
    rows.writePost rows.lamportPost t) →
  (∀ H, receiptCoverage pool (ts H) ((eval H driver).2.map ShaFrame.visible)) →
  (∀ H, ∀ nv ∈ natives, ∀ t ∈ ts H, t.1.committed = true →
    balanceFootprint system nv.vaultKey t) →
  (∀ nv ∈ natives, 0 < nv.rentMin) →
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
    nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val) →
  -- Adopted Poseidon2 collision resistance (B1) for same-note double-spend across distinct `(sk, salt)`.
  Poseidon2CR3Bound (campaignMassPair (domV D d adv k) g) Q_P_tot epsP2Coll collFound →
  (∀ H coins
    (L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system (cellBytes1 ∘ dc) cellLamports H),
    (∃ pre, ts H = pre ++ (L.initTx :: L.rest)) →
    SeqPoseidon2Collision (L.events ContractAny borrow deref H)
      (extWOf D d adv k (L.events ContractAny borrow deref) H coins) →
    collFound (H, coins)) →
  -- Conclusions:
  (∀ H, ∀ m : solana_pubkey.Pubkey,
    (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
    nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
  (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ env ix accounts sg b a ok body log,
      r = .call ix accounts sg b a ok body → ix.program_id = pool →
      processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (fun _ infos' _ =>
        (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
        (AspisE2E.ReleaseIds.ReturnedIds →
          AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
          AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
  campaignMass (domV D d adv k) g
    (TheoremABad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    BinCombinedMerkleCollision.kappa (Q + k * 1111) +
    epsP2Coll Q_P_tot ∧
  campaignMass (domV D d adv k) g
    (TheoremABad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    epsP2Coll Q_P_tot

end AspisE2E.TheoremA
