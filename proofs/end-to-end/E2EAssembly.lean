import E2EAsmGlue

/-!
# E2EAssembly — end-to-end funds theorem, unaided adversary (tier U)

TARGET: landing branch `codex/landing-hvzk-20261210` (`1fe32599635`, HVZK pin plus the merged
end-to-end branches) with `codex/cost-k-20261210` (`4a3d96876eb`) and `codex/t01-join-20261210`
(`3e51f5e15b0`) merged; QUICK prover translation, 32-bit wasm page; Pool translation `AspisX2`,
verifier translation `AspisX1`.  Branch `codex/asm-glue-20261210`.

This file replaces the design draft of `codex/e2e-assembly-20261210` (`494dd2b282d`), which was never
compiled and had `sorry` at every TODO.  Status of the draft's TODO tags here:

* T01 (exports), T02 (one integration tree): done by job t01-join and the landing branch.
* T06 (one class), T12 (several masters), T13 (M-F1-6 collision term): this job, `E2EAsmGlue`.
* T09 (rejected-call cost), T11 (bound with slack, zero-query case), the S0 `rfl` check
  (`campaignMass = rustCampaignMass`) and H1a (verifier soundness as a premise): job cost-k,
  `E2ECostKBound`; used below.
* T14 (one `k`): job cost-k gives one `K` bounding the verifier campaign length `kV` and the number
  `kP` of submitted Pool instructions (`hkV`, `hkP`); the identification of each component's count
  with the experiment's trace is not proved (cost-k (V1), (V2)).
* OPEN, named premises of the theorem below (no `sorry` stands in for them):
  - `hSpendCovers` — TODO[T03, T08, T14]: on `¬ BadExtract`, every terminal event of every
    master's ledger has an extracted witness satisfying `SpendRelationCore`.
  - `MasterLedger.hF16` (inside `masters`) — TODO[T04, T05]: M-F1-6's premises at every oracle `H`
    over the host `oracleTerminalHost`; today stated per `H` as a premise.
  - SPL (TODO[T07], job spl-repair): owner decision 10 Dec ~11:40 UTC, the headline
    `e2e_funds_theorem_native` is for native SOL pools and has NO SPL premise.  SPL vaults are one
    more payout case in the separate EXTENSION `e2e_funds_theorem_native_spl_ext`, which carries
    `SplPoolRootClassified`.  The shared parts (verification, marker, tree/ledger) are stated once
    in `e2e_funds_core`; a payout kind enters only through its failure event and its containment
    in the extraction event.
  - TODO[T10] (Pool-side SHA-256 calls on adversary-chosen inputs, assembly C9) is NOT represented
    by any binder: the bound below does not account for them.  The draft's `PoolShaAccounted := True`
    placeholder was removed because a `True` binder states nothing.

No `sorry`, no `native_decide`, no new axioms.

What the theorem is NOT: it does not say funds are safe.  It excludes theft by an adversary holding a
valid witness (F1c), redirect (F2), privacy (F3), completeness (F4), honest users' proofs visible to
the adversary (tier A), Pool-side SHA-256 accounting (C9), and it is about the translated Rust, not the
deployed binaries.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

/-! ## 1. M-F1-5's rows, bundled (organisation only: every field is a parameter of
`pool_sequence_no_double_spend`, nothing is discharged by bundling) -/

namespace AspisE2E.Assembly.DS

open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.State AspisRefine.State.RawMarker8 AspisRefine.State.MarkerFold33
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Hybrid15
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisSequenceInvariants.PoolSeq58
open AspisSequenceInvariants.PoolSeq58V2
open AspisSequenceInvariants.PoolPreserve58
open AspisSequenceInvariants.PoolSeq58V3
open AspisSequenceInvariants.CarriedBorrow
open AspisSequenceInvariants.NativeBounds32
open AspisSequenceInvariants.DispatchInit6
open AspisSequenceInvariants.Multi
open AspisSequenceInvariants.PoolSeq4

/-- The adopted SDK, runtime and CPI rows and deployment identities that M-F1-5
(`pool_sequence_no_double_spend`) takes besides the sequence and the class.  The codec bridge is not
a field: it is proved (`pool_encode_verifier_decode_eq`). -/
structure DoubleSpendRowsE2E (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports) where
  systemId : solana_sdk_ids.system_program.id = .ok system
  tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token
  hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys
  hPoolNeTok : pool ≠ token
  eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq
  bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes
  clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone
  metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta
  builders : SystemBuilders12
  createExecute : SignedCopyOneSemantics
  createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute
  unsigned : InvocationPostState
  signed : SignedInvocationPostState
  createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable
  allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable
  assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable
  transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable
  unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned
  signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed
  createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed
  VerifierAccepts : VerifierAcceptance
  response : InvocationSemantics
  verifier : InvocationPostState
  verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
    (verifierInvocation VerifierAccepts response)
  verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
    (verifierInvocation VerifierAccepts response) verifier
  execute : SignedCopyTwoSemantics
  boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute
  frame : AspisContracts.RuntimeCpi.poolFrame execute signed
  writePost : WriteDataPostState
  writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost
  writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 writePost
  lamportPost : AspisRefine.NativeSol.TransferLamportsPostState
  lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost
  ownerRow : PoolCpiOwnerWriteRow pool unsigned signed verifier
  hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes
  hLamportsCarried : PoolLamportsCarried cellLamports

/-- M-F1-5 (ds-inv ninth pass, multi-master) applied with the proved codec bridge: every master's
committed nullifiers are duplicate-free. -/
theorem DoubleSpendRowsE2E.nodup {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (rows : DoubleSpendRowsE2E pool token system cellBytes cellLamports)
    (ts : List ObservedTransaction13) (before after : PhysicalAccountState)
    (hThread : Transactions13 ts before after)
    (hClasses : ∀ t ∈ ts, TxClassDS8 pool cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t) :
    ∀ m : solana_pubkey.Pubkey, (committedNullifiersForMaster pool m ts).Nodup := fun m =>
  ((pool_sequence_no_double_spend pool token system ts before after hThread
    rows.systemId rows.tokenId rows.hPoolNeSys rows.hPoolNeTok
    (fun r b s rv h1 h2 h3 => AspisE2E.CodecBridge.pool_encode_verifier_decode_eq r b s rv h1 h2 h3)
    rows.eqRow rows.bytesRow rows.clone rows.metas rows.builders
    rows.createExecute rows.createBoundary rows.unsigned rows.signed rows.createMeta rows.allocateMeta
    rows.assignMeta rows.transferMeta rows.unsignedFrame rows.signedFrame rows.createFrame
    rows.VerifierAccepts rows.response rows.verifier rows.verifierBoundary rows.verifierFrame
    rows.execute rows.boundary rows.frame rows.writePost rows.writeBoundary rows.writeFrame
    rows.lamportPost rows.lamportBoundary rows.ownerRow cellBytes rows.hBorrowCarried cellLamports
    rows.hLamportsCarried hClasses).1 m).1

end AspisE2E.Assembly.DS

/-! ## 2. The game and the theorem -/

namespace AspisE2E.Assembly

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultCons
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.NativeSol
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open FS FS2
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.F16BoundCorollary AspisE2E.PoolLedgerRefinement
open AspisE2E.NativeJoin AspisE2E.SplJoin
open AspisE2E.AsmGlue AspisE2E.AsmGlue.Class AspisE2E.AsmGlue.Custody AspisE2E.Assembly.DS

/-! ### 2.1 The shared core: verification, marker (M-F1-5), tree and ledger (M-F1-6/M-F1-7)

Stated ONCE and independent of the payout kind.  A payout kind enters only through its failure event
`PayoutBad` and the proof that this event lies inside the one extraction event `BadExtractV`. -/

/-- **Shared core of the end-to-end theorem.**  For any payout failure event `PayoutBad` contained,
pointwise, in M-F1-3's extraction failure event, the event "some payout fails or some Pool master's
ledger creates value" has mass at most `e2eBoundSlack Q Q_P K`, and every master's committed
nullifiers are duplicate-free at every oracle.  Uses only the shared part `TxClassSharedE2E` of the
class (M-F1-5 through `toDS8`). -/
theorem e2e_funds_core
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (kV Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H kV [] [] ≤ Q)
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : DoubleSpendRowsE2E pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hShared : ∀ H, ∀ t ∈ ts H, TxClassSharedE2E pool system cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t)
    (masters : List (MasterLedger pool token system cellBytes cellLamports))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    (hSpendCovers : ∀ L ∈ masters,
      SpendExtractionCoversTerminals_HVZK (BadExtractV D d adv kV) L.events L.extW)
    (Q_P kP Q_P_tot : Nat)
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.events H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.events H) (L.extW H coins) → zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K)
    (PayoutBad : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (hPayoutCovers : ∀ H coins, PayoutBad H coins → BadExtractV D d adv kV H coins) :
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    campaignMass (domV D d adv kV) g (fun H coins =>
      PayoutBad H coins ∨ ∃ L ∈ masters, utxoConservationBad L.events L.extW H coins) ≤
      e2eBoundSlack Q Q_P K := by
  classical
  have hNodup : ∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup :=
    fun H => rows.nodup (ts H) (before H) (after H) (hSeq H)
      (fun t ht => (hShared H t ht).toDS8 rows.systemId)
  have hF15 : ∀ L ∈ masters, ∀ H,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool L.master
        (L.initTx H :: L.rest H)).Nodup := by
    intro L hL H
    obtain ⟨pre, hpre⟩ := hSuffix L hL H
    have h := hNodup H L.master
    rw [hpre] at h
    exact nodup_forMaster_suffix pool L.master pre _ h
  let DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop :=
    fun H coins => ¬ PayoutBad H coins
  have hDebitsCovers : ∀ H coins, ¬ BadExtractV D d adv kV H coins → DebitsBacked H coins :=
    fun H coins hNo hBad => hNo (hPayoutCovers H coins hBad)
  have hRel := campaign_conservation_multi_master_relative (domV D d adv kV) g pool token system
    cellBytes cellLamports hChunks masters hF15 (BadExtractV D d adv kV) DebitsBacked hDebitsCovers
    hSpendCovers Q_P kP Q_P_tot hAcct collFound hP2Coll hReduceColl zeroPreFound hZeroPre hReduceZero
  have hS := verifierCampaignSoundness_slack D d ContractAny ContractReserve adv kV Q budget g
  have hSK := epsSoundSlack_mono_k Q hkV hK
  have h2 := epsP2Coll_mono (Q1 := Q_P + 8064 * kP) (Q2 := Q_P + 8064 * K) (by omega)
  have h3 := epsZeroPreimage_mono (Q1 := Q_P + 8064 * kP) (Q2 := Q_P + 8064 * K) (by omega)
  have hMono := campaignMass_mono (domV D d adv kV) g
    (E1 := fun H coins => PayoutBad H coins ∨ ∃ L ∈ masters, utxoConservationBad L.events L.extW H coins)
    (E2 := fun H coins => ¬ DebitsBacked H coins ∨
      ∃ L ∈ masters, utxoConservationBad L.events L.extW H coins)
    (by
      intro H coins hBad
      rcases hBad with hP | hC
      · exact Or.inl (fun hDB => hDB hP)
      · exact Or.inr hC)
  refine ⟨hNodup, ?_⟩
  unfold e2eBoundSlack
  linarith

/-! ### 2.2 Payout case: native SOL vaults (M-F1-9) -/

/-- Native payout failure event: some native vault of the game is not conserved or has a debit not
backed by an accepted proof with a valid extracted witness. -/
def NativePayoutBad (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (pool : solana_pubkey.Pubkey)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ∃ nv ∈ natives, NativeVaultBadE2E D d pool nv.vaultKey nv.rentMin adv k ts before after H coins

/-- The native payout case from the single class: deterministic vault conservation and containment
of the native payout failure event in the one extraction event. -/
theorem native_payout_case
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (pool system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (natives : List NativeVaultSpec)
    (hClass : ∀ H, ∀ t ∈ ts H, TxClassE2E H pool system cellBytes cellLamports createExecute
      u s v w lamportPost natives (campaignRunsV D d adv kV H) t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val) :
    (∀ nv ∈ natives, ∀ H, NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    (∀ H coins, NativePayoutBad D d adv kV pool ts before after natives H coins →
      BadExtractV D d adv kV H coins) := by
  have hRt : ∀ nv ∈ natives, ∀ H, ∀ t ∈ ts H,
      AspisE2E.FaithfulJoin.RuntimeMultiIxFaithfulTxModel H pool nv.vaultKey nv.rentMin t
        (campaignRuns D d adv kV H) :=
    fun nv hnv H t ht => (hClass H t ht).toRuntime nv hnv
  refine ⟨?_, ?_⟩
  · intro nv hnv H
    obtain ⟨_, _, hShape, hRent, _, _⟩ := AspisE2E.FaithfulJoin.multiIx33_seq_exhaust_and_solvency H pool
      nv.vaultKey nv.rentMin (hNatRent nv hnv) (ts H) (campaignRuns D d adv kV H) (before H) (after H)
      (hNatInit nv hnv H).1 (hNatInit nv hnv H).2 (hSeq H) (hRt nv hnv H)
    exact ⟨hShape, hRent⟩
  · rintro H coins ⟨nv, hnv, hB⟩
    exact native_bad_imp_rustFails D d ContractAny pool nv.vaultKey nv.rentMin (hNatRent nv hnv)
      adv kV ts before after H coins (hNatInit nv hnv H).1 (hNatInit nv hnv H).2 (hSeq H)
      (hRt nv hnv H) hB

/-- **The single failure event of the native end-to-end game (tier U).**  At `(H, coins)`: some native
vault is not conserved or has an unbacked debit (`NativePayoutBad`, M-F1-9), or some Pool master's
ledger creates value (`utxoConservationBad`, M-F1-7; double spends enter through
`unspentDistinctValue` and M-F1-5's per-master nodup). -/
def E2EFundsBadNative (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (masters : List (MasterLedger pool token system cellBytes cellLamports))
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  NativePayoutBad D d adv k pool ts before after natives H coins ∨
  ∃ L ∈ masters, utxoConservationBad L.events L.extW H coins

/-- **End-to-end funds theorem for native SOL pools, tier U (unaided adversary).  No SPL premise.**

Probability space: M-F1-3's `(H, coins)` (`campaignMass (domV D d adv kV) g`).  Bound
`e2eBoundSlack Q Q_P K` (job cost-k): verifier soundness counted once, one Poseidon2 collision term
`epsP2Coll (Q_P + 8064 K)`, one zero-preimage term `epsZeroPreimage (Q_P + 8064 K)`, for ANY number of
native vaults and Pool masters.  Deterministic, at every oracle `H`: per-master nullifier uniqueness
(M-F1-5) and physical conservation of every native vault (M-F1-9).

Premise classes (`docs/end-to-end/ASM-GLUE-RESULT.md`): adopted rows (`rows`, `hChunks`, the two
verifier contract rows, the rows inside `TxClassE2E` and `F16SequenceHyps`); adopted cryptographic
assumptions (`hP2Coll`, `hZeroPre`); modelling premises (`budget`, `hAcct`, `hSuffix`, `hkV`, `hkP`);
OPEN premises: `hSpendCovers` TODO[T03,T08,T14], every master's `hF16` TODO[T04,T05], and the open
fields inside `TxClassE2E` (`hProc` C1, `WriteLogInBounds32` C4, `ForeignZeroAssignAtom`,
`TerminalRootAppendSound`, M-F1-9's per-instruction runtime model).  TODO[T10] (Pool-side SHA-256) is
not accounted for. -/
theorem e2e_funds_theorem_native
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (kV Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H kV [] [] ≤ Q)
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : DoubleSpendRowsE2E pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    -- T06: ONE transaction class for every transaction of the sequence.
    (natives : List NativeVaultSpec)
    (hClass : ∀ H, ∀ t ∈ ts H, TxClassE2E H pool system cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost natives
      (campaignRunsV D d adv kV H) t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    -- T12: Pool masters (each `L.hF16` is OPEN premise TODO[T04,T05]).
    (masters : List (MasterLedger pool token system cellBytes cellLamports))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    -- OPEN premise TODO[T03,T08,T14].
    (hSpendCovers : ∀ L ∈ masters,
      SpendExtractionCoversTerminals_HVZK (BadExtractV D d adv kV) L.events L.extW)
    (Q_P kP Q_P_tot : Nat)
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.events H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.events H) (L.extW H coins) → zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K) :
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass (domV D d adv kV) g
      (E2EFundsBadNative D d adv kV pool token system cellBytes cellLamports ts before after
        natives masters) ≤
      e2eBoundSlack Q Q_P K := by
  obtain ⟨hNatDet, hNatCov⟩ := native_payout_case D d ContractAny adv kV pool system cellBytes
    cellLamports rows.createExecute rows.unsigned rows.signed rows.verifier rows.writePost
    rows.lamportPost ts before after hSeq natives hClass hNatRent hNatInit
  obtain ⟨hNodup, hMass⟩ := e2e_funds_core D d ContractAny ContractReserve adv kV Q budget g
    pool token system cellBytes cellLamports hChunks rows ts before after hSeq
    (fun H t ht => (hClass H t ht).shared) masters hSuffix hSpendCovers Q_P kP Q_P_tot hAcct
    collFound hP2Coll hReduceColl zeroPreFound hZeroPre hReduceZero K hkV hkP hK
    (NativePayoutBad D d adv kV pool ts before after natives) hNatCov
  exact ⟨hNodup, hNatDet, hMass⟩

/-- **D4 form** of the native theorem (job cost-k's metric): mass `≤ (Q + Q_P + K)/2^100` for all
`Q`, `Q_P`, `1 ≤ K`; at `(0, 0, 1)` the slack form gives `≤ 0.405 · 2^-100`
(`le_zero_query_of_le_slack`). -/
theorem e2e_funds_theorem_native_D4
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (kV Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H kV [] [] ≤ Q)
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : DoubleSpendRowsE2E pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (natives : List NativeVaultSpec)
    (hClass : ∀ H, ∀ t ∈ ts H, TxClassE2E H pool system cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost natives
      (campaignRunsV D d adv kV H) t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (masters : List (MasterLedger pool token system cellBytes cellLamports))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    (hSpendCovers : ∀ L ∈ masters,
      SpendExtractionCoversTerminals_HVZK (BadExtractV D d adv kV) L.events L.extW)
    (Q_P kP Q_P_tot : Nat)
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.events H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.events H) (L.extW H coins) → zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K) :
    campaignMass (domV D d adv kV) g
      (E2EFundsBadNative D d adv kV pool token system cellBytes cellLamports ts before after
        natives masters) ≤
      ((Q : ℚ) + (Q_P : ℚ) + (K : ℚ)) / (2 : ℚ) ^ 100 :=
  le_D4_of_le_slack Q Q_P K (campaignMass_le_one _ _ _)
    (e2e_funds_theorem_native D d ContractAny ContractReserve adv kV Q budget g pool token system
      cellBytes cellLamports hChunks rows ts before after hSeq natives hClass hNatRent hNatInit
      masters hSuffix hSpendCovers Q_P kP Q_P_tot hAcct collFound hP2Coll hReduceColl
      zeroPreFound hZeroPre hReduceZero K hkV hkP hK).2.2 hK

/-! ### 2.3 EXTENSION (not part of the native headline): SPL token vaults as one more payout case

Carries the OPEN premise `SplPoolRootClassified` (TODO[T07], job spl-repair).  Everything except the
payout case is the shared core above, unchanged. -/

/-- One SPL token vault (M-F1-3 SPL data). -/
structure SplVaultSpec where
  key : solana_pubkey.Pubkey
  mint : solana_pubkey.Pubkey
  pda : solana_pubkey.Pubkey
  dc : DataCells
  lc : LamportCells
  initial : (Bytes → State) → AspisX2.account_write.AccountCopyV1
  observations : (Bytes → State) → Observations1

/-- SPL payout failure event (M-F1-3's `e2eSplDebitsBad`, some SPL vault). -/
def SplPayoutBad (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (pool token : solana_pubkey.Pubkey)
    (before after : (Bytes → State) → PhysicalAccountState)
    (spls : List SplVaultSpec)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ∃ sv ∈ spls, e2eSplDebitsBad D d pool token sv.key adv k sv.observations before after H coins

/-- **EXTENSION: native and SPL payouts.**  The native theorem with SPL vaults added as one more payout
case; the bound is unchanged.  Carries `hSpl` (OPEN, TODO[T07]). -/
theorem e2e_funds_theorem_native_spl_ext
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (kV Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H kV [] [] ≤ Q)
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : DoubleSpendRowsE2E pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (natives : List NativeVaultSpec)
    (hClass : ∀ H, ∀ t ∈ ts H, TxClassE2E H pool system cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost natives
      (campaignRunsV D d adv kV H) t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    -- EXTENSION premise, OPEN TODO[T07] (job spl-repair).
    (spls : List SplVaultSpec)
    (hSpl : ∀ sv ∈ spls, ∀ H, Initial11 token sv.mint sv.pda (sv.initial H) ∧
      before H sv.key = sv.initial H ∧
      SplPoolRootClassified sv.dc sv.lc cellBytes cellLamports H pool token sv.key (sv.initial H)
        (ts H) (sv.observations H) (campaignRunsV D d adv kV H))
    (masters : List (MasterLedger pool token system cellBytes cellLamports))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    (hSpendCovers : ∀ L ∈ masters,
      SpendExtractionCoversTerminals_HVZK (BadExtractV D d adv kV) L.events L.extW)
    (Q_P kP Q_P_tot : Nat)
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.events H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.events H) (L.extW H coins) → zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K) :
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    (∀ sv ∈ spls, ∀ H,
      SolvencyConclusion4 pool token sv.key (sv.observations H) (before H) (after H)) ∧
    campaignMass (domV D d adv kV) g (fun H coins =>
      (NativePayoutBad D d adv kV pool ts before after natives H coins ∨
        SplPayoutBad D d adv kV pool token before after spls H coins) ∨
      ∃ L ∈ masters, utxoConservationBad L.events L.extW H coins) ≤
      e2eBoundSlack Q Q_P K := by
  obtain ⟨hNatDet, hNatCov⟩ := native_payout_case D d ContractAny adv kV pool system cellBytes
    cellLamports rows.createExecute rows.unsigned rows.signed rows.verifier rows.writePost
    rows.lamportPost ts before after hSeq natives hClass hNatRent hNatInit
  have hSplCov : ∀ H coins, SplPayoutBad D d adv kV pool token before after spls H coins →
      BadExtractV D d adv kV H coins := by
    rintro H coins ⟨sv, hsv, hB⟩
    obtain ⟨hI, hS, hA⟩ := hSpl sv hsv H
    exact spl_bad_imp_rustFails D d ContractAny sv.dc sv.lc cellBytes cellLamports pool token sv.key
      sv.mint sv.pda sv.initial adv kV ts sv.observations before after H coins hI hS (hSeq H) hA hB
  obtain ⟨hNodup, hMass⟩ := e2e_funds_core D d ContractAny ContractReserve adv kV Q budget g
    pool token system cellBytes cellLamports hChunks rows ts before after hSeq
    (fun H t ht => (hClass H t ht).shared) masters hSuffix hSpendCovers Q_P kP Q_P_tot hAcct
    collFound hP2Coll hReduceColl zeroPreFound hZeroPre hReduceZero K hkV hkP hK
    (fun H coins => NativePayoutBad D d adv kV pool ts before after natives H coins ∨
      SplPayoutBad D d adv kV pool token before after spls H coins)
    (fun H coins h => h.elim (hNatCov H coins) (hSplCov H coins))
  refine ⟨hNodup, hNatDet, ?_, hMass⟩
  intro sv hsv H
  obtain ⟨hI, hS', hA⟩ := hSpl sv hsv H
  exact oracle_spl_sequence_solvency hI hS' (hSeq H) hA


/-! ## 3. Tier A (honest users' proofs visible to the adversary)

TODO[T15], OPEN[C15..C19]: no aided experiment is defined in Lean; no statement is made here.  See
`docs/end-to-end/E2E-ASSEMBLY.md` section 3.4 on `codex/e2e-assembly-20261210`. -/

end AspisE2E.Assembly

#print axioms AspisE2E.AsmGlue.MasterBytes.load_terminal_master_key_bytes
#print axioms AspisE2E.AsmGlue.pool_nullifiers_nodup_refines_forMaster
#print axioms AspisE2E.AsmGlue.campaign_conservation_multi_master_relative
#print axioms AspisE2E.AsmGlue.canonicalPoolCompressCollision_global
#print axioms AspisE2E.AsmGlue.Class.TxClassSharedE2E.toDS8
#print axioms AspisE2E.AsmGlue.Class.TxClassSharedE2E.toF16
#print axioms AspisE2E.AsmGlue.TxClassE2E.toRuntime
#print axioms AspisE2E.AsmGlue.Custody.native_bad_imp_rustFails
#print axioms AspisE2E.AsmGlue.Custody.spl_bad_imp_rustFails
#print axioms AspisE2E.Assembly.DS.DoubleSpendRowsE2E.nodup
#print axioms AspisE2E.Assembly.e2e_funds_core
#print axioms AspisE2E.Assembly.native_payout_case
#print axioms AspisE2E.Assembly.e2e_funds_theorem_native
#print axioms AspisE2E.Assembly.e2e_funds_theorem_native_D4
#print axioms AspisE2E.Assembly.e2e_funds_theorem_native_spl_ext
