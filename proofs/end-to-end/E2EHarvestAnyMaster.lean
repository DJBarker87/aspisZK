import E2EHarvestReportTrust
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.G3
open AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.PortH.M2

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisSequenceInvariants.NativeBounds32
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.ExtractionRestated AspisE2E.ExtractionCampaign
open AspisE2E.TerminalAppendRun AspisE2E.TerminalAppend AspisE2E.LaneCodec AspisE2E.AppendDischarge
open AspisE2E.LaneBytesCarried AspisE2E.F16HostParam
open AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.PoolLedgerRefinement AspisE2E.AsmGlue AspisE2E.AsmGlue.Class AspisE2E.AsmGlue.Custody
open AspisE2E.Assembly.DS AspisE2E.Assembly AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.Accept
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS
open AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS
open AspisE2E.LeafTreeCore.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS
open AspisSequenceInvariants.PoolSeq4.PortS AspisE2E.FaithfulJoin.PortS
open AspisE2E.AsmGlue.Class.PortS AspisE2E.AsmGlue.Custody.PortS AspisE2E.AsmGlue.PortS
open AspisE2E.Assembly.DS.PortS AspisE2E.Assembly.PortS AspisE2E.Close.PortS
open AspisE2E.PoolCostF.PortS

open AspisE2E.PortH.G4 AspisE2E.PortH.G2

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open AspisE2E.PortH.L5
open AspisE2E.PortH.RuntimeNP

open AspisE2E.PortH.G1.DepositOccurrences AspisE2E.PortH.G1.ProjectedDeposits
open AspisE2E.PortH.Night.Cost AspisE2E.PortH.Night.AttemptedCalls
open AspisE2E.PortH.G1.SharedRecovery AspisE2E.PortH.G1.NoteOwnerCollision
open AspisE2E.HarvestTransport (campaignProgram campaign_search point)
open AspisE2E.HarvestCache (found runP committedRoots)
attribute [local instance] Classical.propDecidable
variable {D : LiteralByteProtocol.Decoder} {d : Input}
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}

local notation "Ledger" => MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows

open AspisE2E.PortH.G1.WitnessCache
open AspisV8R19.OracleProgramOps (eval_bind)



open AspisE2E.HarvestTransport (wideProgram wide_transfer campaign_labels sharedHit labelHit)
open AspisE2E.HarvestCache (finder finder_exact recover_sound valid_eval)
open AspisE2E.PortH.G1.CountedExtraction
attribute [local irreducible] R0P.poseidonPermutation


/-- A ledger may be selected after the world and decoder coins are
known. Only the public master key needs a representative in the list.
The extractor is always the same campaign extractor. -/
def anyMasterBad (D : LiteralByteProtocol.Decoder) (d : Input)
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
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (masters : List (MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows))
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  NativePayoutBad D d adv kV pool ts before after natives H coins ∨
  ∃ L : MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows,
    (∃ R ∈ masters, R.master = L.master) ∧
    (∃ pre, ts H = pre ++ (L.initTx H :: L.rest H)) ∧
    let events := L.toNoG2.toNoG4.events ContractAny borrow deref
    utxoConservationBad events (extWOf D d adv kV events) H coins

theorem original_bad_included (D : LiteralByteProtocol.Decoder) (d : Input)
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
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (masters : List (MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows))
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (cert : ∀ L ∈ masters, (∃ pre, ts H = pre ++ (L.initTx H :: L.rest H)) ∧
      L.extW = extWOf D d adv kV (L.toNoG2.toNoG4.events ContractAny borrow deref)) :
    E2EFundsBadNativeNoG3Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
      pool token system cellBytes cellLamports rows ts before after natives masters H coins →
    anyMasterBad D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
      pool token system cellBytes cellLamports rows ts before after natives masters H coins := by
  rw [E2EFundsBadNativeNoG3_iffZ]
  rintro (nat | ⟨L,mem,fail⟩)
  · exact .inl nat
  · rw [(cert L mem).2] at fail
    exact .inr ⟨L,⟨L,mem,rfl⟩,(cert L mem).1,fail⟩


theorem replace_master (H : Bytes → State) (L : Ledger) (masters : List Ledger)
    (known : ∃ R ∈ masters, R.master = L.master) :
    ∃ alt : List Ledger, staticIDs alt = staticIDs masters ∧ L ∈ alt ∧
      ∀ R ∈ alt, R = L ∨ R ∈ masters := by
  obtain ⟨R,mem,key⟩ := known
  have bytes : R.masterBytes = L.masterBytes := by
    have a := (R.hF16 H).hMasterBytes
    rw [key] at a
    exact Result.ok_injective (a.symm.trans (L.hF16 H).hMasterBytes)
  obtain ⟨front,back,rfl⟩ := List.append_of_mem mem
  refine ⟨front ++ L :: back, ?_, List.mem_append_right _ List.mem_cons_self, ?_⟩
  · simp only [staticIDs,List.map_append,List.map_cons,key,bytes]
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact .inr (List.mem_append_left _ h)
    rcases List.mem_cons.mp h with eq | later
    · exact .inl eq
    · exact .inr (List.mem_append_right _ (List.mem_cons_of_mem _ later))

theorem trace_cover_any
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (masters : List Ledger) (ts : (Bytes → State) → List ObservedTransaction13)
    (spent : (Bytes → State) → Nat)
    (Q Q_P K : Nat) (sample : CampaignSample)
    (budget : ∀ V : EntryContext → Program Bytes State Bool, ownReads V id adv sample.1 kV [] [] ≤ Q)
    (spentBound : spent sample.1 ≤ Q_P + 64 * K)
    (rootBound : (committedPoolRoots pool (ts sample.1)).length ≤ K)
    (hkV : kV ≤ K)
    (nd : ∀ m, (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts sample.1)).Nodup)
    (suffix : ∀ L ∈ masters, ∃ pre, ts sample.1 = pre ++ (L.initTx sample.1 :: L.rest sample.1))
    (ext : ∀ L ∈ masters, L.extW = extWOf D d adv kV (L.toNoG2.toNoG4.events ContractAny borrow deref)) (good : ¬ BadExtractV D d adv kV sample.1 sample.2) :
    let run := traceRun D d adv kV (Q_P + 7844 * K) pool (staticIDs masters) ts spent

    ∀ L : Ledger, (∃ R ∈ masters, R.master = L.master) →
      (∃ pre, ts sample.1 = pre ++ (L.initTx sample.1 :: L.rest sample.1)) →
      (let events := L.toNoG2.toNoG4.events ContractAny borrow deref
       utxoConservationBad events (extWOf D d adv kV events) sample.1 sample.2) →
      jointHit run (Q_P + 8064 * K) JointResult.collision sample ∨
      jointHit run (Q_P + 8064 * K) JointResult.zero sample := by
  intro run L known localSuffix fail
  let fresh : Ledger := { L with
    extW := extWOf D d adv kV (L.toNoG2.toNoG4.events ContractAny borrow deref) }
  obtain ⟨alt,ids,mem,origin⟩ := replace_master sample.1 fresh masters known
  have tails : ∀ R ∈ alt, ∃ pre, ts sample.1 = pre ++ (R.initTx sample.1 :: R.rest sample.1) := by
    intro R hr
    rcases origin R hr with rfl | old
    · exact localSuffix
    · exact suffix R old
  have witnesses : ∀ R ∈ alt, R.extW =
      extWOf D d adv kV (R.toNoG2.toNoG4.events ContractAny borrow deref) := by
    intro R hr
    rcases origin R hr with rfl | old
    · rfl
    · exact ext R old
  have covered := trace_cover ContractAny borrow deref hChunks alt ts spent Q Q_P K sample
    budget spentBound rootBound hkV nd tails witnesses good fresh mem fail
  rw [ids] at covered
  exact covered

#print axioms original_bad_included
#print axioms replace_master
#print axioms trace_cover_any
end AspisE2E.PortH.G3
