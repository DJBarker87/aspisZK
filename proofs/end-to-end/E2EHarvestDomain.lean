import E2EPortHNightStage2Domain
import E2EHarvestReserved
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

theorem e2e_funds_theorem_native_porth5_domain
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (adv : Adversary Bytes State EntryContext) (kV Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H kV [] [] ≤ Q)
    (T : Finset Bytes) (domain : domV D d adv kV ⊆ T) (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (natives : List NativeVaultSpec)
    (hShared : ∀ H, ∀ t ∈ ts H, TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system cellBytes cellLamports
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost t)
    (hLamports : ∀ H, ∀ nv ∈ natives, ∀ t ∈ ts H, t.1.committed = true →
      (t.1.entry nv.vaultKey).copied_lamports = (t.1.before nv.vaultKey).copied_lamports)
    (hPool : ∀ H, ∀ nv ∈ natives, ∀ t ∈ ts H, t.1.committed = true →
      ∀ e ∈ t.1.instructions, poolRoot pool e →
      poolEvidence (oracleSpec dc lc H) H pool nv.vaultKey nv.rentMin e (campaignRunsV D d adv kV H))
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (masters : List (MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    (hExtW : ∀ L ∈ masters, L.extW = extWOf D d adv kV (L.toNoG2.toNoG4.events ContractAny borrow deref))
    (Q_P K : Nat) (hkV : kV ≤ K) (hK : 1 ≤ K)
    (attemptBound : ∀ H, (observedPoolAttempts pool (ts H)).length ≤ K)
    (collisionMass : campaignMassPair T g
      (jointHit (reservedRun D d adv kV Q_P K pool (staticIDs masters) ts)
        (Q_P + 8064 * K) JointResult.collision) ≤
      epsP2Coll (Q_P + 8064 * K))
    (zeroMass : campaignMassPair T g
      (jointHit (reservedRun D d adv kV Q_P K pool (staticIDs masters) ts)
        (Q_P + 8064 * K) JointResult.zero) ≤
      epsZeroPreimage (Q_P + 8064 * K)) :
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass T g
      (E2EFundsBadNativeNoG3Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system cellBytes cellLamports rows ts before after natives masters) ≤
      e2eBoundSlack Q Q_P K := by
  have hClass : ∀ H, ∀ t ∈ ts H, TxClassE2ENoG3 (oracleSpec dc lc H) H pool system cellBytes cellLamports
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost natives (campaignRunsV D d adv kV H) t := by
    intro H t ht
    refine ⟨hShared H t ht, ?_⟩
    intro nv hv
    exact native_history_of_pool ((rows H).hPoolNeSys system (rows H).systemId) (hSeq H)
      (hNatRent nv hv) (hNatInit nv hv H) (hShared H) (hLamports H nv hv) (hPool H nv hv) t ht
  have hNodup : ∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup :=
    fun H => (rows H).nodup (ts H) (before H) (after H) (hSeq H)
      (fun t ht => (hClass H t ht).toNoG2.toNoG4.shared.toDS8 (rows H).systemId)
  have hRt : ∀ nv ∈ natives, ∀ H, ∀ t ∈ ts H,
      RuntimeMultiIxFaithfulTxModelS (oracleSpec dc lc H) H pool nv.vaultKey nv.rentMin t
        (campaignRuns D d adv kV H) :=
    fun nv hnv H t ht => (hClass H t ht).toNoG2.toNoG4.toRuntime nv hnv
  have hNatDet : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val := by
    intro nv hnv H
    obtain ⟨_, _, hShape, hRent, _, _⟩ :=
      multiIx33_seq_exhaust_and_solvencyS (sp := oracleSpec dc lc H) H pool
        nv.vaultKey nv.rentMin (hNatRent nv hnv) (ts H) (campaignRuns D d adv kV H)
        (before H) (after H) (hNatInit nv hnv H).1 (hNatInit nv hnv H).2 (hSeq H) (hRt nv hnv H)
    exact ⟨hShape, hRent⟩
  have hNatCov : ∀ H coins, NativePayoutBad D d adv kV pool ts before after natives H coins →
      BadExtractV D d adv kV H coins := by
    rintro H coins ⟨nv, hnv, hB⟩
    exact native_bad_imp_rustFailsS (sp := oracleSpec dc lc H) D d ContractAny pool
      nv.vaultKey nv.rentMin (hNatRent nv hnv) adv kV ts before after H coins
      (hNatInit nv hnv H).1 (hNatInit nv hnv H).2 (hSeq H) (hRt nv hnv H) hB
  let run := reservedRun D d adv kV Q_P K pool (staticIDs masters) ts
  let cHit := jointHit run (Q_P + 8064 * K) JointResult.collision
  let z := jointHit run (Q_P + 8064 * K) JointResult.zero
  have sub : ∀ H coins,
      E2EFundsBadNativeNoG3Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system cellBytes cellLamports rows ts before after natives masters H coins →
      (BadExtractV D d adv kV H coins ∨ cHit (H, coins)) ∨ z (H, coins) := by
    intro H coins bad
    by_cases hx : BadExtractV D d adv kV H coins
    · exact .inl (.inl hx)
    rw [E2EFundsBadNativeNoG3_iffZ] at bad
    rcases bad with nat | ⟨L, hl, lost⟩
    · exact .inl (.inl (hNatCov H coins nat))
    have roots := (committedPoolRoots_sublist pool (ts H)).length_le.trans (attemptBound H)
    have cover := trace_cover ContractAny borrow deref hChunks masters ts (fun _ => Q_P + 64*K) Q Q_P K
      (H, coins) (budget H) (Nat.le_refl _) roots hkV (hNodup H)
      (fun R hr => hSuffix R hr H) hExtW hx
    rcases cover L hl lost with hit | zero
    · exact .inl (.inr hit)
    · exact .inr zero
  refine ⟨hNodup, hNatDet, (campaignMass_mono T g sub).trans ?_⟩
  apply (campaignMass_union_le T g
    (fun H c => BadExtractV D d adv kV H c ∨ cHit (H,c))
    (fun H c => z (H,c))).trans
  unfold e2eBoundSlack
  refine add_le_add ?_ zeroMass
  apply (campaignMass_union_le T g (BadExtractV D d adv kV)
    (fun H c => cHit (H,c))).trans
  exact add_le_add ((AspisE2E.PortH.Night.badExtract_slack_on_superset D d ContractAny ContractReserve adv kV Q budget T domain g).trans
    (epsSoundSlack_mono_k Q hkV hK)) collisionMass

#print axioms e2e_funds_theorem_native_porth5_domain
end AspisE2E.PortH.G3
