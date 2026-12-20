import E2EPortHL5Final
import E2EPortHNightStreamCost

/-! The porth6 campaign with the scalar Poseidon2 account used by its proof. -/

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

attribute [local instance] Classical.propDecidable
open AspisE2E.PortH.G2 AspisE2E.PortH.G4
open AspisE2E.PortH.Night.Cost

-- The proof is the existing noG4Z consumer, with only its extraction of
-- the scalar inequality replaced by a direct argument.
private theorem e2e_funds_theorem_native_porth2_noG4Z_scalar_cost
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
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (natives : List NativeVaultSpec)
    (hClass : ∀ H, ∀ t ∈ ts H, TxClassE2ENoG4 (oracleSpec dc lc H) H pool system cellBytes cellLamports
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost natives (campaignRunsV D d adv kV H) t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (masters : List (MasterLedgerNoG4Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    (hExtW : ∀ L ∈ masters, L.extW = extWOf D d adv kV (L.events ContractAny borrow deref))
    (Q_P kP Q_P_tot : Nat)
    (hCost : ExtractorPoseidon2QueryCostBound_HVZK Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.events ContractAny borrow deref H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.events ContractAny borrow deref H) (L.extW H coins) → zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K) :
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass (domV D d adv kV) g
      (E2EFundsBadNativeNoG4Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system cellBytes cellLamports ts before after natives masters) ≤
      e2eBoundSlack Q Q_P K := by
  -- 1. M-F1-5: per-master nullifier nodup at every world H (no G4 needed)
  have hNodup : ∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup :=
    fun H => (rows H).nodup (ts H) (before H) (after H) (hSeq H)
      (fun t ht => (hClass H t ht).shared.toDS8 (rows H).systemId)
  have hF15 : ∀ L ∈ masters, ∀ H,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool L.master
        (L.initTx H :: L.rest H)).Nodup := by
    intro L hL H
    obtain ⟨pre, hpre⟩ := hSuffix L hL H
    have h := hNodup H L.master
    rw [hpre] at h
    exact nodup_forMaster_suffix pool L.master pre _ h
  -- 2. M-F1-9: native vault solvency and containment in BadExtractV at every world H (no G4 needed)
  have hRt : ∀ nv ∈ natives, ∀ H, ∀ t ∈ ts H,
      RuntimeMultiIxFaithfulTxModelS (oracleSpec dc lc H) H pool nv.vaultKey nv.rentMin t
        (campaignRuns D d adv kV H) :=
    fun nv hnv H t ht => (hClass H t ht).toRuntime nv hnv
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
  -- 3. M-F1-6 + M-F1-7 conservation on `¬ BadExtractV` (G4 proved at every H with `¬ BadExtractV H coins`)
  have hSub : ∀ H coins,
      E2EFundsBadNativeNoG4Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system cellBytes cellLamports ts before after natives masters H coins →
      (BadExtractV D d adv kV H coins ∨ collFound (H, coins)) ∨ zeroPreFound (H, coins) := by
    intro H coins hBad
    by_cases hExt : BadExtractV D d adv kV H coins
    · exact Or.inl (Or.inl hExt)
    · rcases hBad with hNat | ⟨L, hL, hConsBad⟩
      · exact Or.inl (Or.inl (hNatCov H coins hNat))
      · have hGood : ∃ coins', ¬ BadExtractV D d adv kV H coins' := ⟨coins, hExt⟩
        let hF16H := (L.hF16 H).toF16 ContractAny borrow deref hGood
        have hEvEq : L.events ContractAny borrow deref H = projectF16SeqSZ (oracleSpec dc lc H) hF16H := by
          unfold MasterLedgerNoG4Z.events MasterLedgerNoG4Z.ckTable projectF16SeqSZ
          simp only [hGood, ↓reduceDIte]
          rfl
        have hSpendCoversL : SpendExtractionCoversTerminals_HVZK (BadExtractV D d adv kV)
            (L.events ContractAny borrow deref) L.extW := by
          rw [hExtW L hL]
          exact spendCovers_of_submitted D d ContractAny adv kV pool L.master L.masterBytes
            (L.ckTable ContractAny borrow deref)
            (fun H' => L.initTx H' :: L.rest H')
            (L.events ContractAny borrow deref)
            (fun _ => rfl)
            (fun H' => (L.hF16 H').terminalRootsSubmitted)
        have hCovH := hSpendCoversL H coins hExt
        dsimp only [utxoConservationBad] at hConsBad
        rw [hEvEq] at hCovH hConsBad
        rcases pool_ledger_refinement_to_conservation_forMasterSZ (sp := oracleSpec dc lc H)
            hChunks (hF15 L hL H) hF16H (L.extW H coins) hCovH with ⟨_, hLe1, hLe2, _⟩ | hColl | hZero
        · exfalso
          rcases hConsBad with hGt1 | hGt2 <;> omega
        · rw [← hEvEq] at hColl
          exact Or.inl (Or.inr (hReduceColl L hL H coins hColl))
        · rw [← hEvEq] at hZero
          exact Or.inr (hReduceZero L hL H coins hZero)
  have h1 := campaignMass_mono (domV D d adv kV) g hSub
  have h2 := campaignMass_union_le (domV D d adv kV) g
    (fun H coins => BadExtractV D d adv kV H coins ∨ collFound (H, coins))
    (fun H coins => zeroPreFound (H, coins))
  have h3 := campaignMass_union_le (domV D d adv kV) g
    (BadExtractV D d adv kV) (fun H coins => collFound (H, coins))
  have hCollLe : campaignMass (domV D d adv kV) g (fun H coins => collFound (H, coins)) ≤
      epsP2Coll (Q_P + 8064 * kP) :=
    le_trans hP2Coll.2.2 (epsP2Coll_mono hCost)
  have hZeroLe : campaignMass (domV D d adv kV) g (fun H coins => zeroPreFound (H, coins)) ≤
      epsZeroPreimage (Q_P + 8064 * kP) :=
    le_trans hZeroPre.2.2 (epsZeroPreimage_mono hCost)
  have hS := verifierCampaignSoundness_slack D d ContractAny ContractReserve adv kV Q budget g
  have hSK := epsSoundSlack_mono_k Q hkV hK
  have hP2K := epsP2Coll_mono (Q1 := Q_P + 8064 * kP) (Q2 := Q_P + 8064 * K) (by omega)
  have hZPK := epsZeroPreimage_mono (Q1 := Q_P + 8064 * kP) (Q2 := Q_P + 8064 * K) (by omega)
  refine ⟨hNodup, hNatDet, ?_⟩
  unfold e2eBoundSlack
  linarith

/-- Preserve the porth6 event and probability bound with the scalar
query inequality consumed by the underlying campaign proof. -/
theorem e2e_funds_theorem_native_porth6_scalar_cost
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
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (natives : List NativeVaultSpec)
    (hClass : ∀ H, ∀ t ∈ ts H, TxClassE2ENoG3 (oracleSpec dc lc H) H pool system cellBytes cellLamports
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost natives (campaignRunsV D d adv kV H) t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (masters : List (MasterLedger6 D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    (hExtW : ∀ L ∈ masters, L.extW = extWOf D d adv kV (L.toPorth5.toNoG2.toNoG4.events ContractAny borrow deref))
    (Q_P kP Q_P_tot : Nat)
    (hCost : ExtractorPoseidon2QueryCostBound_HVZK Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.toPorth5.toNoG2.toNoG4.events ContractAny borrow deref H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.toPorth5.toNoG2.toNoG4.events ContractAny borrow deref H) (L.extW H coins) → zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K) :
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass (domV D d adv kV) g
      (E2EFundsBadNative6 D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system cellBytes cellLamports rows ts before after natives masters) ≤
      e2eBoundSlack Q Q_P K := by

  let project := fun L : MasterLedger6 D d adv kV dc lc cellBytes1 pool token system
    cellBytes cellLamports rows => L.toPorth5.toNoG2.toNoG4
  have result := e2e_funds_theorem_native_porth2_noG4Z_scalar_cost dc lc D d ContractAny
    ContractReserve cellBytes1 refBytes borrow deref adv kV Q budget g pool token system
    cellBytes cellLamports hChunks rows ts before after hSeq natives
    (fun H t ht => (hClass H t ht).toNoG2.toNoG4) hNatRent hNatInit (masters.map project)
    (by
      intro L hL H
      obtain ⟨original, mem, rfl⟩ := List.mem_map.mp hL
      exact hSuffix original mem H)
    (by
      intro L hL
      obtain ⟨original, mem, rfl⟩ := List.mem_map.mp hL
      exact hExtW original mem)
    Q_P kP Q_P_tot hCost collFound hP2Coll
    (by
      intro L hL H coins collision
      obtain ⟨original, mem, rfl⟩ := List.mem_map.mp hL
      exact hReduceColl original mem H coins collision)
    zeroPreFound hZeroPre
    (by
      intro L hL H coins zero
      obtain ⟨original, mem, rfl⟩ := List.mem_map.mp hL
      exact hReduceZero original mem H coins zero)
    K hkV hkP hK
  obtain ⟨nodup, backed, bound⟩ := result
  refine ⟨nodup, backed, ?_⟩
  unfold E2EFundsBadNative6 E2EFundsBadNativeNoG3Z E2EFundsBadNativeNoG2Z
  have mapped :
      ((masters.map MasterLedger6.toPorth5).map MasterLedgerNoG3Z.toNoG2).map
        MasterLedgerNoG2Z.toNoG4 = masters.map project := by
    rw [List.map_map, List.map_map]
    rfl
  rw [mapped]
  exact bound

/-- Feed the scalar premise from the exact counted projection of a supplied
ordered stream. The caller links its reduction budget and Pool submission
budget to this stream. -/
theorem extractor_poseidon2_cost_of_returned_steps
    {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V)
    (extract : Fin (poolRows steps).length → Option ExtractorCost.SpendInstance)
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (Q_P kP Q_P_tot : Nat)
    (queries : Q_P_tot ≤ reductionQueriesAt sp (campaignOfSteps steps extract)
      (environmentsOfSteps steps) Q_P)
    (positions : (poolRows steps).length ≤ kP) :
    ExtractorPoseidon2QueryCostBound_HVZK Q_P kP Q_P_tot :=
  queries.trans ((steps_account_le steps extract chunks Q_P).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 8064 positions) Q_P))

#print axioms e2e_funds_theorem_native_porth6_scalar_cost
#print axioms extractor_poseidon2_cost_of_returned_steps

end AspisE2E.PortH.G3
