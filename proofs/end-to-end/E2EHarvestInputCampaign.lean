import E2EHarvestInputReceipt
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


open AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (project jointDomain winMass reserved_le_lazy driver_budget)

open AspisE2E.FaithfulVaultEffect

def inputRecorded (H : Bytes → State) (fs : List (ShaFrame Unit)) (pool : solana_pubkey.Pubkey)
    (env : InvocationSyscalls7) : Execution21 → Prop
  | .call ix accounts _ _ _ _ _ =>
    ∀ clock rent, env.clock = .ok (.Ok clock) → env.rent = .ok (.Ok rent) →
      reachedAgreement H pool accounts ix.data.slice rent ∧
      ShaCall.terminal (terminalInput pool accounts ix.data.slice clock.slot rent) ∈ fs.map ShaFrame.call
  | _ => False

theorem canonical_input_funds {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (padding : EntryContext)
    (transactions : List (ShaFrame Unit) → List ObservedTransaction13)
    (kV Q kP : Nat)
    (caps : ∀ H : Bytes → State,
      let fs := (eval H (canonicalShaCampaign dc lc select step n state [])).2
      (fs.map (fun f => f.own.length)).sum ≤ Q ∧
      (fs.map (fun f => f.call.isPool.toNat)).sum ≤ kP ∧
      (fs.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV)
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec) (Q_P K : Nat) (hkV : kV ≤ K) (hK : 1 ≤ K) :
    let driver := canonicalShaCampaign dc lc select step n state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let ts := fun H => transactions (eval H driver).2
    let T := jointDomain driver contexts padding D d kV
    ∀
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hShared : ∀ H, ∀ t ∈ ts H, TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system cellBytes cellLamports
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost t)
    (hLamports : ∀ H, ∀ nv ∈ natives, ∀ t ∈ ts H, t.1.committed = true →
      (t.1.entry nv.vaultKey).copied_lamports = (t.1.before nv.vaultKey).copied_lamports)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (masters : List (MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows))
    (atRoot : ∀ H, ∀ nv ∈ natives, ∀ t ∈ ts H, t.1.committed = true →
      ∀ e ∈ t.1.instructions, terminalRoot pool e →
      ∃ env, PoolRootEntrypointNoG2 (oracleSpec dc lc H) env pool cellBytes cellLamports
        (rows H).unsigned (rows H).signed (rows H).verifier (rows H).writePost (rows H).lamportPost e ∧
        ClusterRentMinAt env nv.rentMin ∧
        ((∀ L ∈ masters, t ∉ L.initTx H :: L.rest H) →
          AspisRefine.NativeSol.NativeVaultShape pool (e.pre nv.vaultKey) →
          (e.post nv.vaultKey).copied_lamports.val < (e.pre nv.vaultKey).copied_lamports.val →
          inputRecorded H (eval H driver).2 pool env e))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    (hExtW : ∀ L ∈ masters, L.extW = extWOf D d adv kV (L.toNoG2.toNoG4.events ContractAny borrow deref))
    (attemptBound : ∀ H, (observedPoolAttempts pool (ts H)).length ≤ K),
    winMass driver contexts transactions padding D d kV Q_P K pool (staticIDs masters)
      JointResult.collision ≤ epsP2Coll (Q_P + 8064 * K) →
    winMass driver contexts transactions padding D d kV Q_P K pool (staticIDs masters)
      JointResult.zero ≤ epsZeroPreimage (Q_P + 8064 * K) →
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass T g
      (E2EFundsBadNativeNoG3Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system cellBytes cellLamports rows ts before after natives masters) ≤
      e2eBoundSlack (Q + 2*kP + 1585*kV) Q_P K := by
  intro driver contexts adv ts T hSeq hShared hLamports hNatRent hNatInit masters atRoot
    hSuffix hExtW attemptBound coll zero
  have size (H : Bytes → State) : (eval H driver).1.length ≤ Q + 2*kP + 1585*kV := by
    obtain ⟨a,b,c⟩ := caps H
    exact (canonicalShaCampaign_invocation_cost dc lc select step H n state []).2.trans
      (Nat.add_le_add (Nat.add_le_add a (Nat.mul_le_mul_left 2 b)) (Nat.mul_le_mul_left 1585 c))
  refine e2e_funds_theorem_native_porth5_invocations dc lc D d ContractAny ContractReserve
    cellBytes1 refBytes borrow deref adv kV (Q + 2*kP + 1585*kV)
    (fun H => driver_budget driver contexts padding kV _ H (size H))
    T (fun _ h => Finset.mem_union_left _ h) g pool token system
    cellBytes cellLamports hChunks rows ts before after hSeq natives hShared hLamports
    hNatRent hNatInit masters ?_ ?_ hSuffix hExtW Q_P K hkV hK attemptBound
    ((reserved_le_lazy driver contexts transactions padding D d kV Q_P K pool
      (staticIDs masters) JointResult.collision ContractAny g).trans coll)
    ((reserved_le_lazy driver contexts transactions padding D d kV Q_P K pool
      (staticIDs masters) JointResult.zero ContractAny g).trans zero)

  · intro H nv hn t ht hc e he hm
    obtain ⟨env, ep, rent, _⟩ := atRoot H nv hn t ht hc e he hm
    exact ⟨env, ep, rent⟩
  · intro H nv hn t ht hc no e he hs hd
    have hm : terminalRoot pool e := by
      cases hShared H t ht with
      | failed hf _ => exact False.elim (Bool.false_ne_true (hf.symm.trans hc))
      | committed _ _ _ roots => exact debit_forces_terminal (rows H) (roots e he) hs hd
    obtain ⟨env, ep, _, recorded⟩ := atRoot H nv hn t ht hc e he hm
    cases ep with
    | mk ix infos sg b a ok body hEq _ hProc _ _ _ _ _ =>
      subst hEq
      obtain ⟨clock, rent, rt, hClock, hRent, hTerm⟩ :=
        processAt7V_terminal_of_magic _ env pool infos ix.data.slice hProc hm.2
      obtain ⟨agree, found⟩ := recorded no hs hd clock rent hClock hRent
      unfold processTerminalV at hTerm
      obtain ⟨⟨r, rt1, hostOut⟩, hW, hTerm⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hTerm
      have hr : r = .Ok () := congrArg Prod.fst (Result.ok_injective hTerm)
      subst hr
      exact input_receipt (rows H).metas (rows H).clone select step n state padding D d kV
        clock.slot rent hW agree (caps H).2.2 found

#print axioms canonical_input_funds
end AspisE2E.PortH.G3
