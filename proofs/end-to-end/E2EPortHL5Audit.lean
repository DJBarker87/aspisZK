import E2EPortHL5Final

/-! Local consistency and premise audit for porth6. Identity CPI effects do not
witness a creation-performing execution or the full system of assumptions. -/

#print axioms AspisE2E.PortH.G3.e2e_funds_theorem_native_porth5
#print axioms AspisE2E.PortH.G3.e2e_funds_theorem_native_porth6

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

theorem proposed_rows_consistent :
    ∃ (u : InvocationPostState) (s : SignedInvocationPostState) (cells : PoolCellBytes),
      CopyOwnerAndAccountFrame s ∧
      (∀ ac, DataIsEmptyLink cells ac) ∧
      (∀ (system : solana_pubkey.Pubkey) v w st (log : List (Entry Unit)),
        AllocatePreservesOwnerRow system u s v w st log) := by
  refine ⟨fun _ _ st => st, fun _ _ _ st => st,
    fun _ => Array.to_slice (Array.make 0#usize []), ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _; rfl
  · intro _ _ _ _ _; rfl
  · intro system v w st log
    induction log generalizing st with
    | nil => trivial
    | cons e l ih =>
      refine ⟨?_, ih _⟩
      cases e with
      | pool c =>
        intro _ _ account space _ ho
        cases c <;> exact ho
      | verifier _ => trivial
      | WRITE _ _ _ _ _ => trivial

/-- Entry facts in the new sequence are already available for every master
of the old headline. Only the committed initialization and the suffix inclusion
are used to obtain the appropriate shared root class. -/
theorem entry_of_porth5_suffix
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (natives : List NativeVaultSpec)
    (hClass : ∀ H, ∀ t ∈ ts H, TxClassE2ENoG3 (oracleSpec dc lc H) H pool system cellBytes cellLamports
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost natives (campaignRunsV D d adv kV H) t)
    (masters : List (MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    (L : MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows)
    (hL : L ∈ masters) (H : Bytes → State) :
    EntryOwner8 (L.hF16 H).initInfos (L.hF16 H).initRoot.pre ∧
      AspisContracts.EntryData cellBytes (L.hF16 H).initInfos (L.hF16 H).initRoot := by
  obtain ⟨pre, he⟩ := hSuffix L hL H
  have hm : L.initTx H ∈ ts H := by
    rw [he]; exact List.mem_append_right _ (List.mem_cons_self ..)
  exact entry_of_class (L.hF16 H) (hClass H _ hm).shared

#print axioms proposed_rows_consistent
#print axioms entry_of_porth5_suffix
#print axioms dataIsEmptyLink_of_equation
#print axioms acctsN_shape
#print axioms acctsS_shape

end AspisE2E.PortH.G3
