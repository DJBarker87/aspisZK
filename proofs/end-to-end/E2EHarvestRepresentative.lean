import E2EPortHM2Z7
import E2EHarvestFinder
import E2EHarvestSuffix
noncomputable section
namespace AspisE2E.HarvestTransport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisSequenceInvariants.Multi
open AspisR1
open AspisE2E.MerkleForest AspisE2E.UtxoConservation AspisE2E.PoolPoseidonBridge
open AspisE2E.PoolDecodeCanon
open AspisE2E.CheckpointRoots AspisE2E.F16BoundCorollary
open AspisE2E.PoolLedgerRefinement
open AspisE2E.CampaignConservation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
attribute [local instance] Classical.propDecidable
open AspisE2E.PortH AspisE2E.OracleRow
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisRefine.Extension AspisRefine.Pool.VaultConfig.Sequence13
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.ExtractionRestated AspisE2E.ExtractionCampaign
open AspisE2E.TerminalAppendRun AspisE2E.TerminalAppend AspisE2E.LaneCodec AspisE2E.AppendDischarge
open AspisE2E.AsmGlue AspisE2E.Close AspisE2E.CostK
open AspisE2E.HarvestCache (runP allSearch found replay_nodes stripped_count combine_search)
open AspisE2E.PoolLedgerRefinement.PortS AspisE2E.F16BoundCorollary.PortS
open AspisE2E.PortH AspisE2E.OracleRow
open AspisE2E.PortH.G4
open AspisE2E.HarvestCache (Prog Evidence billed owned committedRoots)
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Adapter
open AspisE2E.AsmGlue.PortS AspisE2E.Close.PortS
attribute [local instance] Classical.propDecidable

variable {D : LiteralByteProtocol.Decoder} {d : Input}
    {adv : Adversary Bytes State EntryContext} {k : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
local notation "LedgerZ" => MasterLedgerNoG4Z D d adv k dc lc cellBytes1 pool token system cellBytes cellLamports

theorem representative
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (good : ¬ BadExtractV D d adv k H coins) (ts : List ObservedTransaction13)
    (L : LedgerZ) (suffix : L.initTx H :: L.rest H <:+ ts)
    (nd : (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool L.master
      (L.initTx H :: L.rest H)).Nodup) :
    let program := HarvestCache.fromSuffix pool L.master L.masterBytes (L.initTx H :: L.rest H)
      (point D d adv k H coins)
    (runP program).1.length ≤ 1 + 68 * billed pool L.master (L.initTx H :: L.rest H) ∧
    0 < billed pool L.master (L.initTx H :: L.rest H) ∧
    (found (runP program).2 → GlobalPoseidon2Collision) ∧
    ∀ R : LedgerZ, R.initTx H :: R.rest H <:+ ts → R.master = L.master →
      R.extW = extWOf D d adv k (R.events contract borrow deref) →
      utxoConservationBad (R.events contract borrow deref) R.extW H coins →
      SeqNoteCommitmentZeroPreimage (R.events contract borrow deref H) (R.extW H coins) ∨
        found (runP program).2 := by
  have ok : ∃ c, ¬ BadExtractV D d adv k H c := ⟨coins, good⟩
  let h := (L.hF16 H).toF16 contract borrow deref ok
  have original : L.events contract borrow deref H = projectF16SeqSZ (oracleSpec dc lc H) h := by
    unfold MasterLedgerNoG4Z.events MasterLedgerNoG4Z.ckTable projectF16SeqSZ
    simp only [ok, ↓reduceDIte]
    rfl
  have valid := spendCovers_of_submitted D d contract adv k pool L.master L.masterBytes
    (L.ckTable contract borrow deref) (fun H' => L.initTx H' :: L.rest H')
    (L.events contract borrow deref) (fun _ => rfl)
    (fun H' => (L.hF16 H').terminalRootsSubmitted) H coins good
  obtain ⟨cost, sound, covers⟩ := counted_collision_or_zero hChunks nd h D d adv k H coins
    (L.events contract borrow deref) original valid
  refine ⟨cost, ?_, sound, ?_⟩
  · have hi : owned pool L.master h.initRoot := by
      rw [h.hInitEq]
      simp only [owned, decide_eq_true_eq]
      exact ⟨h.hInitProg, h.hInitMasterKey⟩
    simp [billed, committedRoots, h.hInitCommitted, h.hInitInsts, hi]
  intro R sr key ext
  rw [ext]
  intro bad
  let r := (R.hF16 H).toF16 contract borrow deref ok
  have eq := master_suffix_unique h (key ▸ r) suffix sr
  have mb := r.hMasterBytes
  rw [key] at mb
  have bytes := Result.ok_injective (mb.symm.trans h.hMasterBytes)
  have same : strip (L.events contract borrow deref H) = strip (R.events contract borrow deref H) := by
    unfold MasterLedgerNoG4Z.events
    rw [key, bytes, eq]
    exact strip_project _ _ _ _ _ _
  rcases covers ((funds_iff D d adv k H coins _ _ same).mpr bad) with zero | hit
  · exact .inl ((zero_iff D d adv k H coins _ _ same).mp zero)
  · exact .inr hit

#print axioms representative
end AspisE2E.HarvestTransport
