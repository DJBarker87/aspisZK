import E2EHarvestTransport
import E2EPortHM2Z1
import E2EAsmGlue

/-! Preserve the original funds and zero events while charging collision
recovery only for histories selected with chronological evidence. -/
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
open AspisE2E.HarvestCache (TableCovered)
open AspisE2E.PoolLedgerRefinement.PortS AspisE2E.F16BoundCorollary.PortS
open AspisE2E.PortH AspisE2E.OracleRow
variable {sp : TerminalSpec}

theorem reduce_failure
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (nd : (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool master
      (initTx :: rest)).Nodup)
    (h : F16SequenceHypsSZ sp pool token system master masterBytes cellBytes cellLamports initTx rest before after)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (H : Bytes → State)
    (coins : GSConcreteByteDecoderBank.RawCoins) (a : (Bytes → State) → List LedgerEvent)
    (original : a H = projectF16SeqSZ sp h)
    (old : ∀ i (hi : i < (a H).length) l p, (a H)[i]'hi = .terminal l p →
      ∃ w, extWOf D d adv k a H coins i = some w ∧ SpendRelationCore p w)
    (bad : utxoConservationBad a (extWOf D d adv k a) H coins) :
    SeqNoteCommitmentZeroPreimage (a H) (extWOf D d adv k a H coins) ∨
    (SeqPoseidon2Collision (replayLedger sp h)
      (extWOf D d adv k (fun _ => replayLedger sp h) H coins) ∧
     ∃ evs : List (LeafEventProvenanceBoundS (sp := sp) pool master masterBytes (initTx :: rest)),
       TableCovered ((h.initTail.filter (AspisE2E.HarvestCache.owned pool master)).length + AspisE2E.HarvestCache.billed pool master rest)
         (evs.map LeafEventProvenanceBoundS.ev) (replayTable sp h)) := by
  let b := fun _ : Bytes → State => replayLedger sp h
  have same : strip (a H) = strip (b H) := by
    rw [original]
    exact strip_project pool master masterBytes (f16CheckpointTableSZ sp h) (replayTable sp h) _
  have hyp : LedgerHypotheses (b H) (extWOf D d adv k b H coins) := {
    hSpendValid := spend_valid D d adv k H coins a b same old
    hNullifiersNodup := pool_nullifiers_nodup_refines_forMaster pool master masterBytes h.bytesRow
      h.hMasterBytes (replayTable sp h) (initTx :: rest) nd
    hAuthenticAnchors := replayLedger_anchors hChunks h
  }
  rcases utxo_conservation_dichotomy_split _ _ hyp with good | coll | zero
  · have violation := (funds_iff D d adv k H coins a b same).mp bad
    exact False.elim (violation.elim (Nat.not_lt_of_ge good.2.1) (Nat.not_lt_of_ge good.2.2.1))
  · exact Or.inr ⟨coll, replayTable_cost h⟩
  · exact Or.inl ((zero_iff D d adv k H coins a b same).mpr zero)

#print axioms reduce_failure
end AspisE2E.HarvestTransport
