import E2EHarvestSource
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
variable {sp : TerminalSpec}

theorem counted_collision_or_zero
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
    :
    let v := HarvestCache.runP (HarvestCache.fromSuffix pool master masterBytes (initTx :: rest)
      (point D d adv k H coins))
    v.1.length ≤ 1 + 68 * HarvestCache.billed pool master (initTx :: rest) ∧
      (found v.2 → GlobalPoseidon2Collision) ∧
      (utxoConservationBad a (extWOf D d adv k a) H coins →
        SeqNoteCommitmentZeroPreimage (a H) (extWOf D d adv k a H coins) ∨ found v.2) := by
  let b := fun _ : Bytes → State => replayLedger sp h
  have same : strip (a H) = strip (b H) := by
    rw [original]
    exact strip_project pool master masterBytes (f16CheckpointTableSZ sp h) (replayTable sp h) _
  have valid := spend_valid D d adv k H coins a b same old
  rw [by_event D d adv k H coins b] at valid
  obtain ⟨evs,order,nodes⟩ := replay_nodes h (point D d adv k H coins) valid
  obtain ⟨cost, sound, complete⟩ := combine_search (replayLedger sp h) (point D d adv k H coins)
    (evs.map LeafEventProvenanceBoundS.ev) (1 + 53 * AspisE2E.HarvestCache.billed pool master (initTx :: rest)) nodes
  obtain ⟨extra, out⟩ := HarvestCache.suffix_exact hChunks order (replayTable sp h)
    (point D d adv k H coins)
  change (runP (HarvestCache.fromSuffix pool master masterBytes (initTx :: rest)
    (point D d adv k H coins))).2 =
    (runP (allSearch (replayLedger sp h) (point D d adv k H coins)
      (evs.map LeafEventProvenanceBoundS.ev))).2 at out
  dsimp only
  rw [out]
  refine ⟨extra.trans ?_, sound, ?_⟩
  · have size : (strip (replayLedger sp h)).length ≤ AspisE2E.HarvestCache.billed pool master (initTx :: rest) :=
      stripped_count (pool := pool) (master := master) (masterBytes := masterBytes)
        h.bytesRow h.hMasterBytes (initTx :: rest) (replayTable sp h)
    exact (Nat.add_le_add_left cost _).trans (by omega)
  · intro bad
    rcases reduce_failure hChunks nd h D d adv k H coins a original old bad with zero | ⟨coll,_⟩
    · exact .inl zero
    · rw [by_event] at coll
      exact .inr (complete coll)

#print axioms counted_collision_or_zero
end AspisE2E.HarvestTransport
