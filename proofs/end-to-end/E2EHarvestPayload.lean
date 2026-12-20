import E2EHarvestPath
import E2EHarvestValues
import E2EPortHM2Z1
import E2EPortHG1MorningReadProjectedLeaves
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PoolLedgerRefinement.PortS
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
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert
open AspisSequenceInvariants.Multi
open AspisE2E.MerkleForest AspisE2E.UtxoConservation AspisE2E.PoolPoseidonBridge
open AspisE2E.PoolDecodeCanon
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
attribute [local instance] Classical.propDecidable
open AspisE2E.PortH AspisE2E.OracleRow
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS AspisE2E.F16BoundCorollary.PortS
variable {sp : TerminalSpec}

open AspisE2E.HarvestCache (valueOf fromValues replay)
open AspisE2E.PortH.G1.ReadProjectedLeaves (projectedLeaf)
variable {pool master : solana_pubkey.Pubkey} {mb : Array U8 32#usize}

theorem insertion_value (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rEv : Execution21) (ev : InsertedLeafEvent)
    (h : LeafEventFromRootBoundS sp pool master mb rEv ev) :
    (rootToEvent pool master mb rEv).bind projectedLeaf = some (valueOf ev) := by
  obtain ⟨view, proj⟩ := poolChunksM31_12_implies_fieldProjection2 hChunks
  obtain ⟨_, ix, infos, sg, b, a, ok, body, hREq, hP_E, hBody⟩ := h
  cases ev with
  | deposit lD ownerKey amount assetId salt commitment pLeaf hComm0 hLane0 hPair0 =>
    rcases hBody with ⟨rentE, r0E, r1E, logE, dInE, drvE, a0E, _, hLoadD, hDrvD,
      hA0D, hMD, hOw, hAmt, hAs, hSa, hCommD, hLaneD, ⟨wD, hSwD, hLwD⟩⟩
    have hL256 : lD.val < 2 ^ UScalarTy.U8.numBits := by
      have := lD.isLt; change lD.val < 2 ^ 8; omega
    have hLaneLt := show (UScalar.ofNatCore lD.val hL256 : U8).val < 8 by simp [UScalar.ofNatCore_val_eq]
    have hR2E : rootToEvent pool master mb rEv =
        some (.deposit ⟨(UScalar.ofNatCore lD.val hL256 : U8).val, hLaneLt⟩
          (digest12ToM31 drvE.owner_key)
          ⟨drvE.amount.val, (decode_deposit_canon_and_lt hDrvD).2.2.1⟩
          (m31ToExact dInE.master.identity.asset_id)
          (digest12ToM31 drvE.salt)) := by
      rw [hREq]
      exact rootToEvent_of_deposit hLaneLt hP_E hLoadD hDrvD hA0D hMD hCommD hLaneD
    have ⟨hOwCan, hSaCan, hAmtLt, _⟩ := decode_deposit_canon_and_lt hDrvD
    have hAmtCan : Canon drvE.amount := by unfold Canon; omega
    have hAsCan' : Canon dInE.master.identity.asset_id := load_deposit_inputs_asset_id_canon hLoadD
    have ⟨hCommCan, hCommM31⟩ :=
      pool_v1_note_commitment_toM31 view proj drvE.owner_key drvE.salt commitment
        drvE.amount dInE.master.identity.asset_id hOwCan hSaCan hAmtCan hAsCan' hCommD
    have ⟨_, hLeafM31⟩ :=
      single_output_leaf_digest_toM31 commitment pLeaf wD hCommCan hSwD hLwD
    rw [hR2E]
    simp only [Option.bind_some, projectedLeaf, LedgerEvent.pairLeaf, valueOf,
      InsertedLeafEvent.lane, InsertedLeafEvent.pairLeaf, hLeafM31, hCommM31,
      Option.map_some, UScalar.ofNatCore_val_eq]
    rfl
  | terminalTransfer lT pubT pLeaf hPairT =>
    rcases hBody with ⟨slotE, rentE, r0E, r1E, logE, tInE, _, hLoadT, hMT, hPubT, laneEq⟩
    have ⟨hRecCan, hChgCan⟩ := (load_terminal_inputs_commitments_canon hLoadT).1 pubT hPubT
    have hNullT : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        tInE.request.public = .ok pubT.nullifier := by
      rw [hPubT]; rfl
    have hR2E : rootToEvent pool master mb rEv =
        some (.terminal ⟨tInE.output_lane.val, (load_terminal_inputs_nullifier_canon hLoadT hNullT).2⟩
          (terminalInputsToPublic tInE)) := by
      rw [hREq]
      exact rootToEvent_of_terminal hP_E hLoadT hNullT hMT
    rw [hR2E]
    simp only [Option.bind_some, projectedLeaf, LedgerEvent.pairLeaf, valueOf,
      InsertedLeafEvent.lane, InsertedLeafEvent.pairLeaf, hPairT,
      terminalInputsToPublic_pairLeaf_transfer hPubT hRecCan hChgCan, Option.map_some]
    exact congrArg (fun l => some (l, _)) (Fin.ext laneEq)
  | terminalWithdrawal lW pubW pLeaf hPairW =>
    rcases hBody with ⟨slotE, rentE, r0E, r1E, logE, tInE, _, hLoadT, hMT, hPubW, laneEq⟩
    have hChgCan := (load_terminal_inputs_commitments_canon hLoadT).2 pubW hPubW
    have hNullW : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        tInE.request.public = .ok pubW.nullifier := by
      rw [hPubW]; rfl
    have hR2E : rootToEvent pool master mb rEv =
        some (.terminal ⟨tInE.output_lane.val, (load_terminal_inputs_nullifier_canon hLoadT hNullW).2⟩
          (terminalInputsToPublic tInE)) := by
      rw [hREq]
      exact rootToEvent_of_terminal hP_E hLoadT hNullW hMT
    rw [hR2E]
    simp only [Option.bind_some, projectedLeaf, LedgerEvent.pairLeaf, valueOf,
      InsertedLeafEvent.lane, InsertedLeafEvent.pairLeaf, hPairW,
      terminalInputsToPublic_pairLeaf_withdrawal hPubW hChgCan, Option.map_some]
    exact congrArg (fun l => some (l, _)) (Fin.ext laneEq)
#print axioms insertion_value

open AspisE2E.PortH.G1.ReadProjectedLeaves (readList readList_spec)
open AspisE2E.HarvestCache (compress compress_spec runP)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

def selectedEvents (pool master : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (rs : List Execution21) : List LedgerEvent :=
  (rs.filter (inserts pool master)).filterMap (rootToEvent pool master mb)

theorem selected_values (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    {rs : List Execution21} {es : List InsertedLeafEvent}
    (h : InOrder sp pool master mb rs es) :
    (selectedEvents pool master mb rs).filterMap projectedLeaf = es.reverse.map valueOf := by
  unfold selectedEvents
  rw [List.filterMap_filterMap]
  exact HarvestOrder.recover h _ valueOf (insertion_value hChunks)

theorem read_replay (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    {rs : List Execution21} {es : List InsertedLeafEvent}
    (h : InOrder sp pool master mb rs es) :
    let read := readList compress (selectedEvents pool master mb rs)
    (runP read).1.length ≤ 4 * es.length ∧
    runP (bind read fromValues) = ((runP read).1 ++ (runP (replay es)).1, (runP (replay es)).2) := by
  obtain ⟨hv, _, hc⟩ := readList_spec compress (fun p => (compress_spec p).1)
    (fun p => (compress_spec p).2.1) (selectedEvents pool master mb rs)
  rw [selected_values hChunks h] at hv hc
  refine ⟨by simpa only [List.length_map, List.length_reverse] using hc, ?_⟩
  dsimp only [runP]
  simp only [eval_bind, hv, HarvestCache.fromValues_exact]

#print axioms selected_values
#print axioms read_replay
end AspisE2E.PoolLedgerRefinement.PortS
