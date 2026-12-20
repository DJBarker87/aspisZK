import E2EPortHM2Z1
import E2EPortH4Headline

/-!
# E2EPortHM2Z2: the ledger-refinement and campaign theorems of `E2EPortH4Headline` for `F16SequenceHypsSZ` (`MasterLedgerSZ`, `e2e_funds_theorem_native_porthZ`, ...) without `zeroAssign`

Mechanical parallel copy of the declarations of the original module that depend (directly or through other copied declarations)
on `F16SequenceHypsS`, with the dependency renamed by the suffix `Z`; the originals are unchanged.  Statements and proofs are those
of the originals except where `F16SequenceHypsSZ` (E2EPortHM2Bound) differs from `F16SequenceHypsS`: the field `zeroAssign` is
absent, the Pool-root `poolExtra` predicate additionally carries the adopted row `ZRowS`, and the initialize root has `hInitZ32`.
No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.AsmGlue.PortS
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
variable {sp : TerminalSpec} {spOf : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → TerminalSpec}

-- source proofs/end-to-end/E2EAsmGlue.lean:401-432
/-- `pool_ledger_refinement_to_conservation` with M-F1-5's per-master nodup in place of the
all-master nodup.  `bytesRow` and `hMasterBytes` are fields of `F16SequenceHyps`; no premise is
added. -/
theorem pool_ledger_refinement_to_conservation_forMasterSZ
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (hF15m : (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool master
      (initTx :: rest)).Nodup)
    (hF16 : F16SequenceHypsSZ sp pool token system master masterBytes cellBytes cellLamports initTx rest before after)
    (extW : Nat → Option SpendWitness)
    (hSpendValid : ∀ (i : Nat) (hi : i < (projectF16SeqSZ _ hF16).length)
        (laneId : Fin 8) (pub : R0P.Public M31),
      (projectF16SeqSZ _ hF16)[i]'hi = .terminal laneId pub →
      ∃ w, extW i = some w ∧ SpendRelationCore pub w) :
    let events := projectF16SeqSZ _ hF16
    (totalWithdrawn events + totalFees events + unspentValue events extW = totalDeposited events ∧
     totalWithdrawn events + totalFees events + unspentValue events extW ≤ totalDeposited events ∧
     totalWithdrawn events + totalFees events + unspentDistinctValue events extW ≤ totalDeposited events ∧
     totalWithdrawn events + totalFees events ≤ totalDeposited events) ∨
    SeqPoseidon2Collision events extW ∨
    SeqNoteCommitmentZeroPreimage events extW := by
  let events := projectF16SeqSZ _ hF16
  have hHyp : LedgerHypotheses events extW := {
    hSpendValid := hSpendValid
    hNullifiersNodup := pool_nullifiers_nodup_refines_forMaster pool master masterBytes hF16.bytesRow
      hF16.hMasterBytes (f16CheckpointTableSZ _ hF16) (initTx :: rest) hF15m
    hAuthenticAnchors := pool_authentic_anchors_refinesSZ hChunks hF16
  }
  exact utxo_conservation_dichotomy_split events extW hHyp

end AspisE2E.AsmGlue.PortS

namespace AspisE2E.AsmGlue.PortS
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
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS AspisE2E.AsmGlue.PortS
variable {sp : TerminalSpec} {spOf : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → TerminalSpec}

-- source proofs/end-to-end/E2EAsmGlue.lean:434-448
/-- One Pool master's ledger in the end-to-end game: its own sequence (from its `initialize`
transaction on), the M-F1-6 premises for that sequence at every oracle, and the extracted witness
map for its terminal events (indexed by position in this master's ledger).  `extW` is a projection
of the ONE campaign extractor run (`coins`), not an extra extractor. -/
structure MasterLedgerSZ (spOf : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → TerminalSpec) (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports) where
  master : solana_pubkey.Pubkey
  masterBytes : Array U8 32#usize
  initTx : (Bytes → State) → ObservedTransaction13
  rest : (Bytes → State) → List ObservedTransaction13
  before : (Bytes → State) → PhysicalAccountState
  after : (Bytes → State) → PhysicalAccountState
  hF16 : ∀ H, F16SequenceHypsSZ (spOf H) pool token system master masterBytes cellBytes cellLamports
    (initTx H) (rest H) (before H) (after H)
  extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness

end AspisE2E.AsmGlue.PortS

namespace AspisE2E.AsmGlue.PortS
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
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS AspisE2E.AsmGlue.PortS
variable {sp : TerminalSpec} {spOf : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → TerminalSpec}

-- source proofs/end-to-end/E2EAsmGlue.lean:450-455
/-- The projected ledger of one master at oracle `H` (M-F1-7's `projectF16Seq`). -/
def MasterLedgerSZ.events {spOf : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → TerminalSpec} {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (L : MasterLedgerSZ spOf pool token system cellBytes cellLamports) (H : Bytes → State) :
    List LedgerEvent :=
  projectF16SeqSZ _ (L.hF16 H)

end AspisE2E.AsmGlue.PortS

namespace AspisE2E.AsmGlue.PortS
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
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS AspisE2E.AsmGlue.PortS
variable {sp : TerminalSpec} {spOf : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → TerminalSpec}

-- source proofs/end-to-end/E2EAsmGlue.lean:457-519
/-- **T12: several masters, union bound unchanged.**  For any finite list of masters, the event
"some debit is not backed, or SOME master's ledger violates value conservation" has mass at most
`Pr[BadExtract] + epsP2Coll (Q_P + 8064 k) + epsZeroPreimage (Q_P + 8064 k)`, the same bound as for
one master (`m_f1_7_campaign_conservation_relative`).  The reason: every master's conservation
failure lies, pointwise, in the same three events (one extraction failure event of the one
campaign, one collision event and one zero-preimage event of the one reduction, whose query count
`Q_P_tot` already covers the whole campaign).  No term is multiplied by the number of masters. -/
theorem campaign_conservation_multi_master_relativeSZ
    (S : Finset Bytes) (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (masters : List (MasterLedgerSZ spOf pool token system cellBytes cellLamports))
    (hF15 : ∀ L ∈ masters, ∀ H,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool L.master
        (L.initTx H :: L.rest H)).Nodup)
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (hDebitsCovers : ∀ H coins, ¬ BadExtract H coins → DebitsBacked H coins)
    (hSpendCovers : ∀ L ∈ masters, SpendExtractionCoversTerminals_HVZK BadExtract L.events L.extW)
    (Q_P k Q_P_tot : Nat)
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P k Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair S g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.events H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair S g) Q_P_tot epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.events H) (L.extW H coins) → zeroPreFound (H, coins)) :
    campaignMass S g (fun H coins =>
      ¬ DebitsBacked H coins ∨
      ∃ L ∈ masters, utxoConservationBad L.events L.extW H coins) ≤
      campaignMass S g BadExtract +
      epsP2Coll (Q_P + 8064 * k) +
      epsZeroPreimage (Q_P + 8064 * k) := by
  have hCost : ExtractorPoseidon2QueryCostBound_HVZK Q_P k Q_P_tot := hAcct.bound hChunks
  have hSub : ∀ H coins,
      (¬ DebitsBacked H coins ∨ ∃ L ∈ masters, utxoConservationBad L.events L.extW H coins) →
      (BadExtract H coins ∨ collFound (H, coins)) ∨ zeroPreFound (H, coins) := by
    intro H coins hBad
    by_cases hExt : BadExtract H coins
    · exact Or.inl (Or.inl hExt)
    · rcases hBad with hNoDeb | ⟨L, hL, hConsBad⟩
      · exact False.elim (hNoDeb (hDebitsCovers H coins hExt))
      · rcases pool_ledger_refinement_to_conservation_forMasterSZ hChunks (hF15 L hL H) (L.hF16 H)
            (L.extW H coins) (hSpendCovers L hL H coins hExt) with ⟨_, hLe1, hLe2, _⟩ | hColl | hZero
        · exfalso
          dsimp only [utxoConservationBad, MasterLedgerSZ.events] at hConsBad
          rcases hConsBad with hGt1 | hGt2 <;> omega
        · exact Or.inl (Or.inr (hReduceColl L hL H coins hColl))
        · exact Or.inr (hReduceZero L hL H coins hZero)
  have h1 := campaignMass_mono S g hSub
  have h2 := campaignMass_union_le S g
    (fun H coins => BadExtract H coins ∨ collFound (H, coins))
    (fun H coins => zeroPreFound (H, coins))
  have h3 := campaignMass_union_le S g BadExtract (fun H coins => collFound (H, coins))
  have hCollLe : campaignMass S g (fun H coins => collFound (H, coins)) ≤ epsP2Coll (Q_P + 8064 * k) :=
    le_trans hP2Coll.2.2 (epsP2Coll_mono hCost)
  have hZeroLe : campaignMass S g (fun H coins => zeroPreFound (H, coins)) ≤
      epsZeroPreimage (Q_P + 8064 * k) :=
    le_trans hZeroPre.2.2 (epsZeroPreimage_mono hCost)
  linarith

end AspisE2E.AsmGlue.PortS

namespace AspisE2E.Assembly.PortS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
open AspisE2E.PortH AspisE2E.OracleRow
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS AspisE2E.AsmGlue.PortS
variable {sp : TerminalSpec} {spOf : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → TerminalSpec}

-- source proofs/end-to-end/E2EAssembly.lean:167-247
/-- **Shared core of the end-to-end theorem.**  For any payout failure event `PayoutBad` contained,
pointwise, in M-F1-3's extraction failure event, the event "some payout fails or some Pool master's
ledger creates value" has mass at most `e2eBoundSlack Q Q_P K`, and every master's committed
nullifiers are duplicate-free at every oracle.  Uses only the shared part `TxClassSharedE2E` of the
class (M-F1-5 through `toDS8`). -/
theorem e2e_funds_coreSZ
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
    (masters : List (MasterLedgerSZ spOf pool token system cellBytes cellLamports))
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
  have hRel := (campaign_conservation_multi_master_relativeSZ (spOf := spOf)) (domV D d adv kV) g pool token system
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

end AspisE2E.Assembly.PortS

namespace AspisE2E.Assembly.PortS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
open AspisE2E.PortH AspisE2E.OracleRow
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS AspisE2E.AsmGlue.PortS AspisE2E.Assembly.PortS
variable {sp : TerminalSpec} {spOf : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → TerminalSpec}

-- source proofs/end-to-end/E2EAssembly.lean:301-315
/-- **The single failure event of the native end-to-end game (tier U).**  At `(H, coins)`: some native
vault is not conserved or has an unbacked debit (`NativePayoutBad`, M-F1-9), or some Pool master's
ledger creates value (`utxoConservationBad`, M-F1-7; double spends enter through
`unspentDistinctValue` and M-F1-5's per-master nodup). -/
def E2EFundsBadNativeSZ (spOf : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → TerminalSpec) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (masters : List (MasterLedgerSZ spOf pool token system cellBytes cellLamports))
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  NativePayoutBad D d adv k pool ts before after natives H coins ∨
  ∃ L ∈ masters, utxoConservationBad L.events L.extW H coins

end AspisE2E.Assembly.PortS

namespace AspisE2E.Assembly.PortS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
open AspisE2E.PortH AspisE2E.OracleRow
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS AspisE2E.AsmGlue.PortS AspisE2E.Assembly.PortS
variable {sp : TerminalSpec} {spOf : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → TerminalSpec}

-- source proofs/end-to-end/E2EAssembly.lean:317-389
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
theorem e2e_funds_theorem_nativeSZ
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
    (masters : List (MasterLedgerSZ spOf pool token system cellBytes cellLamports))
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
      (E2EFundsBadNativeSZ spOf D d adv kV pool token system cellBytes cellLamports ts before after
        natives masters) ≤
      e2eBoundSlack Q Q_P K := by
  obtain ⟨hNatDet, hNatCov⟩ := native_payout_case D d ContractAny adv kV pool system cellBytes
    cellLamports rows.createExecute rows.unsigned rows.signed rows.verifier rows.writePost
    rows.lamportPost ts before after hSeq natives hClass hNatRent hNatInit
  obtain ⟨hNodup, hMass⟩ := (e2e_funds_coreSZ (spOf := spOf)) D d ContractAny ContractReserve adv kV Q budget g
    pool token system cellBytes cellLamports hChunks rows ts before after hSeq
    (fun H t ht => (hClass H t ht).shared) masters hSuffix hSpendCovers Q_P kP Q_P_tot hAcct
    collFound hP2Coll hReduceColl zeroPreFound hZeroPre hReduceZero K hkV hkP hK
    (NativePayoutBad D d adv kV pool ts before after natives) hNatCov
  exact ⟨hNodup, hNatDet, hMass⟩

end AspisE2E.Assembly.PortS

namespace AspisE2E.Close.PortS
set_option autoImplicit false
open Aeneas Aeneas.Std
open AspisX1 aspis_r1_cost_probe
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
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.Payment.Codecs
open AspisE2E.F16HostParam
open AspisE2E.UtxoConservation (SpendWitness SpendRelationCore InputWitnessRel LedgerEvent)
open AspisE2E.PoolLedgerRefinement (terminalInputsToPublic projectTxSeq txEvents rootEvents rootToEvent
  RootTerminalWitness RootDepositWitness projectF16Seq)
open AspisE2E.CheckpointRoots (terminalPoolBytes)
open AspisE2E.CampaignConservation (SpendExtractionCoversTerminals_HVZK)
open AspisE2E.CostK (BadExtractV campaignRunsV domV)
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean R0C.V3.hitsChain3 GenericNoHit.hitFrom
open AspisE2E.PortH AspisE2E.OracleRow
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS AspisE2E.AsmGlue.PortS AspisE2E.Assembly.PortS
variable {sp : TerminalSpec} {spOf : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → TerminalSpec}

-- source proofs/end-to-end/E2EClose.lean:442-457
/-- Per master: the M-F1-7 premise for a `MasterLedger` whose witness map is the extractor projection. -/
theorem masterLedger_spendCoversSZ (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : AspisX2.PoolCellBytes}
    {cellLamports : AspisX2.PoolCellLamports}
    (L : MasterLedgerSZ spOf pool token system cellBytes cellLamports)
    (hExtW : L.extW = extWOf D d adv kV L.events)
    (hSub : ∀ H, TerminalRootsSubmitted H pool L.masterBytes (L.initTx H :: L.rest H)
      (campaignRunsV D d adv kV H)) :
    SpendExtractionCoversTerminals_HVZK (BadExtractV D d adv kV) L.events L.extW := by
  rw [hExtW]
  exact spendCovers_of_submitted D d ContractAny adv kV pool L.master L.masterBytes
    (fun H => AspisE2E.PoolLedgerRefinement.PortS.f16CheckpointTableSZ _ (L.hF16 H))
    (fun H => L.initTx H :: L.rest H) L.events (fun _ => rfl) hSub

end AspisE2E.Close.PortS

namespace AspisE2E.Close.Headline.PortS
set_option autoImplicit false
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
open AspisE2E.Assembly
open AspisE2E.Close (TerminalRootsSubmitted extWOf masterLedger_spendCovers)
open AspisE2E.PortH AspisE2E.OracleRow
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS AspisE2E.AsmGlue.PortS AspisE2E.Assembly.PortS AspisE2E.Close.PortS
variable {sp : TerminalSpec} {spOf : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → TerminalSpec}

-- source proofs/end-to-end/E2EClose.lean:553-614
/-- **End-to-end funds theorem for native SOL pools, tier U, with `hSpendCovers` discharged.**

Statement and conclusion are those of `AspisE2E.Assembly.e2e_funds_theorem_native`; the single change is
that the open premise `hSpendCovers` (T03, T08, T14) is replaced by
* `hExtW` (definition of the experiment's ledger witness map: each master's `extW` is the projection
  `extWOf` of the one campaign extractor), and
* `hSubmitted` (experiment identification C6, per `H`, on the forward run: every committed Pool terminal
  root of the master has its request among the campaign submissions, accepted at `H`).
`hSpendCovers` is derived by `masterLedger_spendCovers` (uses the adopted row `ContractAny`). -/
theorem e2e_funds_theorem_native_closedSZ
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
    (masters : List (MasterLedgerSZ spOf pool token system cellBytes cellLamports))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    -- replaces `hSpendCovers`:
    (hExtW : ∀ L ∈ masters, L.extW = extWOf D d adv kV L.events)
    (hSubmitted : ∀ L ∈ masters, ∀ H, TerminalRootsSubmitted H pool L.masterBytes
      (L.initTx H :: L.rest H) (campaignRunsV D d adv kV H))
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
      (E2EFundsBadNativeSZ spOf D d adv kV pool token system cellBytes cellLamports ts before after
        natives masters) ≤
      e2eBoundSlack Q Q_P K :=
  (e2e_funds_theorem_nativeSZ (spOf := spOf)) D d ContractAny ContractReserve adv kV Q budget g pool token system
    cellBytes cellLamports hChunks rows ts before after hSeq natives hClass hNatRent hNatInit
    masters hSuffix
    (fun L hL => (masterLedger_spendCoversSZ (spOf := spOf)) D d ContractAny adv kV L (hExtW L hL) (hSubmitted L hL))
    Q_P kP Q_P_tot hAcct collFound hP2Coll hReduceColl zeroPreFound hZeroPre hReduceZero K hkV hkP hK

end AspisE2E.Close.Headline.PortS

namespace AspisE2E.Close.Headline.PortS
set_option autoImplicit false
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
open AspisE2E.Assembly
open AspisE2E.Close (TerminalRootsSubmitted extWOf masterLedger_spendCovers)
open AspisE2E.PortH AspisE2E.OracleRow
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS AspisE2E.AsmGlue.PortS AspisE2E.Assembly.PortS AspisE2E.Close.PortS AspisE2E.Close.Headline.PortS

/-- **Native headline with M-F1-6 at every world `H` (f16-porth).**  e2e-close's `e2e_funds_theorem_native_closed` with every master's M-F1-6 premise bundle at the oracle spec of world `H` (`MasterLedgerSZ (oracleSpec dc lc)`, field `hF16 : ∀ H, F16SequenceHypsSZ (oracleSpec dc lc H) …`) instead of the real host.  Proof: the generated `e2e_funds_theorem_native_closedSZ` at `spOf := oracleSpec dc lc`. -/
theorem e2e_funds_theorem_native_porthZ
    (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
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
    (masters : List (MasterLedgerSZ (oracleSpec dc lc) pool token system cellBytes cellLamports))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    -- replaces `hSpendCovers`:
    (hExtW : ∀ L ∈ masters, L.extW = extWOf D d adv kV L.events)
    (hSubmitted : ∀ L ∈ masters, ∀ H, TerminalRootsSubmitted H pool L.masterBytes
      (L.initTx H :: L.rest H) (campaignRunsV D d adv kV H))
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
      (E2EFundsBadNativeSZ (oracleSpec dc lc) D d adv kV pool token system cellBytes cellLamports ts before after
        natives masters) ≤
      e2eBoundSlack Q Q_P K :=
  e2e_funds_theorem_native_closedSZ (spOf := oracleSpec dc lc) D d ContractAny ContractReserve adv kV Q budget g pool token system cellBytes cellLamports hChunks rows ts before after hSeq natives hClass hNatRent hNatInit masters hSuffix hExtW hSubmitted Q_P kP Q_P_tot hAcct collFound hP2Coll hReduceColl zeroPreFound hZeroPre hReduceZero K hkV hkP hK

#print axioms e2e_funds_theorem_native_porthZ
#print axioms e2e_funds_theorem_native_closedSZ

end AspisE2E.Close.Headline.PortS

