import E2EHarvestPathSearch
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ProjectedDeposits

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.UtxoConservation AspisE2E.PoolLedgerRefinement
open AspisE2E.PortH.G1.DepositOccurrences AspisE2E.PortH.G1.ZeroRecovery
open AspisE2E.PortH.Night.AttemptedCalls

open AspisE2E.PortH.G3.Reached (PathLedger)
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.CausalFirstHitUnionBound
open AspisRefine.Stage2 AspisR1 OraclePortStoredExperimentC4
open AspisBlitzRustCampW2
open AspisE2E.CampaignConservation AspisE2E.Close AspisE2E.OracleRow
open AspisE2E.PortH.G4 AspisE2E.PortH.Night.Cost
open AspisE2E.PortH.G1.SharedRecovery AspisE2E.PortH.G1.NoteOwnerCollision
open AspisContracts.CoreSliceIteratorModel

attribute [local irreducible] projectTxSeq rootToEvent PathLedger.ckTable

/-- Attach the sampled master view to its global transaction
offset. The offset comes from lengths and does not select a suffix proof. -/
def pathProjection
    {D : LiteralByteProtocol.Decoder} {d : Input}
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    {adv : Adversary Bytes State EntryContext} {k : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {H : Bytes → State} (L : PathLedger D d adv k dc lc cellBytes1 pool token system cellBytes cellLamports H)
    (ts : List ObservedTransaction13) : MasterProjection :=
  let suffix := L.initTx :: L.rest
  ⟨L.master, L.masterBytes, ts.length - suffix.length, suffix, L.ckTable contract borrow deref H⟩

/-- The sampled master list supplies its shared deposits once per
committed physical position using the existing suffix equations. -/
theorem replayAndFind_for_paths
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (sample : CampaignSample) (masters : List (PathLedger D d adv k dc lc cellBytes1 pool token system cellBytes cellLamports sample.1))
    (ts : (Bytes → State) → List ObservedTransaction13)
    (suffixes : ∀ L ∈ masters, ∃ pre, ts sample.1 = pre ++ (L.initTx :: L.rest))
    {V : Type} (steps : PoolSteps (oracleSpec dc lc sample.1) V)
    (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (poolBound : (poolRows steps).length ≤ K) (rootBound : (committedPoolRoots pool (ts sample.1)).length ≤ K)
    (verifierBound : k ≤ K) (chunks : poolChunksM31_12)
    (budget : ∀ W : EntryContext → Program Bytes State Bool, ownReads W id adv sample.1 k [] [] ≤ Q) :
    let views := masters.map (fun L => pathProjection contract borrow deref L (ts sample.1))
    let deposits := productionDeposits pool (ts sample.1) views
    let run := eval sample.1 (replayAndFind D d adv k deposits sample.2 steps own)
    run.1.length ≤ Q + 2696 * k ∧
    ∃ (out : RecoveryHits) (charge : Nat), run.2 = .ok (out, charge) ∧
      charge ≤ Q_P + 7686 * K ∧ Sound out ∧
      ∀ L ∈ masters, Covers (L.events contract borrow deref sample.1) (extWOf D d adv k (L.events contract borrow deref) sample.1 sample.2) out := by
  let viewOf :=
    fun L : PathLedger D d adv k dc lc cellBytes1 pool token system cellBytes cellLamports sample.1 =>
      pathProjection contract borrow deref L (ts sample.1)
  let views := masters.map viewOf
  let deposits := productionDeposits pool (ts sample.1) views
  have validView : ∀ v ∈ views, v.ofCampaign (ts sample.1) := by
    intro v member
    obtain ⟨L, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨pre, eq⟩ := suffixes L mem
    refine ⟨pre, eq, ?_⟩
    change (ts sample.1).length - (L.initTx :: L.rest).length = pre.length
    rw [eq, List.length_append, Nat.add_sub_cancel]
  have depositBound := (productionDeposits_committed_budget pool (ts sample.1) views).trans rootBound
  obtain ⟨sha, out, charge, ran, cost, good, covers⟩ :=
    replayAndFind_shared D d adv k Q deposits sample dc lc steps own Q_P K
      ownBound poolBound depositBound verifierBound contract chunks budget
  refine ⟨sha, out, charge, ran, cost, good, ?_⟩
  intro L member
  apply covers (L.events contract borrow deref)
  intro e ledger row deposit
  have viewMember : viewOf L ∈ views := List.mem_map.mpr ⟨L, member, rfl⟩
  have projected : e ∈ projectTxSeq pool (viewOf L).master (viewOf L).masterBytes
      (viewOf L).snapshots (viewOf L).suffix := by
    change e ∈ projectTxSeq pool L.master L.masterBytes (L.ckTable contract borrow deref sample.1)
      (L.initTx :: L.rest)
    exact ledger
  exact productionDeposits_cover pool (ts sample.1) views validView (viewOf L) viewMember projected deposit

#print axioms replayAndFind_for_paths
end AspisE2E.PortH.G1.ProjectedDeposits
