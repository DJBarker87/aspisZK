import E2EPortHG1MorningDepositOccurrences

/-! Recover the original note/owner collision witnesses on the actual ghost replay. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.NoteOwnerCollision

open Aeneas Aeneas.Std AspisX2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisV8R19.CausalFirstHitUnionBound
open AspisRefine.Payment AspisRefine.Stage2 AspisRefine.Pool.VaultConfig.Sequence13
open AspisR1 OraclePortStoredExperimentC4
open AspisBlitzRustCampW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CampaignConservation AspisE2E.CostK AspisE2E.OracleRow AspisE2E.Close
open AspisE2E.UtxoConservation AspisE2E.PortH.G4 AspisE2E.PortH.Night.Cost
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.DepositOccurrences AspisE2E.PortH.G1.GhostReplay
open AspisContracts.CoreSliceIteratorModel

/-- Use the replay's exact recorded verifier rows as the collision finder's
input. The shared deposit list and counted Pool stream are supplied once. -/
def replayAndFindNoteOwner (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (events : List LedgerEvent) (coins : GSConcreteByteDecoderBank.RawCoins)
    {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V) (own : Nat) :
    Program Bytes State (Result (NoteOwnerHits × Nat)) :=
  let model := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
  AspisV8R19.OracleProgramOps.bind (replay model adv k [] [] []) fun rows =>
    .done (findNoteOwnerFromRows D events coins rows steps own)

theorem replayAndFindNoteOwner_spec (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (events : List LedgerEvent) (sample : CampaignSample)
    {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V) (own : Nat)
    (budget : ∀ W : EntryContext → Program Bytes State Bool, ownReads W id adv sample.1 k [] [] ≤ Q) :
    let run := eval sample.1 (replayAndFindNoteOwner D d adv k events sample.2 steps own)
    run.1.length ≤ Q + 2696 * k ∧
    run.2 = findNoteOwnerFromRows D events sample.2 (campaignRunsV D d adv k sample.1) steps own := by
  simp only [replayAndFindNoteOwner, eval_bind, eval, List.append_nil]
  exact ⟨replay_campaign_query_bound D d contract adv sample.1 k Q budget,
    congrArg (fun rows => findNoteOwnerFromRows D events sample.2 rows steps own)
      (replay_campaign D d contract adv sample.1 k)⟩

/-- Retain the actual porth6 master events after executing the common
ghost replay. The statement exposes both distinct query charges. -/
theorem replayAndFindNoteOwner_for_master_suffixes
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes AspisV8R19.SourceDuplexStep.State EntryContext) (k : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey) (bytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (masters : List (MasterLedgerNoG4Z D d adv k dc lc cellBytes1 pool token system cellBytes cellLamports))
    (ts : (Bytes → AspisV8R19.SourceDuplexStep.State) → List ObservedTransaction13) (sample : CampaignSample)
    (suffixes : ∀ L ∈ masters, ∃ pre, ts sample.1 = pre ++ (L.initTx sample.1 :: L.rest sample.1))
    (witnesses : ∀ L ∈ masters, L.extW = extWOf D d adv k (L.events contract borrow deref))
    {V : Type} (steps : PoolSteps (oracleSpec dc lc sample.1) V)
    (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (poolBound : (poolRows steps).length ≤ K) (observedBound : (observedPoolAttempts pool (ts sample.1)).length ≤ K)
    (verifierBound : k ≤ K) (chunks : poolChunksM31_12)
    (Q : Nat) (budget :
      ∀ W : EntryContext → Program Bytes AspisV8R19.SourceDuplexStep.State Bool,
        ownReads W id adv sample.1 k [] [] ≤ Q) :
    let run := eval sample.1
      (replayAndFindNoteOwner D d adv k (sharedDeposits pool bytes (ts sample.1)) sample.2 steps own)
    run.1.length ≤ Q + 2696 * k ∧
    ∃ (out : NoteOwnerHits) (charge : Nat),
      run.2 = .ok (out, charge) ∧
      charge ≤ Q_P + 7686 * K ∧
      (∀ p, out.1 = some p → DifferentNote p.1 p.2 ∧ p.1.commit = p.2.commit) ∧
      (∀ p, out.2 = some p → p.1 ≠ p.2 ∧ ownerKey p.1 = ownerKey p.2) ∧
      (∀ L ∈ masters,
        (SeqNoteCommitmentCollision (L.events contract borrow deref sample.1) (L.extW sample.1 sample.2) →
          ∃ p, out.1 = some p) ∧
        (SeqOwnerKeyCollision (L.events contract borrow deref sample.1) (L.extW sample.1 sample.2) →
          ∃ p, out.2 = some p)) := by
  have replayed := replayAndFindNoteOwner_spec D d contract adv k Q
    (sharedDeposits pool bytes (ts sample.1)) sample steps own budget
  refine ⟨replayed.1, ?_⟩
  rw [replayed.2]
  exact findNoteOwner_for_master_suffixes D d contract adv k dc lc cellBytes1 refBytes borrow deref
    pool token system bytes cellBytes cellLamports masters ts sample suffixes witnesses steps
    own Q_P K ownBound poolBound observedBound verifierBound chunks

#print axioms replayAndFindNoteOwner_for_master_suffixes

end AspisE2E.PortH.G1.NoteOwnerCollision
