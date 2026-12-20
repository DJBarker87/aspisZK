import E2EHarvestWide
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

open AspisV8R19.OracleProgramOps
open AspisE2E.PortH.Night.AttemptedCalls
attribute [local irreducible] R0P.poseidonPermutation


open AspisE2E.HarvestCache (bareSuffix bare_suffix_transfer visit witnessProg finder recover
  Log finder_exact every every_cost selected_every)
open AspisE2E.PortH.G1.WitnessCache AspisE2E.PortH.G1.NoteOwnerCollision
open AspisE2E.PortH.Night.Cost AspisE2E.PortH.G1.CountedExtraction


open AspisE2E.PortH.G1.SharedRecovery
open AspisE2E.HarvestCache (onValues fromSuffix labelledSearch labelled_spec)
open AspisE2E.PoolLedgerRefinement

def labelHit (e : Evidence) := (∃ p, e.2.1 = some p) ∨ ∃ p, e.2.2 = some p
def sharedHit (hits : RecoveryHits) := (∃ p, hits.note = some p) ∨ ∃ p, hits.owner = some p

theorem suffix_labels (pool master : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (ts : List ObservedTransaction13) (table : Table) (w : HarvestCache.Select)
    (hits : RecoveryHits)
    (covered : let xs := projectTxSeq pool master mb table ts
               Covers xs (fun i => w xs[i]?) hits) :
    labelHit (runP (fromSuffix pool master mb ts w)).2 → sharedHit hits := by
  let xs := projectTxSeq pool master mb table ts
  have same : labelledSearch (projectTxSeq pool master mb (fun _ _ => []) ts) w =
      labelledSearch xs w := by
    unfold labelledSearch xs
    rw [strip_project pool master mb (fun _ _ => []) table ts]
  have spec := recoverCollisions_correct (seqNotePreimages xs (fun i => w xs[i]?))
    (seqSpendSks xs (fun i => w xs[i]?))
  have eq := (labelled_spec xs w).2
  unfold runP at eq
  simp only [labelHit, runP, fromSuffix, eval_bind, onValues, eval, same, eq]
  rintro (⟨p,h⟩ | ⟨p,h⟩)
  · obtain ⟨a,b,ne,matchEq⟩ := spec.1 p h
    exact .inl (covered.note ⟨_,a,_,b,ne,matchEq⟩)
  · obtain ⟨a,b,ne,matchEq⟩ := spec.2.2.1 p h
    exact .inr (covered.owner ⟨_,a,_,b,ne,matchEq⟩)

variable {D : LiteralByteProtocol.Decoder} {d : Input}
    {adv : Adversary Bytes State EntryContext} {k : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
local notation "LedgerZ" => MasterLedgerNoG4Z D d adv k dc lc cellBytes1 pool token system cellBytes cellLamports



theorem campaign_labels
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (masters : List LedgerZ) (hits : RecoveryHits)
    (ext : ∀ L ∈ masters, L.extW = extWOf D d adv k (L.events contract borrow deref))
    (covered : ∀ L ∈ masters, Covers (L.events contract borrow deref H) (L.extW H coins) hits) :
    ∀ e ∈ (runP (campaignProgram masters H (point D d adv k H coins))).2,
      labelHit e → sharedHit hits := by
  unfold campaignProgram
  rw [(run_batch _ _).2]
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  unfold forMaster
  cases pick : masters.find? (fun L => decide (L.master = m)) with
  | none => simp [labelHit, runP, eval]
  | some L =>
    have mem := List.mem_of_find?_eq_some pick
    have c := covered L mem
    rw [ext L mem, by_event] at c
    exact suffix_labels pool L.master L.masterBytes (L.initTx H :: L.rest H)
      (L.ckTable contract borrow deref H) _ hits c

#print axioms suffix_labels
#print axioms campaign_labels
end AspisE2E.HarvestTransport
