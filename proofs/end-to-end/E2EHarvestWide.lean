import E2EHarvestBare
import E2EHarvestBatch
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

def bareBatch (g : solana_pubkey.Pubkey → Prog Unit) :
    List solana_pubkey.Pubkey → Prog Unit
  | [] => .done ()
  | m :: ms => bind (g m) fun _ => bareBatch g ms

theorem batch_transfer (f : solana_pubkey.Pubkey → Prog Evidence)
    (g : solana_pubkey.Pubkey → Prog Unit) (ms : List solana_pubkey.Pubkey)
    (paths : Log)
    (single : ∀ m, (runP (g m)).1.length ≤ (runP (f m)).1.length ∧
      ∀ log : Log, (runP (g m)).1 ⊆ log → paths ⊆ log →
        ∀ p, (runP (f m)).2.1 = some p → ∃ q, recover log = some q) :
    (runP (bareBatch g ms)).1.length ≤ (runP (batch f ms)).1.length ∧
    ∀ log : Log, (runP (bareBatch g ms)).1 ⊆ log → paths ⊆ log →
      ∀ e ∈ (runP (batch f ms)).2, ∀ p, e.1 = some p → ∃ q, recover log = some q := by
  induction ms with
  | nil => exact ⟨Nat.le_refl _, fun _ _ _ _ mem => nomatch mem⟩
  | cons m ms ih =>
    simp only [runP, bareBatch, batch, eval_bind, eval, List.append_nil, List.length_append]
    refine ⟨Nat.add_le_add (single m).1 ih.1, ?_⟩
    intro log incl hp e mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact (single m).2 log (List.append_subset.mp incl).1 hp
    · exact ih.2 log (List.append_subset.mp incl).2 hp e tail

variable {D : LiteralByteProtocol.Decoder} {d : Input}
    {adv : Adversary Bytes State EntryContext} {k : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
local notation "LedgerZ" => MasterLedgerNoG4Z D d adv k dc lc cellBytes1 pool token system cellBytes cellLamports


def bareMaster (masters : List LedgerZ) (H : Bytes → State)
    (m : solana_pubkey.Pubkey) : Prog Unit :=
  match masters.find? (fun L => decide (L.master = m)) with
  | none => .done ()
  | some L => bareSuffix pool L.master L.masterBytes (L.initTx H :: L.rest H)

def wideProgram (masters : List LedgerZ) (H : Bytes → State) (cache : RecoveryCache) :=
  finder (bind (visit witnessProg (every cache)) fun _ =>
    bareBatch (bareMaster masters H) (masters.map fun L => L.master).dedup)

theorem wide_transfer (masters : List LedgerZ) (H : Bytes → State)
    (cache : RecoveryCache) (runs : List CampaignSubmission) :
    let old := runP (campaignProgram masters H (pointFromCache H runs cache))
    let wide := runP (wideProgram masters H cache)
    wide.1.length ≤ 25 * cache.length + old.1.length ∧
      ∀ e ∈ old.2, ∀ p, e.1 = some p → ∃ q, wide.2 = some q := by
  have step := batch_transfer (forMaster masters H (pointFromCache H runs cache))
    (bareMaster masters H) (masters.map fun L => L.master).dedup
    (runP (visit witnessProg (every cache))).1 (by
      intro m
      unfold bareMaster forMaster
      cases masters.find? (fun L => decide (L.master = m))
      · exact ⟨Nat.le_refl _, fun _ _ _ _ h => nomatch h⟩
      · exact bare_suffix_transfer _ _ _ _ _ _ (selected_every H runs cache))
  simp only [runP, wideProgram, finder_exact, eval_bind, List.length_append]
  exact ⟨Nat.add_le_add (every_cost cache) step.1, step.2 _
    (fun _ h => List.mem_append.mpr (.inr h)) (fun _ h => List.mem_append.mpr (.inl h))⟩

#print axioms batch_transfer
#print axioms wide_transfer
end AspisE2E.HarvestTransport
