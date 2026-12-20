import E2EHarvestCandidateSearch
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
open AspisE2E.PortH.RuntimeNP

open AspisE2E.PortH.G1.DepositOccurrences AspisE2E.PortH.G1.ProjectedDeposits
open AspisE2E.PortH.Night.Cost AspisE2E.PortH.Night.AttemptedCalls
open AspisE2E.PortH.G1.SharedRecovery AspisE2E.PortH.G1.NoteOwnerCollision
open AspisE2E.HarvestTransport (campaignProgram path_search point)
open AspisE2E.HarvestCache (found runP committedRoots)
attribute [local instance] Classical.propDecidable
variable {D : LiteralByteProtocol.Decoder} {d : Input}
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}

open AspisE2E.PortH.G3.Reached (PathLedger)
local notation "Ledger" => PathLedger D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports

open AspisE2E.PortH.G1.WitnessCache
open AspisV8R19.OracleProgramOps (eval_bind)



open AspisE2E.HarvestTransport (pathWideProgram path_wide_transfer path_labels sharedHit labelHit)
open AspisE2E.HarvestCache (finder finder_exact recover_sound valid_eval)
open AspisE2E.PortH.G1.CountedExtraction
attribute [local irreducible] R0P.poseidonPermutation

open AspisE2E.HarvestTransport (pathBareMaster)
namespace Reached
open AspisE2E.HarvestCache (bareSuffix)

open AspisE2E.PortH.G1.ZeroRecovery
open AspisE2E.HarvestCache (billed visit witnessProg every every_cost selected_every bare_suffix_transfer)
open AspisE2E.HarvestTransport (capped capped_total bareBatch pathRepresentative by_event suffix_labels)
attribute [local instance] Classical.propDecidable

def quotaResult (allowance : Nat) (hits : RecoveryHits) (charge : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID) (ts : List ObservedTransaction13)
    (cache : RecoveryCache) : JointResult :=
  let p := quotaProgram pool ids ts cache
  let v := runP (HarvestLimit.limit (allowance - charge) p)
  ⟨hits, [(v.2.getD none, hits.note, hits.owner)], charge + v.1.length⟩

/-- Given the physical transaction trace and already incurred charge, the
remaining SHA program receives no oracle function or proof-bearing ledger. -/
def quotaFinder (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k allowance : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID) (ts : List ObservedTransaction13)
    (spent : Nat) (coins : GSConcreteByteDecoderBank.RawCoins) :
    Program Bytes State (Result JointResult) :=
  let source := traceSource D d adv k (traceDeposits pool ids ts) coins spent
  AspisV8R19.OracleProgramOps.bind source fun result =>
    .done (do
      let out ← result
      .ok (quotaResult allowance out.result.1 out.result.2 pool ids ts out.cache))

def quotaRun (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k allowance : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID) (ts : (Bytes → State) → List ObservedTransaction13)
    (spent : (Bytes → State) → Nat) (s : CampaignSample) :=
  eval s.1 (quotaFinder D d adv k allowance pool ids (ts s.1) (spent s.1) s.2)

theorem quota_hit
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (good : ¬ BadExtractV D d adv kV H coins)
    (L : Ledger H) (ts : List ObservedTransaction13)
    (suffix : ∃ pre, ts = pre ++ L.initTx :: L.rest)
    (loc : laneSuffix pool L.masterBytes ts = L.initTx :: L.rest)
    (nd : (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool L.master ts).Nodup)
    (cache : RecoveryCache) (hits : RecoveryHits) (charge allowance : Nat)
    (fit : charge + 25 * cache.length + 69 * (committedPoolRoots pool ts).length ≤ allowance)
    (sel : pointFromCache H (campaignRunsV D d adv kV H) cache = point D d adv kV H coins)
    (covered : Covers (L.events contract borrow deref H)
      (extWOf D d adv kV (L.events contract borrow deref) H coins) hits)
    (bad : utxoConservationBad (L.events contract borrow deref)
      (extWOf D d adv kV (L.events contract borrow deref)) H coins) :
    let out := quotaResult allowance hits charge pool (roster pool ts) ts cache
    out.collision ∨ out.zero := by
  obtain ⟨pre,eq⟩ := suffix
  have suf : L.initTx :: L.rest <:+ ts := ⟨pre,eq.symm⟩
  rw [eq] at nd
  obtain ⟨bound,live,_,complete⟩ := pathRepresentative contract borrow deref chunks H coins good ts
    L suf (nodup_forMaster_suffix pool L.master pre _ nd)
  rcases complete L suf rfl bad with zero | hit
  · exact .inr (covered.zero zero)
  refine .inl ⟨_,List.mem_singleton_self _,?_⟩
  rcases hit with ⟨p,hp⟩ | labels
  · have sub := selected_every H (campaignRunsV D d adv kV H) cache
    rw [sel] at sub
    obtain ⟨cost,transfer⟩ := bare_suffix_transfer pool L.master L.masterBytes
      (L.initTx :: L.rest) _ _ sub
    have enough := cost.trans (bound.trans (HarvestCache.suffix_charge 68 suf live))
    let ids := roster pool ts
    have member : L.master ∈ ids.map Prod.fst :=
      List.mem_map.mpr ⟨_,ledger_member L ⟨pre,eq⟩,rfl⟩
    have incl := (capped_total pool ts (traceMaster pool ids ts) (ids.map Prod.fst)).2 L.master member
    have same := candidate_program L ts ⟨pre,eq⟩ loc
    have fitOne : (runP (traceMaster pool ids ts L.master)).1.length ≤ 69 * billed pool L.master ts := by
      rw [show traceMaster pool ids ts L.master = _ from same]
      exact enough
    specialize incl fitOne
    have inc := List.Subset.trans (show (runP (bareSuffix pool L.master L.masterBytes (L.initTx :: L.rest))).1 ⊆
        (runP (traceMaster pool ids ts L.master)).1 by rw [show traceMaster pool ids ts L.master = _ from same]) incl
    let prog := quotaProgram pool ids ts cache
    have cap : (runP prog).1.length ≤ allowance - charge := by
      apply (quota_cost pool ids ts cache).trans
      omega
    left
    change ∃ q, (runP (HarvestLimit.limit (allowance - charge) prog)).2.getD none = some q
    rw [runP, HarvestLimit.sufficient _ _ _ cap]
    change ∃ q, (runP prog).2 = some q
    simp only [prog,quotaProgram,runP,finder_exact,eval_bind]
    exact transfer _ (fun _ hx => List.mem_append_right _ (inc hx))
      (fun _ hx => List.mem_append_left _ hx) p hp
  · rw [by_event] at covered
    exact .inr (suffix_labels pool L.master L.masterBytes (L.initTx :: L.rest)
      (L.ckTable contract borrow deref H) _ hits covered labels)

#print axioms quota_hit
end Reached
end AspisE2E.PortH.G3
