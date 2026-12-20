import E2EHarvestPathDeposits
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

def pathResult (allowance : Nat) (hits : RecoveryHits) (charge : Nat)
    (H : Bytes → State) (masters : List (Ledger H)) (cache : RecoveryCache) : JointResult :=
  let p := pathWideProgram H masters cache
  let v := runP (HarvestLimit.limit (allowance - charge) p)
  ⟨hits, [(v.2.getD none, hits.note, hits.owner)], charge + v.1.length⟩

theorem path_sound (allowance : Nat) (hits : RecoveryHits) (charge : Nat)
    (H : Bytes → State) (masters : List (Ledger H)) (cache : RecoveryCache)
    (sound : Sound hits) (budget : charge ≤ allowance) :
    let out := pathResult allowance hits charge H masters cache
    out.charge ≤ allowance ∧ (out.collision → GlobalPoseidon2Collision) := by
  let p := pathWideProgram H masters cache
  constructor
  · change charge + (runP (HarvestLimit.limit (allowance - charge) p)).1.length ≤ allowance
    exact (Nat.add_le_add_left (HarvestLimit.bounded _ _ _) charge).trans (by omega)
  rintro ⟨e,mem,hit⟩
  obtain rfl := List.mem_singleton.mp mem
  rcases hit with ⟨⟨x,y⟩,hx⟩ | ⟨q,hq⟩ | ⟨q,hq⟩
  · change (runP (HarvestLimit.limit (allowance - charge) p)).2.getD none = some (x,y) at hx
    rw [runP, HarvestLimit.exact_view] at hx
    dsimp only at hx
    split at hx
    · change (runP p).2 = some (x,y) at hx
      unfold p pathWideProgram runP at hx
      rw [finder_exact] at hx
      obtain ⟨ne,eq⟩ := recover_sound _ (valid_eval _) hx
      refine .inl ⟨x.1,x.2,y.1,y.2,?_,eq⟩
      by_cases same : x.1 = y.1
      · exact .inr (fun h => ne (Prod.ext same h))
      · exact .inl same
    · cases hx
  · exact .inr (.inl ⟨q.1,q.2,sound.note q hq⟩)
  · exact .inr (.inr ⟨q.1,q.2,sound.owner q hq⟩)

def pathRun (allowance : Nat) (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (s : CampaignSample) (masters : List (Ledger s.1)) (ts : (Bytes → State) → List ObservedTransaction13)
    (steps : ∀ H, PoolSteps (oracleSpec dc lc H) Unit) (own : (Bytes → State) → Nat)
    : View Bytes State (Result JointResult) :=
  let views := masters.map fun L => pathProjection contract borrow deref
    L (ts s.1)
  let source := replayAndFindRetaining D d adv kV
    (productionDeposits pool (ts s.1) views) s.2 (steps s.1) (own s.1)
  eval s.1 (AspisV8R19.OracleProgramOps.bind source fun result =>
    .done (do
      let out ← result
      .ok (pathResult allowance out.result.1 out.result.2 s.1 masters out.cache)))


theorem path_exact (allowance : Nat) (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (s : CampaignSample) (masters : List (Ledger s.1)) (ts : (Bytes → State) → List ObservedTransaction13)
    (steps : ∀ H, PoolSteps (oracleSpec dc lc H) Unit) (own : (Bytes → State) → Nat)
    :
    let old := eval s.1 (replayAndFind D d adv kV
      (productionDeposits pool (ts s.1) (masters.map fun L => pathProjection contract borrow deref L (ts s.1)))
      s.2 (steps s.1) (own s.1))
    let joined := pathRun allowance contract borrow deref s masters ts steps own
    joined.1 = old.1 ∧ ∀ hits charge, old.2 = .ok (hits, charge) →
      ∃ cache : RecoveryCache, cache.length = kV ∧
        pointFromCache s.1 (campaignRunsV D d adv kV s.1) cache = point D d adv kV s.1 s.2 ∧
        joined.2 = .ok (pathResult allowance hits charge s.1 masters cache) := by
  let views := masters.map fun L => pathProjection contract borrow deref
    L (ts s.1)
  obtain ⟨log, out, retained, orig, runs, aligned, _, pointwise⟩ :=
    replayAndFindRetaining_exact D d contract adv kV s
      (productionDeposits pool (ts s.1) views) (steps s.1) (own s.1)
  have sel : pointFromCache s.1 out.runs out.cache = point D d adv kV s.1 s.2 := funext pointwise
  dsimp only [pathRun]
  dsimp only [views] at log retained orig
  simp only [eval_bind, eval, List.append_nil, retained]
  refine ⟨log, ?_⟩
  intro hits charge he
  have result := Result.ok_injective (orig.symm.trans he)
  simp only [bind_ok]
  have len : (campaignRunsV D d adv kV s.1).length = kV :=
    AspisE2E.F16HostParam.shadow_length _ _ adv s.1 kV [] [] []
  rw [runs] at aligned sel
  refine ⟨out.cache, aligned.length_eq.symm.trans len, sel, ?_⟩
  rw [result]

#print axioms path_exact
#print axioms path_sound
theorem path_cover
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (sample : CampaignSample) (masters : List (Ledger sample.1)) (ts : (Bytes → State) → List ObservedTransaction13)
    (steps : ∀ H, PoolSteps (oracleSpec dc lc H) Unit) (own : (Bytes → State) → Nat)
    (Q Q_P K : Nat)
    (budget : ∀ V : EntryContext → Program Bytes State Bool, ownReads V id adv sample.1 kV [] [] ≤ Q)
    (ownBound : own sample.1 ≤ Q_P)
    (poolBound : (poolRows (steps sample.1)).length ≤ K)
    (rootBound : (committedPoolRoots pool (ts sample.1)).length ≤ K)
    (hkV : kV ≤ K)
    (nd : ∀ m, (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts sample.1)).Nodup)
    (suffix : ∀ L ∈ masters, ∃ pre, ts sample.1 = pre ++ (L.initTx :: L.rest)) :
    let run := fun _ : CampaignSample => pathRun (Q_P + 7780 * K) ContractAny borrow deref sample masters ts steps own
    (run sample).1.length ≤ Q + 2696 * kV ∧
    (∃ out, (run sample).2 = .ok out ∧ out.charge ≤ Q_P + 7780 * K ∧
      Sound out.hits ∧ (out.collision → GlobalPoseidon2Collision)) ∧
    (¬ BadExtractV D d adv kV sample.1 sample.2 →
    ∀ L ∈ masters, utxoConservationBad (L.events ContractAny borrow deref)
      (extWOf D d adv kV (L.events ContractAny borrow deref)) sample.1 sample.2 →
      jointHit run (Q_P + 8064 * K) JointResult.collision sample ∨
      jointHit run (Q_P + 8064 * K) JointResult.zero sample) := by
  obtain ⟨sha, out, charge, ran, cost, sound, covers⟩ :=
    replayAndFind_for_paths D d ContractAny adv kV Q dc lc cellBytes1 refBytes
      borrow deref pool token system cellBytes cellLamports sample masters ts
      suffix (steps sample.1) (own sample.1) Q_P K ownBound poolBound rootBound hkV hChunks budget
  obtain ⟨tape, finish⟩ := path_exact (Q_P + 7780 * K) ContractAny borrow deref sample masters ts steps own
  obtain ⟨cache, size, sel, output⟩ := finish _ _ ran
  have safe := path_sound (Q_P + 7780 * K) out charge sample.1 masters cache sound (by omega)
  have cap := safe.1.trans (show Q_P + 7780 * K ≤ Q_P + 8064 * K by omega)
  refine ⟨by rw [tape]; exact sha, ⟨_, output, safe.1, sound, safe.2⟩, ?_⟩
  intro good
  obtain ⟨bound, valid, complete⟩ := path_search ContractAny borrow deref hChunks sample.1
    sample.2 good (ts sample.1) masters
    (by
      intro L hl
      obtain ⟨pre, he⟩ := suffix L hl
      exact ⟨pre, he.symm⟩)
    (by
      intro L hl
      obtain ⟨pre, he⟩ := suffix L hl
      have n := nd L.master
      rw [he] at n
      exact nodup_forMaster_suffix pool L.master pre _ n)
  rw [pool_count_eq] at bound
  have oldCap := bound.trans (Nat.mul_le_mul_left 69 rootBound)
  obtain ⟨extra, transfer⟩ := path_wide_transfer sample.1 masters cache
    (campaignRunsV D d adv kV sample.1)
  rw [sel] at extra transfer
  let p := pathWideProgram sample.1 masters cache
  have fit : (runP p).1.length ≤ Q_P + 7780 * K - charge := by
    apply extra.trans
    omega
  have full := HarvestLimit.sufficient R0P.poseidonPermutation _ p fit
  intro L hl bad
  rcases complete L hl bad with zero | ⟨e, he, hit⟩
  · obtain ⟨q,hq⟩ := (covers _ hl).zero zero
    exact .inr ⟨_,output,cap,q,hq⟩
  refine .inl ⟨_,output,cap,_,List.mem_singleton_self _,?_⟩
  rcases hit with ⟨q,hq⟩ | labels
  · obtain ⟨r,hr⟩ := transfer e he q hq
    left
    refine ⟨r,?_⟩
    change (eval R0P.poseidonPermutation (HarvestLimit.limit (Q_P + 7780 * K - charge) p)).2.getD none = some r
    rw [full]
    exact hr
  · exact .inr (path_labels ContractAny borrow deref sample.1 sample.2
      masters out covers e he labels)

#print axioms path_cover
end AspisE2E.PortH.G3
