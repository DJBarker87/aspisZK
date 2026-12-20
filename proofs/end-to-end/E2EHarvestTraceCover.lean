import E2EHarvestFixed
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
open AspisE2E.HarvestTransport (campaignProgram campaign_search point)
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

local notation "Ledger" => MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows

open AspisE2E.PortH.G1.WitnessCache
open AspisV8R19.OracleProgramOps (eval_bind)



open AspisE2E.HarvestTransport (wideProgram wide_transfer campaign_labels sharedHit labelHit)
open AspisE2E.HarvestCache (finder finder_exact recover_sound valid_eval)
open AspisE2E.PortH.G1.CountedExtraction
attribute [local irreducible] R0P.poseidonPermutation

theorem trace_cover
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (masters : List Ledger) (ts : (Bytes → State) → List ObservedTransaction13)
    (spent : (Bytes → State) → Nat)
    (Q Q_P K : Nat) (sample : CampaignSample)
    (budget : ∀ V : EntryContext → Program Bytes State Bool, ownReads V id adv sample.1 kV [] [] ≤ Q)
    (spentBound : spent sample.1 ≤ Q_P + 64 * K)
    (rootBound : (committedPoolRoots pool (ts sample.1)).length ≤ K)
    (hkV : kV ≤ K)
    (nd : ∀ m, (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts sample.1)).Nodup)
    (suffix : ∀ L ∈ masters, ∃ pre, ts sample.1 = pre ++ (L.initTx sample.1 :: L.rest sample.1))
    (ext : ∀ L ∈ masters, L.extW = extWOf D d adv kV (L.toNoG2.toNoG4.events ContractAny borrow deref)) (good : ¬ BadExtractV D d adv kV sample.1 sample.2) :
    let run := traceRun D d adv kV (Q_P + 7844 * K) pool (staticIDs masters) ts spent
    ∀ L ∈ masters, utxoConservationBad (L.toNoG2.toNoG4.events ContractAny borrow deref)
      L.extW sample.1 sample.2 →
      jointHit run (Q_P + 8064 * K) JointResult.collision sample ∨
      jointHit run (Q_P + 8064 * K) JointResult.zero sample := by
  let empty : ∀ H, PoolSteps (oracleSpec dc lc H) Unit := fun _ => []
  have located := locate ContractAny borrow deref masters sample.1 (ts sample.1) suffix ⟨_,good⟩
  have eq := trace_run_exact (Q_P + 64 * K + 7780 * K) ContractAny borrow deref
    masters ts empty spent sample located
  change traceRun D d adv kV (Q_P + 64 * K + 7780 * K) pool (staticIDs masters) ts spent sample = _ at eq
  obtain ⟨_, ⟨out, ran, bound, _, _⟩, cover⟩ :=
    sweep_cover ContractAny borrow deref hChunks masters ts empty spent Q (Q_P + 64*K) K sample
      budget spentBound (Nat.zero_le _) rootBound hkV nd suffix ext
  have transfer : ∀ event,
      jointHit (sweepRun (Q_P + 64 * K + 7780 * K) ContractAny borrow deref masters ts empty spent)
        (Q_P + 64 * K + 8064 * K) event sample →
      jointHit (traceRun D d adv kV (Q_P + 7844 * K) pool (staticIDs masters) ts spent)
        (Q_P + 8064 * K) event sample := by
    rintro event ⟨x,hx,_,hit⟩
    have same := Result.ok_injective (hx.symm.trans ran)
    subst x
    rw [show Q_P + 7844 * K = Q_P + 64 * K + 7780 * K by omega]
    exact ⟨out, by rw [eq]; exact ran, by omega, hit⟩
  intro run L mem bad
  exact (cover good L mem bad).imp (transfer _) (transfer _)

#print axioms trace_cover
theorem trace_sound (allowance : Nat) (hits : RecoveryHits) (charge : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID) (ts : List ObservedTransaction13) (cache : RecoveryCache)
    (sound : Sound hits) (budget : charge ≤ allowance) :
    let out := traceResult allowance hits charge pool ids ts cache
    out.charge ≤ allowance ∧ (out.collision → GlobalPoseidon2Collision) := by
  let p := traceProgram pool ids ts cache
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
      unfold p traceProgram runP at hx
      rw [finder_exact] at hx
      obtain ⟨ne,eq⟩ := recover_sound _ (valid_eval _) hx
      refine .inl ⟨x.1,x.2,y.1,y.2,?_,eq⟩
      by_cases same : x.1 = y.1
      · exact .inr (fun h => ne (Prod.ext same h))
      · exact .inl same
    · cases hx
  · exact .inr (.inl ⟨q.1,q.2,sound.note q hq⟩)
  · exact .inr (.inr ⟨q.1,q.2,sound.owner q hq⟩)

open AspisE2E.PortH.G1.GhostReplay

theorem trace_all_samples
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (masters : List Ledger) (ts : (Bytes → State) → List ObservedTransaction13)
    (spent : (Bytes → State) → Nat)
    (Q Q_P K : Nat) (sample : CampaignSample)
    (budget : ∀ V : EntryContext → Program Bytes State Bool, ownReads V id adv sample.1 kV [] [] ≤ Q)
    (spentBound : spent sample.1 ≤ Q_P + 64 * K)
    (rootBound : (committedPoolRoots pool (ts sample.1)).length ≤ K)
    (hkV : kV ≤ K)
    :
    let run := traceRun D d adv kV (Q_P + 7844 * K) pool (staticIDs masters) ts spent
    (run sample).1.length ≤ Q + 2696 * kV ∧
    ∃ out, (run sample).2 = .ok out ∧ spent sample.1 ≤ out.charge ∧ out.charge ≤ Q_P + 7844 * K ∧
      Sound out.hits ∧ (out.collision → GlobalPoseidon2Collision) := by
  let events := traceDeposits pool (staticIDs masters) (ts sample.1)
  let empty : PoolSteps (oracleSpec dc lc sample.1) Unit := []
  have dep := (productionDeposits_committed_budget pool (ts sample.1)
    ((staticIDs masters).map (fromTrace pool (ts sample.1)))).trans rootBound
  obtain ⟨sha, hits, charge, ran, bound, sound, _⟩ :=
    replayAndFind_shared D d adv kV Q events sample dc lc empty (spent sample.1)
      (Q_P + 64*K) K spentBound (Nat.zero_le _) dep hkV ContractAny hChunks budget
  obtain ⟨log, out, retained, orig, _⟩ :=
    replayAndFindRetaining_exact D d ContractAny adv kV sample events empty (spent sample.1)
  have result := Result.ok_injective (orig.symm.trans ran)
  have source : traceSource D d adv kV events sample.2 (spent sample.1) =
      replayAndFindRetaining D d adv kV events sample.2 empty (spent sample.1) :=
    trace_source_exact D d adv kV events sample.2 empty (spent sample.1)
  have safe := trace_sound (Q_P + 7844 * K) hits charge pool (staticIDs masters)
    (ts sample.1) out.cache sound (by omega)
  have lower : spent sample.1 ≤ charge := by
    obtain ⟨cache, resolved, _⟩ := recoveryCache_exact D d adv kV sample
    have prior := retained
    rw [← source] at prior
    simp only [traceSource, eval_bind, eval, replay_campaign D d ContractAny adv sample.1 kV,
      resolved, bind_ok] at prior
    have eq := Result.ok_injective prior
    rw [← eq] at result
    have amount := congrArg Prod.snd result
    change (traceCheck events cache (spent sample.1)).2 = charge at amount
    rw [← amount]
    simp only [traceCheck]
    omega
  dsimp only [events] at source retained log
  simp only [traceRun, traceFinder, source, eval_bind, eval, List.append_nil, retained, bind_ok, result]
  exact ⟨by rw [log]; exact sha, _, rfl, lower.trans (Nat.le_add_right _ _), safe.1, sound, safe.2⟩

#print axioms trace_all_samples
end AspisE2E.PortH.G3
