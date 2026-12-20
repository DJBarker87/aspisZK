import E2EHarvestRepresentative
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

def batch (f : solana_pubkey.Pubkey → Prog Evidence) :
    List solana_pubkey.Pubkey → Prog (List Evidence)
  | [] => .done []
  | m :: ms => bind (f m) fun x => bind (batch f ms) fun xs => .done (x :: xs)

theorem run_batch (f : solana_pubkey.Pubkey → Prog Evidence) (ms : List solana_pubkey.Pubkey) :
    (runP (batch f ms)).1.length = (ms.map fun m => (runP (f m)).1.length).sum ∧
    (runP (batch f ms)).2 = ms.map fun m => (runP (f m)).2 := by
  induction ms with
  | nil => exact ⟨rfl, rfl⟩
  | cons m ms ih =>
    unfold runP at *
    simp only [batch, eval_bind, eval, List.append_nil, List.length_append, ih.1, ih.2,
      List.map_cons, List.sum_cons, and_self]
#print axioms run_batch

variable {D : LiteralByteProtocol.Decoder} {d : Input}
    {adv : Adversary Bytes State EntryContext} {k : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
local notation "LedgerZ" => MasterLedgerNoG4Z D d adv k dc lc cellBytes1 pool token system cellBytes cellLamports

def forMaster (masters : List LedgerZ) (H : Bytes → State) (w : HarvestCache.Select)
    (m : solana_pubkey.Pubkey) : Prog Evidence :=
  match masters.find? (fun L => decide (L.master = m)) with
  | none => .done (none, none, none)
  | some L => HarvestCache.fromSuffix pool L.master L.masterBytes (L.initTx H :: L.rest H) w

def campaignProgram (masters : List LedgerZ) (H : Bytes → State) (w : HarvestCache.Select) :
    Prog (List Evidence) :=
  batch (forMaster masters H w) (masters.map fun L => L.master).dedup

theorem campaign_search
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (good : ¬ BadExtractV D d adv k H coins) (ts : List ObservedTransaction13)
    (masters : List LedgerZ)
    (suffix : ∀ L ∈ masters, L.initTx H :: L.rest H <:+ ts)
    (nd : ∀ L ∈ masters, (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool
      L.master (L.initTx H :: L.rest H)).Nodup)
    (ext : ∀ L ∈ masters, L.extW = extWOf D d adv k (L.events contract borrow deref)) :
    let program := campaignProgram masters H (point D d adv k H coins)
    (runP program).1.length ≤ 69 * ((committedRoots ts).filter (atProgram pool)).length ∧
    (∀ e ∈ (runP program).2, found e → GlobalPoseidon2Collision) ∧
    ∀ R ∈ masters, utxoConservationBad (R.events contract borrow deref) R.extW H coins →
      SeqNoteCommitmentZeroPreimage (R.events contract borrow deref H) (R.extW H coins) ∨
        ∃ e ∈ (runP program).2, found e := by
  classical
  let ms := (masters.map fun L => L.master).dedup
  let f := forMaster masters H (point D d adv k H coins)
  have hf : ∀ m ∈ ms, let p := f m
      (∃ tail, tail <:+ ts ∧ 0 < billed pool m tail ∧
        (runP p).1.length ≤ 1 + 68 * billed pool m tail) ∧
      (found (runP p).2 → GlobalPoseidon2Collision) ∧
      ∀ R ∈ masters, R.master = m →
        utxoConservationBad (R.events contract borrow deref) R.extW H coins →
        SeqNoteCommitmentZeroPreimage (R.events contract borrow deref H) (R.extW H coins) ∨
          found (runP p).2 := by
    intro m hm
    dsimp only [f, forMaster]
    cases hit : masters.find? (fun L => decide (L.master = m)) with
    | none =>
      obtain ⟨L, hl, key⟩ := List.mem_map.mp (List.mem_dedup.mp hm)
      exact False.elim (List.find?_eq_none.mp hit L hl (decide_eq_true key))
    | some L =>
      have hl := List.mem_of_find?_eq_some hit
      have test := List.find?_some hit
      have key : L.master = m := of_decide_eq_true test
      subst m
      obtain ⟨cost, live, sound, covers⟩ := representative contract borrow deref hChunks H coins
        good ts L (suffix L hl) (nd L hl)
      exact ⟨⟨_, suffix L hl, live, cost⟩, sound,
        fun R hr eq => covers R (suffix R hr) eq (ext R hr)⟩
  dsimp only [campaignProgram]
  refine ⟨?_, ?_, ?_⟩
  · rw [(run_batch f ms).1]
    exact HarvestCache.campaign_charge 68 ts ms (List.nodup_dedup _)
      (fun m => (runP (f m)).1.length) (fun m hm => (hf m hm).1)
  · rw [(run_batch f ms).2]
    intro e he
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
    exact (hf m hm).2.1
  · intro R hr bad
    have hm : R.master ∈ ms := List.mem_dedup.mpr (List.mem_map.mpr ⟨R, hr, rfl⟩)
    rcases (hf _ hm).2.2 R hr rfl bad with zero | hit
    · exact .inl zero
    · rw [(run_batch f ms).2]
      exact .inr ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, hit⟩

#print axioms campaign_search
end AspisE2E.HarvestTransport
