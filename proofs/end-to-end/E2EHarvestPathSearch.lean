import E2EHarvestOnPath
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

open AspisE2E.PortH.G3.Reached (PathLedger)
variable {D : LiteralByteProtocol.Decoder} {d : Input}
    {adv : Adversary Bytes State EntryContext} {k : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
local notation "LedgerZ" => PathLedger D d adv k dc lc cellBytes1 pool token system cellBytes cellLamports

theorem pathRepresentative
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (good : ¬ BadExtractV D d adv k H coins) (ts : List ObservedTransaction13)
    (L : LedgerZ H) (suffix : L.initTx :: L.rest <:+ ts)
    (nd : (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool L.master
      (L.initTx :: L.rest)).Nodup) :
    let program := HarvestCache.fromSuffix pool L.master L.masterBytes (L.initTx :: L.rest)
      (point D d adv k H coins)
    (runP program).1.length ≤ 1 + 68 * billed pool L.master (L.initTx :: L.rest) ∧
    0 < billed pool L.master (L.initTx :: L.rest) ∧
    (found (runP program).2 → GlobalPoseidon2Collision) ∧
    ∀ R : LedgerZ H, R.initTx :: R.rest <:+ ts → R.master = L.master →
      utxoConservationBad (R.events contract borrow deref) (extWOf D d adv k (R.events contract borrow deref)) H coins →
      SeqNoteCommitmentZeroPreimage (R.events contract borrow deref H) ((extWOf D d adv k (R.events contract borrow deref)) H coins) ∨
        found (runP program).2 := by
  have ok : ∃ c, ¬ BadExtractV D d adv k H c := ⟨coins, good⟩
  let h := (L.hF16).toF16 contract borrow deref ok
  have original : L.events contract borrow deref H = projectF16SeqSZ (oracleSpec dc lc H) h := by
    unfold PathLedger.events PathLedger.ckTable projectF16SeqSZ
    simp only [ok, ↓reduceDIte]
    rfl
  have valid := L.covers contract borrow deref coins good
  obtain ⟨cost, sound, covers⟩ := counted_collision_or_zero hChunks nd h D d adv k H coins
    (L.events contract borrow deref) original valid
  refine ⟨cost, ?_, sound, ?_⟩
  · have hi : owned pool L.master h.initRoot := by
      rw [h.hInitEq]
      simp only [owned, decide_eq_true_eq]
      exact ⟨h.hInitProg, h.hInitMasterKey⟩
    simp [billed, committedRoots, h.hInitCommitted, h.hInitInsts, hi]
  intro R sr key
  intro bad
  let r := (R.hF16).toF16 contract borrow deref ok
  have eq := master_suffix_unique h (key ▸ r) suffix sr
  have mb := r.hMasterBytes
  rw [key] at mb
  have bytes := Result.ok_injective (mb.symm.trans h.hMasterBytes)
  have same : strip (L.events contract borrow deref H) = strip (R.events contract borrow deref H) := by
    unfold PathLedger.events
    rw [key, bytes, eq]
    exact strip_project _ _ _ _ _ _
  rcases covers ((funds_iff D d adv k H coins _ _ same).mpr bad) with zero | hit
  · exact .inl ((zero_iff D d adv k H coins _ _ same).mp zero)
  · exact .inr hit

#print axioms pathRepresentative

def pathForMaster (H : Bytes → State) (masters : List (LedgerZ H)) (w : HarvestCache.Select)
    (m : solana_pubkey.Pubkey) : Prog Evidence :=
  match masters.find? (fun L => decide (L.master = m)) with
  | none => .done (none, none, none)
  | some L => HarvestCache.fromSuffix pool L.master L.masterBytes (L.initTx :: L.rest) w

def pathProgram (H : Bytes → State) (masters : List (LedgerZ H)) (w : HarvestCache.Select) :
    Prog (List Evidence) :=
  batch (pathForMaster H masters w) (masters.map fun L => L.master).dedup

theorem path_search
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (good : ¬ BadExtractV D d adv k H coins) (ts : List ObservedTransaction13)
    (masters : List (LedgerZ H))
    (suffix : ∀ L ∈ masters, L.initTx :: L.rest <:+ ts)
    (nd : ∀ L ∈ masters, (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool
      L.master (L.initTx :: L.rest)).Nodup) :
    let program := pathProgram H masters (point D d adv k H coins)
    (runP program).1.length ≤ 69 * ((committedRoots ts).filter (atProgram pool)).length ∧
    (∀ e ∈ (runP program).2, found e → GlobalPoseidon2Collision) ∧
    ∀ R ∈ masters, utxoConservationBad (R.events contract borrow deref) (extWOf D d adv k (R.events contract borrow deref)) H coins →
      SeqNoteCommitmentZeroPreimage (R.events contract borrow deref H) ((extWOf D d adv k (R.events contract borrow deref)) H coins) ∨
        ∃ e ∈ (runP program).2, found e := by
  classical
  let ms := (masters.map fun L => L.master).dedup
  let f := pathForMaster H masters (point D d adv k H coins)
  have hf : ∀ m ∈ ms, let p := f m
      (∃ tail, tail <:+ ts ∧ 0 < billed pool m tail ∧
        (runP p).1.length ≤ 1 + 68 * billed pool m tail) ∧
      (found (runP p).2 → GlobalPoseidon2Collision) ∧
      ∀ R ∈ masters, R.master = m →
        utxoConservationBad (R.events contract borrow deref) (extWOf D d adv k (R.events contract borrow deref)) H coins →
        SeqNoteCommitmentZeroPreimage (R.events contract borrow deref H) ((extWOf D d adv k (R.events contract borrow deref)) H coins) ∨
          found (runP p).2 := by
    intro m hm
    dsimp only [f, pathForMaster]
    cases hit : masters.find? (fun L => decide (L.master = m)) with
    | none =>
      obtain ⟨L, hl, key⟩ := List.mem_map.mp (List.mem_dedup.mp hm)
      exact False.elim (List.find?_eq_none.mp hit L hl (decide_eq_true key))
    | some L =>
      have hl := List.mem_of_find?_eq_some hit
      have test := List.find?_some hit
      have key : L.master = m := of_decide_eq_true test
      subst m
      obtain ⟨cost, live, sound, covers⟩ := pathRepresentative contract borrow deref hChunks H coins
        good ts L (suffix L hl) (nd L hl)
      exact ⟨⟨_, suffix L hl, live, cost⟩, sound,
        fun R hr eq => covers R (suffix R hr) eq⟩
  dsimp only [pathProgram]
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

#print axioms path_search

def pathBareMaster (H : Bytes → State) (masters : List (LedgerZ H))
    (m : solana_pubkey.Pubkey) : Prog Unit :=
  match masters.find? (fun L => decide (L.master = m)) with
  | none => .done ()
  | some L => bareSuffix pool L.master L.masterBytes (L.initTx :: L.rest)

def pathWideProgram (H : Bytes → State) (masters : List (LedgerZ H)) (cache : RecoveryCache) :=
  finder (bind (visit witnessProg (every cache)) fun _ =>
    bareBatch (pathBareMaster H masters) (masters.map fun L => L.master).dedup)

theorem path_wide_transfer (H : Bytes → State) (masters : List (LedgerZ H))
    (cache : RecoveryCache) (runs : List CampaignSubmission) :
    let old := runP (pathProgram H masters (pointFromCache H runs cache))
    let wide := runP (pathWideProgram H masters cache)
    wide.1.length ≤ 25 * cache.length + old.1.length ∧
      ∀ e ∈ old.2, ∀ p, e.1 = some p → ∃ q, wide.2 = some q := by
  have step := batch_transfer (pathForMaster H masters (pointFromCache H runs cache))
    (pathBareMaster H masters) (masters.map fun L => L.master).dedup
    (runP (visit witnessProg (every cache))).1 (by
      intro m
      unfold pathBareMaster pathForMaster
      cases masters.find? (fun L => decide (L.master = m))
      · exact ⟨Nat.le_refl _, fun _ _ _ _ h => nomatch h⟩
      · exact bare_suffix_transfer _ _ _ _ _ _ (selected_every H runs cache))
  simp only [runP, pathWideProgram, finder_exact, eval_bind, List.length_append]
  exact ⟨Nat.add_le_add (every_cost cache) step.1, step.2 _
    (fun _ h => List.mem_append.mpr (.inr h)) (fun _ h => List.mem_append.mpr (.inl h))⟩

#print axioms path_wide_transfer

theorem path_labels
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (masters : List (LedgerZ H)) (hits : RecoveryHits)
    (covered : ∀ L ∈ masters, Covers (L.events contract borrow deref H) ((extWOf D d adv k (L.events contract borrow deref)) H coins) hits) :
    ∀ e ∈ (runP (pathProgram H masters (point D d adv k H coins))).2,
      labelHit e → sharedHit hits := by
  unfold pathProgram
  rw [(run_batch _ _).2]
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  unfold pathForMaster
  cases pick : masters.find? (fun L => decide (L.master = m)) with
  | none => simp [labelHit, runP, eval]
  | some L =>
    have mem := List.mem_of_find?_eq_some pick
    have c := covered L mem
    rw [by_event] at c
    exact suffix_labels pool L.master L.masterBytes (L.initTx :: L.rest)
      (L.ckTable contract borrow deref H) _ hits c

#print axioms path_labels
end AspisE2E.HarvestTransport
