import E2EPortHG1MorningZeroCampaign
import E2EPortHG1MorningGhostReplay
import E2EPortHM2Z7
import E2EPortHNightAttemptedCalls

/-! Use one deposit candidate per committed Pool root occurrence. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.DepositOccurrences

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Payment

open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert
open AspisSequenceInvariants.Multi

open AspisE2E.UtxoConservation AspisE2E.PoolLedgerRefinement
open AspisE2E.PortH.G1.ZeroRecovery
attribute [local instance] Classical.propDecidable

open AspisE2E.PortH.Night.AttemptedCalls

def committedPoolRoots (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    List Execution21 :=
  ts.flatMap fun t =>
    if t.1.committed then t.1.instructions.filter (atProgram pool) else []

/-- The observed preorder retains calls under failed roots and in rolled-back
transactions. It contains only the invocations reached in this observation. -/
def observedPoolAttempts (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    List Execution21 :=
  ts.flatMap fun t => (t.1.instructions.flatMap inOrder).filter (atProgram pool)

private theorem programRoots_sublist (pool : solana_pubkey.Pubkey) (roots : List Execution21) :
    (roots.filter (atProgram pool)).Sublist ((roots.flatMap inOrder).filter (atProgram pool)) := by
  induction roots with
  | nil => exact List.Sublist.slnil
  | cons root tail ih =>
      have localRoot : ([root].filter (atProgram pool)).Sublist ((inOrder root).filter (atProgram pool)) := by
        cases root with
        | atom before after => exact List.Sublist.slnil
        | seq first second => exact List.nil_sublist _
        | call ix infos sg before after success body =>
            exact (List.nil_sublist (inOrder body) |>.cons_cons (.call ix infos sg before after success body)
              |>.filter (atProgram pool))
      simpa only [← List.filter_append, List.flatMap_cons, List.singleton_append] using localRoot.append ih

/-- The original committed-occurrence list keeps its order and multiplicity
when embedded into the shared preorder of physical Pool attempts. -/
theorem committedPoolRoots_sublist (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    (committedPoolRoots pool ts).Sublist (observedPoolAttempts pool ts) := by
  induction ts with
  | nil => exact List.Sublist.slnil
  | cons tx tail ih =>
      unfold committedPoolRoots observedPoolAttempts at *
      simp only [List.flatMap_cons]
      split
      · exact (programRoots_sublist pool tx.1.instructions).append ih
      · exact (List.nil_sublist _).append ih

/-- A deposit targets the account at index zero. The bytes parameter is
only read by the terminal alternative of the original projection. -/
private def rootDeposit (pool : solana_pubkey.Pubkey) (bytes : Array U8 32#usize) :
    Execution21 → Option LedgerEvent
  | r@(.call _ infos ..) =>
      if indexed : ∃ a, Slice.index_usize infos 0#usize = .ok a then
        let a := Classical.choose indexed
        match rootToEvent pool a.key bytes r with
        | some (e@(.deposit ..)) => some e
        | _ => none
      else none
  | _ => none

private theorem rootDeposit_covers (pool master : solana_pubkey.Pubkey)
    (masterBytes bytes : Array U8 32#usize) (r : Execution21) {e : LedgerEvent} {row : NoteRow}
    (original : rootToEvent pool master masterBytes r = some e)
    (deposit : depositRow e = some row) :
    atProgram pool r = true ∧ rootDeposit pool bytes r = some e := by
  cases e <;> try contradiction
  next lane owner amount asset salt =>
    cases r with
    | call ix infos sg before after ok body =>
        by_cases programId : ix.program_id = pool
        · by_cases witness : RootDepositWitness pool master infos ix.data.slice
          · obtain ⟨dInputs, drv, a0, comm, depLane, loads, decodes, indexed, accountKey, hashes, selects, bound⟩ :=
              witness
            have account : ∃ a, Slice.index_usize infos 0#usize = .ok a := ⟨a0, indexed⟩
            have sameAccount := Result.ok_injective ((Classical.choose_spec account).symm.trans indexed)
            have selected : RootDepositWitness pool master infos ix.data.slice :=
              ⟨dInputs, drv, a0, comm, depLane, loads, decodes, indexed, accountKey, hashes, selects, bound⟩
            refine ⟨by simp only [atProgram, programId, decide_true], ?_⟩
            simp only [rootDeposit, dite_eq_left account, sameAccount, accountKey]
            rw [show rootToEvent pool master bytes (.call ix infos sg before after ok body) =
                rootToEvent pool master masterBytes (.call ix infos sg before after ok body) by
              simp only [rootToEvent, ite_eq_left programId, dite_eq_left selected]]
            rw [original]
          · by_cases terminal : RootTerminalWitness pool masterBytes infos ix.data.slice
            · simp only [rootToEvent, ite_eq_left programId, dite_eq_right witness, dite_eq_left terminal] at original
              cases original
            · simp only [rootToEvent, ite_eq_left programId, dite_eq_right witness, dite_eq_right terminal] at original
              cases original
        · simp only [rootToEvent, ite_eq_right programId] at original
          cases original
    | atom before after => cases original
    | seq first second => cases original

def sharedDeposits (pool : solana_pubkey.Pubkey) (bytes : Array U8 32#usize)
    (ts : List ObservedTransaction13) : List LedgerEvent :=
  (committedPoolRoots pool ts).filterMap (rootDeposit pool bytes)

theorem sharedDeposits_cap (pool : solana_pubkey.Pubkey) (bytes : Array U8 32#usize)
    (ts : List ObservedTransaction13) :
    ((sharedDeposits pool bytes ts).filterMap depositRow).length ≤ (committedPoolRoots pool ts).length :=
  (List.length_filterMap_le ..).trans (List.length_filterMap_le ..)

/-- A projected deposit identifies the exact committed transaction and
root indices even when equal roots or deposits occur more than once. -/
theorem projected_deposit_root (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12)) (suffix : List ObservedTransaction13)
    {e : LedgerEvent} {row : NoteRow}
    (member : e ∈ projectTxSeq pool master masterBytes ckAt suffix)
    (deposit : depositRow e = some row) :
    ∃ (i j : Nat) (tx : ObservedTransaction13) (root : Execution21), suffix[i]? = some tx ∧ tx.1.committed = true ∧
      tx.1.instructions[j]? = some root ∧ rootToEvent pool master masterBytes root = some e := by
  unfold projectTxSeq at member
  obtain ⟨i, _, emitted⟩ := List.mem_flatMap.mp member
  cases txAt : suffix[i]? with
  | none => simp [txAt] at emitted
  | some tx =>
      simp only [txAt] at emitted
      unfold txEvents at emitted
      split at emitted
      next committed =>
        obtain ⟨j, _, emitted⟩ := List.mem_flatMap.mp emitted
        cases rootAt : tx.1.instructions[j]? with
        | none => simp [rootAt] at emitted
        | some r =>
          simp only [rootAt, rootEvents, List.mem_append] at emitted
          rcases emitted with inRoot | checkpoint
          · exact ⟨i, j, tx, r, txAt, committed, rootAt, Option.mem_toList.mp inRoot⟩
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp checkpoint
            contradiction
      next _ => contradiction

theorem projected_deposit_pool (pool master : solana_pubkey.Pubkey)
    (bytes : Array U8 32#usize) (root : Execution21) {e : LedgerEvent} {row : NoteRow}
    (original : rootToEvent pool master bytes root = some e) (deposit : depositRow e = some row) :
    atProgram pool root = true :=
  (rootDeposit_covers pool master bytes bytes root original deposit).1

/-- Two master views of the same physical root cannot disagree about the
deposit data. This includes repeated suffixes and repeated master entries. -/
theorem projected_deposit_unique (pool master other : solana_pubkey.Pubkey)
    (masterBytes otherBytes : Array U8 32#usize) (root : Execution21)
    {e f : LedgerEvent} {rowE rowF : NoteRow}
    (first : rootToEvent pool master masterBytes root = some e)
    (second : rootToEvent pool other otherBytes root = some f)
    (depositE : depositRow e = some rowE) (depositF : depositRow f = some rowF) :
    e = f :=
  Option.some.inj ((rootDeposit_covers pool master masterBytes masterBytes root first depositE).2.symm.trans
    (rootDeposit_covers pool other otherBytes masterBytes root second depositF).2)

theorem projected_deposit_covered (pool master : solana_pubkey.Pubkey) (masterBytes bytes : Array U8 32#usize)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (pre suffix : List ObservedTransaction13) {e : LedgerEvent} {row : NoteRow}
    (member : e ∈ projectTxSeq pool master masterBytes ckAt suffix)
    (deposit : depositRow e = some row) :
    row ∈ (sharedDeposits pool bytes (pre ++ suffix)).filterMap depositRow := by
  obtain ⟨i, j, tx, root, txAt, committed, rootAt, original⟩ :=
    projected_deposit_root pool master masterBytes ckAt suffix member deposit
  have ⟨isPool, found⟩ := rootDeposit_covers pool master masterBytes bytes root original deposit
  have txMem : tx ∈ pre ++ suffix := List.mem_append_right _ (List.mem_of_getElem? txAt)
  have rootMem : root ∈ committedPoolRoots pool (pre ++ suffix) := by
    apply List.mem_flatMap.mpr
    refine ⟨tx, txMem, ?_⟩
    simp only [ite_eq_left committed, List.mem_filter]
    exact ⟨List.mem_of_getElem? rootAt, isPool⟩
  exact List.mem_filterMap.mpr ⟨e, List.mem_filterMap.mpr ⟨root, rootMem, found⟩, deposit⟩

open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 AspisBlitzRustConvW2
open AspisBlitzRustCampW2 AspisRefine.Stage2 AspisE2E.Close

open AspisE2E.CampaignConservation AspisE2E.CostK AspisE2E.OracleRow
open AspisE2E.PortH.G4 AspisE2E.PortH.Night.Cost AspisE2E.PortH.G1.CountedExtraction
open AspisContracts.CoreSliceIteratorModel

/-- Use the committed root stream of the porth6 transaction world for every
master suffix. The Pool charge is still read from the separate ordered stream. -/
theorem findZeroWithCharge_for_master_suffixes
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
    (poolBound : (poolRows steps).length ≤ K) (rootBound : (committedPoolRoots pool (ts sample.1)).length ≤ K)
    (verifierBound : k ≤ K) (chunks : poolChunksM31_12) :
    ∃ out charge,
      findZeroWithCharge extractSharedPoseidon2 D adv d k (fun H => sharedDeposits pool bytes (ts H))
        sample steps own = .ok (out, charge) ∧
      ExtractorPoseidon2QueryCostBound_HVZK Q_P K charge ∧
      (∀ p, out = some p → p.commit = UtxoConservation.zeroDigest) ∧
      (∀ L ∈ masters,
        SeqNoteCommitmentZeroPreimage (L.events contract borrow deref sample.1) (L.extW sample.1 sample.2) →
        ∃ p, out = some p) := by
  obtain ⟨out, charge, ran, cost, correct, covers⟩ :=
    findZeroWithCharge_shared_deposits D adv d k (fun H => sharedDeposits pool bytes (ts H)) sample dc lc
      steps own Q_P K ownBound poolBound ((sharedDeposits_cap pool bytes _).trans rootBound)
      verifierBound contract chunks
  refine ⟨out, charge, ran, cost, correct, ?_⟩
  intro L mem zero
  obtain ⟨pre, splitTx⟩ := suffixes L mem
  rw [witnesses L mem] at zero
  apply covers (L.events contract borrow deref) ?_ zero
  intro e member row deposit
  rw [splitTx]
  exact projected_deposit_covered pool L.master L.masterBytes bytes (L.ckTable contract borrow deref sample.1)
    pre (L.initTx sample.1 :: L.rest sample.1) member deposit

open AspisE2E.PortH.G1.GhostReplay

/-- Execute the ghost replay and counted finder on the same original sample,
covering every actual porth6 master suffix with one counted scan. -/
theorem replayAndFind_for_master_suffixes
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
    (poolBound : (poolRows steps).length ≤ K) (rootBound : (committedPoolRoots pool (ts sample.1)).length ≤ K)
    (verifierBound : k ≤ K) (chunks : poolChunksM31_12)
    (Q : Nat) (budget :
      ∀ W : EntryContext → Program Bytes AspisV8R19.SourceDuplexStep.State Bool,
        ownReads W id adv sample.1 k [] [] ≤ Q) :
    let run := eval sample.1
      (replayAndFind D d adv k (sharedDeposits pool bytes (ts sample.1)) sample.2 steps own)
    run.1.length ≤ Q + 2696 * k ∧
    ∃ out charge,
      run.2 = .ok (out, charge) ∧
      ExtractorPoseidon2QueryCostBound_HVZK Q_P K charge ∧
      (∀ p, out = some p → p.commit = UtxoConservation.zeroDigest) ∧
      (∀ L ∈ masters,
        SeqNoteCommitmentZeroPreimage (L.events contract borrow deref sample.1) (L.extW sample.1 sample.2) →
        ∃ p, out = some p) := by
  have replayed :=
    replayAndFind_spec D d contract adv k Q (fun H => sharedDeposits pool bytes (ts H)) sample steps own budget
  refine ⟨replayed.1, ?_⟩
  rw [replayed.2]
  exact findZeroWithCharge_for_master_suffixes D d contract adv k dc lc cellBytes1 refBytes borrow deref
    pool token system bytes cellBytes cellLamports masters ts sample suffixes witnesses steps
    own Q_P K ownBound poolBound rootBound verifierBound chunks

open AspisE2E.PortH.G1.NoteOwnerCollision

/-- The original porth6 master suffixes share one concrete note and
owner-key collision recovery, including their original extractor witnesses. -/
theorem findNoteOwner_for_master_suffixes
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
    (verifierBound : k ≤ K) (chunks : poolChunksM31_12) :
    ∃ (out : NoteOwnerHits) (charge : Nat),
      findNoteOwnerFromRows D (sharedDeposits pool bytes (ts sample.1)) sample.2
        (campaignRunsV D d adv k sample.1) steps own = .ok (out, charge) ∧
      charge ≤ Q_P + 7686 * K ∧
      (∀ p, out.1 = some p → DifferentNote p.1 p.2 ∧ p.1.commit = p.2.commit) ∧
      (∀ p, out.2 = some p → p.1 ≠ p.2 ∧ ownerKey p.1 = ownerKey p.2) ∧
      (∀ L ∈ masters,
        (SeqNoteCommitmentCollision (L.events contract borrow deref sample.1) (L.extW sample.1 sample.2) →
          ∃ p, out.1 = some p) ∧
        (SeqOwnerKeyCollision (L.events contract borrow deref sample.1) (L.extW sample.1 sample.2) →
          ∃ p, out.2 = some p)) := by
  have rootBound := (committedPoolRoots_sublist pool (ts sample.1)).length_le.trans observedBound
  obtain ⟨out, charge, ran, cost, correctNote, correctOwner, covers⟩ :=
    findNoteOwner_shared_deposits D adv d k (fun H => sharedDeposits pool bytes (ts H)) sample dc lc
      steps own Q_P K ownBound poolBound ((sharedDeposits_cap pool bytes _).trans rootBound)
      verifierBound contract chunks
  refine ⟨out, charge, ran, cost, correctNote, correctOwner, ?_⟩
  intro L mem
  obtain ⟨pre, splitTx⟩ := suffixes L mem
  rw [witnesses L mem]
  apply covers (L.events contract borrow deref)
  intro e member row deposit
  rw [splitTx]
  exact projected_deposit_covered pool L.master L.masterBytes bytes (L.ckTable contract borrow deref sample.1)
    pre (L.initTx sample.1 :: L.rest sample.1) member deposit

#print axioms findNoteOwner_for_master_suffixes
#print axioms replayAndFind_for_master_suffixes
#print axioms committedPoolRoots_sublist
#print axioms findZeroWithCharge_for_master_suffixes
#print axioms sharedDeposits_cap
#print axioms projected_deposit_covered

end AspisE2E.PortH.G1.DepositOccurrences
