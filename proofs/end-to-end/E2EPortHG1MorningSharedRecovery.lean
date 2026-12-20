import E2EPortHG1MorningNoteOwnerReplay

/-! Count the same extraction, note catalogue and three searches together. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.SharedRecovery

open Aeneas Aeneas.Std
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.OracleProgramOps (eval_bind)
open AspisRefine.Stage2 AspisRefine.Payment AspisR1 OraclePortStoredExperimentC4
open AspisBlitzRustCampW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CampaignConservation AspisE2E.CostK AspisE2E.Close AspisE2E.OracleRow
open AspisE2E.UtxoConservation AspisE2E.PortH.Night.Cost
open AspisE2E.PortH.G1.ZeroRecovery AspisE2E.PortH.G1.NoteOwnerCollision
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.GhostReplay
open AspisContracts.CoreSliceIteratorModel

private def scan (rows : List NoteRow) : QueryProgram RecoveryHits :=
  AspisV8R19.OracleProgramOps.bind (collectSelectedNotes rows) fun notes =>
    recoverZeroAndCollisions notes (selectedKeys rows)

private theorem scan_count (perm : PermState → PermState) (rows : List NoteRow) :
    (eval perm (scan rows)).1.length ≤ 11 * rows.length := by
  have notes := collectSelectedNotes_bound perm rows
  have keys := selectedKeys_length rows
  simp only [scan, eval_bind, List.length_append, recoverZeroAndCollisions_count]
  omega

structure Sound (out : RecoveryHits) : Prop where
  zero : ∀ p, out.zero = some p → p.commit = zeroDigest
  note : ∀ p, out.note = some p → DifferentNote p.1 p.2 ∧ p.1.commit = p.2.commit
  owner : ∀ p, out.owner = some p → p.1 ≠ p.2 ∧ ownerKey p.1 = ownerKey p.2

structure Covers (events : List LedgerEvent) (witness : Nat → Option SpendWitness)
    (out : RecoveryHits) : Prop where
  zero : SeqNoteCommitmentZeroPreimage events witness → ∃ p, out.zero = some p
  note : SeqNoteCommitmentCollision events witness → ∃ p, out.note = some p
  owner : SeqOwnerKeyCollision events witness → ∃ p, out.owner = some p

private theorem scan_correct (rows : List NoteRow) :
    let out := (eval R0P.poseidonPermutation (scan rows)).2
    Sound out ∧
      (∀ events witness,
        (∀ p ∈ seqNotePreimages events witness,
          p ∈ seqNotePreimages (selectedEvents rows) (selectedWitness rows)) →
        (∀ sk ∈ seqSpendSks events witness, sk ∈ selectedKeys rows) →
        Covers events witness out) := by
  let notes := (eval R0P.poseidonPermutation (collectSelectedNotes rows)).2
  let keys := selectedKeys rows
  have checked := recoverZeroAndCollisions_correct notes keys
  simp only [scan, eval_bind]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro p h
    exact (checked.1 p h).2
  · intro p h
    exact (checked.2.2.1 p h).2.2
  · intro p h
    exact (checked.2.2.2.2.1 p h).2.2
  · intro events witness noteCoverage ownerCoverage
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨p, mem, zero⟩
      exact checked.2.1 ⟨p, collectSelectedNotes_cover rows (noteCoverage p mem), zero⟩
    · rintro ⟨p, memP, q, memQ, distinct, equal⟩
      exact checked.2.2.2.1 ⟨p, collectSelectedNotes_cover rows (noteCoverage p memP),
        q, collectSelectedNotes_cover rows (noteCoverage q memQ), distinct, equal⟩
    · rintro ⟨p, memP, q, memQ, distinct, equal⟩
      exact checked.2.2.2.2.2 ⟨p, ownerCoverage p memP, q, ownerCoverage q memQ, distinct, equal⟩

/-- Recover all three witness kinds from the already evaluated extractor
cache. Only the remaining note and owner digest reads are performed here. -/
def findFromCache (events : List LedgerEvent) (cache : RecoveryCache)
    {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V) (own : Nat) :
    RecoveryHits × Nat :=
  let (rows, extractCharge) := rowsFromCache events cache
  let checked := eval R0P.poseidonPermutation (scan rows)
  (checked.2, own + poolCharge sp (poolRows steps) + extractCharge + checked.1.length)

/-- Resolve the supplied tape once, then recover all three kinds of
witnesses from one shared set of evaluated note and owner digests. -/
def find (D : LiteralByteProtocol.Decoder) (events : List LedgerEvent)
    (coins : GSConcreteByteDecoderBank.RawCoins) (runs : List CountedExtraction.CampaignSubmission)
    {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V) (own : Nat) :
    Result (RecoveryHits × Nat) := do
  let cache ← recoveryCache extractSharedPoseidon2 D coins runs
  .ok (findFromCache events cache steps own)

/-- Run the shared finder on each campaign sample. Coverage applies to
every original target ledger with deposits covered by the shared list. -/
theorem find_shared
    (D : LiteralByteProtocol.Decoder) (d : Input) (adv : Adversary Bytes State EntryContext)
    (k : Nat) (events : List LedgerEvent) (sample : CampaignSample)
    (dc : DataCells) (lc : LamportCells) {V : Type} (steps : PoolSteps (oracleSpec dc lc sample.1) V)
    (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (poolBound : (poolRows steps).length ≤ K) (depositBound : (events.filterMap depositRow).length ≤ K)
    (verifierBound : k ≤ K)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (chunks : poolChunksM31_12) :
    ∃ (out : RecoveryHits) (charge : Nat),
      find D events sample.2 (campaignRunsV D d adv k sample.1) steps own = .ok (out, charge) ∧
      charge ≤ Q_P + 7686 * K ∧ Sound out ∧
      (∀ target : (Bytes → State) → List LedgerEvent,
        (∀ e ∈ target sample.1, ∀ row, depositRow e = some row → row ∈ events.filterMap depositRow) →
        Covers (target sample.1) (extWOf D d adv k target sample.1 sample.2) out) := by
  let runs := campaignRunsV D d adv k sample.1
  let sp := oracleSpec dc lc sample.1
  let rows := selectedRows D d sample.2 events runs
  obtain ⟨cache, resolved, _, cacheBound⟩ := recoveryCache_exact D d adv k sample
  let extractCharge := (rowsFromCache events cache).2
  have extractBound : extractCharge ≤ 7600 * k := cacheBound
  obtain ⟨c, rowsResolved, _⟩ := recoveryRows_exact D adv d k events sample
  have rowsExact : rowsFromCache events cache = (rows, extractCharge) := by
    have cacheResolved : recoveryRows extractSharedPoseidon2 D events sample.2 runs =
        .ok (rowsFromCache events cache) := by
      simp only [recoveryRows, resolved, bind_ok, runs]
    have same := Result.ok_injective (cacheResolved.symm.trans rowsResolved)
    have left : (rowsFromCache events cache).1 = rows := congrArg Prod.fst same
    exact Prod.ext left rfl
  let checked := eval R0P.poseidonPermutation (scan rows)
  let charge := own + poolCharge sp (poolRows steps) + extractCharge + checked.1.length
  have runCount : runs.length = k := AspisE2E.F16HostParam.shadow_length _ _ adv sample.1 k [] [] []
  have rowCount : rows.length ≤ (events.filterMap depositRow).length + runs.length := by
    unfold rows selectedRows
    simp only [List.length_append]
    exact Nat.add_le_add_left (List.length_filterMap_le ..) _
  have scanBound : checked.1.length ≤ 11 * rows.length := scan_count _ _
  obtain ⟨fieldView, projection, _⟩ := full_implies_eight2 chunks
  have pool := poolCharge_bound sp (poolRows steps) fieldView projection
  obtain ⟨sound, covers⟩ := scan_correct rows
  refine ⟨checked.2, charge, ?_, ?_, sound, ?_⟩
  · simp only [find, resolved, bind_ok, findFromCache, rowsExact]
    rfl
  · change own + poolCharge sp (poolRows steps) + extractCharge + checked.1.length ≤ Q_P + 7686 * K
    omega
  · intro target deposits
    exact covers _ _
      (fun _ mem => selected_notes_cover_of_deposits D d adv k target events sample.1 sample.2 contract deposits mem)
      (fun _ mem => selectedKeys_cover D d adv k target events sample.1 sample.2 contract mem)

/-- Produce the original tape with the same SHA ghost replay, then run
the combined counted search once. -/
def replayAndFind (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (events : List LedgerEvent) (coins : GSConcreteByteDecoderBank.RawCoins)
    {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V) (own : Nat) :
    Program Bytes State (Result (RecoveryHits × Nat)) :=
  let model := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
  AspisV8R19.OracleProgramOps.bind (replay model adv k [] [] []) fun rows =>
    .done (find D events coins rows steps own)

theorem replayAndFind_shared (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (events : List LedgerEvent) (sample : CampaignSample)
    (dc : DataCells) (lc : LamportCells) {V : Type} (steps : PoolSteps (oracleSpec dc lc sample.1) V)
    (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (poolBound : (poolRows steps).length ≤ K) (depositBound : (events.filterMap depositRow).length ≤ K)
    (verifierBound : k ≤ K)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (chunks : poolChunksM31_12)
    (budget : ∀ W : EntryContext → Program Bytes State Bool, ownReads W id adv sample.1 k [] [] ≤ Q) :
    let run := eval sample.1 (replayAndFind D d adv k events sample.2 steps own)
    run.1.length ≤ Q + 2696 * k ∧
    ∃ (out : RecoveryHits) (charge : Nat), run.2 = .ok (out, charge) ∧
      charge ≤ Q_P + 7686 * K ∧ Sound out ∧
      (∀ target : (Bytes → State) → List LedgerEvent,
        (∀ e ∈ target sample.1, ∀ row, depositRow e = some row → row ∈ events.filterMap depositRow) →
        Covers (target sample.1) (extWOf D d adv k target sample.1 sample.2) out) := by
  simp only [replayAndFind, eval_bind, eval, List.append_nil]
  refine ⟨replay_campaign_query_bound D d contract adv sample.1 k Q budget, ?_⟩
  rw [replay_campaign D d contract adv sample.1 k]
  exact find_shared D d adv k events sample dc lc steps own Q_P K ownBound poolBound depositBound verifierBound
    contract chunks

def FindsZero {Ω : Type} (run : Ω → Result (RecoveryHits × Nat)) (ω : Ω) : Prop :=
  ∃ out charge p, run ω = .ok (out, charge) ∧ out.zero = some p

def FindsNoteOrOwnerCollision {Ω : Type} (run : Ω → Result (RecoveryHits × Nat)) (ω : Ω) : Prop :=
  ∃ out charge, run ω = .ok (out, charge) ∧
    ((∃ p, out.note = some p) ∨ (∃ p, out.owner = some p))

/-- Apply the numerical mass bounds of the two actual finder events.
The counted execution supplies their validity and the original
ledger-event inclusions for every target of the same sample. -/
theorem finder_event_mass_le {Ω : Type} (prob : (Ω → Prop) → ℚ)
    (run : Ω → Result (RecoveryHits × Nat)) (maxQueries : Nat)
    (targets : Ω → List (List LedgerEvent × (Nat → Option SpendWitness)))
    (subadd : ProbSubadditive prob)
    (checked : ∀ ω, ∃ out charge, run ω = .ok (out, charge) ∧ charge ≤ maxQueries ∧ Sound out ∧
      ∀ target ∈ targets ω, Covers target.1 target.2 out)
    (zeroMass : prob (FindsZero run) ≤ epsZeroPreimage maxQueries)
    (collisionMass : prob (FindsNoteOrOwnerCollision run) ≤ epsP2Coll maxQueries) :
    NoteCommitmentZeroPreimageBound prob maxQueries epsZeroPreimage (FindsZero run) ∧
    Poseidon2CR3Bound prob maxQueries epsP2Coll (FindsNoteOrOwnerCollision run) ∧
    prob (fun ω => ∃ target ∈ targets ω,
      SeqNoteCommitmentZeroPreimage target.1 target.2 ∨
        SeqNoteCommitmentCollision target.1 target.2 ∨ SeqOwnerKeyCollision target.1 target.2) ≤
      epsZeroPreimage maxQueries + epsP2Coll maxQueries := by
  refine ⟨⟨subadd.1, ?_, zeroMass⟩, ⟨subadd.1, ?_, collisionMass⟩, ?_⟩
  · rintro ω ⟨out, charge, p, found, zero⟩
    obtain ⟨checkedOut, checkedCharge, ran, _, sound, _⟩ := checked ω
    have same : checkedOut = out := congrArg Prod.fst (Result.ok_injective (ran.symm.trans found))
    rw [same] at sound
    exact ⟨p, sound.zero p zero⟩
  · rintro ω ⟨out, charge, found, collision⟩
    obtain ⟨checkedOut, checkedCharge, ran, _, sound, _⟩ := checked ω
    have same : checkedOut = out := congrArg Prod.fst (Result.ok_injective (ran.symm.trans found))
    rw [same] at sound
    rcases collision with ⟨p, note⟩ | ⟨p, owner⟩
    · obtain ⟨different, equal⟩ := sound.note p note
      exact Or.inr (Or.inl ⟨p.1, p.2, different, equal⟩)
    · obtain ⟨different, equal⟩ := sound.owner p owner
      exact Or.inr (Or.inr ⟨p.1, p.2, different, equal⟩)
  · have inclusion (ω : Ω) (bad : ∃ target ∈ targets ω,
        SeqNoteCommitmentZeroPreimage target.1 target.2 ∨
          SeqNoteCommitmentCollision target.1 target.2 ∨ SeqOwnerKeyCollision target.1 target.2) :
        FindsZero run ω ∨ FindsNoteOrOwnerCollision run ω := by
      obtain ⟨out, charge, ran, _, _, coverage⟩ := checked ω
      obtain ⟨target, member, event⟩ := bad
      have covers := coverage target member
      rcases event with zero | note | owner
      · obtain ⟨p, found⟩ := covers.zero zero
        exact Or.inl ⟨out, charge, p, ran, found⟩
      · exact Or.inr ⟨out, charge, ran, Or.inl (covers.note note)⟩
      · exact Or.inr ⟨out, charge, ran, Or.inr (covers.owner owner)⟩
    exact (subadd.1 _ _ inclusion).trans
      ((subadd.2 _ _).trans (add_le_add zeroMass collisionMass))

#print axioms finder_event_mass_le
#print axioms replayAndFind_shared
#print axioms find_shared

end AspisE2E.PortH.G1.SharedRecovery
