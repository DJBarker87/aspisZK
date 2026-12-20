import E2EPortHG1MorningCountedExtraction
import E2EPortHG1MorningExtractorReuse
import E2EPortHG1MorningZeroSelection
import E2EPortHNightStreamCost
import E2EPortHG1MorningNoteOwnerCollision

/-! Resolve, charge and search the same zero-preimage campaign rows.
Pool invocations are the supplied ordered occurrence stream. -/

set_option autoImplicit false

noncomputable section

namespace AspisE2E.PortH.G1.CountedExtraction

open Aeneas Aeneas.Std AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.CausalFirstHitUnionBound
open AspisRefine.Stage2 AspisRefine.Payment
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.ExtractorCost AspisE2E.Close AspisE2E.CostK AspisE2E.OracleRow AspisE2E.PoolCostF
open AspisE2E.CampaignConservation AspisE2E.UtxoConservation
open AspisE2E.PortH.G1.ZeroRecovery AspisE2E.PortH.Night.Cost
open AspisContracts.CoreSliceIteratorModel
open AspisE2E.PortH.G1.NoteOwnerCollision

attribute [local irreducible] extractShared extractP GSByteJointSpendExtractor.extract
  R0P.poseidonPermutation extCount

private def chargedRow (runExtractor : SpendInstance → Option SpendRelation.Wspend × Nat) :
    Option SpendInstance → Option NoteRow × Nat
  | none => (none, 0)
  | some s =>
      let run := runExtractor s
      (run.1.map fun w => (.terminal 0 s.pub, some (toSW w)), run.2)

private theorem chargedRow_exact (runExtractor : SpendInstance → Option SpendRelation.Wspend × Nat)
    (agrees : ∀ s, (runExtractor s).1 = instanceOutcome (some s))
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (coins : GSConcreteByteDecoderBank.RawCoins) (r : CampaignSubmission)
    (input : Option SpendInstance) (matched : InstanceMatches D d coins r input) :
    (chargedRow runExtractor input).1 = extractedRow D d coins r := by
  cases reply : r.reply
  · have absent := matched.2 reply
    simp only [absent, chargedRow, extractedRow, reply, Bool.false_eq_true, ite_false]
  · obtain ⟨outcome, parse⟩ := matched.1 reply
    cases input with
    | none =>
        have noOutput : extractOut D d r coins = none := outcome.symm
        simp only [chargedRow, extractedRow, reply, ite_true, noOutput]
    | some s =>
        have publicEq := parse s rfl
        have witness : (runExtractor s).1 = extractOut D d r coins :=
          (agrees s).trans outcome
        simp only [chargedRow, extractedRow, reply, ite_true, witness, publicEq]
        cases extractOut D d r coins <;> rfl

private theorem chargedRows_exact (runExtractor : SpendInstance → Option SpendRelation.Wspend × Nat)
    (agrees : ∀ s, (runExtractor s).1 = instanceOutcome (some s))
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (coins : GSConcreteByteDecoderBank.RawCoins) {runs : List CampaignSubmission}
    {inputs : List (Option SpendInstance)}
    (matched : List.Forall₂ (InstanceMatches D d coins) runs inputs) :
    (inputs.map (chargedRow runExtractor)).filterMap Prod.fst = runs.filterMap (extractedRow D d coins) := by
  induction matched with
  | nil => rfl
  | cons row tail ih =>
      simp only [List.map_cons, List.filterMap_cons, chargedRow_exact _ agrees _ _ _ _ _ row, ih]

private theorem chargedRows_bound (runExtractor : SpendInstance → Option SpendRelation.Wspend × Nat)
    (bound : ∀ s, (runExtractor s).2 ≤ 7600) (inputs : List (Option SpendInstance)) :
    ((inputs.map (chargedRow runExtractor)).map Prod.snd).sum ≤ 7600 * inputs.length := by
  induction inputs with
  | nil => exact Nat.zero_le _
  | cons input tail ih =>
      have charge : (chargedRow runExtractor input).2 ≤ 7600 := by
        cases input with
        | none => exact Nat.zero_le _
        | some s => exact bound s
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

def poolCharge (sp : TerminalSpec) (rows : List (ReturnedPool sp)) : Nat :=
  (rows.map fun p => invocationCount sp p.env p.submission).sum

theorem poolCharge_bound (sp : TerminalSpec) (rows : List (ReturnedPool sp))
    (view : FieldView2) (proj : FieldProjection2 view) :
    poolCharge sp rows ≤ 64 * rows.length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row tail ih =>
      have charge := (invocationCount_spec sp row.env view proj row.submission).2
      simp only [poolCharge, List.map_cons, List.sum_cons, List.length_cons] at *
      omega

abbrev RecoveryCache := List (Option NoteRow × Nat)

/-- Keep the outcome and count at every verifier position. It is the same
counted extraction used by the shared finder. -/
def recoveryCache (runExtractor : SpendInstance → Option SpendRelation.Wspend × Nat)
    (D : LiteralByteProtocol.Decoder) (coins : GSConcreteByteDecoderBank.RawCoins)
    (runs : List CampaignSubmission) : Result RecoveryCache := do
  let inputs ← acceptedInstances D coins runs
  .ok (inputs.map (chargedRow runExtractor))

def rowsFromCache (events : List LedgerEvent) (charged : RecoveryCache) : List NoteRow × Nat :=
  (events.filterMap depositRow ++ charged.filterMap Prod.fst, (charged.map Prod.snd).sum)

/-- Resolve the same verifier tape once for every recovery routine. -/
def recoveryRows (runExtractor : SpendInstance → Option SpendRelation.Wspend × Nat)
    (D : LiteralByteProtocol.Decoder) (events : List LedgerEvent)
    (coins : GSConcreteByteDecoderBank.RawCoins) (runs : List CampaignSubmission) :
    Result (List NoteRow × Nat) := do
  let charged ← recoveryCache runExtractor D coins runs
  .ok (rowsFromCache events charged)

/-- Use the provided verifier tape and deposit events for the counted scan. -/
def findZeroFromRows (runExtractor : SpendInstance → Option SpendRelation.Wspend × Nat)
    (D : LiteralByteProtocol.Decoder) (events : List LedgerEvent)
    (coins : GSConcreteByteDecoderBank.RawCoins) (runs : List CampaignSubmission)
    {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V) (own : Nat) :
    Result (Option NotePreimage × Nat) := do
  let (rows, extractCharge) ← recoveryRows runExtractor D events coins runs
  let scanned := eval R0P.poseidonPermutation (recover (selectedEvents rows) (selectedWitness rows))
  .ok (scanned.2, own + poolCharge sp (poolRows steps) + extractCharge + scanned.1.length)

/-- Read the verifier tape on the same sample as the candidate deposits and coins. -/
def findZeroWithCharge (runExtractor : SpendInstance → Option SpendRelation.Wspend × Nat)
    (D : LiteralByteProtocol.Decoder) (adv : Adversary Bytes State EntryContext)
    (d : Input) (k : Nat) (events : (Bytes → State) → List LedgerEvent)
    (sample : CampaignSample) {sp : TerminalSpec} {V : Type}
    (steps : PoolSteps sp V) (own : Nat) : Result (Option NotePreimage × Nat) :=
  findZeroFromRows runExtractor D (events sample.1) sample.2 (campaignRunsV D d adv k sample.1) steps own

/-- Charge the shared deposit candidates, verifier rows and Pool rows once.
Every target ledger whose deposit rows are covered uses the same finder. -/
private theorem findZeroWithCharge_for_deposits (runExtractor : SpendInstance → Option SpendRelation.Wspend × Nat)
    (agrees : ∀ s, (runExtractor s).1 = instanceOutcome (some s))
    (extractBound : ∀ s, (runExtractor s).2 ≤ 7600)
    (D : LiteralByteProtocol.Decoder) (adv : Adversary Bytes State EntryContext)
    (d : Input) (k : Nat) (events : (Bytes → State) → List LedgerEvent)
    (sample : CampaignSample) (dc : DataCells) (lc : LamportCells)
    {V : Type} (steps : PoolSteps (oracleSpec dc lc sample.1) V)
    (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (poolBound : (poolRows steps).length ≤ K) (depositBound : ((events sample.1).filterMap depositRow).length ≤ K)
    (verifierBound : k ≤ K)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (chunks : poolChunksM31_12) :
    ∃ out charge, findZeroWithCharge runExtractor D adv d k events sample steps own = .ok (out, charge) ∧
      ExtractorPoseidon2QueryCostBound_HVZK Q_P K charge ∧
      (∀ p, out = some p → p.commit = zeroDigest) ∧
      (∀ target : (Bytes → State) → List LedgerEvent,
        (∀ e ∈ target sample.1, ∀ row, depositRow e = some row →
          row ∈ (events sample.1).filterMap depositRow) →
        SeqNoteCommitmentZeroPreimage (target sample.1) (extWOf D d adv k target sample.1 sample.2) →
        ∃ p, out = some p) := by
  let runs := campaignRunsV D d adv k sample.1
  let sp := oracleSpec dc lc sample.1
  obtain ⟨inputs, ran, matched, _⟩ := campaignAcceptedInstances_exact D d adv k sample.1 sample.2
  let charged := inputs.map (chargedRow runExtractor)
  let rows := (events sample.1).filterMap depositRow ++ charged.filterMap Prod.fst
  have same : rows = selectedRows D d sample.2 (events sample.1) runs := by
    unfold rows charged selectedRows
    rw [chargedRows_exact _ agrees D d sample.2 matched]
  let scan := eval R0P.poseidonPermutation (recover (selectedEvents rows) (selectedWitness rows))
  let charge := own + poolCharge sp (poolRows steps) + (charged.map Prod.snd).sum + scan.1.length
  have extractor := chargedRows_bound _ extractBound inputs
  have inputLength : inputs.length = runs.length := matched.length_eq.symm
  change (charged.map Prod.snd).sum ≤ 7600 * inputs.length at extractor
  obtain ⟨fieldView, projection, _⟩ := full_implies_eight2 chunks
  have pool := poolCharge_bound sp (poolRows steps) fieldView projection
  have scanBound : scan.1.length ≤ 10 * ((events sample.1).filterMap depositRow |>.length) +
      10 * runs.length := by
    change (eval R0P.poseidonPermutation (recover (selectedEvents rows) (selectedWitness rows))).1.length ≤ _
    refine (recover_count _ _ _).trans ?_
    rw [same]
    simp only [selectedEvents, selectedRows, List.length_map, List.length_append]
    have selected := List.length_filterMap_le
      (f := extractedRow D d sample.2) (l := runs)
    omega
  refine ⟨scan.2, charge, ?_, ?_, ?_, ?_⟩
  · simp only [findZeroWithCharge, findZeroFromRows, recoveryRows, recoveryCache, rowsFromCache, ran, bind_ok, scan, rows, charged, charge, sp]
    rfl
  · change own + poolCharge sp (poolRows steps) + (charged.map Prod.snd).sum + scan.1.length ≤ Q_P + 8064 * K
    have runCount : runs.length = k :=
      AspisE2E.F16HostParam.shadow_length _ _ adv sample.1 k [] [] []
    have num : runs.length ≤ K := runCount.le.trans verifierBound
    omega
  · intro p found
    have recovered := recover_on_sample (fun _ => selectedEvents rows) (fun _ => selectedWitness rows) sample
    exact (recovered.1 p found).2
  · intro target deposits zero
    obtain ⟨p, member, isZero⟩ := zero
    have covered :=
      selected_notes_cover_of_deposits D d adv k target (events sample.1) sample.1 sample.2 contract
        deposits member
    have targetZero : SeqNoteCommitmentZeroPreimage (selectedEvents rows) (selectedWitness rows) := by
      rw [same]
      exact ⟨p, covered, isZero⟩
    exact (recover_on_sample (fun _ => selectedEvents rows) (fun _ => selectedWitness rows) sample).2.1.mp
      targetZero

/-- For one projected ledger at the common cap, the counted extractor and
zero-preimage search fit the original scalar bound together with the
adversary's supplied count and the supplied Pool occurrence stream. -/
theorem findZeroWithCharge_of_matching (runExtractor : SpendInstance → Option SpendRelation.Wspend × Nat)
    (agrees : ∀ s, (runExtractor s).1 = instanceOutcome (some s))
    (extractBound : ∀ s, (runExtractor s).2 ≤ 7600)
    (D : LiteralByteProtocol.Decoder) (adv : Adversary Bytes State EntryContext)
    (d : Input) (k : Nat) (events : (Bytes → State) → List LedgerEvent)
    (sample : CampaignSample) (dc : DataCells) (lc : LamportCells)
    {V : Type} (steps : PoolSteps (oracleSpec dc lc sample.1) V)
    (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (poolBound : (poolRows steps).length ≤ K) (ledgerBound : (events sample.1).length ≤ K)
    (verifierBound : k ≤ K)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (chunks : poolChunksM31_12) :
    ∃ out charge, findZeroWithCharge runExtractor D adv d k events sample steps own = .ok (out, charge) ∧
      ExtractorPoseidon2QueryCostBound_HVZK Q_P K charge ∧
      (∀ p, out = some p → p.commit = zeroDigest) ∧
      (SeqNoteCommitmentZeroPreimage (events sample.1) (extWOf D d adv k events sample.1 sample.2) →
        ∃ p, out = some p) := by
  have depositBound := (List.length_filterMap_le (f := depositRow) (l := events sample.1)).trans ledgerBound
  obtain ⟨out, charge, ran, cost, correct, covers⟩ :=
    findZeroWithCharge_for_deposits runExtractor agrees extractBound D adv d k events sample dc lc
      steps own Q_P K ownBound poolBound depositBound verifierBound contract chunks
  exact ⟨out, charge, ran, cost, correct,
    covers events (fun e mem row matched => List.mem_filterMap.mpr ⟨e, mem, matched⟩)⟩

private theorem extractorAgreement (s : SpendInstance) :
    (extractSharedPoseidon2 s).1 = instanceOutcome (some s) :=
  (extractSharedPoseidon2_matches s).trans
    ((instanceExtract_eq s).symm.trans (instanceOutcome_some s).symm)

/-- The stored witness, including a missing extraction, for this
particular ordered verifier row. Rejected rows always store none. -/
def CacheMatches (D : LiteralByteProtocol.Decoder) (d : Input)
    (coins : GSConcreteByteDecoderBank.RawCoins) (r : CampaignSubmission)
    (entry : Option NoteRow × Nat) : Prop :=
  entry.1.bind Prod.snd = if r.reply then (extractOut D d r coins).map toSW else none

private theorem chargedWitness_exact (D : LiteralByteProtocol.Decoder) (d : Input)
    (coins : GSConcreteByteDecoderBank.RawCoins) (r : CampaignSubmission)
    (input : Option SpendInstance) (matched : InstanceMatches D d coins r input) :
    CacheMatches D d coins r (chargedRow extractSharedPoseidon2 input) := by
  unfold CacheMatches
  cases reply : r.reply
  · have absent := matched.2 reply
    simp only [reply, Bool.false_eq_true, ite_false, absent, chargedRow, Option.bind_none]
  · have witness := (matched.1 reply).1
    cases input with
    | none =>
        have noOutput : extractOut D d r coins = none := witness.symm
        simp only [reply, ite_true, noOutput, chargedRow, Option.bind_none, Option.map_none]
    | some s =>
        have outcome : (extractSharedPoseidon2 s).1 = extractOut D d r coins :=
          (extractorAgreement s).trans witness
        simp only [reply, ite_true, chargedRow, outcome]
        cases extractOut D d r coins <;> rfl

private theorem mapCache_exact (D : LiteralByteProtocol.Decoder) (d : Input)
    (coins : GSConcreteByteDecoderBank.RawCoins) {runs : List CampaignSubmission}
    {inputs : List (Option SpendInstance)}
    (matched : List.Forall₂ (InstanceMatches D d coins) runs inputs) :
    List.Forall₂ (CacheMatches D d coins) runs (inputs.map (chargedRow extractSharedPoseidon2)) := by
  induction matched with
  | nil => exact .nil
  | cons row tail ih => exact .cons (chargedWitness_exact D d coins _ _ row) ih

theorem recoveryCache_exact (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (sample : CampaignSample) :
    let runs := campaignRunsV D d adv k sample.1
    ∃ cache, recoveryCache extractSharedPoseidon2 D sample.2 runs = .ok cache ∧
      List.Forall₂ (CacheMatches D d sample.2) runs cache ∧
      (cache.map Prod.snd).sum ≤ 7600 * k := by
  let runs := campaignRunsV D d adv k sample.1
  obtain ⟨inputs, ran, matched, _⟩ := campaignAcceptedInstances_exact D d adv k sample.1 sample.2
  have runCount : runs.length = k := AspisE2E.F16HostParam.shadow_length _ _ adv sample.1 k [] [] []
  have count : inputs.length = k := matched.length_eq.symm.trans runCount
  refine ⟨inputs.map (chargedRow extractSharedPoseidon2), ?_, mapCache_exact D d sample.2 matched, ?_⟩
  · simp only [recoveryCache, ran, bind_ok, runs]
  · exact (chargedRows_bound _ extractSharedPoseidon2_count inputs).trans (Nat.mul_le_mul_left 7600 count.le)

/-- Resolve the actual accepted inputs once. The returned count pays
for the same list of notes used by any subsequent recovery scan. -/
theorem recoveryRows_exact
    (D : LiteralByteProtocol.Decoder) (adv : Adversary Bytes State EntryContext)
    (d : Input) (k : Nat) (events : List LedgerEvent) (sample : CampaignSample) :
    let runs := campaignRunsV D d adv k sample.1
    ∃ charge, recoveryRows extractSharedPoseidon2 D events sample.2 runs =
      .ok (selectedRows D d sample.2 events runs, charge) ∧ charge ≤ 7600 * k := by
  let runs := campaignRunsV D d adv k sample.1
  obtain ⟨inputs, ran, matched, _⟩ := campaignAcceptedInstances_exact D d adv k sample.1 sample.2
  have outcome := chargedRows_exact _ extractorAgreement D d sample.2 matched
  have stageBound := chargedRows_bound _ extractSharedPoseidon2_count inputs
  have runCount : runs.length = k := AspisE2E.F16HostParam.shadow_length _ _ adv sample.1 k [] [] []
  have count : inputs.length = k := matched.length_eq.symm.trans runCount
  refine ⟨((inputs.map (chargedRow extractSharedPoseidon2)).map Prod.snd).sum, ?_, ?_⟩
  · simp only [recoveryRows, recoveryCache, rowsFromCache, ran, bind_ok, selectedRows, outcome, runs]
  · exact stageBound.trans (Nat.mul_le_mul_left 7600 count.le)

theorem findZeroWithCharge_campaign
    (D : LiteralByteProtocol.Decoder) (adv : Adversary Bytes State EntryContext)
    (d : Input) (k : Nat) (events : (Bytes → State) → List LedgerEvent)
    (sample : CampaignSample) (dc : DataCells) (lc : LamportCells)
    {V : Type} (steps : PoolSteps (oracleSpec dc lc sample.1) V)
    (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (poolBound : (poolRows steps).length ≤ K) (ledgerBound : (events sample.1).length ≤ K)
    (verifierBound : k ≤ K)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (chunks : poolChunksM31_12) :
    ∃ out charge, findZeroWithCharge extractSharedPoseidon2 D adv d k events sample steps own = .ok (out, charge) ∧
      ExtractorPoseidon2QueryCostBound_HVZK Q_P K charge ∧
      (∀ p, out = some p → p.commit = zeroDigest) ∧
      (SeqNoteCommitmentZeroPreimage (events sample.1) (extWOf D d adv k events sample.1 sample.2) →
        ∃ p, out = some p) :=
  findZeroWithCharge_of_matching extractSharedPoseidon2 extractorAgreement extractSharedPoseidon2_count
    D adv d k events sample dc lc steps own Q_P K ownBound poolBound ledgerBound verifierBound contract chunks

theorem findZeroWithCharge_shared_deposits
    (D : LiteralByteProtocol.Decoder) (adv : Adversary Bytes State EntryContext)
    (d : Input) (k : Nat) (events : (Bytes → State) → List LedgerEvent)
    (sample : CampaignSample) (dc : DataCells) (lc : LamportCells)
    {V : Type} (steps : PoolSteps (oracleSpec dc lc sample.1) V)
    (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (poolBound : (poolRows steps).length ≤ K) (depositBound : ((events sample.1).filterMap depositRow).length ≤ K)
    (verifierBound : k ≤ K)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (chunks : poolChunksM31_12) :
    ∃ out charge, findZeroWithCharge extractSharedPoseidon2 D adv d k events sample steps own = .ok (out, charge) ∧
      ExtractorPoseidon2QueryCostBound_HVZK Q_P K charge ∧
      (∀ p, out = some p → p.commit = zeroDigest) ∧
      (∀ target : (Bytes → State) → List LedgerEvent,
        (∀ e ∈ target sample.1, ∀ row, depositRow e = some row →
          row ∈ (events sample.1).filterMap depositRow) →
        SeqNoteCommitmentZeroPreimage (target sample.1) (extWOf D d adv k target sample.1 sample.2) →
        ∃ p, out = some p) :=
  findZeroWithCharge_for_deposits extractSharedPoseidon2 extractorAgreement extractSharedPoseidon2_count
    D adv d k events sample dc lc steps own Q_P K ownBound poolBound depositBound verifierBound contract chunks

abbrev NoteOwnerHits :=
  Option (NotePreimage × NotePreimage) × Option (DigestM31 × DigestM31)

private def scanNoteOwner (rows : List NoteRow) : QueryProgram NoteOwnerHits :=
  AspisV8R19.OracleProgramOps.bind (collectSelectedNotes rows) fun notes =>
    recoverCollisions notes (selectedKeys rows)

private theorem scanNoteOwner_count (perm : PermState → PermState) (rows : List NoteRow) :
    (eval perm (scanNoteOwner rows)).1.length ≤ 11 * rows.length := by
  have notes := collectSelectedNotes_bound perm rows
  have keys := selectedKeys_length rows
  simp only [scanNoteOwner, AspisV8R19.OracleProgramOps.eval_bind, List.length_append, recoverCollisions_count]
  omega

/-- Run the concrete extractor once and recover note and owner collisions
from the shared deposit and extracted preimage lists. -/
def findNoteOwnerFromRows (D : LiteralByteProtocol.Decoder) (events : List LedgerEvent)
    (coins : GSConcreteByteDecoderBank.RawCoins) (runs : List CampaignSubmission)
    {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V) (own : Nat) : Result (NoteOwnerHits × Nat) := do
  let (rows, extractCharge) ← recoveryRows extractSharedPoseidon2 D events coins runs
  let scanned := eval R0P.poseidonPermutation (scanNoteOwner rows)
  .ok (scanned.2, own + poolCharge sp (poolRows steps) + extractCharge + scanned.1.length)

/-- One shared candidate scan covers the original note and owner-key
collision events of every target ledger whose deposit rows are included. -/
theorem findNoteOwner_shared_deposits
    (D : LiteralByteProtocol.Decoder) (adv : Adversary Bytes State EntryContext)
    (d : Input) (k : Nat) (events : (Bytes → State) → List LedgerEvent)
    (sample : CampaignSample) (dc : DataCells) (lc : LamportCells)
    {V : Type} (steps : PoolSteps (oracleSpec dc lc sample.1) V)
    (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (poolBound : (poolRows steps).length ≤ K) (depositBound : ((events sample.1).filterMap depositRow).length ≤ K)
    (verifierBound : k ≤ K)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (chunks : poolChunksM31_12) :
    ∃ (out : NoteOwnerHits) (charge : Nat),
      findNoteOwnerFromRows D (events sample.1) sample.2 (campaignRunsV D d adv k sample.1) steps own =
        .ok (out, charge) ∧
      charge ≤ Q_P + 7686 * K ∧
      (∀ p, out.1 = some p → DifferentNote p.1 p.2 ∧ p.1.commit = p.2.commit) ∧
      (∀ p, out.2 = some p → p.1 ≠ p.2 ∧ ownerKey p.1 = ownerKey p.2) ∧
      (∀ target : (Bytes → State) → List LedgerEvent,
        (∀ e ∈ target sample.1, ∀ row, depositRow e = some row →
          row ∈ (events sample.1).filterMap depositRow) →
        (SeqNoteCommitmentCollision (target sample.1) (extWOf D d adv k target sample.1 sample.2) →
          ∃ p, out.1 = some p) ∧
        (SeqOwnerKeyCollision (target sample.1) (extWOf D d adv k target sample.1 sample.2) →
          ∃ p, out.2 = some p)) := by
  let runs := campaignRunsV D d adv k sample.1
  let rows := selectedRows D d sample.2 (events sample.1) runs
  let sp := oracleSpec dc lc sample.1
  obtain ⟨inputs, ran, matched, _⟩ := campaignAcceptedInstances_exact D d adv k sample.1 sample.2
  let charged := inputs.map (chargedRow extractSharedPoseidon2)
  have same : (events sample.1).filterMap depositRow ++ charged.filterMap Prod.fst = rows := by
    unfold rows charged selectedRows
    rw [chargedRows_exact _ extractorAgreement D d sample.2 matched]
  let scan := eval R0P.poseidonPermutation (scanNoteOwner rows)
  let charge := own + poolCharge sp (poolRows steps) + (charged.map Prod.snd).sum + scan.1.length
  have extractor := chargedRows_bound _ extractSharedPoseidon2_count inputs
  have inputLength : inputs.length = runs.length := matched.length_eq.symm
  have runCount : runs.length = k := AspisE2E.F16HostParam.shadow_length _ _ adv sample.1 k [] [] []
  obtain ⟨fieldView, projection, _⟩ := full_implies_eight2 chunks
  have pool := poolCharge_bound sp (poolRows steps) fieldView projection
  have rowCount : rows.length ≤ ((events sample.1).filterMap depositRow).length + runs.length := by
    unfold rows selectedRows
    simp only [List.length_append]
    exact Nat.add_le_add_left (List.length_filterMap_le ..) _
  have cost := scanNoteOwner_count R0P.poseidonPermutation rows
  let notes := (eval R0P.poseidonPermutation (collectSelectedNotes rows)).2
  let keys := selectedKeys rows
  have outcome : scan.2 = (eval R0P.poseidonPermutation (recoverCollisions notes keys)).2 := by
    simp only [scan, scanNoteOwner, AspisV8R19.OracleProgramOps.eval_bind, notes, keys]
  have hits := recoverCollisions_correct notes keys
  change
    (∀ p, (eval R0P.poseidonPermutation (recoverCollisions notes keys)).2.1 = some p → _) ∧
    _ at hits
  refine ⟨scan.2, charge, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [findNoteOwnerFromRows, recoveryRows, recoveryCache, rowsFromCache, ran, bind_ok, scan, charged, charge, sp, same]
    rfl
  · change own + poolCharge sp (poolRows steps) + (charged.map Prod.snd).sum + scan.1.length ≤ Q_P + 7686 * K
    change (charged.map Prod.snd).sum ≤ 7600 * inputs.length at extractor
    change scan.1.length ≤ 11 * rows.length at cost
    omega
  · intro p found
    exact (hits.1 p (congrArg Prod.fst outcome ▸ found)).2.2
  · intro p found
    exact (hits.2.2.1 p (congrArg Prod.snd outcome ▸ found)).2.2
  · intro target covered
    have note (p : NotePreimage)
        (member : p ∈ seqNotePreimages (target sample.1) (extWOf D d adv k target sample.1 sample.2)) :
        p ∈ notes :=
      collectSelectedNotes_cover rows
        (selected_notes_cover_of_deposits D d adv k target (events sample.1) sample.1 sample.2 contract covered member)
    have key (sk : DigestM31)
        (member : sk ∈ seqSpendSks (target sample.1) (extWOf D d adv k target sample.1 sample.2)) :
        sk ∈ keys :=
      selectedKeys_cover D d adv k target (events sample.1) sample.1 sample.2 contract member
    constructor
    · rintro ⟨p, mp, q, mq, different, equal⟩
      rw [outcome]
      exact hits.2.1 ⟨p, note p mp, q, note q mq, different, equal⟩
    · rintro ⟨p, mp, q, mq, different, equal⟩
      rw [outcome]
      exact hits.2.2.2 ⟨p, key p mp, q, key q mq, different, equal⟩

#print axioms recoveryCache_exact
#print axioms recoveryRows_exact
#print axioms findNoteOwner_shared_deposits
#print axioms findZeroWithCharge_shared_deposits
#print axioms findZeroWithCharge_of_matching
#print axioms findZeroWithCharge_campaign

end AspisE2E.PortH.G1.CountedExtraction
