import E2EClose
import E2EPortHG1MorningZeroRecovery

/-! A finite enumeration of the witnesses used by the sequence zero-preimage
event. It preserves event inclusion without algorithmic use of the ledger
projection's classical selection. -/

set_option autoImplicit false

namespace AspisE2E.PortH.G1.ZeroRecovery

open Aeneas Aeneas.Std AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.CausalFirstHitUnionBound AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5 AspisBlitzRustEmb
open AspisRefine.Payment AspisRefine.Stage2
open AspisE2E.Close AspisE2E.CostK AspisE2E.CampaignConservation AspisE2E.UtxoConservation
open AspisE2E.Verifier AspisE2E.NativeJoin

abbrev CampaignSubmission := Submission Bytes State EntryContext Bool
abbrev NoteRow := LedgerEvent × Option SpendWitness

def depositRow : LedgerEvent → Option NoteRow
  | e@(.deposit _ _ _ _ _) => some (e, none)
  | _ => none

/-- There is at most one row per submission. Lane zero is an unused field
of the terminal carrier here. The note list uses its variant and asset. -/
noncomputable def extractedRow (D : LiteralByteProtocol.Decoder) (d : Input)
    (coins : GSConcreteByteDecoderBank.RawCoins) (r : CampaignSubmission) : Option NoteRow :=
  if r.reply then
    match extractOut D d r coins,
        SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes with
    | some w, some pub => some (.terminal 0 pub, some (toSW w))
    | _, _ => none
  else none

noncomputable def selectedRows (D : LiteralByteProtocol.Decoder) (d : Input)
    (coins : GSConcreteByteDecoderBank.RawCoins) (events : List LedgerEvent)
    (runs : List CampaignSubmission) : List NoteRow :=
  events.filterMap depositRow ++ runs.filterMap (extractedRow D d coins)

def selectedEvents (rows : List NoteRow) : List LedgerEvent := rows.map Prod.fst

def selectedWitness (rows : List NoteRow) (i : Nat) : Option SpendWitness :=
  rows[i]?.bind Prod.snd

private def spendNotes (pub : R0P.Public M31) (w : SpendWitness)
    (owner : DigestM31) : List NotePreimage :=
  let input : NotePreimage := ⟨owner, w.inputValue, pub.assetId, w.salt⟩
  let change : NotePreimage := ⟨w.changeOwner, w.changeValue, pub.assetId, w.changeSalt⟩
  match pub.variant with
  | .privateTransfer => [input, ⟨w.recipientOwner, w.outputValue, pub.assetId, w.recipientSalt⟩, change]
  | .withdrawal => [input, change]

private def notesFor (event : Option LedgerEvent) (witness : Option SpendWitness) :
    List NotePreimage :=
  match event with
  | some (.deposit _ owner amount asset salt) => [⟨owner, amount, asset, salt⟩]
  | some (.terminal _ pub) =>
      match witness with
      | some w => spendNotes pub w (ownerKey w.sk)
      | none => []
  | _ => []

private theorem notesFor_terminal_agree {p q : R0P.Public M31} (left right : Fin 8)
    (w : SpendWitness) (agree : CoreAgree p q) :
    notesFor (some (.terminal left p)) (some w) =
      notesFor (some (.terminal right q)) (some w) := by
  simp only [notesFor, spendNotes]
  rw [agree.1, agree.2.2.2.1]

private theorem notesFor_mem_of_row {rows : List NoteRow} {row : NoteRow} {p : NotePreimage}
    (mem : row ∈ rows) (note : p ∈ notesFor (some row.1) row.2) :
    p ∈ seqNotePreimages (selectedEvents rows) (selectedWitness rows) := by
  obtain ⟨i, hi, atIndex⟩ := List.mem_iff_getElem.mp mem
  have rowAt : rows[i]? = some row := (List.getElem?_eq_getElem hi).trans (congrArg some atIndex)
  have iBound : i < (selectedEvents rows).length := by
    simpa only [selectedEvents, List.length_map] using hi
  have eventAt : (selectedEvents rows)[i]? = some row.1 := by
    simp only [selectedEvents, List.getElem?_map, rowAt, Option.map_some]
  have witnessAt : selectedWitness rows i = row.2 := by simp [selectedWitness, rowAt]
  change p ∈ (List.range (selectedEvents rows).length).flatMap
    (fun i => notesFor (selectedEvents rows)[i]? (selectedWitness rows i))
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr iBound, by rwa [eventAt, witnessAt]⟩

private theorem chosen_terminal_row (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (events : (Bytes → State) → List LedgerEvent)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    {i : Nat} {lane : Fin 8} {pub : R0P.Public M31} {w : SpendWitness}
    (eventAt : (events H)[i]? = some (.terminal lane pub))
    (witnessAt : extWOf D d adv k events H coins i = some w) :
    ∃ decoded,
      (.terminal 0 decoded, some w) ∈ (campaignRunsV D d adv k H).filterMap (extractedRow D d coins) ∧
      CoreAgree decoded pub := by
  classical
  unfold extWOf at witnessAt
  rw [eventAt] at witnessAt
  dsimp only at witnessAt
  split at witnessAt
  next found =>
    let r := Classical.choose found
    have serves := Classical.choose_spec found
    change r ∈ campaignRunsV D d adv k H ∧ Serves H pub r at serves
    obtain ⟨member, inputs, pubEq, submitted⟩ := serves
    change (extractOut D d r coins).map toSW = some w at witnessAt
    cases output : extractOut D d r coins with
    | none => simp [output] at witnessAt
    | some extracted =>
        have witnessEq : toSW extracted = w := by simpa only [output, Option.map_some, Option.some.injEq] using witnessAt
        obtain ⟨decoded, parsed, _⟩ := extractWords_some_valid _ _ coins extracted output
        obtain ⟨request, answer, encoded, carries, accepted⟩ := submitted
        have reached := stage2_entry_ok_rustVerdict_true D d contract H r.context answer accepted
        have image := reached.2.2
        have reply : r.reply = true := (campaignRunsV_reply D d adv k H r member).trans reached.1
        have agree := decoded_coreAgree H inputs r.context ⟨request, answer, encoded, carries, accepted⟩
          (callerImage d r.context) decoded image parsed
        refine ⟨decoded, List.mem_filterMap.mpr ⟨r, member, ?_⟩, pubEq ▸ agree⟩
        have publicBytes : SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes =
            some decoded := parsed
        simp only [extractedRow, reply, ite_true, output, publicBytes, witnessEq]
  next _ => simp at witnessAt

/-- Keep the original zero-preimage event. Each of its actual preimages
appears among the deposits and extracted submission rows. -/
theorem selected_notes_cover_of_deposits (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (events : (Bytes → State) → List LedgerEvent)
    (shared : List LedgerEvent) (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) {p : NotePreimage}
    (deposits : ∀ e ∈ events H, ∀ row, depositRow e = some row →
      row ∈ shared.filterMap depositRow)
    (note : p ∈ seqNotePreimages (events H) (extWOf D d adv k events H coins)) :
    let rows := selectedRows D d coins shared (campaignRunsV D d adv k H)
    p ∈ seqNotePreimages (selectedEvents rows) (selectedWitness rows) := by
  let rows := selectedRows D d coins shared (campaignRunsV D d adv k H)
  change p ∈ (List.range (events H).length).flatMap
    (fun i => notesFor (events H)[i]? (extWOf D d adv k events H coins i)) at note
  obtain ⟨i, inRange, localNote⟩ := List.mem_flatMap.mp note
  cases atEvent : (events H)[i]? with
  | none => simp [atEvent, notesFor] at localNote
  | some event =>
      cases event with
      | checkpoint => simp [atEvent, notesFor] at localNote
      | deposit lane owner amount asset salt =>
          let e : LedgerEvent := .deposit lane owner amount asset salt
          have member : e ∈ events H := List.mem_of_getElem? atEvent
          have target : (e, none) ∈ rows :=
            List.mem_append_left _ (deposits e member (e, none) rfl)
          exact notesFor_mem_of_row target (by simpa only [atEvent, notesFor, e] using localNote)
      | terminal lane pub =>
          cases atWitness : extWOf D d adv k events H coins i with
          | none => simp [atEvent, atWitness, notesFor] at localNote
          | some w =>
              obtain ⟨decoded, termRow, agree⟩ :=
                chosen_terminal_row D d adv k events H coins contract atEvent atWitness
              have target : (.terminal 0 decoded, some w) ∈ rows := List.mem_append_right _ termRow
              rw [atEvent, atWitness, ← notesFor_terminal_agree 0 lane w agree] at localNote
              exact notesFor_mem_of_row target localNote

theorem selected_notes_cover (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (events : (Bytes → State) → List LedgerEvent)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) {p : NotePreimage}
    (note : p ∈ seqNotePreimages (events H) (extWOf D d adv k events H coins)) :
    let rows := selectedRows D d coins (events H) (campaignRunsV D d adv k H)
    p ∈ seqNotePreimages (selectedEvents rows) (selectedWitness rows) := by
  exact selected_notes_cover_of_deposits D d adv k events (events H) H coins contract
    (fun e mem row matched => List.mem_filterMap.mpr ⟨e, mem, matched⟩) note

/-- Keep the exact spend keys carried by the selected verifier rows. -/
def selectedKeys (rows : List NoteRow) : List DigestM31 :=
  rows.filterMap fun row => row.2.map SpendWitness.sk

theorem selectedKeys_length (rows : List NoteRow) :
    (selectedKeys rows).length ≤ rows.length :=
  List.length_filterMap_le ..

/-- Every key used by an original serving extraction occurs in the
same selected row set as the note candidates. -/
theorem selectedKeys_cover (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (events : (Bytes → State) → List LedgerEvent) (shared : List LedgerEvent)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) {key : DigestM31}
    (original : key ∈ seqSpendSks (events H) (extWOf D d adv k events H coins)) :
    key ∈ selectedKeys (selectedRows D d coins shared (campaignRunsV D d adv k H)) := by
  unfold seqSpendSks at original
  obtain ⟨i, _, localKey⟩ := List.mem_flatMap.mp original
  cases eventAt : (events H)[i]? with
  | none => simp [eventAt] at localKey
  | some event =>
      cases event with
      | checkpoint => simp [eventAt] at localKey
      | deposit => simp [eventAt] at localKey
      | terminal lane pub =>
          cases witnessAt : extWOf D d adv k events H coins i with
          | none => simp [eventAt, witnessAt] at localKey
          | some w =>
              obtain ⟨decoded, member, _⟩ :=
                chosen_terminal_row D d adv k events H coins contract eventAt witnessAt
              have sameKey : key = w.sk := by simpa only [eventAt, witnessAt, List.mem_singleton] using localKey
              change key ∈ List.filterMap _ _
              exact List.mem_filterMap.mpr
                ⟨(.terminal 0 decoded, some w), List.mem_append_right _ member, congrArg some sameKey.symm⟩

private def queriedNotes : NoteRow → QueryProgram (List NotePreimage)
  | (.terminal _ pub, some w) =>
      bind (hashOwner w.sk) fun owner => .done (spendNotes pub w owner)
  | (event, witness) => .done (notesFor (some event) witness)

private theorem queriedNotes_bound (perm : PermState → PermState) (row : NoteRow) :
    (eval perm (queriedNotes row)).1.length ≤ 1 ∧ (eval perm (queriedNotes row)).2.length ≤ 3 := by
  obtain ⟨event, witness⟩ := row
  cases event with
  | deposit => simp [queriedNotes, notesFor, eval]
  | checkpoint => simp [queriedNotes, notesFor, eval]
  | terminal lane pub =>
      cases witness with
      | none => simp [queriedNotes, notesFor, eval]
      | some w =>
          cases variant : pub.variant <;>
            simp [queriedNotes, eval_bind, eval, hashOwner_count, spendNotes, variant]

private theorem queriedNotes_exact (row : NoteRow) :
    (eval R0P.poseidonPermutation (queriedNotes row)).2 = notesFor (some row.1) row.2 := by
  obtain ⟨event, witness⟩ := row
  cases event with
  | deposit => rfl
  | checkpoint => rfl
  | terminal lane pub =>
      cases witness with
      | none => rfl
      | some w => simp only [queriedNotes, eval_bind, eval, hashOwner_value, notesFor]

/-- Construct the note preimages from the selected rows, charging the
owner-key evaluations needed to recover the input-note owners. -/
def collectSelectedNotes : List NoteRow → QueryProgram (List NotePreimage)
  | [] => .done []
  | row :: rest =>
      bind (queriedNotes row) fun notes =>
        bind (collectSelectedNotes rest) fun later => .done (notes ++ later)

theorem collectSelectedNotes_bound (perm : PermState → PermState) (rows : List NoteRow) :
    (eval perm (collectSelectedNotes rows)).1.length ≤ rows.length ∧
    (eval perm (collectSelectedNotes rows)).2.length ≤ 3 * rows.length := by
  induction rows with
  | nil => simp [collectSelectedNotes, eval]
  | cons row rows ih =>
      have here := queriedNotes_bound perm row
      simp only [collectSelectedNotes, eval_bind, eval, List.append_nil, List.length_append, List.length_cons]
      constructor <;> omega

private theorem collectSelectedNotes_exact (rows : List NoteRow) :
    (eval R0P.poseidonPermutation (collectSelectedNotes rows)).2 =
      rows.flatMap (fun row => notesFor (some row.1) row.2) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      simp only [collectSelectedNotes, eval_bind, eval, queriedNotes_exact, ih, List.flatMap_cons]

theorem collectSelectedNotes_cover (rows : List NoteRow) {p : NotePreimage}
    (member : p ∈ seqNotePreimages (selectedEvents rows) (selectedWitness rows)) :
    p ∈ (eval R0P.poseidonPermutation (collectSelectedNotes rows)).2 := by
  change p ∈ (List.range (selectedEvents rows).length).flatMap
    (fun i => notesFor (selectedEvents rows)[i]? (selectedWitness rows i)) at member
  obtain ⟨i, within, localNote⟩ := List.mem_flatMap.mp member
  have index : i < rows.length := by
    simpa only [List.mem_range, selectedEvents, List.length_map] using within
  let row : NoteRow := rows[i]
  have rowAt : rows[i]? = some row := List.getElem?_eq_getElem index
  have eventAt : (selectedEvents rows)[i]? = some row.1 := by
    simp only [selectedEvents, List.getElem?_map, rowAt, Option.map_some]
  have witnessAt : selectedWitness rows i = row.2 := by simp [selectedWitness, rowAt]
  rw [eventAt, witnessAt] at localNote
  rw [collectSelectedNotes_exact]
  exact List.mem_flatMap.mpr ⟨row, List.mem_of_getElem? rowAt, localNote⟩

/-- The actual finite list of extracted submissions gives a finder on the
same sample. Its Poseidon2 log here is the subsequent recovery scan. -/
noncomputable def recoverSelected (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (events : (Bytes → State) → List LedgerEvent)
    (sample : CampaignSample) : QueryProgram (Option NotePreimage) :=
  let rows := selectedRows D d sample.2 (events sample.1) (campaignRunsV D d adv k sample.1)
  recover (selectedEvents rows) (selectedWitness rows)

theorem recoverSelected_includes_event (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (events : (Bytes → State) → List LedgerEvent)
    (sample : CampaignSample) (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (zero : SeqNoteCommitmentZeroPreimage (events sample.1) (extWOf D d adv k events sample.1 sample.2)) :
    ∃ p, (eval R0P.poseidonPermutation (recoverSelected D d adv k events sample)).2 = some p ∧
      p.commit = zeroDigest := by
  let rows := selectedRows D d sample.2 (events sample.1) (campaignRunsV D d adv k sample.1)
  obtain ⟨p, member, isZero⟩ := zero
  have covered := selected_notes_cover D d adv k events sample.1 sample.2 contract member
  have check := recover_on_sample (fun _ => selectedEvents rows) (fun _ => selectedWitness rows) sample
  obtain ⟨out, found⟩ := check.2.1.mp ⟨p, covered, isZero⟩
  exact ⟨out, found, (check.1 out found).2⟩

theorem recoverSelected_scan_count (perm : PermState → PermState)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (events : (Bytes → State) → List LedgerEvent)
    (sample : CampaignSample) :
    (eval perm (recoverSelected D d adv k events sample)).1.length ≤
      10 * ((events sample.1).length + (campaignRunsV D d adv k sample.1).length) := by
  unfold recoverSelected
  refine (recover_count _ _ _).trans ?_
  simp only [selectedEvents, selectedRows, List.length_map, List.length_append]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (List.length_filterMap_le ..) (List.length_filterMap_le ..))

#print axioms collectSelectedNotes_cover
#print axioms collectSelectedNotes_bound
#print axioms selectedKeys_cover
#print axioms selected_notes_cover
#print axioms recoverSelected_includes_event
#print axioms recoverSelected_scan_count

end AspisE2E.PortH.G1.ZeroRecovery
