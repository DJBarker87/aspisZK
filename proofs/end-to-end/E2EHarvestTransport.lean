import E2EClose
import E2EHarvestReplay

/-! Transport the funds event across checkpoint table choices. This does
not assert equality of the collision predicates for different forests. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.HarvestTransport
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.State.Fold8
open AspisE2E.PoolLedgerRefinement AspisE2E.UtxoConservation AspisRefine.BorrowFix12
open AspisE2E.Close AspisE2E.CampaignConservation AspisE2E.CostK
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

abbrev Table := Nat → Nat → List HarvestCache.Raw

def keep : LedgerEvent → List LedgerEvent
  | .checkpoint _ => []
  | e => [e]

def strip (xs : List LedgerEvent) := xs.flatMap keep

theorem strip_flat {X : Type} (xs : List X) (f g : X → List LedgerEvent)
    (h : ∀ x, strip (f x) = strip (g x)) :
    strip (xs.flatMap f) = strip (xs.flatMap g) := by
  unfold strip at *
  simp only [List.flatMap_assoc]
  exact congrArg (List.flatMap · xs) (funext h)

theorem strip_project (pool master : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (a b : Table) (ts : List ObservedTransaction13) :
    strip (projectTxSeq pool master mb a ts) = strip (projectTxSeq pool master mb b ts) := by
  unfold projectTxSeq
  apply strip_flat
  intro i
  cases ts[i]? with
  | none => rfl
  | some t =>
    dsimp only
    unfold txEvents
    split
    · apply strip_flat
      intro j
      cases t.1.instructions[j]? with
      | none => rfl
      | some r =>
        dsimp only
        have skip (l : List HarvestCache.Raw) :
            strip (l.map (fun ll => LedgerEvent.checkpoint (HarvestCache.mapped ll))) = [] := by
          induction l with
          | nil => rfl
          | cons x xs ih =>
            unfold strip at *
            simp only [List.map_cons, List.flatMap_cons, keep, List.nil_append, ih]
        have remove (c : Table) : strip (rootEvents pool master mb c i j r) =
            strip (rootToEvent pool master mb r).toList := by
          have hh := skip (c i j)
          unfold strip at *
          rw [rootEvents, List.flatMap_append]
          exact (congrArg (_ ++ ·) hh).trans (List.append_nil _)
        exact (remove a).trans (remove b).symm
    · rfl

theorem ignore_checkpoint {X : Type} (xs : List LedgerEvent) (f : LedgerEvent → List X)
    (h : ∀ ll, f (.checkpoint ll) = []) :
    xs.flatMap f = (strip xs).flatMap f := by
  unfold strip
  rw [List.flatMap_assoc]
  apply congrArg (List.flatMap · xs)
  funext e
  cases e <;> simp [keep, h]

theorem ignore_sum (xs : List LedgerEvent) (f : LedgerEvent → Nat)
    (h : ∀ ll, f (.checkpoint ll) = 0) :
    (xs.map f).sum = ((strip xs).map f).sum := by
  unfold strip
  induction xs with
  | nil => rfl
  | cons e xs ih => cases e <;> simp [keep, h, ih]

private theorem filterMap_range_getElem? {α : Type} (xs : List α) :
    (List.range xs.length).filterMap (fun k => xs[k]?) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
    simp only [List.getElem?_cons_zero, List.filterMap_map]
    congr 1


theorem indexed {X : Type} (xs : List LedgerEvent) (f : Option LedgerEvent → List X)
    (hn : f none = []) (hc : ∀ ll, f (some (.checkpoint ll)) = []) :
    (List.range xs.length).flatMap (fun i => f xs[i]?) =
      (strip xs).flatMap (fun e => f (some e)) := by
  rw [← ignore_checkpoint xs _ hc]
  conv_rhs => rw [← filterMap_range_getElem? xs]
  induction List.range xs.length with
  | nil => rfl
  | cons i is ih =>
    cases h : xs[i]? <;> simp [h, ih, hn]


def outNotes (w : Option LedgerEvent → Option SpendWitness) (e : Option LedgerEvent) :
    List (DigestM31 × Nat) :=
  match e with
  | some (.terminal _ pub) =>
    match w e with
    | some a =>
      match pub.variant, pub.recipient with
      | .privateTransfer, some r => [(r, a.outputValue.val), (pub.change, a.changeValue.val)]
      | .withdrawal, _ => [(pub.change, a.changeValue.val)]
      | _, _ => []
    | none => []
  | _ => []

def inNotes (w : Option LedgerEvent → Option SpendWitness) (e : Option LedgerEvent) :
    List (DigestM31 × Nat) :=
  match e with
  | some (.terminal _ pub) =>
    match w e with
    | some a => [(inputCommitment pub a, a.inputValue.val)]
    | none => []
  | _ => []

theorem issued (w : Option LedgerEvent → Option SpendWitness) (xs : List LedgerEvent) :
    spendOutputNotes xs (fun i => w xs[i]?) =
      Multiset.ofList ((strip xs).flatMap fun e => outNotes w (some e)) := by
  unfold spendOutputNotes
  apply congrArg Multiset.ofList
  rw [← indexed xs (outNotes w) rfl (fun _ => rfl)]
  apply congrArg (List.flatMap · _)
  funext i
  dsimp only
  cases xs[i]? with
  | none => rfl
  | some e => cases e <;> rfl

theorem consumed (w : Option LedgerEvent → Option SpendWitness) (xs : List LedgerEvent) :
    spentNotesList xs (fun i => w xs[i]?) =
      ((strip xs).flatMap fun e => inNotes w (some e)) := by
  unfold spentNotesList
  rw [← indexed xs (inNotes w) rfl (fun _ => rfl)]
  apply congrArg (List.flatMap · _)
  funext i
  dsimp only
  cases xs[i]? with
  | none => rfl
  | some e => cases e <;> rfl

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

def point (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (H : Bytes → State)
    (coins : GSConcreteByteDecoderBank.RawCoins) (e : Option LedgerEvent) :=
  extWOf D d adv k (fun _ => e.toList) H coins 0

theorem by_event (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (H : Bytes → State)
    (coins : GSConcreteByteDecoderBank.RawCoins) (ev : (Bytes → State) → List LedgerEvent) :
    extWOf D d adv k ev H coins = fun i => point D d adv k H coins (ev H)[i]? := by
  funext i
  unfold point extWOf
  dsimp only
  cases (ev H)[i]? <;> rfl

theorem funds_iff (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (H : Bytes → State)
    (coins : GSConcreteByteDecoderBank.RawCoins) (a b : (Bytes → State) → List LedgerEvent)
    (same : strip (a H) = strip (b H)) :
    utxoConservationBad a (extWOf D d adv k a) H coins ↔
      utxoConservationBad b (extWOf D d adv k b) H coins := by
  have eqsum (f : LedgerEvent → Nat) (z : ∀ l, f (.checkpoint l) = 0) :
      ((a H).map f).sum = ((b H).map f).sum := by
    rw [ignore_sum _ _ z, ignore_sum (b H) _ z, same]
  have dep : totalDeposited (a H) = totalDeposited (b H) := by
    unfold totalDeposited
    apply eqsum
    intro l; rfl
  have fee : totalFees (a H) = totalFees (b H) := by
    unfold totalFees
    apply eqsum
    intro l; rfl
  have wd : totalWithdrawn (a H) = totalWithdrawn (b H) := by
    unfold totalWithdrawn
    apply eqsum
    intro l; rfl
  have nd : depositNotes (a H) = depositNotes (b H) := by
    unfold depositNotes
    apply congrArg Multiset.ofList
    suffices ∀ f : LedgerEvent → List (DigestM31 × Nat), (∀ l, f (.checkpoint l) = []) →
        (a H).flatMap f = (b H).flatMap f by apply this; intro l; rfl
    intro f z
    rw [ignore_checkpoint _ _ z, ignore_checkpoint (b H) _ z, same]
  unfold utxoConservationBad unspentValue unspentDistinctValue unspentNotes unspentDistinctNotes
    spentNotes createdNotes
  rw [by_event D d adv k H coins a, by_event D d adv k H coins b]
  simp only [issued, consumed, same, dep, fee, wd, nd]


theorem terminal_mem (xs : List LedgerEvent) (l : Fin 8) (p : R0P.Public M31) :
    LedgerEvent.terminal l p ∈ strip xs ↔ LedgerEvent.terminal l p ∈ xs := by
  constructor
  · intro hit
    obtain ⟨e, he, present⟩ := List.mem_flatMap.mp hit
    cases e <;> simp [keep] at present
    obtain ⟨rfl,rfl⟩ := present
    exact he
  · intro h
    exact List.mem_flatMap.mpr ⟨_, h, List.mem_cons_self⟩

theorem spend_valid (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (H : Bytes → State)
    (coins : GSConcreteByteDecoderBank.RawCoins) (a b : (Bytes → State) → List LedgerEvent)
    (same : strip (a H) = strip (b H))
    (old : ∀ i (hi : i < (a H).length) l p, (a H)[i]'hi = .terminal l p →
      ∃ w, extWOf D d adv k a H coins i = some w ∧ SpendRelationCore p w) :
    ∀ j (hj : j < (b H).length) l p, (b H)[j]'hj = .terminal l p →
      ∃ w, extWOf D d adv k b H coins j = some w ∧ SpendRelationCore p w := by
  intro j hj l p ev
  have hit : LedgerEvent.terminal l p ∈ a H := by
    rw [← terminal_mem, same, terminal_mem]
    exact ev ▸ List.getElem_mem hj
  obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.mp hit
  obtain ⟨w, hw, ok⟩ := old i hi l p hi'
  simp only [by_event, List.getElem?_eq_getElem hi, hi'] at hw
  simp only [by_event, List.getElem?_eq_getElem hj, ev]
  exact ⟨w, hw, ok⟩

def notes (w : Option LedgerEvent → Option SpendWitness) (e : Option LedgerEvent) : List NotePreimage :=
    match e with
    | some (LedgerEvent.deposit _ owner amount assetId salt) =>
        [⟨owner, amount, assetId, salt⟩]
    | some (LedgerEvent.terminal _ pub) =>
        match w e with
        | some w =>
            let inp : NotePreimage := ⟨ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩
            let chg : NotePreimage := ⟨w.changeOwner, w.changeValue, pub.assetId, w.changeSalt⟩
            match pub.variant with
            | .privateTransfer =>
                [inp, ⟨w.recipientOwner, w.outputValue, pub.assetId, w.recipientSalt⟩, chg]
            | .withdrawal => [inp, chg]
        | none => []
    | _ => []

theorem note_list (w : Option LedgerEvent → Option SpendWitness) (xs : List LedgerEvent) :
    seqNotePreimages xs (fun i => w xs[i]?) = (strip xs).flatMap (fun e => notes w (some e)) := by
  unfold seqNotePreimages
  rw [← indexed xs (notes w) rfl (fun _ => rfl)]
  apply congrArg (List.flatMap · _)
  funext i
  dsimp only
  cases xs[i]? with
  | none => rfl
  | some e => cases e <;> rfl

theorem zero_iff (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (H : Bytes → State)
    (coins : GSConcreteByteDecoderBank.RawCoins) (a b : (Bytes → State) → List LedgerEvent)
    (same : strip (a H) = strip (b H)) :
    SeqNoteCommitmentZeroPreimage (a H) (extWOf D d adv k a H coins) ↔
    SeqNoteCommitmentZeroPreimage (b H) (extWOf D d adv k b H coins) := by
  unfold SeqNoteCommitmentZeroPreimage
  rw [by_event D d adv k H coins a, by_event D d adv k H coins b]
  simp only [note_list, same]

#print axioms strip_project
#print axioms spend_valid
#print axioms funds_iff
#print axioms zero_iff
end AspisE2E.HarvestTransport
