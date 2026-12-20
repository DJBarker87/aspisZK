import E2EHarvestNodeBound
import E2EPortHG1MorningNoteOwnerCollision

/-! Join the three collision searches on the same supplied ledger.
Projection, extraction and provision of the append stream are separate. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.HarvestCache
open AspisE2E.UtxoConservation AspisE2E.HarvestTransport
open AspisE2E.PortH.G1.ZeroRecovery (hashOwner hashOwner_count hashOwner_value)
open AspisE2E.PortH.G1.NoteOwnerCollision
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local irreducible] R0P.poseidonPermutation

abbrev Select := Option LedgerEvent → Option SpendWitness

def keys (w : Select) (e : Option LedgerEvent) : List DigestM31 :=
  match e with
  | some (.terminal _ _) =>
    match w e with
    | some v => [v.sk]
    | none => []
  | _ => []

theorem key_list (w : Select) (xs : List LedgerEvent) :
    seqSpendSks xs (fun i => w xs[i]?) = (strip xs).flatMap (fun e => keys w (some e)) := by
  unfold seqSpendSks
  rw [← indexed xs (keys w) rfl (fun _ => rfl)]
  apply congrArg (List.flatMap · _)
  funext i
  dsimp only
  cases xs[i]? with
  | none => rfl
  | some e => cases e <;> rfl

def fromOwner (pub : R0P.Public M31) (v : SpendWitness) (owner : DigestM31) : List NotePreimage :=
  let inp : NotePreimage := ⟨owner, v.inputValue, pub.assetId, v.salt⟩
  let chg : NotePreimage := ⟨v.changeOwner, v.changeValue, pub.assetId, v.changeSalt⟩
  match pub.variant with
  | .privateTransfer => [inp, ⟨v.recipientOwner, v.outputValue, pub.assetId, v.recipientSalt⟩, chg]
  | .withdrawal => [inp, chg]

def readNote (w : Select) (e : LedgerEvent) : Prog (List NotePreimage) :=
  match e with
  | .deposit _ o v a s => .done [⟨o,v,a,s⟩]
  | .checkpoint _ => .done []
  | .terminal _ pub =>
    match w (some e) with
    | none => .done []
    | some v => bind (hashOwner v.sk) fun owner => .done (fromOwner pub v owner)

theorem read_spec (w : Select) (e : LedgerEvent) :
    (runP (readNote w e)).2 = notes w (some e) ∧
    (runP (readNote w e)).1.length + 3 * (notes w (some e)).length +
      (keys w (some e)).length ≤ 11 := by
  cases e with
  | deposit => exact ⟨rfl, Nat.le_of_ble_eq_true rfl⟩
  | checkpoint => exact ⟨rfl, Nat.zero_le _⟩
  | terminal l pub =>
    cases found : w (some (.terminal l pub)) with
    | none => simp only [runP, readNote, found, eval, notes, keys]; exact ⟨True.intro,Nat.zero_le _⟩
    | some v =>
      simp only [runP, readNote, found, eval_bind, eval, notes, keys, List.append_nil,
        hashOwner_value, hashOwner_count]
      constructor
      · rfl
      · cases pub.variant <;> exact Nat.le_of_ble_eq_true rfl

def readAll (w : Select) : List LedgerEvent → Prog (List NotePreimage)
  | [] => .done []
  | x :: xs => bind (readNote w x) fun a => bind (readAll w xs) fun b => .done (a ++ b)

theorem read_all (w : Select) (xs : List LedgerEvent) :
    (runP (readAll w xs)).2 = xs.flatMap (fun e => notes w (some e)) ∧
    (runP (readAll w xs)).1.length + 3 * (runP (readAll w xs)).2.length +
      (xs.flatMap (fun e => keys w (some e))).length ≤ 11 * xs.length := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    obtain ⟨eq, bound⟩ := read_spec w x
    unfold runP at *
    simp only [readAll, eval_bind, eval, List.append_nil, List.flatMap_cons, eq,
      List.length_append, List.length_cons]
    exact ⟨congrArg (_ ++ ·) ih.1, by omega⟩

def labelledSearch (xs : List LedgerEvent) (w : Select) :=
  bind (readAll w (strip xs)) fun ns =>
    recoverCollisions ns ((strip xs).flatMap fun e => keys w (some e))

theorem labelled_spec (xs : List LedgerEvent) (w : Select) :
    (runP (labelledSearch xs w)).1.length ≤ 11 * (strip xs).length ∧
    (runP (labelledSearch xs w)).2 =
      (runP (recoverCollisions (seqNotePreimages xs (fun i => w xs[i]?))
        (seqSpendSks xs (fun i => w xs[i]?)))).2 := by
  obtain ⟨eq,cost⟩ := read_all w (strip xs)
  unfold runP at *
  rw [labelledSearch, eval_bind]
  dsimp only
  rw [List.length_append, recoverCollisions_count, note_list, key_list]
  constructor
  · omega
  · rw [eq]

abbrev Evidence := Option (Pair × Pair) × Option (NotePreimage × NotePreimage) × Option Pair

def found (r : Evidence) := (∃ p, r.1 = some p) ∨ (∃ p, r.2.1 = some p) ∨ ∃ p, r.2.2 = some p

def allSearch (xs : List LedgerEvent) (w : Select)
    (es : List AspisE2E.LeafTreeCore.InsertedLeafEvent) : Prog Evidence :=
  bind (compressionProgram xs w es) fun nodes =>
    bind (labelledSearch xs w) fun rest => .done (nodes, rest)

theorem combine_search (xs : List LedgerEvent) (w : Select)
    (es : List AspisE2E.LeafTreeCore.InsertedLeafEvent) (budget : Nat)
    (node : let v := runP (compressionProgram xs w es)
            v.1.length ≤ budget ∧
            (∀ x y, v.2 = some (x,y) → Collision x y) ∧
            (SeqNodeCompressCollision xs (fun i => w xs[i]?) →
              ∃ x y, v.2 = some (x,y) ∧ Collision x y)) :
    let out := runP (allSearch xs w es)
    out.1.length ≤ budget + 11 * (strip xs).length ∧
    (found out.2 → GlobalPoseidon2Collision) ∧
    (SeqPoseidon2Collision xs (fun i => w xs[i]?) → found out.2) := by
  obtain ⟨cn, ns, nc⟩ := node
  obtain ⟨cost, out⟩ := labelled_spec xs w
  obtain ⟨noteOk, noteComplete, keyOk, keyComplete⟩ :=
    recoverCollisions_correct (seqNotePreimages xs (fun i => w xs[i]?)) (seqSpendSks xs (fun i => w xs[i]?))
  unfold runP at *
  simp only [allSearch, eval_bind, eval, List.append_nil, List.length_append, out]
  refine ⟨Nat.add_le_add cn cost, ?_, ?_⟩
  · rintro (⟨⟨x,y⟩, hit⟩ | ⟨p,hit⟩ | ⟨p,hit⟩)
    · obtain ⟨ne, eq⟩ := ns x y hit
      refine Or.inl ⟨x.1,x.2,y.1,y.2,?_,eq⟩
      by_cases h : x.1 = y.1
      · exact .inr (fun same => ne (Prod.ext h same))
      · exact .inl h
    · obtain ⟨_,_,ne,eq⟩ := noteOk p hit
      exact .inr (.inl ⟨p.1,p.2,ne,eq⟩)
    · obtain ⟨_,_,ne,eq⟩ := keyOk p hit
      exact .inr (.inr ⟨p.1,p.2,ne,eq⟩)
  · rintro (nodes | notes | keys)
    · obtain ⟨x,y,hit,_⟩ := nc nodes
      exact .inl ⟨(x,y),hit⟩
    · exact .inr (.inl (noteComplete notes))
    · exact .inr (.inr (keyComplete keys))

#print axioms labelled_spec
#print axioms combine_search
end AspisE2E.HarvestCache
