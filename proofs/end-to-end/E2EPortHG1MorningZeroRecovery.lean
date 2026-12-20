import E2ECampaignConservation
import AspisV8R19.OracleProgramOps

/-! Finite Poseidon2 query program for recovering the note preimage in the
sequence-local zero-preimage event. The ledger and extracted witnesses
are the supplied observations of the same campaign sample. -/

set_option autoImplicit false

namespace AspisE2E.PortH.G1.ZeroRecovery

open AspisE2E.UtxoConservation AspisE2E.CampaignConservation
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

abbrev PermState := Fin 16 → M31
abbrev QueryProgram (A : Type) := Program PermState PermState A

attribute [local irreducible] R0P.poseidonPermutation

/-- Read the three permutation calls of the production note sponge. -/
def hashNote (p : NotePreimage) : QueryProgram DigestM31 :=
  let middle : DigestM31 := fun i =>
    if i.val = 0 then p.value.val else if i.val = 1 then p.assetId
    else p.salt ⟨i.val - 2, by omega⟩
  let last : DigestM31 := fun i => if h : i.val < 2 then p.salt ⟨i.val + 6, by omega⟩ else 0
  .ask (absorb (spongeInit 0x4153_0003 18) p.owner) fun first =>
    .ask (absorb first middle) fun second =>
      .ask (absorb second last) fun third =>
        .done (digestOf third)

theorem hashNote_count (perm : PermState → PermState) (p : NotePreimage) :
    (eval perm (hashNote p)).1.length = 3 := rfl

theorem hashNote_value (p : NotePreimage) :
    (eval R0P.poseidonPermutation (hashNote p)).2 = p.commit := rfl

/-- Read the single permutation call of the production owner-key sponge. -/
def hashOwner (sk : DigestM31) : QueryProgram DigestM31 :=
  .ask (absorb (spongeInit 0x4153_0001 8) sk) fun answer => .done (digestOf answer)

theorem hashOwner_count (perm : PermState → PermState) (sk : DigestM31) :
    (eval perm (hashOwner sk)).1.length = 1 := rfl

theorem hashOwner_value (sk : DigestM31) :
    (eval R0P.poseidonPermutation (hashOwner sk)).2 = ownerKey sk := rfl

private def testNote (p : NotePreimage) : QueryProgram Bool :=
  bind (hashNote p) fun digest => .done (AspisR1.InputWitnessCheck.digestEqCheck digest zeroDigest)

private theorem testNote_count (perm : PermState → PermState) (p : NotePreimage) :
    (eval perm (testNote p)).1.length = 3 := by
  simp only [testNote, eval_bind, eval, List.append_nil, hashNote_count]

private theorem testNote_correct (p : NotePreimage) :
    (eval R0P.poseidonPermutation (testNote p)).2 = true ↔ p.commit = zeroDigest := by
  simp only [testNote, eval_bind, eval, hashNote_value]
  exact AspisR1.InputWitnessCheck.digestEqCheck_eq_true_iff _ _

attribute [local irreducible] testNote

private def scanNotes : List NotePreimage → QueryProgram (Option NotePreimage)
  | [] => .done none
  | p :: rest =>
      bind (testNote p) fun hit => if hit then .done (some p) else scanNotes rest

private theorem scanNotes_count (perm : PermState → PermState) (notes : List NotePreimage) :
    (eval perm (scanNotes notes)).1.length ≤ 3 * notes.length := by
  induction notes with
  | nil => simp only [scanNotes, eval, List.length_nil, Nat.mul_zero, Nat.le_refl]
  | cons p rest ih =>
      rw [scanNotes, eval_bind]
      dsimp only
      rw [List.length_append, testNote_count]
      split
      · simp [eval]
      · simp only [List.length_cons]
        omega

private theorem scanNotes_sound (perm : PermState → PermState)
    (notes : List NotePreimage) {p : NotePreimage}
    (hit : (eval perm (scanNotes notes)).2 = some p) :
    p ∈ notes ∧ (eval perm (testNote p)).2 = true := by
  induction notes with
  | nil => simp [scanNotes, eval] at hit
  | cons head rest ih =>
      rw [scanNotes, eval_bind] at hit
      dsimp only at hit
      split at hit
      next yes =>
        change some head = some p at hit
        cases hit
        exact ⟨List.mem_cons_self, yes⟩
      next _ =>
        obtain ⟨mem, zero⟩ := ih hit
        exact ⟨List.mem_cons_of_mem head mem, zero⟩

private theorem scanNotes_complete (perm : PermState → PermState) (notes : List NotePreimage)
    (known : ∃ p ∈ notes, (eval perm (testNote p)).2 = true) :
    ∃ p, (eval perm (scanNotes notes)).2 = some p := by
  induction notes with
  | nil => simp at known
  | cons head rest ih =>
      rw [scanNotes, eval_bind]
      dsimp only
      split
      next _ =>
        exact ⟨head, rfl⟩
      next no =>
        apply ih
        obtain ⟨p, mem, zero⟩ := known
        rcases List.mem_cons.mp mem with rfl | mem
        · exact (no zero).elim
        · exact ⟨p, mem, zero⟩

private def terminalNotes (pub : R0P.Public M31) (w : SpendWitness)
    (owner : DigestM31) : List NotePreimage :=
  let inp : NotePreimage := ⟨owner, w.inputValue, pub.assetId, w.salt⟩
  let chg : NotePreimage := ⟨w.changeOwner, w.changeValue, pub.assetId, w.changeSalt⟩
  match pub.variant with
  | .privateTransfer => [inp, ⟨w.recipientOwner, w.outputValue, pub.assetId, w.recipientSalt⟩, chg]
  | .withdrawal => [inp, chg]

private def collectRow (event : Option LedgerEvent) (witness : Option SpendWitness) :
    QueryProgram (List NotePreimage) :=
  match event with
  | some (.deposit _ owner amount asset salt) => .done [⟨owner, amount, asset, salt⟩]
  | some (.terminal _ pub) =>
      match witness with
      | some w =>
          bind (hashOwner w.sk) fun owner => .done (terminalNotes pub w owner)
      | none => .done []
  | _ => .done []

private theorem collectRow_count (perm : PermState → PermState) (event : Option LedgerEvent)
    (witness : Option SpendWitness) :
    (eval perm (collectRow event witness)).1.length ≤ 1 ∧
      (eval perm (collectRow event witness)).2.length ≤ 3 := by
  cases event with
  | none => simp [collectRow, eval]
  | some e =>
      cases e with
      | deposit => simp [collectRow, eval]
      | checkpoint => simp [collectRow, eval]
      | terminal lane pub =>
          cases witness with
          | none => simp [collectRow, eval]
          | some w => cases variant : pub.variant <;> simp [collectRow, eval_bind, eval, hashOwner_count, terminalNotes, variant]

private def collectPositions (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    List Nat → QueryProgram (List NotePreimage)
  | [] => .done []
  | i :: tail =>
      bind (collectRow events[i]? (extW i)) fun head =>
        bind (collectPositions events extW tail) fun rest => .done (head ++ rest)

private theorem collectPositions_count (perm : PermState → PermState)
    (events : List LedgerEvent) (extW : Nat → Option SpendWitness) (positions : List Nat) :
    (eval perm (collectPositions events extW positions)).1.length ≤ positions.length ∧
      (eval perm (collectPositions events extW positions)).2.length ≤ 3 * positions.length := by
  induction positions with
  | nil => simp only [collectPositions, eval, List.length_nil, Nat.mul_zero, Nat.le_refl, and_self]
  | cons pos tail ih =>
      obtain ⟨queries, notes⟩ := collectRow_count perm events[pos]? (extW pos)
      simp only [collectPositions, eval_bind, eval, List.append_nil, List.length_cons,
        List.length_append]
      constructor <;> omega

private theorem collectPositions_exact (events : List LedgerEvent) (extW : Nat → Option SpendWitness)
    (positions : List Nat) :
    (eval R0P.poseidonPermutation (collectPositions events extW positions)).2 =
      positions.flatMap (fun i => match events[i]? with
        | some (LedgerEvent.deposit _ owner amount assetId salt) => [⟨owner, amount, assetId, salt⟩]
        | some (LedgerEvent.terminal _ pub) =>
          match extW i with
          | some w => terminalNotes pub w (ownerKey w.sk)
          | none => []
        | _ => []) := by
  induction positions with
  | nil => rfl
  | cons i rest ih =>
      simp only [collectPositions, eval_bind, eval, List.flatMap_cons, ih]
      congr 1
      cases events[i]? with
      | none => rfl
      | some e =>
          cases e with
          | deposit => rfl
          | checkpoint => rfl
          | terminal lane pub => cases extW i <;> rfl

/-- Traverse actual deposit and terminal positions and return the first note
whose three-query commitment is zero. No witness is chosen from a proof. -/
def recover (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    QueryProgram (Option NotePreimage) :=
  bind (collectPositions events extW (List.range events.length)) scanNotes

/-- The complete reconstruction and scan charge includes the input-owner
query and every tested note, including failed tests preceding a hit. -/
theorem recover_count (perm : PermState → PermState)
    (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    (eval perm (recover events extW)).1.length ≤ 10 * events.length := by
  obtain ⟨queries, notes⟩ := collectPositions_count perm events extW (List.range events.length)
  rw [recover, eval_bind]
  dsimp only
  rw [List.length_append]
  have scan := scanNotes_count perm (eval perm (collectPositions events extW (List.range events.length))).2
  simp only [List.length_range] at queries notes
  omega

private theorem recover_outcome (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    (eval R0P.poseidonPermutation (recover events extW)).2 =
      (eval R0P.poseidonPermutation (scanNotes (seqNotePreimages events extW))).2 := by
  rw [recover, eval_bind]
  dsimp only
  have candidates := collectPositions_exact events extW (List.range events.length)
  rw [candidates]
  rfl

/-- On the existing SHA-world/extractor-coin sample, the counted program
returns a sequence witness exactly on the existing zero-preimage event.
The supplied witness map is evaluated on that same sample. -/
theorem recover_on_sample (events : CampaignSample → List LedgerEvent)
    (extW : CampaignSample → Nat → Option SpendWitness) (sample : CampaignSample) :
    let run := eval R0P.poseidonPermutation (recover (events sample) (extW sample))
    (∀ p, run.2 = some p → p ∈ seqNotePreimages (events sample) (extW sample) ∧ p.commit = zeroDigest) ∧
    (SeqNoteCommitmentZeroPreimage (events sample) (extW sample) ↔ ∃ p, run.2 = some p) ∧
    run.1.length ≤ 10 * (events sample).length := by
  dsimp only
  have outcome := recover_outcome (events sample) (extW sample)
  refine ⟨?_, ⟨?_, ?_⟩, recover_count _ _ _⟩
  · intro p hit
    rw [outcome] at hit
    obtain ⟨mem, zero⟩ := scanNotes_sound _ _ hit
    exact ⟨mem, (testNote_correct p).mp zero⟩
  · intro existsZero
    rw [outcome]
    obtain ⟨p, mem, zero⟩ := existsZero
    exact scanNotes_complete _ _ ⟨p, mem, (testNote_correct p).mpr zero⟩
  · rintro ⟨p, hit⟩
    rw [outcome] at hit
    obtain ⟨mem, zero⟩ := scanNotes_sound _ _ hit
    exact ⟨p, mem, (testNote_correct p).mp zero⟩

#print axioms hashNote_value
#print axioms hashOwner_value
#print axioms recover_count
#print axioms recover_on_sample

end AspisE2E.PortH.G1.ZeroRecovery
