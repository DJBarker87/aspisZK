import E2EPortHG1MorningZeroRecovery

/-! Counted collision recovery on supplied distinct preimages. -/

set_option autoImplicit false

namespace AspisE2E.PortH.G1.NoteOwnerCollision

open AspisE2E.UtxoConservation AspisE2E.PortH.G1.ZeroRecovery
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.InputWitnessCheck

private def labelled {A : Type} (hash : A → QueryProgram DigestM31) :
    List A → QueryProgram (List (A × DigestM31))
  | [] => .done []
  | x :: tail =>
      bind (hash x) fun digest =>
        bind (labelled hash tail) fun rest => .done ((x, digest) :: rest)

private theorem labelled_eval {A : Type} (hash : A → QueryProgram DigestM31)
    (perm : PermState → PermState) (xs : List A) (actual : A → DigestM31) (charge : Nat)
    (value : ∀ x, (eval perm (hash x)).2 = actual x)
    (cost : ∀ x, (eval perm (hash x)).1.length = charge) :
    (eval perm (labelled hash xs)).2 = xs.map (fun x => (x, actual x)) ∧
      (eval perm (labelled hash xs)).1.length = charge * xs.length := by
  induction xs with
  | nil => simp [labelled, eval]
  | cons x xs ih =>
      simp only [labelled, eval_bind, eval, List.append_nil, value, cost,
        List.map_cons, List.length_append, List.length_cons, Nat.mul_succ, ih.1, ih.2, Nat.add_comm, and_self]

private def findMate {A B : Type} (test : A → B → Bool) (left : A) : List B → Option B
  | [] => none
  | right :: tail => if test left right then some right else findMate test left tail

private theorem findMate_sound {A B : Type} (test : A → B → Bool) (left : A) (xs : List B)
    {right : B} (hit : findMate test left xs = some right) :
    right ∈ xs ∧ test left right = true := by
  induction xs with
  | nil => cases hit
  | cons x xs ih =>
      unfold findMate at hit
      split at hit
      next good =>
        cases hit
        exact ⟨List.mem_cons_self, good⟩
      next _ =>
        have kept := ih hit
        exact ⟨List.mem_cons_of_mem x kept.1, kept.2⟩

private theorem findMate_complete {A B : Type} (test : A → B → Bool) (left : A) (xs : List B)
    (present : ∃ right ∈ xs, test left right = true) :
    ∃ right, findMate test left xs = some right := by
  induction xs with
  | nil => simp at present
  | cons x xs ih =>
      unfold findMate
      split
      next _ => exact ⟨x, rfl⟩
      next bad =>
        apply ih
        obtain ⟨right, belongs, passes⟩ := present
        rcases List.mem_cons.mp belongs with rfl | belongs
        · exact (bad passes).elim
        · exact ⟨right, belongs, passes⟩

private def findPair {A : Type} (test : A → A → Bool) (all : List A) :
    List A → Option (A × A)
  | [] => none
  | left :: tail =>
      match findMate test left all with
      | some right => some (left, right)
      | none => findPair test all tail

private theorem findPair_sound {A : Type} (test : A → A → Bool) (all lefts : List A)
    {p : A × A} (hit : findPair test all lefts = some p) :
    p.1 ∈ lefts ∧ p.2 ∈ all ∧ test p.1 p.2 = true := by
  induction lefts with
  | nil => cases hit
  | cons left tail ih =>
      unfold findPair at hit
      cases mate : findMate test left all with
      | none =>
          rw [mate] at hit
          obtain ⟨mem, rightMem, passes⟩ := ih hit
          exact ⟨List.mem_cons_of_mem left mem, rightMem, passes⟩
      | some right =>
          rw [mate] at hit
          cases hit
          exact ⟨List.mem_cons_self, findMate_sound test left all mate⟩

private theorem findPair_complete {A : Type} (test : A → A → Bool) (all lefts : List A)
    (present : ∃ left ∈ lefts, ∃ right ∈ all, test left right = true) :
    ∃ p, findPair test all lefts = some p := by
  induction lefts with
  | nil => simp at present
  | cons x tail ih =>
      unfold findPair
      cases mate : findMate test x all with
      | none =>
          obtain ⟨left, belongs, pair⟩ := present
          rcases List.mem_cons.mp belongs with rfl | belongs
          · obtain ⟨right, found⟩ := findMate_complete test _ all pair
            rw [mate] at found
            cases found
          · exact ih ⟨left, belongs, pair⟩
      | some right => exact ⟨(x, right), rfl⟩

private def labelledCollision {A : Type} (different : A → A → Bool)
    (rows : List (A × DigestM31)) : Option (A × A) :=
  (findPair (fun x y => different x.1 y.1 && digestEqCheck x.2 y.2) rows rows).map
    (fun p => (p.1.1, p.2.1))

private theorem labelledCollision_correct {A : Type} (different : A → A → Bool)
    (xs : List A) (actual : A → DigestM31) :
    let out := labelledCollision different (xs.map (fun x => (x, actual x)))
    (∀ p, out = some p → p.1 ∈ xs ∧ p.2 ∈ xs ∧ different p.1 p.2 = true ∧ actual p.1 = actual p.2) ∧
    ((∃ x ∈ xs, ∃ y ∈ xs, different x y = true ∧ actual x = actual y) → ∃ p, out = some p) := by
  dsimp only
  let labels := xs.map (fun x => (x, actual x))
  let test := fun (x y : A × DigestM31) => different x.1 y.1 && digestEqCheck x.2 y.2
  constructor
  · intro p found
    change (findPair test labels labels).map _ = some p at found
    cases got : findPair test labels labels with
    | none => simp [got] at found
    | some pair =>
        rw [got] at found
        obtain ⟨left, right, yes⟩ := findPair_sound test labels labels got
        obtain ⟨a, inA, leftEq⟩ := List.mem_map.mp left
        obtain ⟨b, inB, rightEq⟩ := List.mem_map.mp right
        change some (pair.1.1, pair.2.1) = some p at found
        cases found
        change different pair.1.1 pair.2.1 && digestEqCheck pair.1.2 pair.2.2 = true at yes
        rw [← leftEq, ← rightEq] at yes ⊢
        simp only [Bool.and_eq_true] at yes
        exact ⟨inA, inB, yes.1, (digestEqCheck_eq_true_iff _ _).mp yes.2⟩
  · rintro ⟨x, inX, y, inY, distinct, equal⟩
    have keyX : (x, actual x) ∈ labels := List.mem_map.mpr ⟨x, inX, rfl⟩
    have keyY : (y, actual y) ∈ labels := List.mem_map.mpr ⟨y, inY, rfl⟩
    have yes : test (x, actual x) (y, actual y) = true := by
      change different x y && digestEqCheck (actual x) (actual y) = true
      simp only [Bool.and_eq_true]
      exact ⟨distinct, (digestEqCheck_eq_true_iff _ _).mpr equal⟩
    obtain ⟨p, found⟩ := findPair_complete test labels labels ⟨_, keyX, _, keyY, yes⟩
    change ∃ pair, (findPair test labels labels).map _ = some pair
    rw [found]
    exact ⟨(p.1.1, p.2.1), rfl⟩

def DifferentNote (x y : NotePreimage) : Prop :=
  x.owner ≠ y.owner ∨ x.value ≠ y.value ∨ x.assetId ≠ y.assetId ∨ x.salt ≠ y.salt

private def differentNote (x y : NotePreimage) : Bool :=
  !digestEqCheck x.owner y.owner || decide (x.value ≠ y.value) ||
    decide (x.assetId ≠ y.assetId) || !digestEqCheck x.salt y.salt

private def differentOwner (x y : DigestM31) : Bool :=
  !digestEqCheck x y

private theorem digestCheck_ne_true (x y : DigestM31) :
    digestEqCheck x y ≠ true ↔ x ≠ y :=
  not_congr (digestEqCheck_eq_true_iff _ _)

private theorem differentNote_correct (x y : NotePreimage) :
    differentNote x y = true ↔ DifferentNote x y := by
  simp only [differentNote, DifferentNote, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    digestCheck_ne_true, decide_eq_true_eq, or_assoc]

private theorem differentOwner_correct (x y : DigestM31) :
    differentOwner x y = true ↔ x ≠ y := by
  simp only [differentOwner, Bool.not_eq_true', Bool.eq_false_iff, digestCheck_ne_true]

/-- Hash each supplied note and spend key once, then compare the labelled
outputs without making any more Poseidon2 calls. -/
def recoverCollisions (notes : List NotePreimage) (keys : List DigestM31) :
    QueryProgram (Option (NotePreimage × NotePreimage) × Option (DigestM31 × DigestM31)) :=
  bind (labelled hashNote notes) fun ns =>
    bind (labelled hashOwner keys) fun ks =>
      .done (labelledCollision differentNote ns, labelledCollision differentOwner ks)

theorem recoverCollisions_count (perm : PermState → PermState)
    (notes : List NotePreimage) (keys : List DigestM31) :
    (eval perm (recoverCollisions notes keys)).1.length = 3 * notes.length + keys.length := by
  have ns := labelled_eval hashNote perm notes (fun p => (eval perm (hashNote p)).2) 3
    (fun _ => rfl) (hashNote_count perm)
  have ks := labelled_eval hashOwner perm keys (fun sk => (eval perm (hashOwner sk)).2) 1
    (fun _ => rfl) (hashOwner_count perm)
  simp only [recoverCollisions, eval_bind, eval, List.append_nil, List.length_append, ns.2, ks.2, Nat.one_mul]

/-- Every returned pair is an original Poseidon2 collision. If the
supplied preimage lists contain any such pair, the corresponding finder
returns an explicit witness. -/
theorem recoverCollisions_correct (notes : List NotePreimage) (keys : List DigestM31) :
    let out := (eval R0P.poseidonPermutation (recoverCollisions notes keys)).2
    (∀ p, out.1 = some p → p.1 ∈ notes ∧ p.2 ∈ notes ∧ DifferentNote p.1 p.2 ∧ p.1.commit = p.2.commit) ∧
    ((∃ x ∈ notes, ∃ y ∈ notes, DifferentNote x y ∧ x.commit = y.commit) → ∃ p, out.1 = some p) ∧
    (∀ p, out.2 = some p → p.1 ∈ keys ∧ p.2 ∈ keys ∧ p.1 ≠ p.2 ∧ ownerKey p.1 = ownerKey p.2) ∧
    ((∃ x ∈ keys, ∃ y ∈ keys, x ≠ y ∧ ownerKey x = ownerKey y) → ∃ p, out.2 = some p) := by
  have ns := labelled_eval hashNote R0P.poseidonPermutation notes NotePreimage.commit 3
    hashNote_value (hashNote_count R0P.poseidonPermutation)
  have ks := labelled_eval hashOwner R0P.poseidonPermutation keys ownerKey 1
    hashOwner_value (hashOwner_count R0P.poseidonPermutation)
  simp only [recoverCollisions, eval_bind, eval, ns.1, ks.1]
  have nc := labelledCollision_correct differentNote notes NotePreimage.commit
  have kc := labelledCollision_correct differentOwner keys ownerKey
  simpa only [differentNote_correct, differentOwner_correct] using
    And.intro nc.1 (And.intro nc.2 (And.intro kc.1 kc.2))

structure RecoveryHits where
  zero : Option NotePreimage
  note : Option (NotePreimage × NotePreimage)
  owner : Option (DigestM31 × DigestM31)

private def isZero (_ : Unit) (p : NotePreimage × DigestM31) : Bool :=
  digestEqCheck p.2 zeroDigest

private def labelledZero (xs : List (NotePreimage × DigestM31)) : Option NotePreimage :=
  (findMate isZero () xs).map Prod.fst

private theorem labelledZero_correct (notes : List NotePreimage) :
    let out := labelledZero (notes.map (fun p => (p, p.commit)))
    (∀ p, out = some p → p ∈ notes ∧ p.commit = zeroDigest) ∧
    ((∃ p ∈ notes, p.commit = zeroDigest) → ∃ p, out = some p) := by
  let labels := notes.map (fun p => (p, p.commit))
  constructor
  · intro p found
    change (findMate isZero () labels).map Prod.fst = some p at found
    cases picked : findMate isZero () labels with
    | none => simp [picked] at found
    | some row =>
        rw [picked] at found
        obtain ⟨rowMem, hits⟩ := findMate_sound isZero () labels picked
        obtain ⟨candidate, mem, rowEq⟩ := List.mem_map.mp rowMem
        change some row.1 = some p at found
        cases found
        rw [← rowEq] at hits ⊢
        exact ⟨mem, (digestEqCheck_eq_true_iff _ _).mp hits⟩
  · rintro ⟨p, mem, h⟩
    have known : (p, p.commit) ∈ labels := List.mem_map.mpr ⟨p, mem, rfl⟩
    have hits : isZero () (p, p.commit) = true := (digestEqCheck_eq_true_iff _ _).mpr h
    obtain ⟨row, found⟩ := findMate_complete isZero () labels ⟨_, known, hits⟩
    change ∃ p, (findMate isZero () labels).map Prod.fst = some p
    rw [found]
    exact ⟨row.1, rfl⟩

/-- The zero and note-collision searches use the same note digests. The
owner search likewise reads one hash of each supplied key. -/
def recoverZeroAndCollisions (notes : List NotePreimage) (keys : List DigestM31) : QueryProgram RecoveryHits :=
  bind (labelled hashNote notes) fun ns =>
    bind (labelled hashOwner keys) fun ks =>
      .done ⟨labelledZero ns, labelledCollision differentNote ns, labelledCollision differentOwner ks⟩

theorem recoverZeroAndCollisions_count (perm : PermState → PermState)
    (notes : List NotePreimage) (keys : List DigestM31) :
    (eval perm (recoverZeroAndCollisions notes keys)).1.length = 3 * notes.length + keys.length := by
  have ns := labelled_eval hashNote perm notes (fun p => (eval perm (hashNote p)).2) 3
    (fun _ => rfl) (hashNote_count perm)
  have ks := labelled_eval hashOwner perm keys (fun sk => (eval perm (hashOwner sk)).2) 1
    (fun _ => rfl) (hashOwner_count perm)
  simp only [recoverZeroAndCollisions, eval_bind, eval, List.append_nil, List.length_append, ns.2, ks.2, Nat.one_mul]

theorem recoverZeroAndCollisions_correct (notes : List NotePreimage) (keys : List DigestM31) :
    let out := (eval R0P.poseidonPermutation (recoverZeroAndCollisions notes keys)).2
    (∀ p, out.zero = some p → p ∈ notes ∧ p.commit = zeroDigest) ∧
    ((∃ p ∈ notes, p.commit = zeroDigest) → ∃ p, out.zero = some p) ∧
    (∀ p, out.note = some p → p.1 ∈ notes ∧ p.2 ∈ notes ∧ DifferentNote p.1 p.2 ∧ p.1.commit = p.2.commit) ∧
    ((∃ x ∈ notes, ∃ y ∈ notes, DifferentNote x y ∧ x.commit = y.commit) → ∃ p, out.note = some p) ∧
    (∀ p, out.owner = some p → p.1 ∈ keys ∧ p.2 ∈ keys ∧ p.1 ≠ p.2 ∧ ownerKey p.1 = ownerKey p.2) ∧
    ((∃ x ∈ keys, ∃ y ∈ keys, x ≠ y ∧ ownerKey x = ownerKey y) → ∃ p, out.owner = some p) := by
  have ns := labelled_eval hashNote R0P.poseidonPermutation notes NotePreimage.commit 3
    hashNote_value (hashNote_count R0P.poseidonPermutation)
  have ks := labelled_eval hashOwner R0P.poseidonPermutation keys ownerKey 1
    hashOwner_value (hashOwner_count R0P.poseidonPermutation)
  simp only [recoverZeroAndCollisions, eval_bind, eval, ns.1, ks.1]
  have zero := labelledZero_correct notes
  have nc := labelledCollision_correct differentNote notes NotePreimage.commit
  have kc := labelledCollision_correct differentOwner keys ownerKey
  simpa only [differentNote_correct, differentOwner_correct] using
    And.intro zero.1 (And.intro zero.2 (And.intro nc.1 (And.intro nc.2 (And.intro kc.1 kc.2))))

#print axioms recoverZeroAndCollisions_count
#print axioms recoverZeroAndCollisions_correct
#print axioms recoverCollisions_count
#print axioms recoverCollisions_correct

end AspisE2E.PortH.G1.NoteOwnerCollision
