import Sound.Numbers
import Mathlib.Data.List.Basic

/-!
# V2 Bounded Collision Search and Width-24 Poseidon2 Generic Bound

Ported from V1 `proofs/end-to-end/E2EBoundedCollision.lean` (branch `e2e-sound`) and adapted to
the Aspis V2 width-24 Plonky3 `0.6.1` Poseidon2 10-limb digest (`Digest24 := Fin 10 → ZMod p`,
`p = 2^31 - 1`) and the generic collision/zero-preimage bound of `docs/v2-128/PROOF128.md`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false

namespace V2.Funds.BoundedCollision

open V2.Sound

/-- Base prime modulus `p = 2^31 - 1` (M31). -/
abbrev P24 : Nat := 2 ^ 31 - 1

/-- Base field `M = F_p`. -/
abbrev M24 := ZMod P24

/-- 10-limb canonical width-24 Poseidon2 digest (`40` bytes). -/
abbrev Digest24 := Fin 10 → M24

/-- Transcript of `(input, digest)` pairs for a finite list of inputs. -/
def receipts {α : Type} (f : α → Digest24) (xs : List α) : List (α × Digest24) :=
  xs.map fun x => (x, f x)

/-- Exhaustive pairwise collision search over a finite query list. -/
def search {α : Type} [DecidableEq α] (f : α → Digest24) (xs : List α) : Option (α × α) :=
  let log := receipts f xs
  ((log.product log).find? fun p => decide (p.1.1 ≠ p.2.1 ∧ p.1.2 = p.2.2)).map
    fun p => (p.1.1, p.2.1)

theorem sound {α : Type} [DecidableEq α] {f : α → Digest24} {xs : List α} {a b : α}
    (h : search f xs = some (a, b)) : a ∈ xs ∧ b ∈ xs ∧ a ≠ b ∧ f a = f b := by
  obtain ⟨⟨x, y⟩, hit, eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hx, hy⟩ := List.mem_product.mp (List.mem_of_find?_eq_some hit)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
  cases eq
  have hh := List.find?_some hit
  exact ⟨hu, hv, of_decide_eq_true hh⟩

theorem complete {α : Type} [DecidableEq α] {f : α → Digest24} {xs : List α} {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) (eq : f a = f b) :
    (search f xs).isSome := by
  rw [search, Option.isSome_map, List.find?_isSome]
  refine ⟨((a, f a), (b, f b)), List.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact List.mem_map.mpr ⟨a, ha, rfl⟩
  · exact List.mem_map.mpr ⟨b, hb, rfl⟩
  · exact decide_eq_true (show a ≠ b ∧ f a = f b from ⟨ne, eq⟩)

/-- Search for a zero-preimage `f x = 0` over a finite query list. -/
def searchZero {α : Type} (f : α → Digest24) (xs : List α) : Option α :=
  xs.find? fun x => decide (f x = fun _ => 0)

theorem searchZero_sound {α : Type} {f : α → Digest24} {xs : List α} {a : α}
    (h : searchZero f xs = some a) : a ∈ xs ∧ f a = fun _ => 0 := by
  unfold searchZero at h
  have hh := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true hh⟩

theorem searchZero_complete {α : Type} {f : α → Digest24} {xs : List α} {a : α}
    (ha : a ∈ xs) (hz : f a = fun _ => 0) : (searchZero f xs).isSome := by
  rw [searchZero, List.find?_isSome]
  exact ⟨a, ha, decide_eq_true hz⟩

/-- Finite collision/zero-preimage transcript across the four Option B3 (`V2-PIN-5`) width-24
Poseidon2 domains (`ownerKey24`, `noteCommitment24`, internal `nodeCompress24` with tweak
`0x41531005`, and level-0 `pairLeafCompress24` with tweak `0x41531006` and explicit
`secondOccupied` bit in lane `22`). -/
structure Queries24 (NoteIn : Type) where
  owners : List Digest24
  notes : List NoteIn
  nodes : List (Digest24 × Digest24)
  pairLeaves : List (Digest24 × Digest24 × Bool)

/-- Found a collision in `ownerKey`, `noteCommit`, `nodeCompress` (`0x41531005`), or
`pairLeafCompress` (`0x41531006`), or a zero-preimage of `pairLeafCompress` (matching
`PROOF128.md` §"Poseidon2 assumptions and generic bounds" and `SENTINEL.md` §2.2 Option B3). -/
def found24 {NoteIn : Type} [DecidableEq NoteIn]
    (ownerKey : Digest24 → Digest24)
    (noteCommit : NoteIn → Digest24)
    (nodeCompress : Digest24 × Digest24 → Digest24)
    (pairLeafCompress : Digest24 × Digest24 × Bool → Digest24)
    (q : Queries24 NoteIn) : Prop :=
  (search ownerKey q.owners).isSome ∨
  (search noteCommit q.notes).isSome ∨
  (search nodeCompress q.nodes).isSome ∨
  (search pairLeafCompress q.pairLeaves).isSome ∨
  (searchZero pairLeafCompress q.pairLeaves).isSome

/-- Permutation charge of a `Queries24` transcript:
1 permutation per owner key (`10` words), 2 per note commitment (`22` words at rate `14`),
1 per internal node compression (`20` words, tweak `0x41531005`), and 1 per level-0 pair-leaf
compression (`20` words plus `secondOccupied` in lane `22`, tweak `0x41531006`). -/
def charge24 {NoteIn : Type} (q : Queries24 NoteIn) : Nat :=
  q.owners.length + 2 * q.notes.length + q.nodes.length + q.pairLeaves.length

/-- Transcript succeeds within permutation allowance `allowance`. -/
def wins24 {NoteIn : Type} [DecidableEq NoteIn]
    (ownerKey : Digest24 → Digest24)
    (noteCommit : NoteIn → Digest24)
    (nodeCompress : Digest24 × Digest24 → Digest24)
    (pairLeafCompress : Digest24 × Digest24 × Bool → Digest24)
    (allowance : Nat) (q : Queries24 NoteIn) : Prop :=
  charge24 q ≤ allowance ∧ found24 ownerKey noteCommit nodeCompress pairLeafCompress q

theorem empty24 {NoteIn : Type} [DecidableEq NoteIn]
    (ownerKey : Digest24 → Digest24)
    (noteCommit : NoteIn → Digest24)
    (nodeCompress : Digest24 × Digest24 → Digest24)
    (pairLeafCompress : Digest24 × Digest24 × Bool → Digest24)
    (allowance : Nat) :
    ¬ wins24 ownerKey noteCommit nodeCompress pairLeafCompress allowance ⟨[], [], [], []⟩ := by
  rintro ⟨_, h | h | h | h | h⟩ <;> simp [search, searchZero, receipts] at h

/-- Width-24 Poseidon2 generic collision and zero-preimage upper bound `P(t, 0)` for Option B3
(`docs/v2-128/PROOF128.md` and `docs/v2-128/SENTINEL.md` §2.2):
`(13 * C(t, 2) + 11 * t) * p^14 / (p^24 - t)` for `t < p^10`, else `1`.
Covers Note CR `(2C+t)b24`, Owner CR `(C+t)b24`, internal Node CR (`0x41531005`, `(4C+4t)b24`),
level-0 `pairLeafCompress` (`0x41531006`) CR and zero-preimage (`(4C+4t)b24`), and Nullifier CR
`(2C+t)b24` simultaneously by union bound. -/
noncomputable def epsP2Coll24 (t : Nat) : ℚ :=
  if t < P24 ^ 10 then
    let C : ℚ := (t.choose 2 : ℚ)
    let b24 : ℚ := (P24 : ℚ) ^ 14 / ((P24 : ℚ) ^ 24 - (t : ℚ))
    min 1 ((13 * C + 11 * (t : ℚ)) * b24)
  else 1

theorem epsP2Coll24_nonneg (t : Nat) : 0 ≤ epsP2Coll24 t := by
  unfold epsP2Coll24
  split_ifs with h
  · apply le_min (by norm_num)
    apply mul_nonneg (by positivity)
    apply div_nonneg (by positivity)
    have hp : (1 : ℚ) ≤ (P24 : ℚ) := by unfold P24; norm_num
    have hpow : (P24 : ℚ) ^ 10 ≤ (P24 : ℚ) ^ 24 := pow_le_pow_right₀ hp (by decide)
    have ht : (t : ℚ) < (P24 : ℚ) ^ 10 := by exact_mod_cast h
    linarith
  · norm_num

theorem epsP2Coll24_zero : epsP2Coll24 0 = 0 := by
  unfold epsP2Coll24
  have h : 0 < P24 ^ 10 := by unfold P24; positivity
  simp [h]

/-- Per-strategy Option B3 Poseidon2-24 collision and pair-leaf zero-preimage assumption
(`PROOF128.md` §"Combined campaign bound", `h = 0`, and `SENTINEL.md` §2.2). -/
def CollisionBound24 {Ω NoteIn : Type} [DecidableEq NoteIn]
    (prob : (Ω → Prop) → ℚ)
    (ownerKey : Digest24 → Digest24)
    (noteCommit : NoteIn → Digest24)
    (nodeCompress : Digest24 × Digest24 → Digest24)
    (pairLeafCompress : Digest24 × Digest24 × Bool → Digest24)
    (external allowance : Nat) (strategy : Ω → Queries24 NoteIn) : Prop :=
  prob (fun ω => wins24 ownerKey noteCommit nodeCompress pairLeafCompress allowance (strategy ω)) ≤
    epsP2Coll24 (external + allowance)

#print axioms sound
#print axioms complete
#print axioms searchZero_sound
#print axioms searchZero_complete
#print axioms empty24
#print axioms epsP2Coll24_nonneg
#print axioms epsP2Coll24_zero

end V2.Funds.BoundedCollision
