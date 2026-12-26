import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace V2.KeysProof.R13.Split
structure Note where
  cm : String
  value : Nat
structure Part where
  input : Note
  amount : Nat

def room (fee : Nat) (n : Note) := n.value - fee
def total (fee : Nat) (ns : List Note) := (ns.map (room fee)).sum
def covered (fee : Nat) (p : Part) :=
  0 < p.amount ∧ ∃ change, p.amount + change + fee = p.input.value

/-- The amount loop before the stable descending sort. -/
def allocate (fee need : Nat) : List Note → List Part
  | [] => []
  | n :: ns => ⟨n, if ns.isEmpty then need else room fee n⟩ ::
      allocate fee (need - room fee n) ns

theorem sources (fee need : Nat) (ns : List Note) :
    (allocate fee need ns).map Part.input = ns := by
  induction ns generalizing need with
  | nil => rfl
  | cons n ns ih => simp [allocate, ih]

/-- Enough capacity, with no redundant prefix. Any minimal feasible selection
has this property regardless of the random draw order. -/
def Minimal (fee need : Nat) (ns : List Note) :=
  need ≤ total fee ns ∧
    ∀ xs ys, ns = xs ++ ys → ys ≠ [] → total fee xs < need

theorem allocation {fee need : Nat} {ns : List Note}
    (ok : Minimal fee need ns) (usable : ∀ n ∈ ns, fee < n.value) :
    ((allocate fee need ns).map Part.amount).sum = need ∧
      ∀ p ∈ allocate fee need ns, covered fee p := by
  induction ns generalizing need with
  | nil =>
    have h := ok.1
    simp [total] at h
    simp [allocate,h]
  | cons n ns ih =>
    obtain ⟨fits, small⟩ := ok
    have pos := small [] (n::ns) rfl (by simp)
    simp [total] at pos
    have u := usable n (by simp)
    have eq : total fee (n::ns) = room fee n + total fee ns := by simp [total]
    rw [eq] at fits
    have hc : room fee n + fee = n.value := Nat.sub_add_cancel (Nat.le_of_lt u)
    by_cases nil : ns = []
    · subst ns
      simp [allocate, covered]
      simp [total] at fits
      exact ⟨pos, room fee n - need, by omega⟩
    have lt := small [n] ns rfl nil
    simp [total] at lt
    have next : Minimal fee (need - room fee n) ns := by
      refine ⟨by omega, ?_⟩
      intro xs ys e ne
      have h := small (n::xs) ys (by simp [e]) ne
      simp only [total, List.map_cons, List.sum_cons] at h ⊢
      omega
    obtain ⟨sum, rest⟩ := ih next (fun x hx => usable x (by simp [hx]))
    simp only [allocate, List.isEmpty_iff, nil, ↓reduceIte, List.map_cons, List.sum_cons, sum]
    refine ⟨by omega, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact ⟨by dsimp; omega, 0, by dsimp; omega⟩
    exact rest p h

/-- The relayer may have seen one more submission than the chain has settled. -/
inductive Outcome | settled | stopped | unknown
def completed : List Part → List Outcome → List Part
  | p::ps, .settled::os => p :: completed ps os
  | _, _ => []

def visible : List Part → List Outcome → List Part
  | p::ps, .settled::os => p :: visible ps os
  | p::_, .unknown::_ => [p]
  | _, _ => []

theorem abort (ps : List Part) (os : List Outcome) :
    completed ps os <+: visible ps os ∧ visible ps os <+: ps ∧
    (visible ps os).length ≤ (completed ps os).length + 1 := by
  induction ps generalizing os with
  | nil => simp [visible,completed]
  | cons p ps ih =>
    cases os with
    | nil => simp [visible, completed]
    | cons o os =>
      cases o with
      | stopped => simp [visible, completed]
      | unknown => simp [visible, completed]
      | settled =>
        obtain ⟨a,b,c⟩ := ih os
        simp only [visible, completed, List.length_cons]
        obtain ⟨xs,ha⟩ := a
        obtain ⟨ys,hb⟩ := b
        exact ⟨⟨xs,congrArg (p :: ·) ha⟩, ⟨ys,congrArg (p :: ·) hb⟩, by omega⟩

def observe (ps : List Part) (os : List Outcome) :=
  (ps.length, (completed ps os).length, (visible ps os).length)

/-- Every final permutation preserves the total. This includes decreasing
amount with arbitrary tie breaking. -/
theorem sound {fee need : Nat} {ns : List Note} {ps : List Part}
    (ok : Minimal fee need ns) (usable : ∀ n ∈ ns, fee < n.value)
    (unique : (ns.map Note.cm).Nodup)
    (sorted : ps.Perm (allocate fee need ns)) (os : List Outcome) :
    (ps.map Part.amount).sum = need ∧
    (((completed ps os).map Part.input).map Note.cm).Nodup ∧
    (∀ p ∈ visible ps os, p.input ∈ ns ∧ covered fee p) ∧
    completed ps os <+: ps := by
  obtain ⟨sum, each⟩ := allocation ok usable
  obtain ⟨a,b,_⟩ := abort ps os
  have pre := a.trans b
  have src := sorted.map Part.input
  rw [sources] at src
  refine ⟨(sorted.map Part.amount).sum_eq.trans sum, ?_, ?_, pre⟩
  · exact ((pre.sublist.map Part.input).map Note.cm).nodup ((src.map Note.cm).nodup_iff.mpr unique)
  intro p hp
  have h := b.subset hp
  exact ⟨src.subset (List.mem_map_of_mem h), each p (sorted.subset h)⟩

/-- Every submission after the first has a confirmed predecessor. -/
theorem predecessor (ps : List Part) (os : List Outcome) (i : Nat)
    (sent : i + 1 < (visible ps os).length) :
    (completed ps os)[i]? = (visible ps os)[i]? ∧ (completed ps os)[i]?.isSome := by
  obtain ⟨⟨ys, e⟩, _, gap⟩ := abort ps os
  have lt : i < (completed ps os).length := by omega
  rw [← e, List.getElem?_append_left lt, List.getElem?_eq_getElem lt]
  exact ⟨rfl, rfl⟩

#print axioms predecessor
#print axioms allocation
#print axioms abort
#print axioms sound
end V2.KeysProof.R13.Split
