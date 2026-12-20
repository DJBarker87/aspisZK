import F2WitnessIdeal

/-! A KDF-only key-recovery collector over decoded candidate inputs.
Every matching input is queried, so an ambiguous selected key comes
with two learned nullifier answers. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.WitnessHardnessN1 (Key HasNullifierCollision)

abbrev NoteInput := Key × Key
abbrev Answer := NoteInput × Key

def point (n : NoteInput) : Key × Option Key := (n.1, some n.2)

def scan : List NoteInput → KQ (List Answer)
  | [] => .ret []
  | n :: rest => .query (point n) fun nf => (scan rest).map ((n, nf) :: ·)

theorem run_scan (F : Key × Option Key → Key) (xs : List NoteInput) :
    run F (scan xs) = xs.map (fun n => (n, F (point n))) := by
  induction xs with
  | nil => rfl
  | cons n rest ih => simp only [scan, run, run_map, ih, List.map_cons]

theorem qs_scan (F : Key × Option Key → Key) (xs : List NoteInput) :
    qs F (scan xs) = xs.map point := by
  induction xs with
  | nil => rfl
  | cons n rest ih => simp only [scan, qs, qs_map, ih, List.map_cons]

def matching (target : Key) (replies : List Answer) : List Answer :=
  replies.filter (fun a => decide (a.2 = target))

def select (target : Key) (replies : List Answer) : Key :=
  ((matching target replies).map (fun a => a.1.1)).headD 0

/-- The event includes the two distinct inputs actually found in the
query receipt list. Both computations happened before selection. -/
def learned (target : Key) (replies : List Answer) : Prop :=
  ∃ a ∈ matching target replies, ∃ b ∈ matching target replies, a.1.1 ≠ b.1.1

theorem learned_hasCollision (target : Key) (xs : List NoteInput)
    (h : learned target (run realKDF (scan xs))) : HasNullifierCollision := by
  obtain ⟨a, ha, b, hb, hne⟩ := h
  unfold matching at ha hb
  rw [List.mem_filter, run_scan] at ha hb
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha.1
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb.1
  refine ⟨x.1, x.2, y.1, y.2, fun he => hne (congrArg Prod.fst he), ?_⟩
  have hx : realKDF (point x) = target := of_decide_eq_true ha.2
  have hy : realKDF (point y) = target := of_decide_eq_true hb.2
  exact hx.trans hy.symm

theorem select_or_learned (F : Key × Option Key → Key) (target : Key)
    (xs : List NoteInput) (x : NoteInput) (hx : x ∈ xs) (hn : F (point x) = target) :
    select target (run F (scan xs)) = x.1 ∨ learned target (run F (scan xs)) := by
  let replies := run F (scan xs)
  have hm : (x, F (point x)) ∈ matching target replies := by
    unfold matching replies
    rw [List.mem_filter, run_scan]
    exact ⟨List.mem_map_of_mem hx, decide_eq_true hn⟩
  cases he : matching target replies with
  | nil => rw [he] at hm; simp at hm
  | cons a rest =>
    have ha : a ∈ matching target replies := he ▸ List.mem_cons_self
    by_cases h : a.1.1 = x.1
    · left
      change select target replies = x.1
      simp only [select, he, List.map_cons, List.headD_cons]
      exact h
    · exact Or.inr ⟨a, ha, (x, F (point x)), hm, h⟩

#print axioms run_scan
#print axioms qs_scan
#print axioms learned_hasCollision
#print axioms select_or_learned
end AspisE2E.F2Morning.Probe
