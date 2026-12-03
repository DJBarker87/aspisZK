import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic

/-! Pure finite composition and triangular readback. No Aspis imports. -/
namespace ManySpend.RplOrdered
open scoped BigOperators
set_option autoImplicit false
noncomputable section
open Classical

/-- A read-order list is executed backwards by the label-moving map. -/
def reverseApply {T X : Type} (step : T → X → X) : List T → X → X
  | [], x => x
  | a :: rest, x => step a (reverseApply step rest x)

theorem reverseApply_preserves {T X V : Type} (step : T → X → X)
    (tasks : List T) (observe : X → V)
    (h : ∀ a ∈ tasks, ∀ x, observe (step a x) = observe x) (x : X) :
    observe (reverseApply step tasks x) = observe x := by
  induction tasks with
  | nil => rfl
  | cons a rest ih =>
    rw [reverseApply, h a (by simp)]
    exact ih (fun b hb => h b (by simp [hb]))

theorem reverseApply_sum {T X : Type} [Fintype X] (step : T → X → X)
    (tasks : List T)
    (h : ∀ a ∈ tasks, ∀ test : X → ℚ, ∑ x, test (step a x) = ∑ x, test x)
    (test : X → ℚ) :
    (∑ x, test (reverseApply step tasks x)) = ∑ x, test x := by
  induction tasks generalizing test with
  | nil => rfl
  | cons a rest ih =>
    change (∑ x, (fun y => test (step a y)) (reverseApply step rest x)) = _
    exact (ih (fun b hb => h b (by simp [hb])) (fun y => test (step a y))).trans
      (h a (by simp) test)

/-- Changes are confined to the targets not yet restored. -/
def AgreesOutside {T C A : Type} (target : T → C) (tasks : List T)
    (current original : C → A) : Prop :=
  ∀ c, c ∉ tasks.map target → current c = original c

/-- An address reads no target at its own position or later in the read order.
The property allows repeated targets, including shared Merkle path slots. -/
def Triangular {T Q C A : Type} (target : T → C) (address : T → (C → A) → Q) :
    List T → Prop
  | [] => True
  | a :: rest =>
      (∀ current original, AgreesOutside target (a :: rest) current original →
        address a current = address a original) ∧ Triangular target address rest

/-- Triangularity supplies the single-coordinate address stability needed for
an involutive swap, for each task in the list. -/
theorem Triangular.own {T Q C A : Type} {target : T → C}
    {address : T → (C → A) → Q} {tasks : List T}
    (ordered : Triangular target address tasks) (a : T) (ha : a ∈ tasks)
    (current original : C → A)
    (outside : ∀ c, c ≠ target a → current c = original c) :
    address a current = address a original := by
  induction tasks with
  | nil => simp at ha
  | cons b rest ih =>
    rcases List.mem_cons.mp ha with heq | ha
    · subst a
      apply ordered.1
      intro c hc
      exact outside c (fun e => hc (by simp [e]))
    · exact ih ordered.2 ha

/-- Removing duplicate tasks preserves the address dependency order. -/
theorem Triangular.sublist {T Q C A : Type} {target : T → C}
    {address : T → (C → A) → Q} {small big : List T}
    (ordered : Triangular target address big) (hsub : small.Sublist big) :
    Triangular target address small := by
  induction hsub with
  | slnil => trivial
  | cons a h ih => exact ih ordered.2
  | cons_cons a h ih =>
    refine ⟨?_, ih ordered.2⟩
    intro current original outside
    apply ordered.1
    intro c hc
    exact outside c (fun hm => hc ((List.Sublist.cons_cons a h).map target |>.subset hm))

def readback {T Q C A : Type} (target : T → C) (address : T → (C → A) → Q)
    (H : Q → A) : List T → (C → A) → (C → A)
  | [], current => current
  | a :: rest, current =>
      readback target address H rest
        (Function.update current (target a) (H (address a current)))

theorem readback_reconstruct {T Q C A : Type} (target : T → C)
    (address : T → (C → A) → Q) (H : Q → A) (tasks : List T)
    (original current : C → A) (ordered : Triangular target address tasks)
    (outside : AgreesOutside target tasks current original)
    (installed : ∀ a ∈ tasks, H (address a original) = original (target a)) :
    readback target address H tasks current = original := by
  induction tasks generalizing current with
  | nil =>
    funext c
    exact outside c (by simp)
  | cons a rest ih =>
    have ha := ordered.1 current original outside
    simp only [readback, ha, installed a (by simp)]
    apply ih _ ordered.2
    · intro c hc
      by_cases heq : c = target a
      · subst c; simp
      · rw [Function.update_of_ne heq]
        exact outside c (by simpa [heq] using hc)
    · intro b hb
      exact installed b (by simp [hb])

/-- Seed coordinates outside the processed target set are untouched. -/
theorem reverseApply_outside {T X C A : Type} (step : T → X → X)
    (target : T → C) (seed : X → C → A)
    (unchanged : ∀ a x c, c ≠ target a → seed (step a x) c = seed x c)
    (tasks : List T) (x : X) :
    AgreesOutside target tasks (seed (reverseApply step tasks x)) (seed x) := by
  intro c hc
  apply reverseApply_preserves step tasks (fun y => seed y c)
  intro a ha y
  exact unchanged a y c (fun heq => hc (List.mem_map.mpr ⟨a, ha, heq.symm⟩))

/-- Reverse swaps install all original labels, provided target slots are
unique and the original addresses are fresh and pairwise distinct. Local
step laws are the only assumptions on the swapping implementation. -/
theorem reverseApply_install {T X Q C A : Type} (step : T → X → X)
    (target : T → C) (address : T → (C → A) → Q)
    (seed : X → C → A) (oracle : X → Q → A) (blocked : Q → Prop)
    (seed_other : ∀ a x c, c ≠ target a → seed (step a x) c = seed x c)
    (oracle_other : ∀ a x q, q ≠ address a (seed x) →
      oracle (step a x) q = oracle x q)
    (install : ∀ a x, ¬ blocked (address a (seed x)) →
      oracle (step a x) (address a (seed x)) = seed x (target a))
    (tasks : List T) (x : X)
    (ordered : Triangular target address tasks)
    (unique : (tasks.map target).Nodup)
    (distinct : (tasks.map (fun a => address a (seed x))).Nodup)
    (fresh : ∀ a ∈ tasks, ¬ blocked (address a (seed x))) :
    ∀ a ∈ tasks,
      oracle (reverseApply step tasks x) (address a (seed x)) = seed x (target a) := by
  induction tasks with
  | nil => simp
  | cons a rest ih =>
    have hu := List.nodup_cons.mp unique
    have hd := List.nodup_cons.mp distinct
    have outside := reverseApply_outside step target seed seed_other rest x
    have ha : address a (seed (reverseApply step rest x)) = address a (seed x) := by
      apply ordered.1
      intro c hc
      exact outside c (fun h => hc (by simp [h]))
    intro b hb
    rcases List.mem_cons.mp hb with heq | hb
    · subst b
      change oracle (step a (reverseApply step rest x)) (address a (seed x)) = _
      rw [← ha, install a _ (by rw [ha]; exact fresh a (by simp))]
      exact outside (target a) hu.1
    · change oracle (step a (reverseApply step rest x)) (address b (seed x)) = _
      rw [oracle_other a _ _ (by
        rw [ha]
        intro heq
        exact hd.1 (List.mem_map.mpr ⟨b, hb, heq⟩))]
      exact ih ordered.2 hu.2 hd.2 (fun c hc => fresh c (by simp [hc])) b hb

end
end ManySpend.RplOrdered
#print axioms ManySpend.RplOrdered.reverseApply_preserves
#print axioms ManySpend.RplOrdered.reverseApply_sum
#print axioms ManySpend.RplOrdered.readback_reconstruct

#print axioms ManySpend.RplOrdered.reverseApply_outside
#print axioms ManySpend.RplOrdered.reverseApply_install

#print axioms ManySpend.RplOrdered.Triangular.own
#print axioms ManySpend.RplOrdered.Triangular.sublist
