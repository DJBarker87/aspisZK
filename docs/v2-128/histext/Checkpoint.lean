import histext.History

noncomputable section
namespace V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

abbrev Archive := List (ℕ × Digest24)
def used (xs : List Action) := (payments xs).map fun p => p.e.pub.nullifier

def push (F : Forest) (a : Action) : Forest := fun j =>
  if dest a = j then F j ++ [child a] else F j

/-- The index in the archive counts prior appends. Multiple publications
at one cut are allowed. -/
def permit (xs : List Action) (F : Forest) (store : Archive) (a : Action) :=
  (F (dest a)).length < 2^20 ∧
    match a with
    | .inl d => depositOK d ∧ d.pairIdx = (F ⟨d.lane,d.laneLt⟩).length
    | .inr p => (p.checkpoint,p.e.pub.anchorRoot) ∈ store ∧ p.e.pub.nullifier ∉ used xs

inductive Reach : List Action → Forest → Archive → Prop
  | start : Reach [] (fun _ => []) []
  | publish {xs F store} : Reach xs F store →
      Reach xs F ((xs.length,root 23 (leaves F)) :: store)
  | add {xs F store a} : Reach xs F store → permit xs F store a →
      Reach (xs ++ [a]) (push F a) store

def current (xs : List Action) (store : Archive) :=
  ∀ c ∈ store, c.1 ≤ xs.length ∧ c.2 = root 23 (leaves (snapshot xs c.1))

theorem unchanged (xs : List Action) (a : Action) (i : ℕ) (le : i ≤ xs.length) :
    snapshot (xs ++ [a]) i = snapshot xs i := by
  unfold snapshot
  rw [List.take_append_of_le_length le]

theorem extendOrder {xs : List Action} {store : Archive} {a : Action}
    (hist : current xs store) (ord : ordered xs) (ok : permit xs (forest xs) store a) :
    ordered (xs ++ [a]) := by
  intro i hi
  simp only [List.length_append,List.length_singleton] at hi
  rw [unchanged xs a i (by omega)]
  by_cases before : i < xs.length
  · rw [List.getElem_append_left before]
    have old := ord i before
    cases h : xs[i] with
    | inl d => rwa [h] at old
    | inr p =>
      rw [h] at old
      dsimp only
      rw [unchanged xs a p.checkpoint (old.2.1.trans before.le)]
      exact old
  · have last : i = xs.length := by omega
    subst i
    rw [List.getElem_append_right le_rfl,List.getElem_singleton]
    have same : snapshot xs xs.length = forest xs := by simp [snapshot]
    rw [same]
    cases a with
    | inl d => exact ok
    | inr p =>
      have anchor := hist _ ok.2.1
      dsimp only
      rw [unchanged xs _ p.checkpoint anchor.1]
      exact ⟨ok.1,anchor⟩

theorem invariant {xs : List Action} {F : Forest} {store : Archive} (run : Reach xs F store) :
    F = forest xs ∧ current xs store ∧ ordered xs ∧ (used xs).Nodup := by
  induction run with
  | start => exact ⟨by funext j; simp [forest],by simp [current],by simp [ordered],
      by simp [used,payments]⟩
  | @publish xs F store _ ih =>
    obtain ⟨rfl,old,ord,fresh⟩ := ih
    refine ⟨rfl,?_,ord,fresh⟩
    intro c hc
    rcases List.mem_cons.mp hc with h | h
    · subst c
      simp [snapshot]
    · exact old _ h
  | @add xs F store a _ ok ih =>
    obtain ⟨rfl,old,ord,fresh⟩ := ih
    refine ⟨?_,?_,extendOrder old ord ok,?_⟩
    · funext j
      exact (append xs a j).symm
    · intro c hc
      have e := old c hc
      rw [unchanged xs a _ e.1]
      exact ⟨e.1.trans (by simp),e.2⟩
    · cases a with
      | inl d => simpa [used,payments,List.filterMap_cons,Sum.getRight?] using fresh
      | inr p =>
        have ne : p.e.pub.nullifier ∉ used xs := ok.2.2
        simpa [used,payments,List.nodup_append,List.disjoint_singleton] using And.intro fresh ne

def executed (xs : List Action) := ∃ F store, Reach xs F store

#print axioms unchanged
#print axioms extendOrder
#print axioms invariant
end V2Model.B3.Hist
