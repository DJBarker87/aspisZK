import HostRecorded
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

theorem steps_original {c : ℕ} (run : Steps e t c l) {i : Fin Q} (mem : i ∈ l) :
    producerAt e t i := by
  induction run with
  | nil => contradiction
  | push a _ prod _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | old
    · exact prod
    exact ih old

theorem find_member {i : Test} {k : ℕ} {a : SlotRecord Q}
    (found : findSlot t i k l = some a) : a.pos ∈ l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [findSlot] at found
    split at found
    · split at found
      · obtain rfl := Option.some.inj found
        exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih found)
    exact List.mem_cons_of_mem _ (ih found)

theorem script_original (r : Recorded t e l) (i : Test) (k : ℕ) (lt : k < arity i) :
    producerAt e t (script r i k).pos := by
  obtain ⟨c,steps⟩ := r.clock
  obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp (r.complete i k lt)
  rw [script,found]
  exact steps_original steps (find_member found)

theorem script_earliest (r : Recorded t e l) (i : Test) (k : ℕ) (lt : k < arity i)
    (j : Fin Q) (eq : input t (script r i k).pos = input t j) :
    (script r i k).pos ≤ j := by
  by_contra! h
  exact (script_original r i k lt).1 j h eq.symm

theorem script_unique {l' : List (Fin Q)} (r : Recorded t e l) (r' : Recorded t e l')
    (i : Test) (k : ℕ) (lt : k < arity i)
    (eq : input t (script r i k).pos = input t (script r' i k).pos) :
    (script r i k).pos = (script r' i k).pos :=
  le_antisymm (script_earliest r i k lt _ eq) (script_earliest r' i k lt _ eq.symm)

#print axioms steps_original
#print axioms find_member
#print axioms script_original
#print axioms script_earliest
#print axioms script_unique
end
end V2.Refine
