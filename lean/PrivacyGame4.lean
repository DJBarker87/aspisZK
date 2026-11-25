import PrivacyGame2
import PrivacyGame3

/-! Fourth pass: the baseline repair fixes the previous hidden-refill example,
but shared slots expose a different obstruction. A shared read uses H in all
games; its answer can enter the publication. B1 and witness-independent
publication marginals do not imply independence of that publication from H.
This is the requested stop-on-counterexample branch, not a chain theorem.
All spaces are finite; the unused second bit is the independent prover tape.
Observer/prover coins are singleton types. No generated file is changed. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.PrivacyGame

namespace RepairedHiddenExample
open ChainObstruction

/-- The old one-read Bool example after the repair: det is empty, so the
observer uses the SAME baseline H in both phases, irrespective of the tape. -/
def repairedView (x : Space) : Bool × Bool := (oracle x false, oracle x false)

theorem repaired_exact :
    SameLaw (uniform (X := Space)) repairedView
      (uniform (X := Space)) g4View := by
  intro v
  rfl

theorem repaired_disagreement :
    mass (uniform (X := Space)) (fun x => distinguish (repairedView x)) = 0 := by
  simp [mass, distinguish, repairedView]
end RepairedHiddenExample

namespace SharedSlotObstruction

/-- A complete uniform oracle on the singleton address type is one bit;
the independent second bit is the ignored coordinate of the shared slot. -/
abbrev Space := Bool × Bool
def oracle (x : Space) (_ : Unit) : Bool := x.1
def tape (x : Space) : Bool := x.2
def shared (_ : Fin 1) : Prop := True
def determined (_ : Fin 1) : Prop := False
def readAddress (_ : Fin 1) : Unit := ()
def det (_ : Bool) (_ : Unit) : Option Bool := none

/-- One shared read, publishing exactly its answer. There is no labelled
distinct pair and no intentional reread. -/
def prover : Prover Unit Bool Bool where
  slots := 1
  next := fun _ => some ()
  output := fun t => (t.headD none).getD false
  distinct := fun _ _ => False

def publication (x : Space) : Bool := prover.publish (oracle x)

theorem publication_shared (x : Space) : publication x = x.1 := by
  simp [publication, Prover.publish, Prover.past, OracleSplit.answers, prover, oracle]

/-- Fresh-tape publication law, computed from the ACTUAL shared-slot run. -/
def pub (pi : Bool) : ℚ := mass (uniform (X := Space)) (fun x => publication x = pi)

theorem pub_uniform (pi : Bool) : pub pi = uniform pi := by
  cases pi <;> norm_num [pub, publication_shared, mass, uniform,
    Fintype.sum_prod_type, Fintype.sum_bool]

/-- T1, for ALL witnesses (not merely one valid witness). Every witness has
this same prover and hence the same fresh-tape publication law. -/
theorem t1 (w w' : Bool) (pi : Bool) :
    mass (uniform (X := Space)) (fun x => (fun _ : Bool => publication x) w = pi) =
    mass (uniform (X := Space)) (fun x => (fun _ : Bool => publication x) w' = pi) := rfl

/-- B1 with coverage in both directions and answer consistency. The only
slot is shared, hence is neither determined nor hidden; det is empty. -/
theorem b1 (x : Space) (a : Unit) (b : Bool) :
    det (publication x) a = some b ↔
      ∃ j : Fin 1, determined j ∧ readAddress j = a ∧ tape x = b := by
  simp [det, determined]

theorem slot_carrier_form (j : Fin 1) : shared j := trivial

/-- One legal postpublication query; D1 has no queries. The output tests
whether the oracle answer equals the published bit. -/
def observer : Observer Unit Bool Bool 1 where
  inFirst := fun _ => false
  firstClosed := by intros; rfl
  before := fun _ => none
  after := fun _ _ => some ()
  output := fun pi t => decide (t = [some pi])

def view (pi h : Bool) : Bool × Bool :=
  (pi, ((trace observer (table (fun _ : Unit => h)) pi 1).headD none).getD false)

theorem view_eq (pi h : Bool) : view pi h = (pi, h) := by
  simp [view, trace, OracleSplit.answers, Observer.next, observer, table]

theorem observer_output (pi h : Bool) :
    observer.output pi (trace observer (table (fun _ : Unit => h)) pi 1) =
      decide (pi = h) := by
  simp [trace, OracleSplit.answers, Observer.next, observer, table, eq_comm]

/-- All four real-side games use H at the shared slot, for the prover and
observer alike. No cache/tape/hidden-table operation changes this run. -/
def g0 (x : Space) : Bool × Bool := view (publication x) x.1
def g1 : Space → Bool × Bool := g0
def g2 : Space → Bool × Bool := g0
def g3 : Space → Bool × Bool := g0

/-- Ideal: publication from pub, independent uniform baseline H. With empty
det this same H serves the observer in both phases. -/
def idealWeight (x : Bool × Bool) : ℚ := pub x.1 * uniform x.2
def g4 (x : Bool × Bool) : Bool × Bool := view x.1 x.2
def accepts (v : Bool × Bool) : Prop := v.1 = v.2

def Alias (_ : Space) : Prop :=
  ∃ j k : Fin 1, j < k ∧ prover.distinct j k ∧ readAddress j = readAddress k
def PreAny (_ : Space) : Prop := ∃ j : Fin 1, ¬shared j
def Hit (_ : Space) : Prop := ∃ j : Fin 1, ¬shared j ∧ ¬determined j

theorem bad_events_zero :
    mass (uniform (X := Space)) Alias + mass (uniform (X := Space)) PreAny +
      mass (uniform (X := Space)) Hit = 0 := by
  simp [mass, Alias, PreAny, Hit, shared, prover]

theorem g3_accepts : mass (uniform (X := Space)) (fun x => accepts (g3 x)) = 1 := by
  norm_num [g3, g0, view_eq, publication_shared, accepts, mass, uniform,
    Fintype.sum_prod_type, Fintype.sum_bool]

theorem g4_accepts : mass idealWeight (fun x => accepts (g4 x)) = 1 / 2 := by
  norm_num [g4, view_eq, accepts, mass, idealWeight, pub_uniform, uniform,
    Fintype.sum_prod_type, Fintype.sum_bool]

/-- The repaired general exact hop is still false in the presence of shared
H-dependent publication. There are no determined-address conflicts at all. -/
theorem repaired_exact_hop_34_false :
    ¬SameLaw (uniform (X := Space)) g3 idealWeight g4 := by
  intro h
  have he := law_event h accepts
  rw [g3_accepts, g4_accepts] at he
  norm_num at he

/-- This time even the requested total bound fails: advantage 1/2, bad mass 0. -/
theorem privacy_chain_bound_false :
    ¬ |mass (uniform (X := Space)) (fun x => accepts (g0 x)) -
        mass idealWeight (fun x => accepts (g4 x))| ≤
      mass (uniform (X := Space)) Alias + mass (uniform (X := Space)) PreAny +
        mass (uniform (X := Space)) Hit := by
  change ¬ |mass (uniform (X := Space)) (fun x => accepts (g3 x)) - _| ≤ _
  rw [g3_accepts, g4_accepts, bad_events_zero]
  norm_num

end SharedSlotObstruction

#print axioms ChainObstruction.exact_hop_34_false
#print axioms RepairedHiddenExample.repaired_exact
#print axioms RepairedHiddenExample.repaired_disagreement
#print axioms SharedSlotObstruction.pub_uniform
#print axioms SharedSlotObstruction.t1
#print axioms SharedSlotObstruction.b1
#print axioms SharedSlotObstruction.slot_carrier_form
#print axioms SharedSlotObstruction.observer_output
#print axioms SharedSlotObstruction.bad_events_zero
#print axioms SharedSlotObstruction.g3_accepts
#print axioms SharedSlotObstruction.g4_accepts
#print axioms SharedSlotObstruction.repaired_exact_hop_34_false
#print axioms SharedSlotObstruction.privacy_chain_bound_false
end PTOP.PrivacyGame
