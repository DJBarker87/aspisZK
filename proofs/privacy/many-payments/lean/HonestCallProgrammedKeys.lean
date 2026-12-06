import HonestCallProgrammedPublic

/-! Lead ruling 19:55: keys overlap by coordinate, including the initial
reservation store. Real and simulator batches are selected per hybrid.
This changes only the charged event; no execution or store is changed. -/
set_option autoImplicit false
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2
variable {Secrets Public Request Publication Q A Ctx Seed K : Type}

def KeyClash (batch : Draw Secrets Q A Seed → Nat → List K)
    (initial : Draw Secrets Q A Seed → List K) (k : Nat) (d : Draw Secrets Q A Seed)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  ∃ a ∈ batch d k, a ∈ initial d ∨
    ∃ j r x, j ≠ k ∧ Entry.event (.request j r x) ∈ log ∧ a ∈ batch d j

theorem initial_clash (batch : Draw Secrets Q A Seed → Nat → List K)
    (initial : Draw Secrets Q A Seed → List K) (k : Nat) (d : Draw Secrets Q A Seed)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) (a : K)
    (ha : a ∈ batch d k) (hi : a ∈ initial d) : KeyClash batch initial k d log :=
  ⟨a,ha,Or.inl hi⟩

theorem coordinate_clash (batch : Draw Secrets Q A Seed → Nat → List K)
    (initial : Draw Secrets Q A Seed → List K) (k j : Nat) (d : Draw Secrets Q A Seed)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) (r : Request) (x : Public) (a : K)
    (ha : a ∈ batch d k) (hj : a ∈ batch d j) (ne : j ≠ k)
    (reached : Entry.event (.request j r x) ∈ log) : KeyClash batch initial k d log :=
  ⟨a,ha,Or.inr ⟨j,r,x,ne,reached,hj⟩⟩

end HonestCall.RevPublic
#print axioms HonestCall.RevPublic.initial_clash
#print axioms HonestCall.RevPublic.coordinate_clash
