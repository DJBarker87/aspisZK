import MonitorFor

noncomputable section
namespace V2.Coupling.Capacity
open PMF ZK3 Sound.RO Sound.RO.Exchange MultiRho3
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Count free slots. A reservation refusal sets the observed flag permanently.
On admission a request uses one slot plus any reservations for retries.
The schedule can depend on the entire sample and the history along its path. -/
abbrev Schedule := ℕ → Option ℕ

def flag (s : Schedule) : ℕ → ℕ → Bool
  | 0, _ => false
  | _+1, 0 => true
  | n+1, k+1 =>
    match s n with
    | none => true
    | some extra => if extra ≤ k then flag s n (k-extra) else true

theorem capacity (s : Schedule) (n k : ℕ) (h : k < n) : flag s n k = true := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [flag]
      cases s n with
      | none => rfl
      | some extra =>
        simp only [ih (k-extra) (by omega), ite_self]

variable {I : Type} (j : I)

/-- The client records the presence of a seed error, retaining the flag
even when later requests succeed. -/
def probe : (n : ℕ) → Bool → Client I Bool n 0
  | 0, seen => .done (PMF.pure seen)
  | n+1, seen => .pay j fun a => probe n (if a = .failedSeed then true else seen)

variable (e : Fin orderF ≃ Sound.F) (family : I → PublicPayment)

theorem simulated (n : ℕ) (seen : Bool) (h : Store) :
    interact e family (probe j n seen) h = PMF.pure seen := by
  induction n generalizing h with
  | zero => rw [probe,interact]
  | succ n ih =>
    rw [probe,interact]
    refine (bindSame _ _ (fun _ => PMF.pure seen) ?_).trans (PMF.bind_const _ _)
    intro o ho
    rw [ite_eq_right (noSeedError e _ o ho)]
    exact ih _

variable {X : Type} (steps : X → Schedule)
def observed (n k : ℕ) (x : X) := PMF.pure (flag (steps x) n k)

theorem refused (law : PMF X) (n k : ℕ) (h : k < n) :
    law.bind (observed steps n k) = PMF.pure true := by
  have eq : observed steps n k = fun _ => PMF.pure true := by
    funext x
    rw [observed,capacity _ _ _ h]
  rw [eq, PMF.bind_const]

theorem separated (law : PMF X) (n k : ℕ) (h : k < n) (d : ℝ)
    (close : Close (law.bind (observed steps n k)) (interact e family (probe j n false) start) d) :
    1 ≤ d := by
  rw [refused steps law n k h,simulated] at close
  simpa [yes] using close (fun b => PMF.pure b)

#print axioms capacity
#print axioms simulated
#print axioms refused
#print axioms separated
end V2.Coupling.Capacity
