import ZK.Composition

noncomputable section
namespace V2.ZK.Campaign
open PMF

/-- The state includes the oracle history. Only the final view is tested.
The index may depend on every earlier response, including aborts. -/
structure Plan (S I View : Type) where
  menu : List I
  choose : ℕ → S → Fin menu.length
  real : I → S → PMF S
  sim : I → S → PMF S
  finish : S → PMF View

variable {S I View : Type} (d : Plan S I View)

def step (f : I → S → PMF S) (i : ℕ) (x : S) := f (d.menu.get (d.choose i x)) x

def run (f : I → S → PMF S) : ℕ → ℕ → S → PMF View
  | 0,_ => d.finish
  | n+1,i => fun x => (step d f i x).bind (run f n (i+1))

/-- Replace the first real call, then average over the new simulated prefix.
The one-call comparison includes the entire real continuation. -/
theorem hybrid [Fintype S] (n i : ℕ) (ε : ℝ)
    (single : ∀ j l, i ≤ j → j+l+1 = i+n → ∀ x,
      Close ((step d d.real j x).bind (run d d.real l (j+1)))
        ((step d d.sim j x).bind (run d d.real l (j+1))) ε)
    (x : S) : Close (run d d.real n i x) (run d d.sim n i x) (n*ε) := by
  induction n generalizing i x with
  | zero => simpa only [run,Nat.cast_zero,zero_mul] using Close.same (d.finish x)
  | succ n ih =>
    have later := mixture (step d d.sim i x) (run d d.real n (i+1))
      (run d d.sim n (i+1)) (fun _ => n*ε)
      (ih (i+1) (fun j l a b => single j l (by omega) (by omega)))
    apply ((single i n le_rfl (by omega) x).trans later).mono
    rw [avg,← Finset.sum_mul,mass,one_mul,Nat.cast_succ,add_mul,one_mul,add_comm]

/-- Count other honest invocations and requested proofs at the same cap.
The distinguished proof has its own internal labels and public read. -/
def reads (n q k p : ℕ) := q + 1369*k + 2^28*(p+(n-1))

def bound (n q k p U f : ℕ) := min 1 (n * charge (reads n q k p) U f)

theorem campaign [Fintype S] (n q k p U f : ℕ) (start : PMF S)
    (single : ∀ j l, j+l+1 = n → ∀ x,
      Close ((step d d.real j x).bind (run d d.real l (j+1)))
        ((step d d.sim j x).bind (run d d.real l (j+1)))
        (min 1 (charge (reads n q k p) U f))) :
    Close (start.bind (run d d.real n 0)) (start.bind (run d d.sim n 0)) (bound n q k p U f) := by
  have h := mixture start _ _ _ (hybrid d n 0 _ (fun j l _ b => single j l (by omega)))
  rw [avg,← Finset.sum_mul,mass,one_mul] at h
  intro test
  exact le_min (Close.one _ _ test)
    ((h test).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)))

#print axioms hybrid
#print axioms campaign
end V2.ZK.Campaign
