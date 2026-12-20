import Mathlib.Data.List.Forall2

/-! Relate the reverse insertion stack to the ordered, filtered source.
Preserve multiplicity even for identical instructions and equal payloads. -/
set_option autoImplicit false
namespace AspisE2E.HarvestOrder
variable {R E V : Type} {rel : R → E → Prop} {take : R → Bool}

def Ordered (rel : R → E → Prop) (take : R → Bool) (rs : List R) (es : List E) : Prop :=
  List.Forall₂ rel (rs.filter take).reverse es

theorem single {r : R} {evs : List E}
    (le : evs.length ≤ 1) (selected : take r = true ↔ evs.length = 1)
    (origin : ∀ e ∈ evs, rel r e) : Ordered rel take [r] evs := by
  cases evs with
  | nil =>
    have h : take r = false := by simpa using selected
    simp [Ordered, h]
  | cons e es =>
    have he : es = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at le; omega)
    subst es
    have h := selected.mpr rfl
    simpa [Ordered, h] using origin e (by simp)

theorem append {xs ys : List R} {es fs : List E}
    (left : Ordered rel take xs es) (right : Ordered rel take ys fs) :
    Ordered rel take (xs ++ ys) (fs ++ es) := by
  unfold Ordered at *
  rw [List.filter_append, List.reverse_append]
  exact List.rel_append right left

theorem recover {rs : List R} {es : List E}
    (h : Ordered rel take rs es) (get : R → Option V) (payload : E → V)
    (read : ∀ r e, rel r e → get r = some (payload e)) :
    (rs.filter take).filterMap get = es.reverse.map payload := by
  suffices hr : ∀ (roots : List R) (events : List E), List.Forall₂ rel roots events →
      roots.filterMap get = events.map payload by
    have eq := hr _ _ h
    simpa [List.filterMap_reverse, List.map_reverse] using congrArg List.reverse eq
  intro roots events proof
  induction proof with
  | nil => rfl
  | cons he _ ih => simp [read _ _ he, ih]

/-- Only the lane count before this insertion and the new payload
are needed to determine the next update. -/
def increment (ns : Fin 8 → Nat) (i : Fin 8) : Fin 8 → Nat :=
  fun j => if j = i then ns i + 1 else ns j

variable {T P : Type}

def replayValues (finish : T → P) (step : Fin 8 → Nat → V → T → (T → P) → P) :
    List (Fin 8 × V) → T → (Fin 8 → Nat) → P
  | [], t, _ => finish t
  | (i, v) :: xs, t, ns =>
      step i (ns i) v t fun t' => replayValues finish step xs t' (increment ns i)

theorem replayValues_eq {X : Type}
    (finish : T → P) (step : Fin 8 → Nat → V → T → (T → P) → P)
    (input : E → Fin 8 × V) (counts : X → Fin 8 → Nat) (push : X → E → X)
    (update : ∀ x e, counts (push x e) = increment (counts x) (input e).1)
    (scan : List E → T → X → P)
    (nil : ∀ t x, scan [] t x = finish t)
    (cons : ∀ e es t x, scan (e :: es) t x =
      step (input e).1 (counts x (input e).1) (input e).2 t
        (fun t' => scan es t' (push x e)))
    (es : List E) (t : T) (x : X) :
    replayValues finish step (es.map input) t (counts x) = scan es t x := by
  induction es generalizing t x with
  | nil => exact (nil t x).symm
  | cons e es ih =>
    rw [List.map_cons, cons]
    rw [replayValues, ← update]
    exact congrArg (step _ _ _ _) (funext fun t' => ih t' _)

#print axioms single
#print axioms append
#print axioms recover
#print axioms replayValues_eq
end AspisE2E.HarvestOrder
