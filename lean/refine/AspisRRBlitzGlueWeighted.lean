import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace AspisRR.BlitzGlue
variable {X Y : Type}
def ws (l : List (X × ℚ)) (f : X → ℚ) : ℚ := (l.map fun z => z.2 * f z.1).sum
@[simp] theorem ws_nil (f : X → ℚ) : ws [] f = 0 := rfl
@[simp] theorem ws_cons (z : X × ℚ) (l : List (X × ℚ)) (f : X → ℚ) :
    ws (z :: l) f = z.2 * f z.1 + ws l f := rfl

theorem ws_add (l : List (X × ℚ)) (f g : X → ℚ) :
    ws l (fun x => f x + g x) = ws l f + ws l g := by
  induction l with
  | nil => simp
  | cons z l ih => simp only [ws_cons, ih]; ring

theorem ws_mul (l : List (X × ℚ)) (c : ℚ) (f : X → ℚ) :
    ws l (fun x => c * f x) = c * ws l f := by
  induction l with
  | nil => simp
  | cons z l ih => simp only [ws_cons, ih]; ring

theorem ws_const (l : List (X × ℚ)) (c : ℚ) : ws l (fun _ => c) = (l.map Prod.snd).sum * c := by
  induction l with
  | nil => simp [ws]
  | cons z l ih => simp only [ws_cons, ih, List.map_cons, List.sum_cons]; ring

theorem ws_swap (l : List (X × ℚ)) (r : List (Y × ℚ)) (f : X → Y → ℚ) :
    ws l (fun x => ws r (f x)) = ws r (fun y => ws l (fun x => f x y)) := by
  induction l with
  | nil => simp only [ws_nil]; rw [ws_const]; simp
  | cons z l ih => simp only [ws_cons, ws_add, ws_mul, ih]
end AspisRR.BlitzGlue
namespace AspisRR.BlitzGlue
variable {X Y : Type}
def pairW (r : List (Y × ℚ)) : List (X × ℚ) → List ((X × Y) × ℚ)
  | [] => []
  | z :: l => r.map (fun u => ((z.1, u.1), z.2 * u.2)) ++ pairW r l

theorem ws_pair (l : List (X × ℚ)) (r : List (Y × ℚ)) (f : X × Y → ℚ) :
    ws (pairW r l) f = ws l (fun x => ws r (fun y => f (x,y))) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [pairW, ws, List.map_append, List.sum_append, List.map_map, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    exact mul_assoc _ _ _
end AspisRR.BlitzGlue

#check @AspisRR.BlitzGlue.ws_swap
#check @AspisRR.BlitzGlue.ws_pair
#print axioms AspisRR.BlitzGlue.ws_swap
#print axioms AspisRR.BlitzGlue.ws_pair
