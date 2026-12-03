import ProgrammedBadTransport
import Mathlib.Tactic

/-! Coordinate-pair union accounting, including BOTH adjacent hybrids and
initial-store keys. Atomic collision bounds are explicit law premises; this
file does not infer them from marginals or from a whole-vector key bound. -/
set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators
namespace HonestCall.RevPublic
open HonestCall
variable {T I : Type} [DecidableEq I]

theorem mass_union (L : Law T) (e f : T → Prop) :
    L.mass (fun x => e x ∨ f x) ≤ L.mass e + L.mass f :=
  mass_le_add_bad L _ _ _ (by intro x hx; simp [hx])

theorem mass_exists_finset (L : Law T) (s : Finset I) (e : I → T → Prop) :
    L.mass (fun x => ∃ i ∈ s, e i x) ≤ ∑ i ∈ s, L.mass (e i) := by
  induction s using Finset.induction_on with
  | empty => simp [Law.mass]
  | @insert i s hi ih =>
    have bound := mass_union L (e i) (fun x => ∃ j ∈ s, e j x)
    have eq : (fun x => ∃ j ∈ insert i s, e j x) =
        (fun x => e i x ∨ ∃ j ∈ s, e j x) := by
      funext x; simp
    rw [eq, Finset.sum_insert hi]
    linarith

/-- One selected call, two adjacent hybrids, c key coordinates per call,
n-1 other ordinals, and m initial keys. The two hybrid events are charged as
a union rather than assumed independent. -/
theorem key_pair_count (L : Law T) (n c m : Nat) (atom : ℚ)
    (cross : (Fin 2 × Fin (n-1) × Fin c × Fin c) → T → Prop)
    (initial : (Fin 2 × Fin c × Fin m) → T → Prop)
    (crossAtom : ∀ i, L.mass (cross i) ≤ atom)
    (initialAtom : ∀ i, L.mass (initial i) ≤ atom) :
    L.mass (fun x => (∃ i, cross i x) ∨ ∃ i, initial i x) ≤
      (2 * (n-1 : Nat) * c * c + 2 * c * m : Nat) * atom := by
  have hc := mass_exists_finset L Finset.univ cross
  have hi := mass_exists_finset L Finset.univ initial
  have bc : (∑ i, L.mass (cross i)) ≤ ∑ _i : (Fin 2 × Fin (n-1) × Fin c × Fin c), atom :=
    Finset.sum_le_sum (fun i _ => crossAtom i)
  have bi : (∑ i, L.mass (initial i)) ≤ ∑ _i : (Fin 2 × Fin c × Fin m), atom :=
    Finset.sum_le_sum (fun i _ => initialAtom i)
  have hu := mass_union L (fun x => ∃ i, cross i x) (fun x => ∃ i, initial i x)
  simp only [Finset.mem_univ, true_and, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at hc hi bc bi
  push_cast
  push_cast at bc bi
  nlinarith

/-- Exact sum of the per-ordinal pair allowance. No endpoint-only budget is
substituted for a hybrid budget here. The initial store contributes linearly. -/
theorem summed_key_pairs (n c m : Nat) (atom : ℚ) :
    sumCalls (fun _ => (2 * (n-1) * c * c + 2 * c * m : Nat) * atom) n =
      (2 * n * (n-1) * c * c + 2 * n * c * m : Nat) * atom := by
  have constant : ∀ (a : ℚ) t, sumCalls (fun _ => a) t = t*a := by
    intro a t
    induction t with
    | zero => simp [sumCalls]
    | succ t ih => simp only [sumCalls, ih, Nat.cast_add, Nat.cast_one]; ring
  rw [constant]
  push_cast
  ring

end HonestCall.RevPublic
end
#print axioms HonestCall.RevPublic.mass_union
#print axioms HonestCall.RevPublic.mass_exists_finset
#print axioms HonestCall.RevPublic.key_pair_count
#print axioms HonestCall.RevPublic.summed_key_pairs
