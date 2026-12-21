import b3replay.Pin5Air

noncomputable section
namespace V2Model.B3Replay
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.ZK.Honest.Trial.Domain
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

def point (x y : ℕ) : Point := (x,y)

/-- A step in the binary expansion of an exponent. Only the two products
of points with literal coordinates need evaluation. -/
abbrev PowerAt (n x y : ℕ) : Prop := power n = (point x y)

theorem seed : PowerAt 1 2 1268011823 := by
  unfold PowerAt
  decide +kernel

theorem doubleAt {n x y : ℕ} (h : PowerAt n x y) (u v : ℕ)
    (step : mul (point x y) (point x y) = (point u v)) : PowerAt (n+n) u v := by
  unfold PowerAt at *
  rw [powerAdd,h,step]

theorem oddAt {n x y : ℕ} (h : PowerAt n x y) (u v : ℕ)
    (step : mul (mul (point x y) (point x y)) g = (point u v)) : PowerAt (n+n+1) u v := by
  unfold PowerAt at *
  rw [powerAdd (n+n) 1,powerAdd n n,h,show power 1 = g from seed,step]

theorem fibre {n x y : ℕ} (u : ℕ) (h : PowerAt n x y)
    (idx : 128 + 512 * rev 21 u = n) : factored u = (point x y) := by
  rw [tables,direct,idx]
  exact h

def GoodRow (i : Line₁) (words : Fin 5 → ℕ) :=
  ∀ k, words k < p ∧ (words k : M) * divisor i k = 1

def row (a b c d e : ℕ) (k : Fin 5) : ℕ :=
  match k.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

theorem verifyRow (i : Line₁) {x y a b c d : ℕ} (w : Fin 5 → ℕ)
    (pt : factored (line i).val = (point x y))
    (lo : factored (line (i.1,0)).val = (point a b))
    (hi : factored (line (i.1,3)).val = (point c d))
    (ok : ∀ k : Fin 5, w k < p ∧ (w k : M) *
      (match k.val with
       | 0 => (x : M)
       | 1 => (y : M)
       | 2 => 2*(a : M)^2-1
       | 3 => 2*(c : M)^2-1
       | _ => 2*(2*(a : M)^2-1)^2-1) = 1) : GoodRow i w := by
  intro k
  specialize ok k
  unfold divisor node
  rw [pt,lo,hi]
  fin_cases k <;> exact ok

#print axioms doubleAt
#print axioms oddAt
#print axioms verifyRow
end V2Model.B3Replay
