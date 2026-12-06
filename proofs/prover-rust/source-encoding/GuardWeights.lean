import GuardCells
import Mathlib.LinearAlgebra.Basis.Defs

/- Exact public row formulas, with the source field/circle representation
supplied as public model inputs. F is M31 and K is QM31 at instantiation.
No assertion about emitted arithmetic is hidden in these definitions. -/
namespace PVSim.Guard
noncomputable section
open scoped BigOperators
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Source limb order: c0.a,c0.b,c1.a,c1.b. -/
structure PublicData (F K : Type*) [Field F] [Field K] [Algebra F K] where
  limbBasis : Module.Basis (Fin 4) F K
  alpha : ℕ → K
  z : Fin 2 → K × K
  queries : Fin 22 → Fin 262144
  /-- The pinned domain::stored_point table, indexed by 4*query+s. -/
  storedPoint : Fin 1048576 → K × K

def tau : Fin 5 → ℕ := ![3,4,2,0,1]
def inverseRow (r : ℕ) : ℕ :=
  r / 64 % 4 + 4 * (r / 256 % 4) + 16 * (r / 16 % 4) +
    64 * (r % 4) + 256 * (r / 4 % 4)

def statementPoint (a : ℕ → K) (k i : ℕ) : K :=
  if k = 0 then a i
  else if k = 1 then
    let carry := ∏ j : Fin 10, if i < j.val then a j.val else 1
    a i + carry - (a i * carry + a i * carry)
  else if i = 6 ∨ i = 7 then 1 - a i else a i

def circleDouble (x : K) : K := x*x + x*x - 1

def circleFactor (z : K × K) (d : Fin 5) : Fin 4 → K :=
  if d.val = 0 then ![1,z.2,z.1,z.1*z.2]
  else
    let x := (circleDouble^[2*d.val-1]) z.1
    let y := circleDouble x
    ![1,x,y,x*y]

def pointFactor (a : ℕ → K) (k : ℕ) (d : Fin 5) : Fin 4 → K :=
  let x := statementPoint a k (9-2*tau d)
  let y := statementPoint a k (8-2*tau d)
  ![(1-x)*(1-y),x*(1-y),(1-x)*y,x*y]

/-- Weights::raw for kinds 1..6, S2. Kind zero is not in the 112 rows. -/
def publicRaw (p : PublicData F K) (kind j : ℕ) : K :=
  if kind = 4 then
    if j < 56 then p.alpha (8+j/28) ^ (j%28) else 0
  else if kind < 4 then
    ∏ d : Fin 5, pointFactor p.alpha (kind-1) d ⟨j / 4^d.val % 4, Nat.mod_lt _ (by omega)⟩
  else
    ∏ d : Fin 5, circleFactor (p.z ⟨(kind-5)%2, Nat.mod_lt _ (by omega)⟩) d
      ⟨j / 4^d.val % 4, Nat.mod_lt _ (by omega)⟩

/-- guard_weight_columns + guard_query_columns in physical row order.
Rows 0..23: six K weights, each expanded to four M31 limbs.
Rows 24..111: 22 queries times four base-field evaluations. -/
def guardH (p : PublicData F K) (r : Fin 1024) (i : Fin 112) : F :=
  if hi : i.val < 24 then
    p.limbBasis.repr (publicRaw p (i.val/4+1) (inverseRow r.val))
      ⟨i.val%4, Nat.mod_lt _ (by omega)⟩
  else
    let q : Fin 22 := ⟨(i.val-24)/4, by omega⟩
    let s := (i.val-24)%4
    let index : Fin 1048576 := ⟨4*(p.queries q).val+s, by
      have hq := (p.queries q).isLt
      have hs : s < 4 := Nat.mod_lt _ (by omega)
      omega⟩
    let z := p.storedPoint index
    p.limbBasis.repr (publicRaw {p with z := fun _ => z} 5 (inverseRow r.val)) 0

/-- opening.rs:16-22, fixed active-row bit masks. -/
def activeMasks : Fin 64 → ℕ := ![6144, 6144, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145,
    6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6144, 4097, 2048, 6145, 2049, 2048, 6145,
    2049, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145,
    6145, 6145, 6145, 6145, 6145, 4097, 6145, 6145, 4097, 26214, 26214, 26214, 26214, 26214, 26214,
    1749]

def sourceInactive (r : Fin 1023) : Bool :=
  (activeMasks ⟨r.val/16, by omega⟩ / 2^(r.val%16)) % 2 == 0

end
end PVSim.Guard
