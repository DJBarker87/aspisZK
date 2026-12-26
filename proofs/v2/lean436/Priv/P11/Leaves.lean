import Priv.P11.Slots

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-- Each coordinate is a base-field coefficient. C1 has 27 trace columns
and five coordinates of D. C2 has two columns of five coordinates each. -/
abbrev Column := Fin 1024 → M
abbrev Folded := Fin 256 → M

def channel (u : Leaf) (a : Column) (s : Fin 4) :=
  let x := (Trial.Domain.factored u.val).1
  ∑ j : Fin 256, a ⟨4*j.val+s.val,by omega⟩ * Concrete.line (2*x^2-1) j.val 8

def valueAt (u : Leaf) (a : Column) (s : ℕ) :=
  let (x,y) := Trial.Domain.factored u.val
  let h := channel u a
  let v := y * h 1
  let w := x * h 2
  let z := x*y * h 3
  if s = 0 then h 0 + v + w + z else if s = 1 then h 0 - v + w - z
  else if s = 2 then h 0 - v - w + z else h 0 + v - w - z

def foldedAt (u : Leaf) (a : Folded) (s : ℕ) : M :=
  if u.val < N/4 then
    let x := (Trial.Domain.factored (4*u.val+s)).1
    ∑ j : Fin 256, a j * Concrete.line (2*x^2-1) j.val 8
  else 0

def octet (a : M) (j : ℕ) := (a.val / 256^(j%4)).toUInt8

/-- The private expansion and the already issued transcript answers
determine coefficients and field words. The caller supplies no leaf
encoding, tree, frame header, stopping counter or oracle response. -/
abbrev Prefix := Fin 245 → Digest
structure Arithmetic where
  first : Observer.Expansion → Fin 32 → Column
  second : Observer.Expansion → Prefix → Fin 10 → Column
  folded : Observer.Expansion → Prefix → Fin 10 → Folded
  body : Observer.Expansion → Prefix → ℕ → ℕ → M

def leafBytes (a : Arithmetic) (w : Observer.Expansion) (x : Prefix)
    (t : Forest.Tree) (u : Leaf) : Fin (width t) → UInt8 := fun j =>
  if t.2 = 0 then octet (valueAt u (a.first w (Fin.ofNat 32 (j.val/4))) (j.val/128)) j
  else if t.2 = 1 then octet (valueAt u (a.second w x (Fin.ofNat 10 (j.val/4))) (j.val/40)) j
  else octet (foldedAt u (a.folded w x (Fin.ofNat 10 (j.val/4))) (j.val/40)) j

theorem inactive (a : Arithmetic) (w : Observer.Expansion) (x : Prefix)
    (i : Fin 8) (u : Leaf) (h : N/4 ≤ u.val) (j : Fin (width (i,2))) :
    leafBytes a w x (i,2) u j = 0 := by
  simp only [leafBytes,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
    if_false,foldedAt,if_neg (not_lt.mpr h)]
  simp [octet]

#print axioms channel
#print axioms valueAt
#print axioms foldedAt
#print axioms leafBytes
#print axioms inactive
end V2.ZK.Campaign.Seeded.Online
