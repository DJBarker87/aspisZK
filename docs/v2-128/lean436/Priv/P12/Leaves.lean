import Priv.P12.JointOpen

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.IOP Sound.RO Hybrid Hybrid.Lazy Forest Honest Concrete Concrete.Fibre
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

variable (e : Fin orderF ≃ F) (z : Trial.Pool)
local notation "pt" => Trial.pointsOf e Trial.Domain.node (Trial.remaining z)

def jointOpened (u : Leaf) (v : V F 600) (b : Fin 3) (k : Fin 5) (s : ℕ) :=
  let (x,y) := Trial.Domain.factored u.val
  let a := fun t => Base.proj k (v (jointPos b (lookup e z u) t))
  let d := y*a 1
  let w := x*a 2
  let r := x*y*a 3
  if s = 0 then a 0+d+w+r else if s = 1 then a 0-d+w-r
  else if s = 2 then a 0-d-w+r else a 0+d-w-r

variable (q : Sound.Sample) (hq : chooseSet z.1.2 = some q)
  (j : Line₁) (hj : j ∈ q.val) (t : IOP.Witness M) (x : V M 8250)
  (y : V F 600) (v : V F 3072)
  (link : ∀ i s b k, Base.proj k (y (jointPos b i s)) =
    Concrete.full (Trial.pointsOf e Trial.Domain.node (Trial.remaining z)) (face v b k) 0 (position i s))
local notation "b₀" => Concrete.full (pt) (freeMap x) + Concrete.full (pt) t
local notation "loc" => Exchange.line j

include hq hj link in
theorem jointOpens (b : Fin 3) (k : Fin 5) (s : ℕ) :
    jointOpened e z (loc) y b k s =
      valueAt (loc) (coeffs (face v b k) 0) s := by
  rw [← opens e z q hq j hj]
  simp only [jointOpened,opened,link]

def first (b : Base M) (y : V F 600) (i : Leaf) (r : ℕ) :=
  if h : r%32 < 27 then opened e z i b ⟨_,h⟩ (r/32)
  else jointOpened e z i y 2 ⟨r%32-27,by omega⟩ (r/32)

def second (y : V F 600) (i : Leaf) (r : ℕ) :=
  jointOpened e z i y ⟨r%10/5,by omega⟩ ⟨r%5,by omega⟩ (r/10)

def firstCol (c : Fin 32) :=
  if h : c.val < 27 then coeffs (freeMap x + t) ⟨_,h⟩
  else coeffs (face v 2 ⟨c.val-27,by omega⟩) 0

def secondCol (c : Fin 10) :=
  coeffs (face v ⟨c.val/5,by omega⟩ ⟨c.val%5,by omega⟩) 0

include hq hj link in
theorem firstWord (r : ℕ) :
    first e z (b₀) y (loc) r =
      valueAt (loc) (firstCol t x v (Fin.ofNat 32 r)) (r/32) := by
  unfold first firstCol
  rw [← map_add]
  change (if h : r%32 < 27 then _ else _) =
    valueAt _ (if h : r%32 < 27 then _ else _) _
  split
  · exact opens e z q hq j hj _ _ _
  · exact jointOpens e z q hq j hj y v link _ _ _

include hq hj link in
theorem secondWord (r : ℕ) :
    second e z y (loc) r =
      valueAt (loc) (secondCol v (Fin.ofNat 10 r)) (r/10) := by
  have eq : (⟨r%5,by omega⟩ : Fin 5) = ⟨(Fin.ofNat 10 r).val%5,by omega⟩ := by
    apply Fin.ext
    change r%5 = (r%10)%5
    omega
  unfold second
  rw [eq]
  exact jointOpens e z q hq j hj y v link _ _ _

structure Remaining where
  folded : Leaf → ℕ → M
  row : ℕ → ℕ → M

abbrev Complete := Online.Input → Trial.Pool → Base M → V F 600 × V F 270 → Remaining

def recover (rest : Complete) : Reconstruct := fun a z b y =>
  let f := rest a z b y
  ⟨fun t => if t = 0 then first e z b y.1 else if t = 1 then second e z y.1 else f.folded,f.row⟩

#print axioms jointOpens
#print axioms firstWord
#print axioms secondWord
#print axioms recover
end V2.ZK.Campaign.Seeded.Online.Wire
