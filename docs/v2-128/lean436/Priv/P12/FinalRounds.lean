import Priv.P12.Partial

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.IOP Sound.RO Honest Concrete Concrete.Dependence
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

variable (p : Points) (z : Trial.Pool) (e : Fin orderF ≃ F) (x : Prefix)

def mixers (j : Fin 27) : G :=
  if j.val = 0 then 1 else
    unpack (scalar e x (132+2*j.val),scalar e x (133+2*j.val))

def relationWeight (k : ℕ) :=
  (∑ s ∈ Finset.range 16, dualWeight p (16*k+s) *
    p.alpha^((4-s%4)%4) * p.beta^((4-s/4)%4))/16

def queryWeight (k : ℕ) : G :=
  ∑ i : Fin 21, algebraMap F G (scalar e x 222 ^ i.val) *
    algebraMap M G (line (Trial.Domain.node (Trial.Lines.sequence z i.rev)) (4*k) 8)

def foldedMessage (v : Y) (k : ℕ) : G := read (92+k) v
def dot64 (f g : ℕ → G) := ∑ j ∈ Finset.range 64, f j * g j

def claims (v : Y) (k : ℕ) :=
  dot64 (foldedMessage v) (if k = 0 then relationWeight p else queryWeight z e x)

def dualVector (j : ℕ) :=
  relationWeight p j + algebraMap F G (scalar e x 225) * queryWeight z e x j

def reducePairs (f : ℕ → G) : ℕ → ℕ → G
  | 0 => f
  | n+1 => fun j =>
    let a := reducePairs f n (2*j)
    let b := reducePairs f n (2*j+1)
    a + (b-a)*algebraMap F G (scalar e x (228+3*n))

def certificateAt (v : Y) (n k : ℕ) :=
  let f := reducePairs e x (foldedMessage v) n
  let g := reducePairs e x (dualVector p z e x) n
  ∑ j ∈ Finset.range (32/2^n),
    if k = 0 then f (2*j) * g (2*j)
    else (f (2*j+1)-f (2*j)) * (g (2*j+1)-g (2*j))

theorem quadratic (a b c d : G) :
    ((2*b-a)*(2*d-c)-b*d-b*d+a*c)/2 = (b-a)*(d-c) := by
  have nz : (2:G) ≠ 0 := by
    have h : (2:F) ≠ 0 := by simpa using Payment.characteristic 2 (by decide) (by decide)
    simpa only [map_ofNat] using (map_ne_zero (algebraMap F G)).mpr h
  rw [div_eq_iff nz]
  ring

def degree (j : ℕ) := if j < 4 then j else j+1

def wide (v : Y) (r k : ℕ) : G :=
  if r = 32 then read (C (degree k)) v
  else if r = 33 then read (E (degree k)) v
  else if r = 34 then foldedMessage v k
  else if r = 49 then claims p z e x v k
  else certificateAt p z e x v (r-50) k

#print axioms relationWeight
#print axioms queryWeight
#print axioms certificateAt
#print axioms quadratic
#print axioms wide
end V2.ZK.Campaign.Seeded.Online.Wire
