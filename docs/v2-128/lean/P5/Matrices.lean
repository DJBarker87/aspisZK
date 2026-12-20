import P4.Exact
import P4.Honest

noncomputable section
namespace V2.ZK.Concrete
open V2.Sound
open scoped V2.Sound.Concrete

/-- Indices follow the coefficient order. The two helper multipliers
are the first two entries of g and the mask multiplier is the last. -/
structure Points where
  x : Fin 10 → F
  t : Fin 3 → F
  node : Fin 21 → M
  kappa : F
  alpha : G
  beta : G
  g : Fin 3 → G

def row (j : ℕ) :=
  j%4*64 + (j/4)%4*256 + (j/16)%4*16 + (j/64)%4 + (j/256)%4*4

def active : List ℕ :=
  [6144,6144,6145,0] ++ List.replicate 21 6145 ++
  [6144,4097,2048,6145,0,2048,6145,0] ++ List.replicate 20 6145 ++
  [4097,6145,6145,4097] ++ List.replicate 6 26214 ++ [1749]

def inactive (j : ℕ) : Bool :=
  !((active[row j / 16]?.getD 0).testBit (row j % 16))

def common (j : ℕ) : Bool :=
  let b := row j / 16
  let r := row j % 16
  j != 1023 && (if b < 57 then decide (13 ≤ r)
    else if b < 63 then r%4 == 0 || r%4 == 3 else r == 11 || r == 13 || r == 15)

def selected (j : ℕ) : Bool :=
  decide (((64 ≤ j ∧ j < 320) ∨ 960 ≤ j) ∧ j%16 < 14)

def column (keep : ℕ → Bool) (i : ℕ) :=
  ((List.range 1024).filter keep)[i]?.getD 0

def coord {K : Type} [Field K] {f : Polynomial K} (h : f ≠ 0) (z : AdjoinRoot f) (i : ℕ) : K :=
  let b := AdjoinRoot.powerBasis h
  if hi : i < b.dim then b.basis.repr z ⟨i,hi⟩ else 0

def line {K : Type} [Field K] (x : K) (j : ℕ) (bits : ℕ) :=
  ∏ k ∈ Finset.range bits, if j.testBit k then (fun y : K => 2*y^2-1)^[k] x else 1

variable (p : Points)

def shifted (r : ℕ) (i : Fin 10) :=
  let x := p.x i
  let carry := ∏ j : Fin 10, if i < j then p.x j else 1
  if r = 0 then x else if r = 1 then x+carry-2*x*carry
  else if i.val = 6 ∨ i.val = 7 then 1-x else x

def maskIndex (i j : ℕ) := (if i < 8 then 64 else 704) + 32*i + j + 2*(j/14)

def weights (r j : ℕ) : F :=
  if r < 3 then ∏ i : Fin 10, if (row j).testBit (9-i.val) then shifted p r i else 1-shifted p r i
  else if r = 3 then ∑ i : Fin 10, ∑ h : Fin 28,
    if j = maskIndex i.val h.val then p.x i ^ h.val else 0
  else
    let t := p.t ⟨(r-4)%3,by omega⟩
    let a := (1-t^2)/(1+t^2)
    let b := 2*t/(1+t^2)
    line a (j/2) 9 * (if j%2 = 0 then 1 else b)

def leaf (r j : ℕ) : M :=
  if j%4 = r%4 then line (p.node ⟨(r/4)%21,by omega⟩) (j/4) 8 else 0

def W (r j : ℕ) : F :=
  if r = 0 then (if inactive j then 1 else 0)
  else if r < 8 then weights p (r-1) j else algebraMap M F (leaf p (r-8) j)

def dualWeight (j : ℕ) : G :=
  algebraMap F G (∑ k ∈ Finset.range 8, p.kappa^k * W p k j)

def dual (i : ℕ) : G :=
  (∑ h ∈ Finset.range 4, dualWeight p (4*i+h) * p.alpha^((4-h)%4))/4

/-- The final 14 rows interleave equal degrees of the first and
second polynomials. Each dual contraction includes division by four. -/
def L (r j : ℕ) : G :=
  let i := j/4
  let t := j%4
  let s := i%4
  if r < 64 then if j/16 = r then p.alpha^t * p.beta^s else 0
  else if r < 148 then
    if s = (r-64)%4 then p.alpha^t *
      algebraMap F G (algebraMap M F (line (p.node ⟨((r-64)/4)%21,by omega⟩) (4*(j/16)) 8))
    else 0
  else
    let d := (r-148)/2
    if r%2 = 0 then
      if t ≤ d ∧ d < t+4 then dualWeight p (4*i+(t+8-d)%4)/4 else 0
    else if s ≤ d ∧ d < s+4 then p.alpha^t * dual p (4*(i/4)+(s+8-d)%4)/4 else 0

def baseEntry (r j : ℕ) : M :=
  if r < 35 then coord quintic_irreducible.ne_zero (weights p (r%7) j) (r/7)
  else leaf p (r-35) j

def traceMatrix : Matrix (Fin 119) (Fin 221) M :=
  fun i k =>
    let j := column common k.val
    baseEntry p i.val j - (if inactive j then baseEntry p i.val 1023 else 0)

def helperMatrix : Matrix (Fin 254) (Fin 817) G :=
  fun i k =>
    let j := column inactive k.val
    if i.val < 92 then algebraMap F G (W p i.val j) else L p (i.val-92) j

def maskMatrix : Matrix (Fin 416) (Fin 744) F :=
  fun i k =>
    let j := column (fun t => !selected t) k.val
    if i.val < 92 then W p i.val j
    else coord field_tower.1.ne_zero (L p ((i.val-92)/2) j) (i.val%2)

def jointMatrix : Matrix (Fin 600) (Fin 3072) F :=
  fun i k =>
    let j := k.val%1024
    let col : Fin 3 := ⟨k.val/1024,by omega⟩
    if i.val < 276 then if i.val/92 = col.val then W p (i.val%92) j else 0
    else coord field_tower.1.ne_zero (p.g col * L p ((i.val-276)/2) j) (i.val%2)

#print axioms traceMatrix
#print axioms helperMatrix
#print axioms maskMatrix
#print axioms jointMatrix
end V2.ZK.Concrete
