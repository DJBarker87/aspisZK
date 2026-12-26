import Priv.P12.Probe
import Priv.P12.WeightsTable

noncomputable section
namespace V2.ZK.Packed.Eval
open Sound Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def shortDual (A : Pair) (i : ℕ) :=
  quarter (sum (fun h => times (cached (4*i+h)) (power A ((4-h)%4))) 4)

def shortFold (A B : Pair) (r j : ℕ) : Pair :=
  let i := j/4
  let t := j%4
  let s := i%4
  if r < 64 then if j/16 = r then times (power A t) (power B s) else 0
  else if r < 148 then
    if s = (r-64)%4 then times (power A t)
      (real (basisAt (101 + ((((r-64)/4)%21 : ℕ) : M)) (4*(j/16)) 8))
    else 0
  else
    let d := (r-148)/2
    if r%2 = 0 then
      if t ≤ d ∧ d < t+4 then quarter (cached (4*i+(t+8-d)%4)) else 0
    else if s ≤ d ∧ d < s+4 then quarter (times (power A t) (shortDual A (4*(i/4)+(s+8-d)%4))) else 0

def fastD (i j : ℕ) :=
  let r := D.rows.getD i 0 % 416
  let t := column (fun k => !selected k) (D.columns.getD j 0 % 744)
  if r < 92 then front r t else part (shortFold (23,11) (31,13) ((r-92)/2) t) (r%2)

def fastH (i j : ℕ) :=
  let r := Helper.rows.getD i 0 % 254
  let t := column inactive (Helper.columns.getD j 0 % 817)
  if r < 92 then real (full r t) else shortFold (23,0) (31,0) (r-92) t


theorem short_eq : shortFold = fold := by
  funext A B r j
  simp only [shortFold,shortDual,cached_eq,fold,dualPair]

theorem fastD_eq : fastD = dCell := by unfold fastD dCell; rw [short_eq]
theorem fastH_eq : fastH = hPair := by unfold fastH hPair; rw [short_eq]

#print axioms fastD_eq
#print axioms fastH_eq
end V2.ZK.Packed.Eval
