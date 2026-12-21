import model.Bridge.Air

noncomputable section
namespace V2.Sound.IOP.Payment.Pin3
open Polynomial Finset
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096

def activeAt (x : Fin 10 → F) :=
  ∑ r : Fin 1024, if inactive (V2.ZK.Concrete.row r.val) then 0
    else selector x r.val

variable (s : Statement)

def atSlot (x : Fin 10 → F) (a : Opening) (side : Edge → Endpoint)
    (j : ℕ) (z : F × F) : F × F :=
  let atRow := fun i => selector x (side (edge i)).r
  let keys := univ.filter fun i => (side (edge i)).slot = j
  let value := fun i => (pattern (fun c _ => a 0 (baseCol c)) i (side (edge i))).eval z.1
  (z.2 - ∑ i ∈ keys, atRow i * value i,
   ∑ i ∈ keys, if enabled s i then atRow i else 0)

def helperAt (x : Fin 10 → F) (a : Opening) (z : F × F) (h : F) :=
  let u := atSlot s x a Edge.src 0 z
  let v := atSlot s x a Edge.src 1 z
  let w := atSlot s x a Edge.dst 0 z
  let y := atSlot s x a Edge.dst 1 z
  let pd := u.1*v.1
  let cd := w.1*y.1
  let pn := u.2*v.1 + v.2*u.1
  let cn := w.2*y.1 + y.2*w.1
  activeAt x * (pd*cd*(pd*(h*cd+cn)-cd*pn))

def atPoint (z : Challenges F) (x : Fin 10 → F) (a : Opening) (j : Fin 33) :=
  let state := fun (b : Fin 4) (k : ℕ) => a b (baseCol ⟨k%27,by omega⟩)
  if j.val < 7 then
    evaluatePoseidon24Quad (localSelector x) (block x) (state 0) (state 1) (state 2) j.val
  else if j.val < 31 then
    ∑ r : Fin 1024, selector x r.val *
      pack (payment s r.val (state 0) (state 1) (state 2)) (j.val-7)
  else if j.val = 31 then helperAt s x a z.1 (a 0 27)
  else helperAt s x a z.2 (a 0 28)

def terminalAt (z : Challenges F) (theta : F) (y : Fin 10 → F) (mu eta : F)
    (x : Fin 10 → F) (a : Opening) :=
  let eq := ∏ i, ((1-y i)*(1-x i)+y i*x i)
  let comp := (ofFn 33 (atPoint s z x a)).eval theta
  a 3 29 + eta * (eq * comp + (mu + mu^2*(1-activeAt x))*(a 0 27 + mu^2*a 0 28))


variable (D : Geometry M F G)
def completeAir : Air F G where
  terminal := terminalAt s
  weight := pointWeights D
  inactive i := if Pin3.inactive (number i).val then 1 else 0
  finalEval := Cube.evaluate 6
  queryWeight i := basisWeight D.last (D.nodes.z i)
  rows := rows s
  sums := sums
  maskTotal := maskTotal
  link := allZero s

local notation "m" => Record.excluded
theorem endpoint (w : Coins D m) {v : Tuple F} (code : InCode D v) :
    EndpointLaw D (completeAir s D) m w v := by
  intro j
  exact ⟨clearedEndpoint D code j (points D m w).1,clearedEndpoint D code j (points D m w).2.1,
    clearedEndpoint D code j (points D m w).2.2⟩

#print axioms endpoint
end V2.Sound.IOP.Payment.Pin3
