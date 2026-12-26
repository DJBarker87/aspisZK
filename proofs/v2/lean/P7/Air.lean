import P8.Poseidon
import P7.Validation
import P7.Quadratic

noncomputable section
namespace V2.Sound.IOP.Payment
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

abbrev Opening := Fin 4 → Col → F

def selector (x : Fin 10 → F) (r : ℕ) :=
  ∏ i : Fin 10, if r.testBit (9-i.val) then x i else 1-x i

def activeAt (x : Fin 10 → F) :=
  ∑ r : Fin 1024, if V2.ZK.Concrete.inactive (V2.ZK.Concrete.row r.val) then 0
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

def basisWeight {I : Type} [DecidableEq I] (b : Basis I G) (x : G) (i : I) :=
  (b.poly (Pi.single i 1)).eval x

theorem basisDot {I : Type} [Fintype I] [DecidableEq I] (b : Basis I G)
    (x : G) (v : I → G) :
    dot v (basisWeight b x) = (b.poly v).eval x := by
  have h : ∑ i, v i • (Pi.single i 1 : I → G) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [← h]
  rw [map_sum,eval_finsetSum]
  simp only [dot,basisWeight,map_smul,eval_smul,smul_eq_mul]

def oodWeight (t : F) (i : Row) :=
  basisWeight D.circle (D.e t) i / D.e ((1+t^2)^512)

def pointWeights (x : Fin 10 → F) (t : Triple F) (j : Fin 7) (i : Row) :=
  let pts : V2.ZK.Concrete.Points := ⟨x,0,0,0,0,0,0⟩
  if j.val < 4 then D.e (V2.ZK.Concrete.weights pts j.val (number i).val)
  else oodWeight D (if j.val = 4 then t.1 else if j.val = 5 then t.2.1 else t.2.2) i

def completeAir : Air F G where
  terminal := terminalAt s
  weight := pointWeights D
  inactive i := if V2.ZK.Concrete.inactive (number i).val then 1 else 0
  finalEval := Cube.evaluate 6
  queryWeight i := basisWeight D.last (D.nodes.z i)
  rows := rows s
  sums := sums
  maskTotal := maskTotal
  link := difference s

def checkedAir (u : Public) := (validate u).map fun a => completeAir a D

theorem validatedLayout (u : Public) (A : Air F G) (ok : checkedAir D u = some A) :
    validPublic u ∧ RowLayout D A perm (relation u.toStatement D) := by
  obtain ⟨a,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨valid,rfl⟩ := (validated u a).mp h
  exact ⟨valid,layout u.toStatement D (completeAir u.toStatement D)⟩

theorem denominator (t : F) : (1+t^2)^512 ≠ 0 := by
  apply pow_ne_zero
  intro h
  have hc : Fintype.card F % 4 = 3 := by
    rw [← Nat.card_eq_fintype_card,card_f]
    exact (show p ≡ 3 [MOD 4] by decide).pow 5 |>.trans (by decide : 3^5 ≡ 3 [MOD 4])
  exact FiniteField.isSquare_neg_one_iff.mp ⟨t,by rw [← sq]; linear_combination -h⟩ hc

theorem clearedEndpoint {v : Tuple F} (code : InCode D v) (j : Col) (t : F) :
    (v j).eval t = (1+t^2)^512 * Function.invFun D.e
      (dot (fun i => D.e (data D v j i)) (oodWeight D t)) := by
  let d := (1+t^2)^512
  have h : dot (fun i => D.e (data D v j i)) (oodWeight D t) =
      D.e ((v j).eval t / d) := by
    unfold oodWeight dot
    simp only [← mul_div_assoc,← Finset.sum_div]
    rw [← show (D.circle.poly (fun i => D.e (data D v j i))).eval (D.e t) =
        ∑ i, D.e (data D v j i) * basisWeight D.circle (D.e t) i from (basisDot _ _ _).symm,
      code j,eval_map_apply,map_div₀]
  rw [h,Function.leftInverse_invFun D.e.injective]
  exact (mul_div_cancel₀ _ (denominator t)).symm

local notation "m" => Record.excluded
theorem endpoint (w : Coins D m) {v : Tuple F} (code : InCode D v) :
    EndpointLaw D (completeAir s D) m w v := by
  intro j
  exact ⟨clearedEndpoint D code j (points D m w).1,clearedEndpoint D code j (points D m w).2.1,
    clearedEndpoint D code j (points D m w).2.2⟩

#print axioms terminalAt
#print axioms basisDot
#print axioms validatedLayout
#print axioms denominator
#print axioms clearedEndpoint
#print axioms endpoint
end V2.Sound.IOP.Payment
