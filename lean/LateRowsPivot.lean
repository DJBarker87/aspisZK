import EarlyRows
import LateRows

/-! Authored late-row field specification. Coefficient order is the public
bijection `order`; no source extraction or guard rank attachment is asserted.
All seven raw vectors are computed from the specified column functionals.
No prepared-part identity is an input. -/
set_option quotPrecheck false
noncomputable section
open scoped BigOperators
namespace PTOP.LateRowsPivot
open ProtocolRecords FoldCoset EndRecord EarlyRows
attribute [local instance] Classical.propDecidable
variable {F : Type*} [Field F]

/-- Public coefficient conversion, including the row permutation. -/
def coefficient {n r : ℕ} (order : Fin r ≃ (Fin n → Bool)) :
    Column F n ≃ₗ[F] Vec F r where
  toFun C j := C (order j)
  invFun q row := q (order.symm row)
  left_inv C := by ext row; simp
  right_inv q := by ext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dependent row: the pivot row is the negated sum of the inactive rows;
the inactive set does not contain the pivot. The special case `pivot = all-false`
is `balancedAt_false` below. -/
def balancedAt {n : ℕ} (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool)) :
    Column F n →ₗ[F] Column F n where
  toFun C row := if row = pivot then -(∑ j ∈ inactive, C j) else C row
  map_add' C D := by ext row; simp [Finset.sum_add_distrib]; split_ifs <;> ring
  map_smul' a C := by ext row; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [Finset.mul_sum]

def inactiveLAt {n : ℕ} (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool)) :
    Column F n →ₗ[F] F where
  toFun C := C pivot + ∑ j ∈ inactive, C j
  map_add' C D := by simp [Finset.sum_add_distrib]; ring
  map_smul' a C := by change a*C _ + ∑ j ∈ inactive, a*C j = a*(C _ + ∑ j ∈ inactive, C j); simp only [Finset.mul_sum, mul_add]

theorem inactive_balancedAt {n : ℕ} (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (hpivot : pivot ∉ inactive) (C : Column F n) :
    inactiveLAt pivot inactive (balancedAt pivot inactive C) = 0 := by
  have h (j) (hj : j ∈ inactive) : j ≠ pivot := by
    intro he; subst j; exact hpivot hj
  simp only [inactiveLAt, balancedAt, LinearMap.coe_mk, AddHom.coe_mk, ite_true]
  change -(∑ j ∈ inactive, C j) + ∑ j ∈ inactive, (if j = pivot then -(∑ k ∈ inactive, C k) else C j) = 0
  simp only [Finset.sum_congr rfl (fun j hj => ite_eq_right (h j hj)), neg_add_cancel]

def balanceColumnsAt {n : ℕ} (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool)) :
    Columns F n →+ Columns F n where
  toFun C l := balancedAt pivot inactive (C l)
  map_zero' := by ext l row; exact congrFun (map_zero (balancedAt pivot inactive)) row
  map_add' C D := by ext l row; exact congrFun (map_add (balancedAt pivot inactive) (C l) (D l)) row

/-- Extract the first 56 converted coefficients for all four row25 R claims. -/
def extraCoefficients {n r : ℕ} (order : Fin r ≃ (Fin n → Bool))
    (first : Fin 56 → Fin r) : Column F n →ₗ[F] Vec F 56 where
  toFun C i := coefficient order C (first i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def circleL {r : ℕ} (x y : F) : Vec F (4*r) →ₗ[F] F where
  toFun q := circleEval q x y
  map_add' a b := by
    simp [circleEval, circleChannels, lineEval, add_mul, Finset.sum_add_distrib]; ring
  map_smul' a b := by
    simp [circleEval, circleChannels, lineEval, Finset.mul_sum, mul_add, mul_assoc]; ring

def fibreL {r : ℕ} (x y : F) : Vec F (4*r) →ₗ[F] Vec F 4 where
  toFun q := circleFibre q x y
  map_add' a b := by
    ext s; fin_cases s <;>
      simp [circleFibre, phiInverse, circleChannels, lineEval, add_mul,
        Finset.sum_add_distrib] <;> ring
  map_smul' a b := by
    ext s; fin_cases s <;>
      simp [circleFibre, phiInverse, circleChannels, lineEval, ← Finset.mul_sum,
        mul_add, mul_assoc] <;> ring

/-- Rows26/27: every column at the two public circle points. -/
def endpoints {n r : ℕ} (order : Fin (4*r) ≃ (Fin n → Bool))
    (zx zy : Fin 2 → F) : Columns F n →ₗ[F] (Fin 2 → Fin 29 → F) where
  toFun C p l := circleL (zx p) (zy p) (coefficient order (C l))
  map_add' C D := by ext p l; exact map_add _ _ _
  map_smul' a C := by ext p l; exact (circleL (zx p) (zy p)).map_smul a _

/-- C1 and C2 are projections in physical lane order of this single array.
No distinctness assumption on the query positions occurs. -/
def originals {n r nq : ℕ} (order : Fin (4*r) ≃ (Fin n → Bool))
    (cx cy : Fin nq → F) : Columns F n →ₗ[F] (Fin nq → Fin 4 → Fin 29 → F) where
  toFun C i s l := fibreL (cx i) (cy i) (coefficient order (C l)) s
  map_add' C D := by ext i s l; exact congrFun (map_add _ _ _) s
  map_smul' a C := by ext i s l; exact congrFun ((fibreL (cx i) (cy i)).map_smul a _) s

/-- Gamma batching in coefficient order. -/
def batched {n r : ℕ} (order : Fin r ≃ (Fin n → Bool)) (gamma : F) :
    Columns F n →ₗ[F] Vec F r where
  toFun C j := ∑ l : Fin 29, gamma^l.val * coefficient order (C l) j
  map_add' C D := by ext j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a C := by ext j; simp [Finset.mul_sum, mul_left_comm]

def columnDot {n : ℕ} (gamma : F) (P : Column F n →ₗ[F] F) : Columns F n →ₗ[F] F where
  toFun C := ∑ l : Fin 29, gamma^l.val * P (C l)
  map_add' C D := by simp [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a C := by simp [map_smul, Finset.mul_sum, mul_left_comm]

/-- The seven public functionals, in weights.raw order: inactive; three MLEs;
R; the two endpoints. -/
def functionals {n r : ℕ} (order : Fin (4*r) ≃ (Fin n → Bool))
    (first : Fin 56 → Fin (4*r)) (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (alpha : Fin n → F) (shift : Fin 2 → List F → List F) (zx zy : Fin 2 → F) :
    Fin 7 → (Column F n →ₗ[F] F) :=
  ![inactiveLAt pivot inactive,
    mleL (claimPoints shift (List.ofFn alpha) 0),
    mleL (claimPoints shift (List.ofFn alpha) 1),
    mleL (claimPoints shift (List.ofFn alpha) 2),
    extraL (extraCoefficients order first)
      ((List.ofFn alpha).getD (n-2) 0) ((List.ofFn alpha).getD (n-1) 0),
    (circleL (zx 0) (zy 0)).comp (coefficient order).toLinearMap,
    (circleL (zx 1) (zy 1)).comp (coefficient order).toLinearMap]

/-- Explicit public raw weight: apply the specified functional to a unit
column at the row corresponding to coefficient j. This is a formula, not an
assumption relating independently supplied raw weights and claims. -/
def rawVector {n r : ℕ} (order : Fin r ≃ (Fin n → Bool))
    (P : Column F n →ₗ[F] F) : Vec F r :=
  fun j => P (Pi.single (order j) 1)

theorem functional_expansion {n r : ℕ} (order : Fin r ≃ (Fin n → Bool))
    (P : Column F n →ₗ[F] F) (C : Column F n) :
    ∑ j, coefficient order C j * rawVector order P j = P C := by
  have he : C = ∑ j : Fin r, C (order j) • Pi.single (order j) 1 := by
    ext row
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hs := Fintype.sum_equiv order
      (fun j => C (order j) * ((Pi.single (order j) (1:F)) : Column F n) row)
      (fun t => C t * ((Pi.single t (1:F)) : Column F n) row) (by intro j; rfl)
    rw [hs]
    symm
    calc
      _ = C row * (Pi.single row (1:F) : Column F n) row := by
        apply Finset.sum_eq_single row
        · intro t _ ht; simp [Ne.symm ht]
        · simp
      _ = C row := by simp
  conv_rhs => rw [he, map_sum]
  simp [coefficient, rawVector, map_smul]

theorem batch_functional {n r : ℕ} (order : Fin r ≃ (Fin n → Bool))
    (gamma : F) (P : Column F n →ₗ[F] F) (C : Columns F n) :
    ∑ j, batched order gamma C j * rawVector order P j = columnDot gamma P C := by
  simp only [batched, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  rw [Finset.sum_comm]
  change _ = ∑ l, gamma^l.val * P (C l)
  apply Finset.sum_congr rfl
  intro l _
  rw [← functional_expansion order P (C l), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The prepared parts are published-slot combinations, with a slots retained
on the left when these are composed into fullVP. -/
def basePreparedParts (gamma : F) (claims : Claims F)
    (ep : Fin 2 → Fin 29 → F) (inactive : F) : Vec F 7 :=
  ![inactive,
    ∑ l : Fin 29, gamma^l.val * claims.1 0 l,
    ∑ l : Fin 29, gamma^l.val * claims.1 1 l,
    ∑ l : Fin 29, gamma^l.val * claims.1 2 l,
    ∑ l : Fin 29, gamma^l.val * claims.2 l,
    ∑ l : Fin 29, gamma^l.val * ep 0 l,
    ∑ l : Fin 29, gamma^l.val * ep 1 l]

theorem baseSevenPrepared {n r : ℕ} (order : Fin (4*r) ≃ (Fin n → Bool))
    (first : Fin 56 → Fin (4*r)) (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (alpha : Fin n → F) (shift : Fin 2 → List F → List F)
    (zx zy : Fin 2 → F) (gamma : F) (C : Columns F n) (i : Fin 7) :
    ∑ j, batched order gamma C j *
      rawVector order (functionals order first pivot inactive alpha shift zx zy i) j =
    basePreparedParts gamma (row25 (extraCoefficients order first) shift (List.ofFn alpha) C)
      (endpoints order zx zy C) (columnDot gamma (inactiveLAt pivot inactive) C) i := by
  rw [batch_functional]
  fin_cases i <;> rfl

/-- Row28 is the computed inactive dot, with no free direction. -/
theorem row28_zero {n : ℕ} (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (hpivot : pivot ∉ inactive) (gamma : F) (C : Columns F n) :
    columnDot gamma (inactiveLAt pivot inactive) (balanceColumnsAt pivot inactive C) = 0 := by
  change (∑ l : Fin 29, gamma^l.val * inactiveLAt pivot inactive (balancedAt pivot inactive (C l))) = 0
  simp only [inactive_balancedAt pivot inactive hpivot, mul_zero, Finset.sum_const_zero]

/-- Original first-fold inputs are gamma-weighted opened values at every
individual queried coset. All maps are linear; repetitions are coherent. -/
theorem baseOriginalBatch {n r nq : ℕ} (order : Fin (4*r) ≃ (Fin n → Bool))
    (gamma : F) (cx cy : Fin nq → F) (C : Columns F n) (i : Fin nq) (s : Fin 4) :
    circleFibre (batched order gamma C) (cx i) (cy i) s =
      ∑ l : Fin 29, gamma^l.val * originals order cx cy C i s l := by
  have h : batched order gamma C = ∑ l : Fin 29, gamma^l.val • coefficient order (C l) := by
    ext j; simp [batched, Finset.sum_apply]
  change fibreL (cx i) (cy i) (batched order gamma C) s = _
  rw [h, map_sum]
  simp [map_smul, Finset.sum_apply, originals]




/-- Address-based specification for C1/C2. Identical positions select the same
public circle point, hence every repeated lane/slot has exactly the same value. -/
def queryOriginals {n r nq : ℕ} (order : Fin (4*r) ≃ (Fin n → Bool))
    (pointX pointY : ℕ → F) (queries : Fin nq → ℕ) :=
  originals order (fun i => pointX (queries i)) (fun i => pointY (queries i))

theorem queryOriginals_repeated {n r nq : ℕ} (order : Fin (4*r) ≃ (Fin n → Bool))
    (pointX pointY : ℕ → F) (queries : Fin nq → ℕ) (C : Columns F n)
    (i j : Fin nq) (same : queries i=queries j) (s : Fin 4) (l : Fin 29) :
    queryOriginals order pointX pointY queries C i s l =
      queryOriginals order pointX pointY queries C j s l := by
  simp only [queryOriginals, originals, LinearMap.coe_mk, AddHom.coe_mk, same]

/-- The optional two-column form of the public gamma compensation is precisely
aggregate_compensation evaluated at a published original-opening slot. It is
not a new premise of full_end_count or a claim about guard ranks. -/
theorem opened_compensation {E : Type*} [Field E] (h : F →+* E) (gamma : E)
    (x y : Fin 29 → F)
    (coordinates : ∀ l, gamma^l.val=gamma^27*h (x l)+gamma^28*h (y l))
    (opened : Fin 29 → F) :
    (∑ l : Fin 29, gamma^l.val*h (opened l)) =
      gamma^27*h (∑ l : Fin 29, x l*opened l)+
        gamma^28*h (∑ l : Fin 29, y l*opened l) := by
  exact congrFun (aggregate_compensation h gamma x y coordinates
    (fun l (_ : Fin 1) => opened l)) 0

/-- The MLE raw row is the explicit public tensor weight, in coefficient order.
The proof uses the sparse unit column rather than evaluating a large sum. -/
theorem raw_mle {n r : ℕ} (order : Fin r ≃ (Fin n → Bool)) (x : List F) (j : Fin r) :
    rawVector order (mleL x) j =
      ∏ i : Fin n, if order j i then x.getD i.val 0 else 1-x.getD i.val 0 := by
  simp [rawVector, mleL, mle, Pi.single_apply]

section ScalarExtension
variable {E : Type*} [Field E]

def liftVec {r : ℕ} (h : F →+* E) (q : Vec F r) : Vec E r := fun j => h (q j)

def batchedLift {n r : ℕ} (order : Fin r ≃ (Fin n → Bool)) (h : F →+* E) (gamma : E) :
    Columns F n →+ Vec E r where
  toFun C j := ∑ l : Fin 29, gamma^l.val * h (coefficient order (C l) j)
  map_zero' := by ext j; simp
  map_add' C D := by ext j; simp [map_add, mul_add, Finset.sum_add_distrib]

def columnDotLift {n : ℕ} (h : F →+* E) (gamma : E) (P : Column F n →ₗ[F] F) :
    Columns F n →+ E where
  toFun C := ∑ l : Fin 29, gamma^l.val * h (P (C l))
  map_zero' := by simp
  map_add' C D := by simp [map_add, mul_add, Finset.sum_add_distrib]

theorem batch_functional_lift {n r : ℕ} (order : Fin r ≃ (Fin n → Bool))
    (h : F →+* E) (gamma : E) (P : Column F n →ₗ[F] F) (C : Columns F n) :
    ∑ j, batchedLift order h gamma C j * h (rawVector order P j) = columnDotLift h gamma P C := by
  change (∑ j, (∑ l : Fin 29, gamma^l.val * h (coefficient order (C l) j)) * h (rawVector order P j)) = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  change _ = ∑ l : Fin 29, gamma^l.val * h (P (C l))
  apply Finset.sum_congr rfl
  intro l _
  rw [← functional_expansion order P (C l), map_sum]
  simp only [map_mul, Finset.mul_sum, mul_assoc]

def preparedParts (h : F →+* E) (gamma : E) (claims : Claims F)
    (ep : Fin 2 → Fin 29 → F) (inactive : E) : Vec E 7 :=
  ![inactive,
    ∑ l : Fin 29, gamma^l.val * h (claims.1 0 l),
    ∑ l : Fin 29, gamma^l.val * h (claims.1 1 l),
    ∑ l : Fin 29, gamma^l.val * h (claims.1 2 l),
    ∑ l : Fin 29, gamma^l.val * h (claims.2 l),
    ∑ l : Fin 29, gamma^l.val * h (ep 0 l),
    ∑ l : Fin 29, gamma^l.val * h (ep 1 l)]

theorem seven_prepared {n r : ℕ} (order : Fin (4*r) ≃ (Fin n → Bool))
    (first : Fin 56 → Fin (4*r)) (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (alpha : Fin n → F) (shift : Fin 2 → List F → List F)
    (zx zy : Fin 2 → F) (h : F →+* E) (gamma : E) (C : Columns F n) (i : Fin 7) :
    ∑ j, batchedLift order h gamma C j *
      h (rawVector order (functionals order first pivot inactive alpha shift zx zy i) j) =
    preparedParts h gamma (row25 (extraCoefficients order first) shift (List.ofFn alpha) C)
      (endpoints order zx zy C) (columnDotLift h gamma (inactiveLAt pivot inactive) C) i := by
  rw [batch_functional_lift]
  fin_cases i <;> rfl

theorem row28_lift {n : ℕ} (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (hpivot : pivot ∉ inactive) (h : F →+* E) (gamma : E) (C : Columns F n) :
    columnDotLift h gamma (inactiveLAt pivot inactive) (balanceColumnsAt pivot inactive C) = 0 := by
  change (∑ l : Fin 29, gamma^l.val * h (inactiveLAt pivot inactive (balancedAt pivot inactive (C l)))) = 0
  simp only [inactive_balancedAt pivot inactive hpivot, map_zero, mul_zero, Finset.sum_const_zero]

theorem hom_two {E : Type*} [Field E] (h : F →+* E) : h (2:F) = (2:E) := by
  rw [show (2:F)=1+1 by ring, map_add]
  simp only [map_one]
  ring

theorem lineBasis_lift (h : F →+* E) (i : ℕ) (x : F) :
    lineBasis i (h x) = h (lineBasis i x) := by
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    by_cases hi : i=0
    · subst i; simp [lineBasis]
    · conv_lhs => rw [lineBasis]
      conv_rhs => rw [lineBasis]
      simp only [hi, ↓reduceIte]
      have hc : 2*h x*h x-1 = h (2*x*x-1) := by simp only [map_sub, map_mul, hom_two, map_one]
      rw [hc, ih (i/2) (by omega)]
      split_ifs <;> simp

theorem fibre_lift {r : ℕ} (h : F →+* E) (q : Vec F (4*r)) (x y : F) :
    circleFibre (liftVec h q) (h x) (h y) = liftVec h (circleFibre q x y) := by
  have hc : 2*h x*h x-1 = h (2*x*x-1) := by simp only [map_sub, map_mul, hom_two, map_one]
  have hl (i : ℕ) : lineBasis i (2*h x*h x-1) = h (lineBasis i (2*x*x-1)) := by rw [hc, lineBasis_lift]
  ext s
  fin_cases s <;>
    simp [circleFibre, phiInverse, circleChannels, lineEval, liftVec, hl,
      map_sum, map_add, map_sub, map_mul]

theorem original_batch {n r nq : ℕ} (order : Fin (4*r) ≃ (Fin n → Bool))
    (h : F →+* E) (gamma : E) (cx cy : Fin nq → F) (C : Columns F n) (i : Fin nq) (s : Fin 4) :
    circleFibre (batchedLift order h gamma C) (h (cx i)) (h (cy i)) s =
      ∑ l : Fin 29, gamma^l.val * h (originals order cx cy C i s l) := by
  have hv : batchedLift order h gamma C = ∑ l : Fin 29, gamma^l.val • liftVec h (coefficient order (C l)) := by
    ext j; simp [batchedLift, liftVec, Finset.sum_apply]
  change fibreL (h (cx i)) (h (cy i)) (batchedLift order h gamma C) s = _
  rw [hv, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [show fibreL (h (cx i)) (h (cy i)) (liftVec h (coefficient order (C l))) =
    liftVec h (circleFibre (coefficient order (C l)) (cx i) (cy i)) from fibre_lift h _ _ _]
  rfl
end ScalarExtension
abbrev Endpoints (F : Type*) := Fin 2 → Fin 29 → F
abbrev Originals (F : Type*) (nq : ℕ) := Fin nq → Fin 4 → Fin 29 → F
abbrev Tail (F : Type*) (m nq : ℕ) :=
  Vec F 7 × (Vec F 7 × (Vec F m × Opening F nq))
abbrev Late (F E : Type*) (m nq : ℕ) :=
  Endpoints F × (E × (Originals F nq × Tail E m nq))
abbrev Full (F E : Type*) (n m nq : ℕ) := Early F n × Late F E m nq
abbrev URecord (F : Type*) (nq : ℕ) :=
  UClaims F × ((Fin 2 → Fin 17 → F) × (Fin nq → Fin 4 → Fin 17 → F))

variable {E : Type*} [Field E]

section Specification
variable {n m nq : ℕ}
variable (order : Fin (4*(4*m)) ≃ (Fin n → Bool))
  (first : Fin 56 → Fin (4*(4*m))) (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
  (alpha : Fin n → F) (shift : Fin 2 → List F → List F)
  (zx zy : Fin 2 → F) (h : F →+* E) (gamma kappa alpha0 alpha1 : E)
  (node : ℕ → E) (queries : Fin nq → ℕ) (cx cy : Fin nq → F)

local notation "dc" => extraCoefficients order first
local notation "raw" => (fun i j => h (rawVector order (functionals order first pivot inactive alpha shift zx zy i) j))
local notation "weights" => (fun j => ∑ i : Fin 7, kappa^(Fin.val i) * raw i j)

/-- All late producer maps, in the order endpoints, inactive, original columns,
and the two fold coefficient arrays, final, folded openings. -/
def lateMap : Columns F n →+ Late F E m nq :=
  (endpoints order zx zy).toAddMonoidHom.prod
    ((columnDotLift h gamma (inactiveLAt pivot inactive)).prod
      ((originals order cx cy).toAddMonoidHom.prod
        ((foldStack weights alpha0 alpha1 node queries).comp
          (batchedLift order h gamma))))

variable (nodes : Fin 28 → F) (w : Fin 29 → List F → F)

/-- The additive full a-record is derived from column functions, before lane
projection. No callback for late slot values is accepted. -/
def columnRecord : Columns F n →+ Full F E n m nq where
  toFun C := (ownRecordFun (canonicalEncode nodes) alpha w dc shift C,
    lateMap order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy C)
  map_add' C D := by
    apply Prod.ext
    · exact ownRecord_add _ _ _ _ _ C D
    · exact map_add _ C D
  map_zero' := by
    apply Prod.ext
    · have h := ownRecord_add (canonicalEncode nodes) alpha w dc shift (0 : Columns F n) 0
      simp only [add_zero] at h
      exact add_left_cancel (show ownRecordFun (canonicalEncode nodes) alpha w dc shift 0 +
        ownRecordFun (canonicalEncode nodes) alpha w dc shift 0 =
        ownRecordFun (canonicalEncode nodes) alpha w dc shift 0+0 by
          simpa only [add_zero] using h.symm)
    · exact map_zero _

variable {Ch : Type*} (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (c : Ch) (eta : F)

def fullRecord (C : Columns F n) : Full F E n m nq :=
  (honest (canonicalEncode nodes) alpha w dc shift terminal c eta C,
   lateMap order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy C)

/-- The chart is a projection of the whole field record, rather than new data. -/
def chartP : Full F E n m nq →+ Chart F n where
  toFun v := freeChart (v.1.1,v.1.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

def extractU : Full F E n m nq →+ URecord F nq where
  toFun v := (traceClaims v.1.2.2,
    (fun p i => v.2.1 p (uLane i), fun q s i => v.2.2.2.1 q s (uLane i)))
  map_zero' := rfl
  map_add' _ _ := rfl

def injectLane (v : Fin 17 → F) (l : Fin 29) : F :=
  if h : l.val < 16 then v ⟨l.val, by omega⟩ else if l.val = 26 then v 16 else 0

def injectU : URecord F nq →+ Full F E n m nq where
  toFun u := (uRecord u.1,
    (fun p l => injectLane (u.2.1 p) l, 0,
      (fun i s l => injectLane (u.2.2 i s) l), 0))
  map_zero' := by ext <;> simp [uRecord, uClaimRecord, injectLane]
  map_add' u v := by
    ext <;> simp [uRecord, uClaimRecord, injectLane] <;> split_ifs <;> simp

theorem restrict_inject (v : Fin 17 → F) (i : Fin 17) :
    injectLane v (uLane i) = v i := by
  by_cases h : i.val < 16
  · simp [injectLane, uLane, h]
  · have hi : i = 16 := Fin.ext (by omega)
    subst i; simp [injectLane, uLane]

theorem extract_inject (u : URecord F nq) :
    extractU (injectU u : Full F E n m nq) = u := by
  apply Prod.ext
  · apply Prod.ext
    · funext p i
      change injectLane (u.1.1 p) (uLane i) = u.1.1 p i
      exact restrict_inject _ _
    · funext i
      change injectLane u.1.2 (uLane i) = u.1.2 i
      exact restrict_inject _ _
  · apply Prod.ext
    · funext p i; exact restrict_inject _ _
    · funext q s i; exact restrict_inject _ _

/-- Both original-opening lane families and both endpoint families have the
required u/v split: every functional of an own column vanishes on trace/H1. -/
theorem own_u_zero (C : Columns F n) :
    extractU (columnRecord order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1
      node queries cx cy nodes w (aColumns C)) = 0 := by
  apply Prod.ext
  · exact trace_a_zero dc shift (List.ofFn alpha) C
  · apply Prod.ext
    · funext p i
      change circleL (zx p) (zy p) (coefficient order (if aLane (uLane i) then C (uLane i) else 0)) = 0
      rw [ite_eq_right (not_a_uLane i), map_zero, map_zero]
    · funext q s i
      change fibreL (cx q) (cy q) (coefficient order (if aLane (uLane i) then C (uLane i) else 0)) s = 0
      rw [ite_eq_right (not_a_uLane i), map_zero, map_zero]
      rfl

/-- Concrete, not assumed, full-record triangular decomposition. -/
theorem full_split (a b : Columns F n) :
    fullRecord order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
      nodes w terminal c eta (aColumns a+bColumns b) =
    columnRecord order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
      nodes w (aColumns a) +
    fullRecord order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
      nodes w terminal c eta (bColumns b) := by
  apply Prod.ext
  · exact honest_split _ _ _ _ _ _ _ _ _ _
  · exact map_add _ _ _

/-- The u-extraction ignores the nonlinear oracle's round coefficients. -/
theorem extract_full (C : Columns F n) :
    extractU (fullRecord order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1
      node queries cx cy nodes w terminal c eta C) =
    extractU (columnRecord order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1
      node queries cx cy nodes w C) := rfl

/-- Prepared parts and aggregate original openings are derived slot maps;
no aggregate opening is added to the observation. -/
def slotsMap : Full F E n m nq →+ FoldSlots E m nq where
  toFun v := (preparedParts h gamma v.1.2.2 v.2.1 v.2.2.1,
    v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2.1,
    (fun i s => ∑ l : Fin 29, gamma^l.val * h (v.2.2.2.1 i s l)), v.2.2.2.2.2.2.2)
  map_zero' := by
    apply Prod.ext
    · funext i; fin_cases i <;> simp [preparedParts]
    · ext <;> simp
  map_add' v u := by
    apply Prod.ext
    · funext i; fin_cases i <;> simp [preparedParts, map_add, mul_add, Finset.sum_add_distrib]
    · refine Prod.ext (by rfl) ?_
      refine Prod.ext (by rfl) ?_
      refine Prod.ext (by rfl) ?_
      apply Prod.ext
      · ext i s; simp [map_add, mul_add, Finset.sum_add_distrib]
      · rfl

theorem specified_slots (C : Columns F n) :
    slotsMap (n:=n) (m:=m) (nq:=nq) h gamma (fullRecord order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1
      node queries cx cy nodes w terminal c eta C) =
    honestSlots (batchedLift order h gamma C) weights alpha0 alpha1
      (preparedParts h gamma (row25 dc shift (List.ofFn alpha) C)
        (endpoints order zx zy C) (columnDotLift h gamma (inactiveLAt pivot inactive) C)) (fun i => h (cx i)) (fun i => h (cy i)) node queries := by
  refine Prod.ext (by rfl) ?_
  refine Prod.ext (by rfl) ?_
  refine Prod.ext (by rfl) ?_
  refine Prod.ext (by rfl) ?_
  apply Prod.ext
  · ext i s; exact (original_batch order h gamma cx cy C i s).symm
  · rfl

end Specification


section Equations
variable {n m nq : ℕ}

def inactiveP : Full F E n m nq →+ E where
  toFun v := v.2.2.1
  map_zero' := rfl
  map_add' _ _ := rfl

def earlyP : Full F E n m nq →+ Early F n := AddMonoidHom.fst _ _


abbrev RepeatEquations (F : Type*) (nq : ℕ) :=
  Fin nq → Fin nq → Fin 4 → Fin 29 → F

/-- Equal public circle fibres have equal per-column wire values. This includes
repeated query positions when the public point is selected by query address. -/
def repeatV (cx cy : Fin nq → F) : Full F E n m nq →+ RepeatEquations F nq where
  toFun v i j s l := if cx i=cx j ∧ cy i=cy j then v.2.2.2.1 i s l-v.2.2.2.1 j s l else 0
  map_zero' := by ext i j s l; simp
  map_add' v u := by ext i j s l; split_ifs with hh <;> simp [hh] <;> ring

theorem repeat_record {Ch : Type*}
    (order : Fin (4*(4*m)) ≃ (Fin n → Bool))
    (first : Fin 56 → Fin (4*(4*m))) (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (alpha : Fin n → F) (shift : Fin 2 → List F → List F)
    (zx zy : Fin 2 → F) (h : F →+* E) (gamma kappa alpha0 alpha1 : E)
    (node : ℕ → E) (queries : Fin nq → ℕ) (cx cy : Fin nq → F)
    (nodes : Fin 28 → F) (w : Fin 29 → List F → F)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (c : Ch) (eta : F)
    (C : Columns F n) :
    repeatV cx cy (fullRecord order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1
      node queries cx cy nodes w terminal c eta C) = 0 := by
  ext i j s l
  change (if cx i=cx j ∧ cy i=cy j then originals order cx cy C i s l-originals order cx cy C j s l else 0) = 0
  split_ifs with hh
  · simp [originals, hh.1, hh.2]
  · rfl

def restV (alpha : Fin n → F) (w : Fin 29 → List F → F) (cx cy : Fin nq → F) :
    Full F E n m nq →+ (((Fin n → F) × F) × (URecord F nq × (E × RepeatEquations F nq))) :=
  ((earlyV alpha w).comp earlyP).prod (extractU.prod (inactiveP.prod (repeatV cx cy)))


/-- Named linear residual: retain this map as a symbol while assembling
whole-history equations; its evaluation is the already specified foldV. -/
def foldResidual (h : F →+* E) (gamma : E) (weights : Vec E (4*(4*m)))
    (alpha0 alpha1 kappa : E) (queries : Fin nq → ℕ)
    (cx cy : Fin nq → F) (lx ly : Fin nq → E) :
    Full F E n m nq →+ FoldEquations E nq :=
  (foldV weights alpha0 alpha1 kappa queries (fun i => h (cx i)) (fun i => h (cy i)) lx ly).toAddMonoidHom.comp
    (slotsMap h gamma)

theorem foldResidual_apply (h : F →+* E) (gamma : E) (weights : Vec E (4*(4*m)))
    (alpha0 alpha1 kappa : E) (queries : Fin nq → ℕ)
    (cx cy : Fin nq → F) (lx ly : Fin nq → E) (v : Full F E n m nq) :
    foldResidual h gamma weights alpha0 alpha1 kappa queries cx cy lx ly v =
    foldV weights alpha0 alpha1 kappa queries (fun i => h (cx i)) (fun i => h (cy i)) lx ly (slotsMap h gamma v) := rfl

/-- The a-slot side of every end equation, including chart consistency,
row28=0, zero trace/H1 a-slots, and the original-to-folded opening equations.
The seven parts are computed by slotsMap from row25 and rows26/27/28. -/
def fullVP (alpha : Fin n → F) (w : Fin 29 → List F → F) (h : F →+* E) (gamma : E)
    (weights : Vec E (4*(4*m))) (alpha0 alpha1 kappa : E)
    (queries : Fin nq → ℕ) (cx cy : Fin nq → F) (lx ly : Fin nq → E) :=
  ((AddMonoidHom.fst (Chart F n) (Full F E n m nq)) -
    chartP.comp (AddMonoidHom.snd _ _)).prod
  (((restV alpha w cx cy).prod (foldResidual h gamma weights alpha0 alpha1 kappa queries cx cy lx ly)).comp
    (AddMonoidHom.snd (Chart F n) (Full F E n m nq)))

variable {Ch : Type*}
def fullRhs (alpha : Fin n → F) (w : Fin 29 → List F → F) (h : F →+* E) (gamma : E)
    (weights : Vec E (4*(4*m))) (alpha0 alpha1 kappa : E)
    (queries : Fin nq → ℕ) (cx cy : Fin nq → F) (lx ly : Fin nq → E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (c : Ch) (eta : F)
    (u : URecord F nq) :=
  ((0 : Chart F n),
    ((((0 : Fin n → F), eta * terminal u.1.1 (List.ofFn alpha) c) -
       earlyV alpha w (uRecord u.1), ((0 : URecord F nq), ((0 : E), -(repeatV cx cy (injectU (F:=F) (E:=E) (n:=n) (m:=m) u))))),
    -(foldResidual h gamma weights alpha0 alpha1 kappa queries cx cy lx ly (injectU (F:=F) (E:=E) (n:=n) (m:=m) u))))
set_option maxHeartbeats 800000 in
/-- Symbolic assembly keeps the coefficient weights opaque during proof of
linearity and subtraction, avoiding reduction of their expanded formulas. -/
theorem equation_pack (alpha : Fin n → F) (w : Fin 29 → List F → F) (h : F →+* E) (gamma : E)
    (weights : Vec E (4*(4*m))) (alpha0 alpha1 kappa : E)
    (queries : Fin nq → ℕ) (cx cy : Fin nq → F) (lx ly : Fin nq → E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (c : Ch) (eta : F)
    (v : Full F E n m nq)
    (he : earlyV alpha w v.1 = (0,eta*terminal (extractU v).1.1 (List.ofFn alpha) c))
    (hi : inactiveP v = 0)
    (hr : repeatV cx cy v = 0)
    (hf : foldResidual (n:=n) (m:=m) (nq:=nq) h gamma weights alpha0 alpha1 kappa queries cx cy lx ly v = 0) :
    fullVP alpha w h gamma weights alpha0 alpha1 kappa queries cx cy lx ly
      (chartP v, v-injectU (extractU v)) =
    fullRhs alpha w h gamma weights alpha0 alpha1 kappa queries cx cy lx ly terminal c eta (extractU v) := by
  apply Prod.ext
  · change chartP v - chartP (v-injectU (extractU v)) = 0
    rw [map_sub]
    have hz : chartP (injectU (extractU v) : Full F E n m nq) = 0 := rfl
    rw [hz, sub_zero, sub_self]
  · apply Prod.ext
    · apply Prod.ext
      · change earlyV alpha w (v.1-(injectU (extractU v)).1) = _
        rw [map_sub, he]
        rfl
      · apply Prod.ext
        · change extractU (v-injectU (extractU v)) = 0
          rw [map_sub, extract_inject, sub_self]
        · apply Prod.ext
          · change inactiveP (v-injectU (extractU v)) = 0
            rw [map_sub, hi]
            change (0:E)-0=0
            exact sub_self _
          · change repeatV cx cy (v-injectU (extractU v)) = _
            rw [map_sub, hr, zero_sub]
            rfl
    · change foldResidual (n:=n) (m:=m) (nq:=nq) h gamma weights alpha0 alpha1 kappa queries cx cy lx ly (v-injectU (extractU v)) = _
      rw [map_sub, hf, zero_sub]
      rfl

end Equations

section Complete
variable {n m nq : ℕ} {Ch : Type*}
variable (order : Fin (4*(4*m)) ≃ (Fin n → Bool))
  (first : Fin 56 → Fin (4*(4*m))) (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
  (alpha : Fin n → F) (shift : Fin 2 → List F → List F)
  (zx zy : Fin 2 → F) (h : F →+* E) (gamma kappa alpha0 alpha1 : E)
  (node : ℕ → E) (queries : Fin nq → ℕ) (cx cy : Fin nq → F) (lx ly : Fin nq → E)
  (nodes : Fin 28 → F) (w : Fin 29 → List F → F)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (c : Ch) (eta : F)
local notation "dc" => extraCoefficients order first
local notation "raw" => (fun i j => h (rawVector order (functionals order first pivot inactive alpha shift zx zy i) j))
local notation "weights" => (fun j => ∑ i : Fin 7, kappa^(Fin.val i) * raw i j)
local notation "record" => fullRecord order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w terminal c eta
local notation "VP" => fullVP (n:=n) (m:=m) (nq:=nq) alpha w h gamma weights alpha0 alpha1 kappa queries cx cy lx ly
local notation "RHS" => fullRhs (n:=n) (m:=m) (nq:=nq) alpha w h gamma weights alpha0 alpha1 kappa queries cx cy lx ly terminal c eta
variable
  (geometry : ∀ i s, node (4*(queries i/4)+s.val) = (![lx i,-lx i,-ly i,ly i] : Vec E 4) s)
  (circleNode : ∀ i, cheb (h (cx i))=node (queries i))
  (lineCircle : ∀ i, lx i*lx i+ly i*ly i=1)
  (hcx : ∀ i, h (cx i) ≠ 0) (hcy : ∀ i, h (cy i) ≠ 0)
  (hlx : ∀ i, lx i ≠ 0) (hly : ∀ i, ly i ≠ 0)
  (hlz : ∀ i, cheb (lx i) ≠ 0) (h2 : (2:E) ≠ 0) (h4 : (4:E) ≠ 0)
  (nodesInjective : Function.Injective nodes)
include geometry circleNode lineCircle hcx hcy hlx hly hlz h2 h4 nodesInjective

/-- Honest containment with all three late specifications and all seven
pairing identities derived. The local inactive equality is discharged by
balanceColumns in the final source construction below. -/
theorem complete_record (C : Columns F n)
    (degree : Degree27 n alpha (oracle w dc shift terminal c eta C))
    (cubeZero : cube n (fun x => terminal ((traceClaims (row25 dc shift x C)).1) x c) = 0)
    (zeroInactive : columnDotLift h gamma (inactiveLAt pivot inactive) C = 0) :
    VP (chartP (record C), record C-injectU (extractU (record C))) = RHS (extractU (record C)) := by
  have he := early_complete (canonicalEncode nodes) alpha w dc shift terminal c eta C
    (canonical_shape nodes nodesInjective n alpha _ degree) cubeZero
  have hf := fold_complete (batchedLift order h gamma C) raw kappa alpha0 alpha1
    (preparedParts h gamma (row25 dc shift (List.ofFn alpha) C)
      (endpoints order zx zy C) (columnDotLift h gamma (inactiveLAt pivot inactive) C))
    (seven_prepared order first pivot inactive alpha shift zx zy h gamma C)
    node queries (fun i => h (cx i)) (fun i => h (cy i)) lx ly geometry circleNode lineCircle hcx hcy hlx hly hlz h2 h4
  rw [← specified_slots order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1
    node queries cx cy nodes w terminal c eta C] at hf
  have hfr : foldResidual h gamma weights alpha0 alpha1 kappa queries cx cy lx ly (record C) = 0 := by
    rw [foldResidual_apply]; exact hf
  exact equation_pack alpha w h gamma weights alpha0 alpha1 kappa queries cx cy lx ly terminal c eta (record C)
    he zeroInactive (repeat_record order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1
      node queries cx cy nodes w terminal c eta C) hfr
end Complete



/-- Pure transport of already checked column identities through the derived
source-value maps. Keeping this step abstract prevents producer reduction. -/
theorem transport_equation {A B C X H U Q : Type*} [Sub X]
    (VP : (H × X) → Q) (rhs : U → Q) (chart : X → H) (inject : U → X)
    (extract : X → U) (record : C → X) (columns : A → B → C)
    (value : A → B → H × X) (uvalue : B → U)
    (values : ∀ a b, value a b = (chart (record (columns a b)), record (columns a b)-inject (uvalue b)))
    (uvalues : ∀ a b, extract (record (columns a b)) = uvalue b)
    (complete : ∀ a b, VP (chart (record (columns a b)), record (columns a b)-inject (extract (record (columns a b)))) = rhs (extract (record (columns a b))))
    (a : A) (b : B) : VP (value a b) = rhs (uvalue b) := by
  rw [values a b, ← uvalues a b]
  exact complete a b

section SourceConstruction
variable {n m nq : ℕ}

def aProject : Columns F n →+ Columns F n where
  toFun := aColumns
  map_add' := aColumns_add
  map_zero' := by ext l row; simp [aColumns]

def bProject : Columns F n →+ Columns F n where
  toFun := bColumns
  map_add' C D := by ext l row; simp [bColumns]; split_ifs <;> simp
  map_zero' := by ext l row; simp [bColumns]

theorem balance_a (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool)) (C : Columns F n) :
    balanceColumnsAt pivot inactive (aColumns C) = aColumns (balanceColumnsAt pivot inactive C) := by
  ext l row
  by_cases h : aLane l
  · simp [balanceColumnsAt, aColumns, h]
  · simp only [balanceColumnsAt, aColumns, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_eq_right h]
    exact congrFun (map_zero (balancedAt pivot inactive)) row

theorem balance_b (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool)) (C : Columns F n) :
    balanceColumnsAt pivot inactive (bColumns C) = bColumns (balanceColumnsAt pivot inactive C) := by
  ext l row
  by_cases h : aLane l
  · simp only [balanceColumnsAt, bColumns, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_eq_left h]
    exact congrFun (map_zero (balancedAt pivot inactive)) row
  · simp [balanceColumnsAt, bColumns, h]

variable {A B Ch : Type*} [AddCommGroup A] [AddCommGroup B]
variable (order : Fin (4*(4*m)) ≃ (Fin n → Bool))
  (first : Fin 56 → Fin (4*(4*m))) (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
  (alpha : Fin n → F) (shift : Fin 2 → List F → List F)
  (zx zy : Fin 2 → F) (h : F →+* E) (gamma kappa alpha0 alpha1 : E)
  (node : ℕ → E) (queries : Fin nq → ℕ) (cx cy : Fin nq → F) (lx ly : Fin nq → E)
  (nodes : Fin 28 → F) (w : Fin 29 → List F → F)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (c : Ch) (eta : F)
  (aSource : A →+ Columns F n) (bSource : B →+ Columns F n) (b0 : Columns F n)
local notation "dc" => extraCoefficients order first
local notation "raw" => (fun i j => h (rawVector order (functionals order first pivot inactive alpha shift zx zy i) j))
local notation "weights" => (fun j => ∑ i : Fin 7, kappa^(Fin.val i) * raw i j)
local notation "record" => fullRecord order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w terminal c eta
local notation "linearRecord" => columnRecord order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w
local notation "bal" => balanceColumnsAt (F := F) pivot inactive

/-- Actual masked/balanced column specification; only public additive source
embeddings are inputs. Their sampler/source attachment remains out of scope. -/
def sourceColumns (a : A) (b : B) : Columns F n :=
  aColumns (bal (aSource a)) + bColumns (bal (b0+bSource b))

def fullE : A →+ Chart F n :=
  (earlyE (canonicalEncode nodes) alpha w dc).comp ((bal).comp aSource)

def fullL : A →+ Full F E n m nq := (linearRecord).comp (aProject.comp ((bal).comp aSource))

/-- Public u-support is the image of the specified observation map on all
balanced trace/H1 columns. Repeated positions are coalesced by the map itself;
this is a computed carrier, not an assumed source-support equality. -/
def fullU : Columns F n →+ URecord F nq :=
  extractU.comp ((linearRecord).comp (bProject.comp bal))

def fullM : B →+ (fullU order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w).range :=
  (fullU order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w).rangeRestrict.comp bSource

def fullOffset : (fullU order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w).range :=
  ⟨fullU order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w b0, ⟨b0,rfl⟩⟩

def fullN (b : B) : Chart F n × Full F E n m nq :=
  let v := record (bColumns (bal (b0+bSource b)))
  (chartP v, v-injectU (extractU v))

-- Named local functions below avoid any assumed slot/value association.
local notation "UU" => (fullU order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w).range
local notation "EE" => (earlyE (canonicalEncode nodes) alpha w dc).comp ((bal).comp aSource)
local notation "LL" => fullL order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w aSource
local notation "MM" => fullM order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w bSource
local notation "OO" => fullOffset order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w b0
local notation "NN" => fullN order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w terminal c eta bSource b0
local notation "CC" => sourceColumns pivot inactive aSource bSource b0
local notation "VP" => fullVP (n:=n) (m:=m) (nq:=nq) alpha w h gamma weights alpha0 alpha1 kappa queries cx cy lx ly
local notation "RHS" => fullRhs (n:=n) (m:=m) (nq:=nq) alpha w h gamma weights alpha0 alpha1 kappa queries cx cy lx ly terminal c eta
local notation "RH" => (fun u : UU => RHS (u : URecord F nq))

theorem source_u (a : A) (b : B) : extractU (record (CC a b)) = ((MM b+OO : UU) : URecord F nq) := by
  rw [sourceColumns, full_split order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1
    node queries cx cy nodes w terminal c eta, map_add,
    own_u_zero order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w,
    zero_add, extract_full order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w terminal c eta]
  change extractU (linearRecord (bProject (bal (b0+bSource b)))) = _
  rw [map_add, map_add, map_add, map_add]
  exact add_comm _ _

theorem source_value (a : A) (b : B) :
    ((EE).prod LL) a+NN b =
      (chartP (record (CC a b)), record (CC a b)-injectU (MM b+OO)) := by
  have hs := full_split order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1
    node queries cx cy nodes w terminal c eta (bal (aSource a)) (bal (b0+bSource b))
  have hu := source_u order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1
    node queries cx cy nodes w terminal c eta aSource bSource b0 a b
  have hb : extractU (record (bColumns (bal (b0+bSource b)))) = MM b+OO := by
    rw [sourceColumns, hs, map_add,
      own_u_zero order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w,
      zero_add] at hu
    exact hu
  apply Prod.ext
  · change EE a+chartP (record (bColumns (bal (b0+bSource b)))) = _
    rw [sourceColumns, hs, map_add]
    rfl
  · change linearRecord (aColumns (bal (aSource a))) +
      (record (bColumns (bal (b0+bSource b)))-injectU (extractU (record (bColumns (bal (b0+bSource b)))))) = _
    rw [hb]
    change _ = record (aColumns (bal (aSource a))+bColumns (bal (b0+bSource b)))-_
    rw [hs]
    abel

theorem source_balancedAt (a : A) (b : B) :
    CC a b = bal (aColumns (aSource a)+bColumns (b0+bSource b)) := by
  rw [map_add, balance_a, balance_b]
  rfl

-- The source/value lemmas above are the reduction boundary. Final assembly
-- uses their names; expanding balanced sums or record producers here is wasteful.
attribute [irreducible] balancedAt balanceColumnsAt lateMap columnRecord fullRecord
  fullU fullM fullOffset fullL fullN sourceColumns

variable
  (hpivot : pivot ∉ inactive)
  (geometry : ∀ i s, node (4*(queries i/4)+s.val) = (![lx i,-lx i,-ly i,ly i] : Vec E 4) s)
  (circleNode : ∀ i, cheb (h (cx i))=node (queries i))
  (lineCircle : ∀ i, lx i*lx i+ly i*ly i=1)
  (hcx : ∀ i, h (cx i) ≠ 0) (hcy : ∀ i, h (cy i) ≠ 0)
  (hlx : ∀ i, lx i ≠ 0) (hly : ∀ i, ly i ≠ 0)
  (hlz : ∀ i, cheb (lx i) ≠ 0) (h2 : (2:E) ≠ 0) (h4 : (4:E) ≠ 0)
  (nodesInjective : Function.Injective nodes)
  (degree : ∀ (a : A) (b : B), Degree27 n alpha
    (oracle w (extraCoefficients order first) shift terminal c eta
      (sourceColumns pivot inactive aSource bSource b0 a b)))
  (cubeZero : ∀ (a : A) (b : B), cube n (fun x => terminal
    ((traceClaims (row25 (extraCoefficients order first) shift x
      (sourceColumns pivot inactive aSource bSource b0 a b))).1) x c) = 0)
include hpivot geometry circleNode lineCircle hcx hcy hlx hly hlz h2 h4 nodesInjective degree cubeZero

/-- The per-source column theorem is checked separately from its transport. -/
theorem column_complete (a : A) (b : B) :
    VP (chartP (record (CC a b)), record (CC a b)-injectU (extractU (record (CC a b)))) =
      RHS (extractU (record (CC a b))) := by
  have hz := (congrArg (columnDotLift h gamma (inactiveLAt pivot inactive))
    (source_balancedAt pivot inactive aSource bSource b0 a b)).trans
      (row28_lift pivot inactive hpivot h gamma (aColumns (aSource a)+bColumns (b0+bSource b)))
  apply complete_record (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (Ch:=Ch)
    (order:=order) (first:=first) (pivot:=pivot) (inactive:=inactive) (alpha:=alpha) (shift:=shift)
    (zx:=zx) (zy:=zy) (h:=h) (gamma:=gamma) (kappa:=kappa) (alpha0:=alpha0) (alpha1:=alpha1)
    (node:=node) (queries:=queries) (cx:=cx) (cy:=cy) (lx:=lx) (ly:=ly) (nodes:=nodes) (w:=w)
    (terminal:=terminal) (c:=c) (eta:=eta) (geometry:=geometry) (circleNode:=circleNode)
    (lineCircle:=lineCircle) (hcx:=hcx) (hcy:=hcy) (hlx:=hlx) (hly:=hly) (hlz:=hlz)
    (h2:=h2) (h4:=h4) (nodesInjective:=nodesInjective) (C:=CC a b)
  · exact degree a b
  · exact cubeZero a b
  · exact hz

/-- All completeness premises of the previous assembly are discharged. -/
theorem full_complete (a : A) (b : B) :
    VP (((EE).prod LL) a+NN b) = RHS ((MM b).val+(OO).val) := by
  exact transport_equation VP RHS chartP injectU extractU record CC
    (fun a b => ((EE).prod LL) a+NN b) (fun b => (MM b).val+(OO).val)
    (source_value order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
      nodes w terminal c eta aSource bSource b0)
    (source_u order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
      nodes w terminal c eta aSource bSource b0)
    (column_complete order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy lx ly
      nodes w terminal c eta aSource bSource b0 hpivot geometry circleNode lineCircle hcx hcy hlx hly hlz h2 h4
      nodesInjective degree cubeZero) a b

/-- Whole-history support for the fully specified public equations. -/
theorem full_end_support
    (ontoE : Function.Surjective EE) (guard : endGuard EE LL VP) (b : B)
    (v : Chart F n × Full F E n m nq) :
    (∃ a, ((EE).prod LL) a+NN b=v) ↔ VP v=RH (MM b+OO) := by
  exact whole_support EE LL MM OO NN VP RH ontoE guard
    (full_complete order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy lx ly
      nodes w terminal c eta aSource bSource b0 hpivot geometry circleNode lineCircle hcx hcy hlx hly hlz h2 h4
      nodesInjective degree cubeZero) b v

variable [Fintype F] [DecidableEq F] [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Exact whole-history count. No Vrest, otherV, otherC, slotValues, earlyValues,
claimValues, or prepared-part identity is a parameter. Guard facts concern VP. -/
theorem full_end_count
    (ontoE : Function.Surjective EE) (ontoM : Function.Surjective MM)
    (guard : endGuard EE LL VP) (u : UU) (v : Chart F n × Full F E n m nq) :
    ((Finset.univ : Finset (A × B)).filter
      (fun p => (MM p.2+OO, ((EE).prod LL) p.1+NN p.2)=(u,v))).card =
    if VP v=RH u then
      (Triangular.coset (MM).ker 0).card * (Triangular.coset ((EE).prod LL).ker 0).card else 0 := by
  have count := whole_count EE LL MM OO NN VP RH ontoE ontoM guard
    (full_complete order first pivot inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy lx ly
      nodes w terminal c eta aSource bSource b0 hpivot geometry circleNode lineCircle hcx hcy hlx hly hlz h2 h4
      nodesInjective degree cubeZero) u v
  by_cases hv : VP v=RH u
  · simp only [hv, ↓reduceIte] at count ⊢
    convert count using 1
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · simp only [hv, ↓reduceIte] at count ⊢
    convert count using 1
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end SourceConstruction

#print axioms fullM
#print axioms fullU
#print axioms fullRhs
#check @full_end_count
#check @full_end_support
#print axioms complete_record
#print axioms source_value
#print axioms specified_slots
#print axioms full_complete
#print axioms full_end_count
#print axioms full_end_support

#print axioms seven_prepared
#print axioms row28_lift
#print axioms repeat_record
#print axioms opened_compensation
#print axioms queryOriginals_repeated
#print axioms raw_mle
#print axioms original_batch
/-! ### The old definitions are the all-false instance. -/
section SpecialCase
attribute [local semireducible] PTOP.LateRows.balanced PTOP.LateRows.balanceColumns balancedAt balanceColumnsAt
variable {n : ℕ} (inactive : Finset (Fin n → Bool))

theorem balancedAt_false :
    balancedAt (F := F) (fun _ => false) inactive = PTOP.LateRows.balanced inactive := by
  apply LinearMap.ext; intro C; ext row; rfl

theorem inactiveLAt_false :
    inactiveLAt (F := F) (fun _ => false) inactive = PTOP.LateRows.inactiveL inactive := by
  apply LinearMap.ext; intro C; rfl

theorem balanceColumnsAt_false :
    balanceColumnsAt (F := F) (fun _ => false) inactive = PTOP.LateRows.balanceColumns inactive := by
  refine AddMonoidHom.ext fun C => funext fun l => ?_
  change balancedAt (F := F) (fun _ => false) inactive (C l) = PTOP.LateRows.balanced inactive (C l)
  rw [balancedAt_false]

end SpecialCase
end PTOP.LateRowsPivot
#print axioms PTOP.LateRowsPivot.balancedAt_false
#print axioms PTOP.LateRowsPivot.inactiveLAt_false
#print axioms PTOP.LateRowsPivot.balanceColumnsAt_false
#print axioms PTOP.LateRowsPivot.inactive_balancedAt
