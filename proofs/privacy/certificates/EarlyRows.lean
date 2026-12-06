import EndRecord
import Mathlib.LinearAlgebra.Lagrange

/-! Symbolic early-row specification. No degree claim follows from an arbitrary
terminal function: `WireShape` is the explicit, validity-independent condition
that its suffix sums have the 28-coefficient representation used on the wire.
The pinned oracle has this shape by its separate degree audit. No source
attachment or masked-cell invariant is asserted here. -/
noncomputable section
open scoped BigOperators
namespace PTOP.EarlyRows
open ProtocolRecords EndRecord
attribute [local instance] Classical.propDecidable
variable {F : Type*} [Field F]

abbrev Column (F : Type*) (n : ℕ) := (Fin n → Bool) → F
abbrev Columns (F : Type*) (n : ℕ) := Fin 29 → Column F n
abbrev Claims (F : Type*) := (Fin 3 → Fin 29 → F) × (Fin 29 → F)
abbrev UClaims (F : Type*) := (Fin 3 → Fin 17 → F) × (Fin 17 → F)

/-- Coordinates are MSB first: coordinate zero is the highest row-index bit.
Any base/extension tower is allowed; columns are lifted by the chosen field
homomorphism before this definition is used. -/
def mle {n : ℕ} (v : Column F n) (x : List F) : F :=
  ∑ row, (∏ i : Fin n, if row i then x.getD i.val 0 else 1-x.getD i.val 0) * v row

def mleL {n : ℕ} (x : List F) : Column F n →ₗ[F] F where
  toFun v := mle v x
  map_add' v w := by simp [mle, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [mle, Finset.mul_sum, mul_left_comm]

/-- Physical indices 16..25=M, 27=G, 28=D. 0..15=trace, 26=H1. -/
def aLane (l : Fin 29) : Prop := (16 ≤ l.val ∧ l.val < 26) ∨ l.val = 27 ∨ l.val = 28

def uLane (i : Fin 17) : Fin 29 := if h : i.val < 16 then ⟨i.val, by omega⟩ else 26

def aColumns {n : ℕ} (a : Columns F n) : Columns F n := fun l => if aLane l then a l else 0
def bColumns {n : ℕ} (b : Columns F n) : Columns F n := fun l => if aLane l then 0 else b l

def traceClaims (s : Claims F) : UClaims F :=
  (fun p i => s.1 p (uLane i), fun i => s.2 (uLane i))

/-- The first array is at x; the other two are the public shifted points.
The fourth claim per column is the two-univariate coefficient functional R_l,
NOT an MLE. Thus D-extra is row25[87+28]=row25[115], zero-based K slots. -/
def claimPoints (shift : Fin 2 → List F → List F) (x : List F) : Fin 3 → List F :=
  Fin.cases x (fun i => shift i x)

def extraL {n : ℕ} (dc : Column F n →ₗ[F] Vec F 56) (a b : F) : Column F n →ₗ[F] F where
  toFun v := (∑ i : Fin 28, ((dc v ⟨i.val, by omega⟩)*a^i.val +
    (dc v ⟨28+i.val, by omega⟩)*b^i.val))
  map_add' v w := by simp [map_add, add_mul, Finset.sum_add_distrib]; ring
  map_smul' c v := by simp [map_smul, Finset.mul_sum, mul_add, mul_assoc]

def row25 {n : ℕ} (dc : Column F n →ₗ[F] Vec F 56)
    (shift : Fin 2 → List F → List F) (x : List F) (C : Columns F n) : Claims F :=
  (fun p l => mle (C l) (claimPoints shift x p),
   fun l => extraL dc (x.getD (n-2) 0) (x.getD (n-1) 0) (C l))

/-- Public weight polynomials enter only through their values w_l(x).
No normalization of concrete exponent tables occurs in these proofs. -/
def mask {n : ℕ} (w : Fin 29 → List F → F) (C : Columns F n) (x : List F) : F :=
  ∑ l, w l x * mle (C l) x

def maskClaims (w : Fin 29 → List F → F) (x : List F) (s : Claims F) : F :=
  ∑ l, w l x * s.1 0 l

def oracle {n : ℕ} {Ch : Type*} (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] Vec F 56) (shift : Fin 2 → List F → List F)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (c : Ch) (eta : F)
    (C : Columns F n) (x : List F) : F :=
  mask w C x + eta * terminal ((traceClaims (row25 dc shift x C)).1) x c +
    extraL dc (x.getD (n-2) 0) (x.getD (n-1) 0) (C 28)

/-- Cube recursion enumerates exactly 2^n points, in MSB-first order. -/
def cube : ℕ → (List F → F) → F
  | 0, f => f []
  | n+1, f => cube n (fun s => f (0::s)) + cube n (fun s => f (1::s))

theorem cube_add (n : ℕ) (f g : List F → F) :
    cube n (fun s => f s+g s) = cube n f+cube n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [cube, ih]; ring

theorem cube_mul (n : ℕ) (c : F) (f : List F → F) :
    cube n (fun s => c*f s) = c*cube n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [cube, ih, mul_add]

/-- Row14, including the D side contribution. This is the cube identity
specification; the rows_mask_sum+512*side_fold identities are its concrete n=10
implementation instance, not an extra equality postulated in completeness. -/
def row14 {n : ℕ} (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] Vec F 56) (C : Columns F n) : F :=
  cube n (fun x => mask w C x + extraL dc (x.getD (n-2) 0) (x.getD (n-1) 0) (C 28))

/-- A wire polynomial is c0,c1,c2..c27, in coefficient order. -/
abbrev Wire (F : Type*) := F × (F × Vec F 26)
abbrev Free (F : Type*) := F × Vec F 26

def wireEval (p : Wire F) (x : F) : F :=
  p.1 + p.2.1*x + ∑ i : Fin 26, p.2.2 i*x^(i.val+2)

def wireBoundary (p : Wire F) : F := 2*p.1 + p.2.1 + ∑ i, p.2.2 i

theorem wire_boundary (p : Wire F) : wireEval p 0 + wireEval p 1 = wireBoundary p := by
  simp [wireEval, wireBoundary]
  ring

def fill (running : F) (h : Free F) : Wire F :=
  (h.1, (running-2*h.1-∑ i, h.2 i, h.2))

theorem fill_boundary (running : F) (h : Free F) : wireBoundary (fill running h) = running := by
  simp only [wireBoundary, fill]; ring

abbrev Rounds (F : Type*) (n : ℕ) := Fin n → Wire F
abbrev Early (F : Type*) (n : ℕ) := F × (Rounds F n × Claims F)
abbrev Chart (F : Type*) (n : ℕ) := F × (Fin n → Free F)

/-- The actual linear encoder is an input because an arbitrary function need
not be degree <=27. Its exact reconstruction obligation is WireShape below. -/
def honestRounds (encode : (F → F) →ₗ[F] Wire F) :
    (n : ℕ) → (Fin n → F) → (List F → F) → Rounds F n
  | 0, _, _ => Fin.elim0
  | n+1, alpha, O => Fin.cases (encode (fun X => cube n (fun s => O (X::s))))
      (honestRounds encode n (fun i => alpha i.succ) (fun s => O (alpha 0::s)))

def WireShape (encode : (F → F) →ₗ[F] Wire F) :
    (n : ℕ) → (Fin n → F) → (List F → F) → Prop
  | 0, _, _ => True
  | n+1, alpha, O =>
    (∀ X, wireEval (encode (fun X => cube n (fun s => O (X::s)))) X =
      cube n (fun s => O (X::s))) ∧
    WireShape encode n (fun i => alpha i.succ) (fun s => O (alpha 0::s))

def boundaries : (n : ℕ) → (Fin n → F) → F → Rounds F n → (Fin n → F)
  | 0, _, _, _ => Fin.elim0
  | n+1, alpha, running, p => Fin.cases (wireBoundary (p 0)-running)
      (boundaries n (fun i => alpha i.succ) (wireEval (p 0) (alpha 0)) (fun i => p i.succ))

def lastEval : (n : ℕ) → (Fin n → F) → F → Rounds F n → F
  | 0, _, running, _ => running
  | n+1, alpha, _, p =>
    lastEval n (fun i => alpha i.succ) (wireEval (p 0) (alpha 0)) (fun i => p i.succ)

/-- All boundaries after initialization, including the terminal evaluation,
are suffix-sum algebra on ANY oracle; there is no relation-validity premise. -/
theorem honest_boundaries (encode : (F → F) →ₗ[F] Wire F) (n : ℕ)
    (alpha : Fin n → F) (O : List F → F) (shape : WireShape encode n alpha O) :
    boundaries n alpha (cube n O) (honestRounds encode n alpha O) = 0 := by
  induction n generalizing O with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change wireBoundary (encode _) - cube (n+1) O = 0
      rw [← wire_boundary, shape.1 0, shape.1 1]
      exact sub_self _
    · change boundaries n _ (wireEval (encode _) (alpha 0)) _ j = 0
      rw [shape.1 (alpha 0)]
      exact congrFun (ih _ _ shape.2) j

theorem honest_terminal (encode : (F → F) →ₗ[F] Wire F) (n : ℕ)
    (alpha : Fin n → F) (O : List F → F) (shape : WireShape encode n alpha O) :
    lastEval n alpha (cube n O) (honestRounds encode n alpha O) = O (List.ofFn alpha) := by
  induction n generalizing O with
  | zero => simp [lastEval, cube]
  | succ n ih =>
    change lastEval n _ (wireEval (encode _) (alpha 0)) _ = _
    simp only [honestRounds, Fin.cases_succ]
    rw [shape.1 (alpha 0), ih _ _ shape.2]
    rw [List.ofFn_succ]

/-- No hidden constraints on the 1+27*n chart: fill eliminates c1 with
coefficient one, in every characteristic. This is a chart theorem, not an
assertion that the physical a-map is onto. -/
def decodeRounds : (n : ℕ) → (Fin n → F) → F → (Fin n → Free F) → Rounds F n
  | 0, _, _, _ => Fin.elim0
  | n+1, alpha, running, h => Fin.cases (fill running (h 0))
      (decodeRounds n (fun i => alpha i.succ)
        (wireEval (fill running (h 0)) (alpha 0)) (fun i => h i.succ))

def freeChart {n : ℕ} (p : F × Rounds F n) : Chart F n :=
  (p.1, fun i => ((p.2 i).1, (p.2 i).2.2))

theorem decode_boundaries (n : ℕ) (alpha : Fin n → F) (running : F) (h : Fin n → Free F) :
    boundaries n alpha running (decodeRounds n alpha running h) = 0 := by
  induction n generalizing running with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · change wireBoundary (fill running (h 0))-running=0
      rw [fill_boundary, sub_self]
    · exact congrFun (ih _ _ _) j

private theorem decode_free (n : ℕ) (alpha : Fin n → F) (running : F)
    (h : Fin n → Free F) (i : Fin n) :
    ((decodeRounds n alpha running h i).1, (decodeRounds n alpha running h i).2.2) = h i := by
  induction n generalizing running with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih _ _ _ j

theorem decode_chart (n : ℕ) (alpha : Fin n → F) (h : Chart F n) :
    freeChart (h.1, decodeRounds n alpha h.1 h.2) = h := by
  apply Prod.ext
  · rfl
  · funext i; exact decode_free n alpha h.1 h.2 i

/-- Explicitly every chart has a boundary-consistent extension. The terminal
equation still links the last early evaluation to the LATER row25 D-extra. -/
theorem chart_no_early_equation (n : ℕ) (alpha : Fin n → F) (h : Chart F n) :
    ∃ p : F × Rounds F n, freeChart p = h ∧ boundaries n alpha p.1 p.2 = 0 := by
  exact ⟨(h.1, decodeRounds n alpha h.1 h.2), decode_chart n alpha h,
    decode_boundaries n alpha h.1 h.2⟩

/-- Vrest on rows14..25: terminal excludes all nonlinear u-only terms.
The row25 D-extra slot is moved to the left with coefficient -1. -/
def earlyVFun {n : ℕ} (alpha : Fin n → F) (w : Fin 29 → List F → F) (v : Early F n) :
    (Fin n → F) × F :=
  (boundaries n alpha v.1 v.2.1,
    lastEval n alpha v.1 v.2.1 - maskClaims w (List.ofFn alpha) v.2.2 - v.2.2.2 28)

theorem wireEval_add (p q : Wire F) (x : F) :
    wireEval (p+q) x = wireEval p x+wireEval q x := by
  simp [wireEval, add_mul, Finset.sum_add_distrib]; ring

private theorem boundaries_add (n : ℕ) (alpha : Fin n → F)
    (s t : F) (p q : Rounds F n) :
    boundaries n alpha (s+t) (p+q) = boundaries n alpha s p+boundaries n alpha t q := by
  induction n generalizing s t with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp [boundaries, wireBoundary, Finset.sum_add_distrib]; ring
    · change boundaries n _ (wireEval (p 0+q 0) (alpha 0)) _ j = _
      rw [wireEval_add]
      exact congrFun (ih _ _ _ _ _) j

private theorem lastEval_add (n : ℕ) (alpha : Fin n → F)
    (s t : F) (p q : Rounds F n) :
    lastEval n alpha (s+t) (p+q) = lastEval n alpha s p+lastEval n alpha t q := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    change lastEval n _ (wireEval (p 0+q 0) (alpha 0)) _ = _
    rw [wireEval_add]
    exact ih _ _ _ _ _

private theorem earlyVFun_add {n : ℕ} (alpha : Fin n → F)
    (w : Fin 29 → List F → F) (p q : Early F n) :
    earlyVFun alpha w (p+q) = earlyVFun alpha w p+earlyVFun alpha w q := by
  apply Prod.ext
  · exact boundaries_add n alpha _ _ _ _
  · simp only [earlyVFun, Prod.fst_add, Prod.snd_add, lastEval_add]
    simp [maskClaims, mul_add, Finset.sum_add_distrib]
    ring

def earlyV {n : ℕ} (alpha : Fin n → F) (w : Fin 29 → List F → F) :
    Early F n →+ ((Fin n → F) × F) where
  toFun := earlyVFun alpha w
  map_zero' := by
    have h := earlyVFun_add alpha w (0 : Early F n) 0
    simp only [add_zero] at h
    exact add_left_cancel (show earlyVFun alpha w 0+earlyVFun alpha w 0 =
      earlyVFun alpha w 0+0 by simpa only [add_zero] using h.symm)
  map_add' := earlyVFun_add alpha w

/-- Honest full v before removal of the u-only row25 claims. Rows14/rounds
have empty u; their witness/trace dependence is an offset, not an a*a term. -/
def honest {n : ℕ} {Ch : Type*} (encode : (F → F) →ₗ[F] Wire F)
    (alpha : Fin n → F) (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] Vec F 56) (shift : Fin 2 → List F → List F)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (c : Ch) (eta : F)
    (C : Columns F n) : Early F n :=
  (row14 w dc C, (honestRounds encode n alpha (oracle w dc shift terminal c eta C),
    row25 dc shift (List.ofFn alpha) C))

/-- Crest: exactly one validity-content premise, CubeZero on the ACTUAL
masked trace/H1. Shape is a degree/encoding premise and applies also to invalid
columns. No witness relation, disjointness, or source-validity predicate is used. -/
theorem early_complete {n : ℕ} {Ch : Type*} (encode : (F → F) →ₗ[F] Wire F)
    (alpha : Fin n → F) (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] Vec F 56) (shift : Fin 2 → List F → List F)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (c : Ch) (eta : F)
    (C : Columns F n)
    (shape : WireShape encode n alpha (oracle w dc shift terminal c eta C))
    (CubeZero : cube n (fun x => terminal ((traceClaims (row25 dc shift x C)).1) x c) = 0) :
    earlyV alpha w (honest encode alpha w dc shift terminal c eta C) =
      (0, eta*terminal ((traceClaims (row25 dc shift (List.ofFn alpha) C)).1) (List.ofFn alpha) c) := by
  have hi : cube n (oracle w dc shift terminal c eta C) = row14 w dc C := by
    have he : oracle w dc shift terminal c eta C = fun x =>
        (mask w C x+extraL dc (x.getD (n-2) 0) (x.getD (n-1) 0) (C 28)) +
        eta*terminal ((traceClaims (row25 dc shift x C)).1) x c := by
      funext x; unfold oracle; ring
    rw [he, cube_add, cube_mul, CubeZero, mul_zero, add_zero]
    rfl
  apply Prod.ext
  · change boundaries n alpha (row14 w dc C) _ = 0
    rw [← hi]; exact honest_boundaries encode n alpha _ shape
  · change lastEval n alpha (row14 w dc C)
      (honestRounds encode n alpha (oracle w dc shift terminal c eta C)) -
      maskClaims w (List.ofFn alpha) (row25 dc shift (List.ofFn alpha) C) -
      (row25 dc shift (List.ofFn alpha) C).2 28 = _
    rw [← hi, honest_terminal encode n alpha _ shape]
    simp [oracle, maskClaims, mask, row25, claimPoints]
    ring


/-- The coefficient-side evaluation and all three MLE arrays are linear. -/
def row25L {n : ℕ} (dc : Column F n →ₗ[F] Vec F 56)
    (shift : Fin 2 → List F → List F) (x : List F) : Columns F n →ₗ[F] Claims F where
  toFun := row25 dc shift x
  map_add' a b := by
    apply Prod.ext
    · funext p l; exact (mleL (claimPoints shift x p)).map_add (a l) (b l)
    · funext l; exact (extraL dc (x.getD (n-2) 0) (x.getD (n-1) 0)).map_add (a l) (b l)
  map_smul' c a := by
    apply Prod.ext
    · funext p l; exact (mleL (claimPoints shift x p)).map_smul c (a l)
    · funext l; exact (extraL dc (x.getD (n-2) 0) (x.getD (n-1) 0)).map_smul c (a l)

def maskL {n : ℕ} (w : Fin 29 → List F → F) (x : List F) : Columns F n →ₗ[F] F where
  toFun C := mask w C x
  map_add' a b := by
    simp only [mask, show ∀ l, mle ((a+b) l) x = mle (a l) x+mle (b l) x from
      fun l => (mleL x).map_add (a l) (b l), mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [mask, show ∀ l, mle ((c • a) l) x = c*mle (a l) x from
      fun l => (mleL x).map_smul c (a l)]
    simp [Finset.mul_sum, mul_left_comm]

def linearOracle {n : ℕ} (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] Vec F 56) (C : Columns F n) (x : List F) : F :=
  mask w C x + extraL dc (x.getD (n-2) 0) (x.getD (n-1) 0) (C 28)

theorem linearOracle_add {n : ℕ} (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] Vec F 56) (a b : Columns F n) :
    linearOracle w dc (a+b) = linearOracle w dc a+linearOracle w dc b := by
  funext x
  change maskL w x (a+b) + extraL dc _ _ (a 28+b 28) = _
  rw [map_add, map_add]
  change mask w a x+mask w b x+(_+_) = _
  simp only [Pi.add_apply, linearOracle]; ring

theorem honestRounds_add (encode : (F → F) →ₗ[F] Wire F) (n : ℕ)
    (alpha : Fin n → F) (O P : List F → F) :
    honestRounds encode n alpha (O+P) = honestRounds encode n alpha O+honestRounds encode n alpha P := by
  induction n generalizing O P with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · change encode (fun X => cube n (fun s => O (X::s)+P (X::s))) = _
      simp only [cube_add]
      exact encode.map_add _ _
    · exact congrFun (ih _ _ _) j

theorem not_a_uLane (i : Fin 17) : ¬ aLane (uLane i) := by
  unfold uLane aLane
  split_ifs
  · change ¬ ((16 ≤ i.val ∧ i.val < 26) ∨ i.val = 27 ∨ i.val = 28)
    omega
  · change ¬ ((16 ≤ 26 ∧ 26 < 26) ∨ 26 = 27 ∨ 26 = 28)
    omega

theorem trace_a_zero {n : ℕ} (dc : Column F n →ₗ[F] Vec F 56)
    (shift : Fin 2 → List F → List F) (x : List F) (a : Columns F n) :
    traceClaims (row25 dc shift x (aColumns a)) = 0 := by
  apply Prod.ext
  · funext p i
    change mle (if aLane (uLane i) then a (uLane i) else 0) _ = 0
    rw [ite_eq_right (not_a_uLane i)]
    exact (mleL _).map_zero
  · funext i
    change extraL dc _ _ (if aLane (uLane i) then a (uLane i) else 0) = 0
    rw [ite_eq_right (not_a_uLane i)]
    exact map_zero _

theorem trace_sum {n : ℕ} (dc : Column F n →ₗ[F] Vec F 56)
    (shift : Fin 2 → List F → List F) (x : List F) (a b : Columns F n) :
    traceClaims (row25 dc shift x (aColumns a+bColumns b)) =
      traceClaims (row25 dc shift x (bColumns b)) := by
  have h := (row25L dc shift x).map_add (aColumns a) (bColumns b)
  change row25 dc shift x (aColumns a+bColumns b) = _ at h
  rw [h]
  have hz := trace_a_zero dc shift x a
  apply Prod.ext
  · funext p i; exact add_eq_right.mpr (congrFun (congrFun (congrArg Prod.fst hz) p) i)
  · funext i; exact add_eq_right.mpr (congrFun (congrArg Prod.snd hz) i)

/-- The only nonlinear oracle term depends on b: arbitrary terminal is safe
for affinity because none of the M/G/D columns reaches it. -/
theorem oracle_split {n : ℕ} {Ch : Type*} (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] Vec F 56) (shift : Fin 2 → List F → List F)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (c : Ch) (eta : F)
    (a b : Columns F n) :
    oracle w dc shift terminal c eta (aColumns a+bColumns b) =
      linearOracle w dc (aColumns a) + oracle w dc shift terminal c eta (bColumns b) := by
  funext x
  have h := congrFun (linearOracle_add w dc (aColumns a) (bColumns b)) x
  simp only [Pi.add_apply, linearOracle] at h
  unfold oracle
  rw [trace_sum]
  change _ = linearOracle w dc (aColumns a) x+_
  unfold linearOracle
  linear_combination h

/-- Explicit v=linear(a)+offset(b), simultaneously for all early rows.
The three/four own row25 claims use a; trace/H1 claims use b. -/
theorem honest_split {n : ℕ} {Ch : Type*} (encode : (F → F) →ₗ[F] Wire F)
    (alpha : Fin n → F) (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] Vec F 56) (shift : Fin 2 → List F → List F)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (c : Ch) (eta : F)
    (a b : Columns F n) :
    honest encode alpha w dc shift terminal c eta (aColumns a+bColumns b) =
      (row14 w dc (aColumns a),
        (honestRounds encode n alpha (linearOracle w dc (aColumns a)),
          row25 dc shift (List.ofFn alpha) (aColumns a))) +
      honest encode alpha w dc shift terminal c eta (bColumns b) := by
  apply Prod.ext
  · change cube n (linearOracle w dc (aColumns a+bColumns b)) = _
    rw [linearOracle_add]
    exact cube_add n _ _
  · apply Prod.ext
    · change honestRounds encode n alpha _ = _
      rw [oracle_split, honestRounds_add]
      rfl
    · exact (row25L dc shift (List.ofFn alpha)).map_add _ _

/-- E is the actual a-record followed by the public chart projection. Its
surjectivity remains the named physical guard, not a theorem about syntax. -/
def EFun {n : ℕ} (encode : (F → F) →ₗ[F] Wire F) (alpha : Fin n → F)
    (w : Fin 29 → List F → F) (dc : Column F n →ₗ[F] Vec F 56) (a : Columns F n) : Chart F n :=
  freeChart (row14 w dc (aColumns a),
    honestRounds encode n alpha (linearOracle w dc (aColumns a)))



theorem aColumns_add {n : ℕ} (a b : Columns F n) :
    aColumns (a+b) = aColumns a+aColumns b := by
  funext l row
  by_cases h : aLane l <;> simp [aColumns, h]

theorem row14_add {n : ℕ} (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] Vec F 56) (a b : Columns F n) :
    row14 w dc (a+b) = row14 w dc a+row14 w dc b := by
  change cube n (linearOracle w dc (a+b)) = _
  rw [linearOracle_add]
  exact cube_add n _ _

theorem EFun_add {n : ℕ} (encode : (F → F) →ₗ[F] Wire F) (alpha : Fin n → F)
    (w : Fin 29 → List F → F) (dc : Column F n →ₗ[F] Vec F 56) (a b : Columns F n) :
    EFun encode alpha w dc (a+b) = EFun encode alpha w dc a+EFun encode alpha w dc b := by
  unfold EFun
  rw [aColumns_add, row14_add, linearOracle_add, honestRounds_add]
  rfl

def earlyE {n : ℕ} (encode : (F → F) →ₗ[F] Wire F) (alpha : Fin n → F)
    (w : Fin 29 → List F → F) (dc : Column F n →ₗ[F] Vec F 56) :
    Columns F n →+ Chart F n where
  toFun := EFun encode alpha w dc
  map_add' := EFun_add encode alpha w dc
  map_zero' := by
    have h := EFun_add encode alpha w dc (0 : Columns F n) 0
    simp only [add_zero] at h
    exact add_left_cancel (show EFun encode alpha w dc 0+EFun encode alpha w dc 0 =
      EFun encode alpha w dc 0+0 by simpa only [add_zero] using h.symm)


/-- Scalar extension is explicit, so base-field trace/M columns and extension
G/D/H1 columns can feed the same specification without assuming tower degrees. -/
def liftColumn {K : Type*} [Field K] {n : ℕ} (f : F →+* K)
    (v : Column F n) : Column K n := fun row => f (v row)

def towerA {K : Type*} [Field K] {n : ℕ} (f : F →+* K)
    (M : Fin 10 → Column F n) (G D : Column K n) : Columns K n := fun l =>
  if h : 16 ≤ l.val ∧ l.val < 26 then liftColumn f (M ⟨l.val-16, by omega⟩)
  else if l.val = 27 then G else if l.val = 28 then D else 0

def towerB {K : Type*} [Field K] {n : ℕ} (f : F →+* K)
    (trace : Fin 16 → Column F n) (H1 : Column K n) : Columns K n := fun l =>
  if h : l.val < 16 then liftColumn f (trace ⟨l.val, h⟩)
  else if l.val = 26 then H1 else 0

/-- Terminal is a graph over row25 D-extra. Every early chart extends to
EVERY terminal rhs when that later slot is unrestricted; no new early equation
or division hypothesis is present. Physical extension is still a guard fact. -/
theorem chart_terminal_extension (n : ℕ) (alpha : Fin n → F)
    (w : Fin 29 → List F → F) (h : Chart F n) (t : F) :
    ∃ v : Early F n, freeChart (v.1, v.2.1) = h ∧ earlyV alpha w v = (0,t) := by
  let p := decodeRounds n alpha h.1 h.2
  let s : Claims F := (0, fun l => if l=28 then lastEval n alpha h.1 p-t else 0)
  refine ⟨(h.1, p, s), decode_chart n alpha h, ?_⟩
  apply Prod.ext
  · exact decode_boundaries n alpha h.1 h.2
  · change lastEval n alpha h.1 p - maskClaims w (List.ofFn alpha) s - s.2 28 = t
    simp only [s, maskClaims, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
      ite_true]
    ring

/-- These exact suffix-sum identities do not even need WireShape. That
condition is needed only when replacing functions by 28 transmitted coefficients. -/
theorem sumcheck_boundary (n : ℕ) (O : List F → F) :
    cube n (fun s => O (0::s)) + cube n (fun s => O (1::s)) = cube (n+1) O := by
  exact Eq.symm (show cube (n+1) O = _ from rfl)

theorem cube_const (n : ℕ) (c : F) : cube n (fun _ => c) = (2:F)^n*c := by
  induction n with
  | zero => simp [cube]
  | succ n ih => simp only [cube, ih, pow_succ]; ring

/-- Marginalization of one Boolean coordinate gives the exact side-fold factor. -/
theorem cube_coordinate (n i : ℕ) (hi : i<n) (f : F → F) :
    cube n (fun x => f (x.getD i 0)) = (2:F)^(n-1)*(f 0+f 1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp only [cube, List.getD_cons_zero, cube_const, Nat.add_sub_cancel]; ring
    | succ i =>
      have h : i<n := by omega
      simp only [cube, List.getD_cons_succ, ih i h, Nat.add_sub_cancel]
      have hn : n = (n-1)+1 := by omega
      conv_rhs => rw [hn, pow_succ]
      ring

/-- For n=10 each side fold is multiplied by 2^9=512. This identity is
independent of the terminal, validity, balancing, and the mask weight family. -/
theorem cube_extra {n : ℕ} (hn : 2 ≤ n) (dc : Column F n →ₗ[F] Vec F 56)
    (D : Column F n) :
    cube n (fun x => extraL dc (x.getD (n-2) 0) (x.getD (n-1) 0) D) =
    (2:F)^(n-1)*
      ((∑ i : Fin 28, dc D ⟨i.val, by omega⟩*(0:F)^i.val) +
       (∑ i : Fin 28, dc D ⟨i.val, by omega⟩*(1:F)^i.val) +
       ((∑ i : Fin 28, dc D ⟨28+i.val, by omega⟩*(0:F)^i.val) +
        (∑ i : Fin 28, dc D ⟨28+i.val, by omega⟩*(1:F)^i.val))) := by
  change cube n (fun x => (∑ i : Fin 28,
    (dc D ⟨i.val, by omega⟩*(x.getD (n-2) 0)^i.val +
      dc D ⟨28+i.val, by omega⟩*(x.getD (n-1) 0)^i.val))) = _
  simp_rw [Finset.sum_add_distrib]
  rw [cube_add,
    cube_coordinate n (n-2) (by omega) (fun t => ∑ i : Fin 28, dc D ⟨i.val, by omega⟩*t^i.val),
    cube_coordinate n (n-1) (by omega) (fun t => ∑ i : Fin 28, dc D ⟨28+i.val, by omega⟩*t^i.val)]
  ring


/-- Canonical wire encoding: interpolate at 28 public distinct nodes and
extract c0,c1,c2..c27. No oracle-dependent choice or inverse is assumed. -/
def coeffWire : Polynomial F →ₗ[F] Wire F where
  toFun p := (p.coeff 0, (p.coeff 1, fun i => p.coeff (i.val+2)))
  map_add' p q := by ext <;> simp [Polynomial.coeff_add]
  map_smul' c p := by ext <;> simp

def sampleAt (nodes : Fin 28 → F) : (F → F) →ₗ[F] (Fin 28 → F) where
  toFun f i := f (nodes i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def canonicalEncode (nodes : Fin 28 → F) : (F → F) →ₗ[F] Wire F :=
  coeffWire.comp ((Lagrange.interpolate Finset.univ nodes).comp (sampleAt nodes))

theorem coeffWire_eval (p : Polynomial F) (hp : p.natDegree < 28) (x : F) :
    wireEval (coeffWire p) x = p.eval x := by
  have h := Polynomial.eval_eq_sum_range' hp x
  rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  simpa [wireEval, coeffWire, add_assoc] using h.symm

/-- This is only a degree condition on the actual suffix-sum functions.
It is NOT relation validity or a verifier-equation/completeness assumption. -/
def Degree27 : (n : ℕ) → (Fin n → F) → (List F → F) → Prop
  | 0, _, _ => True
  | n+1, alpha, O =>
    (∃ p : Polynomial F, p.natDegree < 28 ∧
      ∀ X, p.eval X = cube n (fun s => O (X::s))) ∧
    Degree27 n (fun i => alpha i.succ) (fun s => O (alpha 0::s))

theorem canonical_shape (nodes : Fin 28 → F) (hinj : Function.Injective nodes)
    (n : ℕ) (alpha : Fin n → F) (O : List F → F) (degree : Degree27 n alpha O) :
    WireShape (canonicalEncode nodes) n alpha O := by
  induction n generalizing O with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ih _ _ degree.2⟩
    obtain ⟨p, hp, heval⟩ := degree.1
    have hd : p.degree < (28 : WithBot ℕ) :=
      lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hp)
    have hi : Set.InjOn nodes (Finset.univ : Finset (Fin 28)) := hinj.injOn
    have hpoly : Lagrange.interpolate Finset.univ nodes (fun i => p.eval (nodes i)) = p := by
      apply Eq.symm
      apply Lagrange.eq_interpolate hi
      simpa using hd
    have hf : (fun X => cube n (fun s => O (X::s))) = fun X => p.eval X :=
      funext (fun X => (heval X).symm)
    intro X
    change wireEval (coeffWire (Lagrange.interpolate Finset.univ nodes
      (fun i => cube n (fun s => O (nodes i::s))))) X = _
    simp_rw [← heval]
    rw [hpoly, coeffWire_eval p hp]

/-- The chart is faithful as well as onto the boundary-consistent records. -/
theorem fill_unique (p : Wire F) (running : F) (h : wireBoundary p = running) :
    fill running (p.1, p.2.2) = p := by
  rcases p with ⟨p0,p1,tail⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change running-2*p0-∑ i, tail i = p1
      simp only [wireBoundary] at h
      linear_combination -h
    · rfl

theorem decode_unique (n : ℕ) (alpha : Fin n → F) (running : F) (p : Rounds F n)
    (h : boundaries n alpha running p = 0) :
    decodeRounds n alpha running (fun i => ((p i).1, (p i).2.2)) = p := by
  induction n generalizing running with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have hf : fill running ((p 0).1, (p 0).2.2) = p 0 :=
      fill_unique (p 0) running (sub_eq_zero.mp (congrFun h 0))
    funext i
    refine Fin.cases hf (fun j => ?_) i
    change decodeRounds n _ (wireEval (fill running _) (alpha 0)) _ j = p j.succ
    rw [hf]
    exact congrFun (ih _ _ _ (funext (fun k => congrFun h k.succ))) j


/-- Every round boundary except the initial row14 boundary is valid for
any initial claim and any oracle. It consumes no CubeZero hypothesis. -/
theorem later_boundaries_no_validity (encode : (F → F) →ₗ[F] Wire F) (n : ℕ)
    (alpha : Fin (n+1) → F) (O : List F → F)
    (shape : WireShape encode (n+1) alpha O) (running : F) (i : Fin n) :
    boundaries (n+1) alpha running (honestRounds encode (n+1) alpha O) i.succ = 0 := by
  change boundaries n _ (wireEval (encode _) (alpha 0)) _ i = 0
  rw [shape.1 (alpha 0)]
  exact congrFun (honest_boundaries encode n _ _ shape.2) i

/-- For a nonempty sumcheck, row25's equation does not depend on the initial
mask-sum claim at all. Only the first boundary uses the validity invariant. -/
theorem terminal_no_validity {n : ℕ} {Ch : Type*} (encode : (F → F) →ₗ[F] Wire F)
    (alpha : Fin (n+1) → F) (w : Fin 29 → List F → F)
    (dc : Column F (n+1) →ₗ[F] Vec F 56) (shift : Fin 2 → List F → List F)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (c : Ch) (eta : F)
    (C : Columns F (n+1))
    (shape : WireShape encode (n+1) alpha (oracle w dc shift terminal c eta C)) :
    (earlyV alpha w (honest encode alpha w dc shift terminal c eta C)).2 =
      eta*terminal (traceClaims (row25 dc shift (List.ofFn alpha) C)).1 (List.ofFn alpha) c := by
  have h := honest_terminal encode (n+1) alpha (oracle w dc shift terminal c eta C) shape
  change lastEval (n+1) alpha (row14 w dc C) _ - _ - _ = _
  have hi : ∀ s t (p : Rounds F (n+1)), lastEval (n+1) alpha s p = lastEval (n+1) alpha t p :=
    fun _ _ _ => rfl
  rw [hi (row14 w dc C) (cube (n+1) (oracle w dc shift terminal c eta C))]
  change lastEval (n+1) alpha (cube (n+1) (oracle w dc shift terminal c eta C))
    (honestRounds encode (n+1) alpha (oracle w dc shift terminal c eta C)) - _ - _ = _
  rw [h]
  simp [oracle, honest, maskClaims, mask, row25, claimPoints]
  ring

/-- The whole own-column early output is additive, not just its chart. -/
def ownRecordFun {n : ℕ} (encode : (F → F) →ₗ[F] Wire F) (alpha : Fin n → F)
    (w : Fin 29 → List F → F) (dc : Column F n →ₗ[F] Vec F 56)
    (shift : Fin 2 → List F → List F) (a : Columns F n) : Early F n :=
  (row14 w dc a, honestRounds encode n alpha (linearOracle w dc a),
    row25 dc shift (List.ofFn alpha) a)

theorem ownRecord_add {n : ℕ} (encode : (F → F) →ₗ[F] Wire F) (alpha : Fin n → F)
    (w : Fin 29 → List F → F) (dc : Column F n →ₗ[F] Vec F 56)
    (shift : Fin 2 → List F → List F) (a b : Columns F n) :
    ownRecordFun encode alpha w dc shift (a+b) =
      ownRecordFun encode alpha w dc shift a+ownRecordFun encode alpha w dc shift b := by
  apply Prod.ext
  · exact row14_add w dc a b
  · apply Prod.ext
    · change honestRounds encode n alpha (linearOracle w dc (a+b)) = _
      rw [linearOracle_add, honestRounds_add]
      rfl
    · exact (row25L dc shift (List.ofFn alpha)).map_add a b

theorem wireEval_smul (c : F) (p : Wire F) (x : F) :
    wireEval (c • p) x = c*wireEval p x := by
  simp [wireEval, Finset.mul_sum, mul_add, mul_assoc]

private theorem boundaries_smul (n : ℕ) (alpha : Fin n → F)
    (c s : F) (p : Rounds F n) :
    boundaries n alpha (c*s) (c • p) = c • boundaries n alpha s p := by
  induction n generalizing s with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp [boundaries, wireBoundary]
      rw [← Finset.mul_sum]
      ring
    · change boundaries n _ (wireEval (c • p 0) (alpha 0)) _ j = _
      rw [wireEval_smul]
      exact congrFun (ih _ _ _) j

private theorem lastEval_smul (n : ℕ) (alpha : Fin n → F)
    (c s : F) (p : Rounds F n) :
    lastEval n alpha (c*s) (c • p) = c*lastEval n alpha s p := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change lastEval n _ (wireEval (c • p 0) (alpha 0)) _ = _
    rw [wireEval_smul]
    exact ih _ _ _

/-- Vrest is field-linear on the a-record; the nonlinear terminal is solely
in the public u-dependent right side. -/
def earlyVLinear {n : ℕ} (alpha : Fin n → F) (w : Fin 29 → List F → F) :
    Early F n →ₗ[F] ((Fin n → F) × F) where
  toFun := earlyV alpha w
  map_add' := map_add (earlyV alpha w)
  map_smul' c p := by
    apply Prod.ext
    · exact boundaries_smul n alpha c p.1 p.2.1
    · change lastEval n alpha (c*p.1) (c • p.2.1) -
        maskClaims w (List.ofFn alpha) (c • p.2.2) - (c • p.2.2).2 28 = _
      rw [lastEval_smul]
      simp [maskClaims, earlyV, earlyVFun, mul_left_comm]
      rw [← Finset.mul_sum]
      ring


/-- The u-record has no scalar in rows14..24. Only the trace/H1 four-claim
subrecord of row25 is injected; every mask-only M/G/D slot is zero. -/
def uClaimRecord (s : UClaims F) : Claims F :=
  (fun p l => if h : l.val < 16 then s.1 p ⟨l.val, by omega⟩
    else if l.val = 26 then s.1 p 16 else 0,
   fun l => if h : l.val < 16 then s.2 ⟨l.val, by omega⟩
    else if l.val = 26 then s.2 16 else 0)

def uRecord {n : ℕ} (s : UClaims F) : Early F n := (0, 0, uClaimRecord s)

theorem uClaimRecord_D (s : UClaims F) : (uClaimRecord s).2 28 = 0 := by
  simp [uClaimRecord]

section Assembly
open FoldCoset Triangular
variable {A B X U R Ch K : Type*} [Field K] [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup X] [AddCommGroup U] [AddCommGroup R] {n m nq : ℕ}
variable (aSource : A →+ Columns K n) (nodes : Fin 28 → K)
  (alpha : Fin n → K) (w : Fin 29 → List K → K) (dc : Column K n →ₗ[K] Vec K 56)
variable (Lz : A →+ X) (M : B →+ U) (offset : U)
  (N : B → Chart K n × X) (earlySlots : (Chart K n × X) →+ Early K n)
  (publicClaims : U → UClaims K)
  (shift : Fin 2 → List K → List K) (terminal : (Fin 3 → Fin 17 → K) → List K → Ch → K)
  (c : Ch) (eta : K) (bSource : B → Columns K n)
variable
  (nodesInjective : Function.Injective nodes)
  (degree : ∀ (a : A) (b : B), Degree27 n alpha (oracle w dc shift terminal c eta (aColumns (aSource a)+bColumns (bSource b))))
  (cubeZero : ∀ (a : A) (b : B), cube n (fun x => terminal ((traceClaims (row25 dc shift x (aColumns (aSource a)+bColumns (bSource b)))).1) x c) = 0)
  (earlyValues : ∀ a b, earlySlots ((AddMonoidHom.prod ((earlyE (canonicalEncode nodes) alpha w dc).comp aSource) Lz) a+N b)+uRecord (publicClaims (M b+offset)) =
    honest (canonicalEncode nodes) alpha w dc shift terminal c eta (aColumns (aSource a)+bColumns (bSource b)))
  (claimValues : ∀ (a : A) (b : B), publicClaims (M b+offset) =
    traceClaims (row25 dc shift (List.ofFn alpha) (aColumns (aSource a)+bColumns (bSource b))))

local notation "EV" => AddMonoidHom.comp (earlyV alpha w) earlySlots
local notation "ERHS" => (fun u => (0, eta*terminal (Prod.fst (publicClaims u)) (List.ofFn alpha) c) -
  earlyV alpha w (uRecord (publicClaims u)))

include aSource nodes alpha w dc bSource nodesInjective degree cubeZero earlyValues claimValues

/-- Removes the rows14..25 Crest premise. Only the concrete column values,
u-claim association, shape, and the separate cube-zero invariant are inputs. -/
theorem early_Crest : ∀ a b, EV ((AddMonoidHom.prod ((earlyE (canonicalEncode nodes) alpha w dc).comp aSource) Lz) a+N b) = ERHS (M b+offset) := by
  intro a b
  have hc := early_complete (canonicalEncode nodes) alpha w dc shift terminal c eta (aColumns (aSource a)+bColumns (bSource b)) (canonical_shape nodes nodesInjective n alpha _ (degree a b)) (cubeZero a b)
  rw [← earlyValues a b, map_add] at hc
  rw [← claimValues a b] at hc
  exact eq_sub_of_add_eq hc

variable (otherV : (Chart K n × X) →+ R) (otherRhs : U → R)
  (otherC : ∀ a b, otherV ((AddMonoidHom.prod ((earlyE (canonicalEncode nodes) alpha w dc).comp aSource) Lz) a+N b) = otherRhs (M b+offset))
  (slots : (Chart K n × X) →+ FoldSlots F m nq) (uSlots : U → FoldSlots F m nq)
  (raw : Fin 7 → Vec F (4*(4*m))) (k alpha0 alpha1 : F)
  (node : ℕ → F) (queries : Fin nq → ℕ) (cx cy lx ly : Fin nq → F)
  (q : A → B → Vec F (4*(4*m))) (parts : A → B → Vec F 7)
  (geometry : ∀ i s, node (4*(queries i/4)+s.val) =
    (![lx i,-lx i,-ly i,ly i] : Vec F 4) s)
  (circleNode : ∀ i, cheb (cx i)=node (queries i))
  (lineCircle : ∀ i, lx i*lx i+ly i*ly i=1)
  (hcx : ∀ i, cx i ≠ 0) (hcy : ∀ i, cy i ≠ 0)
  (hlx : ∀ i, lx i ≠ 0) (hly : ∀ i, ly i ≠ 0)
  (hlz : ∀ i, cheb (lx i) ≠ 0) (h2 : (2:F) ≠ 0) (h4 : (4:F) ≠ 0)
  (slotValues : ∀ a b, slots ((AddMonoidHom.prod ((earlyE (canonicalEncode nodes) alpha w dc).comp aSource) Lz) a+N b)+uSlots (M b+offset) =
    honestSlots (q a b) (fun j => ∑ i, k^(Fin.val i)*raw i j)
      alpha0 alpha1 (parts a b) cx cy node queries)
  (earlier : ∀ a b i, ∑ j, q a b j*raw i j=parts a b i)
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
  [Fintype U] [DecidableEq U]

local notation "VR" => AddMonoidHom.prod EV otherV
local notation "RR" => (fun u => (ERHS u, otherRhs u))
local notation "weights" => (fun j => ∑ i : Fin 7, k^(Fin.val i)*raw i j)
local notation "VP" => wholeV VR slots weights alpha0 alpha1 k queries cx cy lx ly
local notation "VF" => foldV weights alpha0 alpha1 k queries cx cy lx ly

include otherC geometry circleNode lineCircle hcx hcy hlx hly hlz h2 h4 slotValues earlier

/-- EndRecord's concrete count with early Crest discharged by the specification.
Rows26..28/C1/C2 remain otherC; seven raw identities and slot association remain
explicit. This does not claim guard ranks, source attachment, or product law. -/
theorem early_end_count
    (ontoE : Function.Surjective ((earlyE (canonicalEncode nodes) alpha w dc).comp aSource)) (ontoM : Function.Surjective M)
    (guard : endGuard ((earlyE (canonicalEncode nodes) alpha w dc).comp aSource) Lz VP) (u : U) (v : Chart K n × X) :
    ((Finset.univ : Finset (A × B)).filter
      (fun p => (M p.2+offset, (AddMonoidHom.prod ((earlyE (canonicalEncode nodes) alpha w dc).comp aSource) Lz) p.1+N p.2)=(u,v))).card =
    if VP v=(RR u, -(VF (uSlots u))) then
      (coset M.ker 0).card * (coset (AddMonoidHom.prod ((earlyE (canonicalEncode nodes) alpha w dc).comp aSource) Lz).ker 0).card else 0 := by
  have hc : ∀ a b, VR ((AddMonoidHom.prod ((earlyE (canonicalEncode nodes) alpha w dc).comp aSource) Lz) a+N b) =
      RR (M b+offset) := by
    intro a b
    apply Prod.ext
    · exact early_Crest aSource nodes alpha w dc Lz M offset N earlySlots publicClaims shift
        terminal c eta bSource nodesInjective degree cubeZero earlyValues claimValues a b
    · exact otherC a b
  have count := concrete_end_count ((earlyE (canonicalEncode nodes) alpha w dc).comp aSource) Lz M offset N
    VR slots uSlots RR raw k alpha0 alpha1 node queries cx cy lx ly q parts geometry circleNode lineCircle
    hcx hcy hlx hly hlz h2 h4 hc slotValues earlier ontoE ontoM guard u v
  by_cases hv : VP v=(RR u, -(VF (uSlots u)))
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
end Assembly

#print axioms earlyVLinear
#print axioms ownRecord_add
#print axioms later_boundaries_no_validity
#print axioms terminal_no_validity
#print axioms canonical_shape
#print axioms decode_unique
#print axioms earlyE
#print axioms cube_extra
#print axioms chart_terminal_extension
#print axioms honest_boundaries
#print axioms honest_terminal
#print axioms chart_no_early_equation
#print axioms early_complete
#print axioms honest_split
#print axioms early_Crest
#print axioms early_end_count
end PTOP.EarlyRows
