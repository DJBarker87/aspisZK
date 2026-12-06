import JoinedStack

/-! Authored protocol specification, partial: the two coefficient folds and their
published field values. References are to PTOP-RESULT.md (18 Nov input), lines
86--91, and source pin aee17fea8c4c1a015fe04de70cef1a283be2519e.
This file does NOT assert the missing public-support or concrete guard attachment.
No emitted Lean is changed. -/
noncomputable section
open scoped BigOperators
namespace PTOP.ProtocolRecords
variable {E : Type*} [Field E]
abbrev Vec (E : Type*) (n : ℕ) := Fin n → E

/-- Physical wire index 4*d+s; sizes remain symbolic. -/
def wire {n : ℕ} (d : Fin n) (s : Fin 4) : Fin (4*n) :=
  ⟨4*d.val+s.val, by omega⟩

def wireEquiv (n : ℕ) : (Fin n × Fin 4) ≃ Fin (4*n) where
  toFun p := wire p.1 p.2
  invFun i := (⟨i.val/4, by omega⟩, ⟨i.val%4, Nat.mod_lt _ (by omega)⟩)
  left_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> simp only [wire] <;> omega
  right_inv i := by apply Fin.ext; simp only [wire]; omega

theorem sum_wire {n : ℕ} (f : Fin (4*n) → E) :
    (∑ i, f i) = ∑ d : Fin n, ∑ s : Fin 4, f (wire d s) := by
  have h := Fintype.sum_equiv (wireEquiv n) (fun p => f (wire p.1 p.2)) f
    (by intro p; rfl)
  simpa only [Fintype.sum_prod_type] using h.symm

/-- weights.rs:7, PERM=[0,3,2,1], not the primal index order. -/
def perm (t : Fin 4) : ℕ := if t.val = 0 then 0 else 4-t.val

/-- PTOP:86, prover.rs:82--88. Quarter belongs to round, once. -/
def round {n : ℕ} (w q : Vec E (4*n)) : Vec E 7 := fun k =>
  (4:E)⁻¹ * ∑ d : Fin n, ∑ s : Fin 4, ∑ t : Fin 4,
    if s.val + perm t = k.val then q (wire d s) * w (wire d t) else 0

/-- PTOP:87--88, prover.rs:92--105, primal constant channel has coefficient one. -/
def fold {n : ℕ} (alpha : E) (q : Vec E (4*n)) : Vec E n :=
  fun d => ∑ s : Fin 4, alpha ^ s.val * q (wire d s)

/-- The actual w1/w2 are dual folds WITH the quarter (prover.rs:102).
This differs from r0/fold.rs's unscaled citedDualFold. -/
def dual {n : ℕ} (alpha : E) (w : Vec E (4*n)) : Vec E n :=
  fun d => (4:E)⁻¹ * ∑ t : Fin 4, alpha ^ perm t * w (wire d t)

private theorem split_ite (p : Prop) [Decidable p] (x y : E) :
    (if p then x+y else 0) = (if p then x else 0) + (if p then y else 0) := by
  by_cases h : p <;> simp [h]

def roundMap {n : ℕ} (w : Vec E (4*n)) : Vec E (4*n) →+ Vec E 7 where
  toFun := round w
  map_zero' := by ext k; simp [round]
  map_add' q r := by
    ext k
    simp only [round, Pi.add_apply, add_mul, split_ite, Finset.sum_add_distrib,
      mul_add]

def foldMap {n : ℕ} (alpha : E) : Vec E (4*n) →+ Vec E n where
  toFun := fold alpha
  map_zero' := by ext d; simp [fold]
  map_add' q r := by ext d; simp [fold, mul_add, Finset.sum_add_distrib]

/-- Evaluation of the seven published round coefficients. -/
def poly (c : Vec E 7) (x : E) : E := ∑ k : Fin 7, c k * x ^ k.val

/-- A small symbolic identity checks every PERM channel, not a concrete
1024-dimensional recurrence. -/
theorem channel_eval (s t : Fin 4) (x v : E) :
    (∑ k : Fin 7, (if s.val + perm t = k.val then v else 0) * x^k.val) =
      v * x^s.val * x^(perm t) := by
  fin_cases s <;> fin_cases t <;>
    simp [perm, Fin.sum_univ_succ] <;> ring

/-- Round evaluation is the primal/dual dot product. No division-cancellation
premise is needed: the same quarter occurs on both sides. -/
theorem round_eval {n : ℕ} (q w : Vec E (4*n)) (alpha : E) :
    poly (round w q) alpha = ∑ d : Fin n, fold alpha q d * dual alpha w d := by
  unfold poly round fold dual
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp [Fin.sum_univ_succ, perm]
  ring

/-- The boundary constraint is a consequence of the producer, not a
surjectivity assertion about its entire public support (PTOP:86). -/
theorem round_boundary {n : ℕ} (w q : Vec E (4*n)) :
    round w q 0 + round w q 4 =
      (4:E)⁻¹ * ∑ d : Fin n, ∑ s : Fin 4, q (wire d s) * w (wire d s) := by
  unfold round
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  simp [Fin.sum_univ_succ, perm]

/-- PTOP:86--88 in wire order. The challenge alpha0 is drawn after c0;
alpha1 after c1. These are separate functions: c0 cannot read either challenge,
c1 reads alpha0 only, final reads both. w1 is computed, never supplied freely. -/
def row29 {n : ℕ} (weights q : Vec E (4*(4*n))) := round weights q
def q1 {n : ℕ} (alpha0 : E) (q : Vec E (4*(4*n))) := fold alpha0 q
def row30 {n : ℕ} (weights q : Vec E (4*(4*n))) (alpha0 : E) :=
  round (dual alpha0 weights) (q1 alpha0 q)
def row31 {n : ℕ} (q : Vec E (4*(4*n))) (alpha0 alpha1 : E) :=
  fold alpha1 (q1 alpha0 q)

def row30Map {n : ℕ} (weights : Vec E (4*(4*n))) (alpha0 : E) :
    Vec E (4*(4*n)) →+ Vec E 7 :=
  (roundMap (dual alpha0 weights)).comp (foldMap alpha0)
def row31Map {n : ℕ} (alpha0 alpha1 : E) :
    Vec E (4*(4*n)) →+ Vec E n :=
  (foldMap alpha1).comp (foldMap alpha0)

/-- The first consistency equality follows from the produced coefficients. -/
theorem first_round_consistency {n : ℕ} (weights q : Vec E (4*(4*n))) (alpha0 : E) :
    poly (row29 weights q) alpha0 =
      ∑ d : Fin (4*n), q1 alpha0 q d * dual alpha0 weights d :=
  round_eval q weights alpha0

/-- In c1 the dependent boundary equals c0(alpha0)/4 (PTOP:87). -/
theorem row30_boundary {n : ℕ} (weights q : Vec E (4*(4*n))) (alpha0 : E) :
    row30 weights q alpha0 0 + row30 weights q alpha0 4 =
      (4:E)⁻¹ * poly (row29 weights q) alpha0 := by
  rw [first_round_consistency, sum_wire]
  exact round_boundary (dual alpha0 weights) (q1 alpha0 q)

/-- The second equality is individual and honest, before any rho aggregation. -/
theorem second_round_consistency {n : ℕ} (weights q : Vec E (4*(4*n)))
    (alpha0 alpha1 : E) :
    poly (row30 weights q alpha0) alpha1 =
      ∑ d : Fin n, row31 q alpha0 alpha1 d * dual alpha1 (dual alpha0 weights) d :=
  round_eval (q1 alpha0 q) (dual alpha0 weights) alpha1

/-- Natural-product line basis, host_commitment.rs:36--37. The recursion is
on the binary coefficient index, not on protocol-sized concrete terms. -/
def lineBasis (i : ℕ) (x : E) : E :=
  if i = 0 then 1 else
    (if i % 2 = 0 then 1 else x) * lineBasis (i/2) (2*x*x-1)
termination_by i

def lineEval {n : ℕ} (q : Vec E n) (x : E) : E :=
  ∑ i : Fin n, q i * lineBasis i.val x

/-- Enc(q1)[4*floor(query/4)+s] uses the actual level-zero nodes.
The query list is ordered; repeated positions give equal values automatically.
Distinctness is only needed later for the public interpolation chart. PTOP:91,95;
prover.rs:589--592; host_commitment.rs:19--30,214--251. -/
def foldedOpenings {n nq : ℕ} (node : ℕ → E) (queries : Fin nq → ℕ)
    (q : Vec E n) : Fin nq → Fin 4 → E :=
  fun i s => lineEval q (node (4*(queries i/4)+s.val))

def foldedOpeningMap {n nq : ℕ} (node : ℕ → E) (queries : Fin nq → ℕ) :
    Vec E n →+ (Fin nq → Fin 4 → E) where
  toFun := foldedOpenings node queries
  map_zero' := by ext i s; simp [foldedOpenings, lineEval]
  map_add' q r := by
    ext i s
    simp [foldedOpenings, lineEval, add_mul, Finset.sum_add_distrib]

def foldedRecordMap {n nq : ℕ} (node : ℕ → E) (queries : Fin nq → ℕ) (alpha0 : E) :
    Vec E (4*n) →+ (Fin nq → Fin 4 → E) :=
  (foldedOpeningMap node queries).comp (foldMap alpha0)

/-- Honest first-fold identity in channel coordinates of circle evaluation.
The inverse four-point transform linking these channels to C1/C2 wire values
is not yet specified here. -/
theorem fold_line_coherence {n : ℕ} (q : Vec E (4*n)) (alpha x : E) :
    lineEval (fold alpha q) x =
      ∑ s : Fin 4, alpha^s.val * lineEval (fun d : Fin n => q (wire d s)) x := by
  simp only [lineEval, fold, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- In particular every published folded query satisfies the coefficient-fold
identity, simultaneously for all positions, without an independence premise. -/
theorem folded_opening_coherence {n nq : ℕ} (q : Vec E (4*n))
    (node : ℕ → E) (queries : Fin nq → ℕ) (alpha0 : E) (i : Fin nq) (s : Fin 4) :
    foldedOpenings node queries (fold alpha0 q) i s =
      ∑ t : Fin 4, alpha0^t.val *
        lineEval (fun d : Fin n => q (wire d t)) (node (4*(queries i/4)+s.val)) :=
  fold_line_coherence q alpha0 _

/-- Source r0/fold.rs:36--48, inverse circle fibre transform, wire slot order. -/
def phiInverse (x y : E) (h : Vec E 4) : Vec E 4 :=
  ![h 0+y*h 1+x*h 2+x*y*h 3, h 0-y*h 1+x*h 2-x*y*h 3,
    h 0-y*h 1-x*h 2+x*y*h 3, h 0+y*h 1-x*h 2-x*y*h 3]

/-- r0/fold.rs:17--33, source denominators are public chart exclusions. -/
def phi (x y : E) (v : Vec E 4) : Vec E 4 :=
  ![(v 0+v 1+v 2+v 3)/4, (v 0-v 1-v 2+v 3)/4/y,
    (v 0+v 1-v 2-v 3)/4/x, (v 0-v 1+v 2-v 3)/4/x/y]

theorem phi_inverse_identity (x y : E) (h : Vec E 4)
    (hx : x ≠ 0) (hy : y ≠ 0) (h4 : (4:E) ≠ 0) :
    phi x y (phiInverse x y h) = h := by
  ext i
  fin_cases i <;> simp [phi, phiInverse] <;> field_simp <;> ring

/-- Circle coefficients have channel order1,y,x,xy. PTOP:67; source
host_commitment.rs:255--274 and r0/encoder.rs:28--34. -/
def circleChannels {n : ℕ} (q : Vec E (4*n)) (x : E) : Vec E 4 :=
  fun s => lineEval (fun d : Fin n => q (wire d s)) (2*x*x-1)
def circleEval {n : ℕ} (q : Vec E (4*n)) (x y : E) : E :=
  let h := circleChannels q x
  h 0+y*h 1+x*h 2+x*y*h 3

def circleFibre {n : ℕ} (q : Vec E (4*n)) (x y : E) : Vec E 4 :=
  phiInverse x y (circleChannels q x)

/-- Honest first-fold query identity, now in the actual four original circle
values rather than only abstract channels. The query node is2*x*x-1. -/
theorem circle_opening_fold {n : ℕ} (q : Vec E (4*n)) (alpha x y : E)
    (hx : x ≠ 0) (hy : y ≠ 0) (h4 : (4:E) ≠ 0) :
    lineEval (fold alpha q) (2*x*x-1) =
      ∑ s : Fin 4, alpha^s.val * phi x y (circleFibre q x y) s := by
  rw [circleFibre, phi_inverse_identity x y _ hx hy h4]
  exact fold_line_coherence q alpha (2*x*x-1)

section Carrier
variable {A B W X Y : Type*} [AddCommGroup A]
  [AddCommGroup X] [AddCommGroup Y]

/-- Coefficient batching after public gamma. Q is the additive physical
coefficient embedding of a; offset contains witness trace, trace masks and H1.
This is an explicit INPUT interface awaiting the balancing/S2/tower instance,
not a claim that the concrete protocol supplies it. -/
def coefficients {n : ℕ} (Q : A →+ Vec E n) (offset : W → B → Vec E n)
    (w : W) (a : A) (b : B) : Vec E n := Q a + offset w b

/-- Postcomposition gives the triangular value equation for every carrier,
not merely at zero or on an assumed data-independent definition. -/
theorem postprocess_value {n : ℕ} (Q : A →+ Vec E n)
    (offset : W → B → Vec E n) (R : Vec E n →+ X) (w : W) (a : A) (b : B) :
    R (coefficients Q offset w a b) = (R.comp Q) a + R (offset w b) := by
  exact R.map_add (Q a) (offset w b)

/-- All four later record families have explicit additive maps. The maps
contain only already-issued challenges. This does not assert public support. -/
theorem fold_records_value {n nq : ℕ} (Q : A →+ Vec E (4*(4*n)))
    (offset : W → B → Vec E (4*(4*n))) (weights : Vec E (4*(4*n)))
    (alpha0 alpha1 : E) (node : ℕ → E) (queries : Fin nq → ℕ)
    (w : W) (a : A) (b : B) :
    let q := coefficients Q offset w a b
    row29 weights q = (roundMap weights).comp Q a + round weights (offset w b) ∧
    row30 weights q alpha0 = (row30Map weights alpha0).comp Q a +
      row30 weights (offset w b) alpha0 ∧
    row31 q alpha0 alpha1 = (row31Map alpha0 alpha1).comp Q a +
      row31 (offset w b) alpha0 alpha1 ∧
    foldedOpenings node queries (q1 alpha0 q) =
      (foldedRecordMap node queries alpha0).comp Q a +
      foldedOpenings node queries (q1 alpha0 (offset w b)) := by
  exact ⟨postprocess_value Q offset (roundMap weights) w a b,
    postprocess_value Q offset (row30Map weights alpha0) w a b,
    postprocess_value Q offset (row31Map alpha0 alpha1) w a b,
    postprocess_value Q offset (foldedRecordMap node queries alpha0) w a b⟩
end Carrier

section Physical
variable {F K : Type*} [Field F] [Field K]

/-- PTOP:64,66: overwrite row zero, the public dependent inactive row.
`inactive` excludes that row; it lists all the OTHER inactive rows. -/
def balance {r : ℕ} (inactive : Finset (Fin r)) (x : Vec E r) : Vec E r :=
  fun i => if i.val = 0 then -(∑ j ∈ inactive, x j) else x i

def balanceMap {r : ℕ} (inactive : Finset (Fin r)) : Vec E r →+ Vec E r where
  toFun := balance inactive
  map_zero' := by ext i; simp [balance]
  map_add' x y := by
    ext i
    simp only [balance, Pi.add_apply]
    split_ifs <;> simp [Finset.sum_add_distrib, add_comm]

/-- Independent coordinates exclude the dependent row. This keeps the
carrier at r-1 cells rather than pretending the overwritten cell is entropy. -/
def extend {S : Type*} [Zero S] {r : ℕ} (x : Vec S (r-1)) : Vec S r :=
  fun i => if h : i.val = 0 then 0 else x ⟨i.val-1, by omega⟩

abbrev Own (F K : Type*) (r : ℕ) :=
  (Fin 10 → Vec F (r-1)) × (Vec K (r-1) × Vec K (r-1))
abbrev Other (F K : Type*) (nt np : ℕ) := Vec F nt × Vec K np

/-- PTOP:67,75: physical lane table, M lanes16..25, G27, D28.
The extension tower is represented by the field homomorphisms f and k. -/
def ownColumns {r : ℕ} (f : F →+* E) (k : K →+* E) (a : Own F K r) :
    Fin 29 → Vec E r := fun l i =>
  if hm : 16 ≤ l.val ∧ l.val < 26 then f (extend (a.1 ⟨l.val-16, by omega⟩) i)
  else if l.val = 27 then k (extend a.2.1 i)
  else if l.val = 28 then k (extend a.2.2 i) else 0

def ownMap {r : ℕ} (f : F →+* E) (k : K →+* E) :
    Own F K r →+ (Fin 29 → Vec E r) where
  toFun := ownColumns f k
  map_zero' := by ext l i; simp [ownColumns, extend]
  map_add' a b := by
    ext l i
    simp only [ownColumns, extend, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> simp [map_add]

/-- Public coefficient conversion `row` and gamma batching: PTOP:67,85,
prover.rs:515--541, transport.rs:10--17. At the concrete size row is the
base-four digit permutation TAU=[3,4,2,0,1]. The generic API retains row
explicitly; no assertion that an arbitrary row is S2 is made. -/
def batch {r : ℕ} (inactive : Finset (Fin r)) (row : Fin r → Fin r)
    (gamma : E) (C : Fin 29 → Vec E r) : Vec E r :=
  fun j => ∑ l : Fin 29, gamma^l.val * balance inactive (C l) (row j)

def batchMap {r : ℕ} (inactive : Finset (Fin r)) (row : Fin r → Fin r)
    (gamma : E) : (Fin 29 → Vec E r) →+ Vec E r where
  toFun := batch inactive row gamma
  map_zero' := by ext j; simp [batch, balance]
  map_add' C D := by
    ext j
    change (∑ l : Fin 29, gamma^l.val *
      balanceMap inactive (C l + D l) (row j)) = _
    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rfl

/-- Raw T stays fixed when b varies. Trace-mask and padding matrices are public
parameters of this partial specification. Helper H is still an input function;
its signed inverse formula and actual eligibility matrices are residual work.
PTOP:64--65. Padding uses effective np coordinates, never extra hidden randomness. -/
def otherColumns {r nt np : ℕ} (f : F →+* E) (k : K →+* E)
    (T : Fin 16 → Vec F r) (H : Vec K r)
    (trace : Fin 16 → Fin r → Fin nt → F) (pad : Fin r → Fin np → K)
    (b : Other F K nt np) : Fin 29 → Vec E r := fun l i =>
  if ht : l.val < 16 then f (T ⟨l.val, ht⟩ i + ∑ j, trace ⟨l.val, ht⟩ i j * b.1 j)
  else if l.val = 26 then k (H i + ∑ j, pad i j * b.2 j) else 0

/-- Actual q from the displayed column table, balancing and conversion, with
m/G/D in a and raw trace/helper plus mask/padding in b. -/
def physicalQ {r nt np : ℕ} (f : F →+* E) (k : K →+* E)
    (inactive : Finset (Fin r)) (row : Fin r → Fin r) (gamma : E)
    (T : Fin 16 → Vec F r) (H : Vec K r)
    (trace : Fin 16 → Fin r → Fin nt → F) (pad : Fin r → Fin np → K)
    (a : Own F K r) (b : Other F K nt np) : Vec E r :=
  batch inactive row gamma (ownColumns f k a + otherColumns f k T H trace pad b)

/-- The additive a-map is DERIVED from the physical table; no linearity
hypothesis on q, the folds, or helper dependence is supplied. -/
theorem physicalQ_value {r nt np : ℕ} (f : F →+* E) (k : K →+* E)
    (inactive : Finset (Fin r)) (row : Fin r → Fin r) (gamma : E)
    (T : Fin 16 → Vec F r) (H : Vec K r)
    (trace : Fin 16 → Fin r → Fin nt → F) (pad : Fin r → Fin np → K)
    (a : Own F K r) (b : Other F K nt np) :
    physicalQ f k inactive row gamma T H trace pad a b =
      ((batchMap inactive row gamma).comp (ownMap f k)) a +
      batch inactive row gamma (otherColumns f k T H trace pad b) :=
  (batchMap inactive row gamma).map_add _ _

/-- Specialize this to roundMap, row30Map, row31Map and foldedRecordMap.
It closes their VALUE equations from columns rather than assuming Q additive. -/
theorem physical_record_value {r nt np : ℕ} {X : Type*} [AddCommGroup X]
    (f : F →+* E) (k : K →+* E)
    (inactive : Finset (Fin r)) (row : Fin r → Fin r) (gamma : E)
    (T : Fin 16 → Vec F r) (H : Vec K r)
    (trace : Fin 16 → Fin r → Fin nt → F) (pad : Fin r → Fin np → K)
    (R : Vec E r →+ X) (a : Own F K r) (b : Other F K nt np) :
    R (physicalQ f k inactive row gamma T H trace pad a b) =
      (R.comp ((batchMap inactive row gamma).comp (ownMap f k))) a +
      R (batch inactive row gamma (otherColumns f k T H trace pad b)) := by
  rw [physicalQ_value, map_add]
  rfl
/-- Each later value equation, now instantiated with the balanced column
producer. Sizes n,nt,np are symbolic; n=64, nt=3787, np=809 is the intended
parameter choice, with r=4*(4*n)=1024 and Own dimension18414 over F when [K:F]=4. -/
theorem physical_fold_values {n nt np nq : ℕ} (f : F →+* E) (k : K →+* E)
    (inactive : Finset (Fin (4*(4*n))))
    (row : Fin (4*(4*n)) → Fin (4*(4*n))) (gamma : E)
    (T : Fin 16 → Vec F (4*(4*n))) (H : Vec K (4*(4*n)))
    (trace : Fin 16 → Fin (4*(4*n)) → Fin nt → F)
    (pad : Fin (4*(4*n)) → Fin np → K)
    (weights : Vec E (4*(4*n))) (alpha0 alpha1 : E)
    (node : ℕ → E) (queries : Fin nq → ℕ)
    (a : Own F K (4*(4*n))) (b : Other F K nt np) :
    let q := physicalQ f k inactive row gamma T H trace pad a b
    let Q := (batchMap inactive row gamma).comp (ownMap f k)
    let off := batch inactive row gamma (otherColumns f k T H trace pad b)
    row29 weights q = (roundMap weights).comp Q a + round weights off ∧
    row30 weights q alpha0 = (row30Map weights alpha0).comp Q a + row30 weights off alpha0 ∧
    row31 q alpha0 alpha1 = (row31Map alpha0 alpha1).comp Q a + row31 off alpha0 alpha1 ∧
    foldedOpenings node queries (q1 alpha0 q) =
      (foldedRecordMap node queries alpha0).comp Q a +
      foldedOpenings node queries (q1 alpha0 off) := by
  exact ⟨physical_record_value f k inactive row gamma T H trace pad (roundMap weights) a b,
    physical_record_value f k inactive row gamma T H trace pad (row30Map weights alpha0) a b,
    physical_record_value f k inactive row gamma T H trace pad (row31Map alpha0 alpha1) a b,
    physical_record_value f k inactive row gamma T H trace pad
      (foldedRecordMap node queries alpha0) a b⟩

/-- Exact attained support for fixed b and an affine a-fibre. The centre still
contains T,H,b: this theorem must NOT be relabelled a witness-independent chart.
It pinpoints what the common-public-coset proof must remove. -/
theorem physical_support {r nt np : ℕ} {X : Type*} [AddCommGroup X]
    (f : F →+* E) (k : K →+* E)
    (inactive : Finset (Fin r)) (row : Fin r → Fin r) (gamma : E)
    (T : Fin 16 → Vec F r) (H : Vec K r)
    (trace : Fin 16 → Fin r → Fin nt → F) (pad : Fin r → Fin np → K)
    (R : Vec E r →+ X) (KA : AddSubgroup (Own F K r))
    (a0 : Own F K r) (b : Other F K nt np) (y : X) :
    (∃ a, a-a0 ∈ KA ∧ R (physicalQ f k inactive row gamma T H trace pad a b) = y) ↔
      y - R (physicalQ f k inactive row gamma T H trace pad a0 b) ∈
        KA.map (R.comp ((batchMap inactive row gamma).comp (ownMap f k))) := by
  simp_rw [physical_record_value]
  exact PTOP.JoinedStack.affine_image KA _ _ rfl a0 _ y

/-- S2 conversion in the retained protocol size, transport.rs:4,10--17.
Each digit is in0..3; bounding this five-term expression is symbolic arithmetic. -/
def s2Row (j : Fin 1024) : Fin 1024 :=
  ⟨(j.val%4)*64 + (j.val/4%4)*256 + (j.val/16%4)*16 +
    (j.val/64%4) + (j.val/256%4)*4, by
      have h0 := Nat.mod_lt j.val (by omega : 0 < 4)
      have h1 := Nat.mod_lt (j.val/4) (by omega : 0 < 4)
      have h2 := Nat.mod_lt (j.val/16) (by omega : 0 < 4)
      have h3 := Nat.mod_lt (j.val/64) (by omega : 0 < 4)
      have h4 := Nat.mod_lt (j.val/256) (by omega : 0 < 4)
      omega⟩

section RecordSupport
variable [Fintype F] [Fintype K] [Fintype E]
attribute [local instance] Classical.propDecidable

/-- Candidate remaining carrier fibre at a prefix; attaching THIS equality to
`consistent step w prefix` is a separate missing chronological specification. -/
def affineSource {r nt np : ℕ} (KA : AddSubgroup (Own F K r))
    (KB : AddSubgroup (Other F K nt np)) (b0 : Other F K nt np)
    (a0 : Other F K nt np → Own F K r) : Finset (Own F K r × Other F K nt np) :=
  Finset.univ.filter (fun p => p.2-b0 ∈ KB ∧ p.1-a0 p.2 ∈ KA)

/-- Public target chart for an empty-u later record. D is its full image,
including dependent folds/openings, rather than a full ambient product. -/
def emptyUSupport {X : Type*} [AddCommGroup X] [Fintype X]
    (D : AddSubgroup X) (v0 : X) : Finset ((Fin 0 → E) × X) :=
  Finset.univ.filter (fun p => p.2-v0 ∈ D)

/-- Conditional concrete Record constructor. The only substantive premises are
(1) image coverage on KA and (2) association of every surviving b-centre with
the SAME public coset. Neither premise asserts Record or Local. This is NOT an
assertion that DESIGN's runtime tests discharge them for this protocol. -/
def physicalRecord {r nt np : ℕ} {X : Type*} [AddCommGroup X] [Fintype X]
    (f : F →+* E) (k : K →+* E)
    (inactive : Finset (Fin r)) (row : Fin r → Fin r) (gamma : E)
    (T : Fin 16 → Vec F r) (H : Vec K r)
    (trace : Fin 16 → Fin r → Fin nt → F) (pad : Fin r → Fin np → K)
    (R : Vec E r →+ X) (KA : AddSubgroup (Own F K r))
    (KB : AddSubgroup (Other F K nt np)) (b0 : Other F K nt np)
    (a0 : Other F K nt np → Own F K r) (D : AddSubgroup X) (v0 : X)
    (guard : KA.map (R.comp ((batchMap inactive row gamma).comp (ownMap f k))) = D)
    (common : ∀ b, b-b0 ∈ KB →
      R (physicalQ f k inactive row gamma T H trace pad (a0 b) b)-v0 ∈ D) :
    PTOP.Triangular.Record (affineSource KA KB b0 a0) KA KB (emptyUSupport (E := E) D v0) := by
  let L := R.comp ((batchMap inactive row gamma).comp (ownMap f k))
  let N := fun b => R (batch inactive row gamma (otherColumns f k T H trace pad b))
  refine {
    M := 0
    L := L
    c := 0
    N := N
    u₀ := 0
    v₀ := fun _ => v0
    DU := ⊥
    DV := D
    support := ?_
    bdir := ?_
    adir := guard
    complete := ?_ }
  · intro u v
    have hu : u = 0 := Subsingleton.elim _ _
    simp [emptyUSupport, hu]
  · simp
  · intro a b hab
    have hab' : b-b0 ∈ KB ∧ a-a0 b ∈ KA := (Finset.mem_filter.mp hab).2
    have base := common b hab'.1
    rw [physical_record_value] at base
    have dir : L (a-a0 b) ∈ D := by
      rw [← guard]
      exact ⟨a-a0 b, hab'.2, rfl⟩
    have hs : L a + N b-v0 = L (a-a0 b)+(L (a0 b)+N b-v0) := by
      rw [map_sub]
      abel
    simp only [AddMonoidHom.zero_apply, zero_add]
    change (0, L a + N b) ∈ emptyUSupport (E := E) D v0
    simp only [emptyUSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hs]
    exact D.add_mem dir base

/-- The Record just constructed observes the specified physical field value.
This applies to R=roundMap weights, row30Map weights alpha0,
row31Map alpha0 alpha1, and foldedRecordMap node queries alpha0. -/
theorem physicalRecord_value {r nt np : ℕ} {X : Type*} [AddCommGroup X] [Fintype X]
    (f : F →+* E) (k : K →+* E)
    (inactive : Finset (Fin r)) (row : Fin r → Fin r) (gamma : E)
    (T : Fin 16 → Vec F r) (H : Vec K r)
    (trace : Fin 16 → Fin r → Fin nt → F) (pad : Fin r → Fin np → K)
    (R : Vec E r →+ X) (KA : AddSubgroup (Own F K r))
    (KB : AddSubgroup (Other F K nt np)) (b0 : Other F K nt np)
    (a0 : Other F K nt np → Own F K r) (D : AddSubgroup X) (v0 : X)
    (guard : KA.map (R.comp ((batchMap inactive row gamma).comp (ownMap f k))) = D)
    (common : ∀ b, b-b0 ∈ KB →
      R (physicalQ f k inactive row gamma T H trace pad (a0 b) b)-v0 ∈ D)
    (a : Own F K r) (b : Other F K nt np) :
    (physicalRecord f k inactive row gamma T H trace pad R KA KB b0 a0 D v0 guard common).value
      (a,b) = (0, R (physicalQ f k inactive row gamma T H trace pad a b)) := by
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · exact (physical_record_value f k inactive row gamma T H trace pad R a b).symm
end RecordSupport

end Physical

#print axioms physicalRecord
#print axioms physicalRecord_value
#print axioms phi_inverse_identity
#print axioms circle_opening_fold
#print axioms physical_fold_values
#print axioms physical_support
#print axioms round_boundary
#print axioms row30_boundary
#print axioms physicalQ_value
#print axioms physical_record_value

#print axioms round_eval
#print axioms first_round_consistency
#print axioms second_round_consistency
#print axioms fold_line_coherence
#print axioms folded_opening_coherence
#print axioms fold_records_value
end PTOP.ProtocolRecords
