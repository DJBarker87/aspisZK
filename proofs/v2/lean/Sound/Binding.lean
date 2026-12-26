import Sound.Product

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]

/-- A nonzero vector discrepancy selects a component before g is drawn.
A free direction has nonzero slope unless only the constant survives. -/
def DirectionTest (a : Batch K) (g : Coeff K) (v : I → Col → K) :=
  (∃ i j, v i j ≠ 0) → ∃ i, (∃ j, v i j ≠ 0) ∧ ∃ k,
    let c := a.checks k
    (v i c.1.succ ≠ 0 ∨ ∀ j : Fin 29, v i j.succ = 0) ∧
    Recorded (c.2 (rest c.1 g))
      (C (batch g (v i) - g c.1 * v i c.1.succ) + C (v i c.1.succ) * X)

theorem separate {a : Batch K} {g : Coeff K} {v : I → Col → K}
    (safe : ¬ projected a g) (test : DirectionTest a g v)
    (zero : ∀ i, batch g (v i) = 0) : ∀ i j, v i j = 0 := by
  intro i j
  by_contra bad
  obtain ⟨r,⟨s,ne⟩,k,slope,reg⟩ := test ⟨i,j,bad⟩
  let c := a.checks k
  have hz := linear_pair _ _ (keep (x := g c.1) (fun h => safe ⟨k,h⟩) reg (by
    rw [eval_add,eval_C,eval_mul,eval_C,eval_X,zero]
    change 0 - g c.1 * v r c.1.succ + v r c.1.succ * g c.1 = 0
    ring))
  have all := slope.resolve_left (fun h => h hz.2)
  cases s using Fin.cases with
  | zero =>
    have eq := zero r
    simp only [batch,all,smul_zero,sum_const_zero,add_zero] at eq
    exact ne eq
  | succ s => exact ne (all s)

theorem circle_injective {D : Geometry B E K} (C : Codes D) :
    Function.Injective D.circle.poly := by
  intro u v h
  have size : 255 < (univ : Finset Line₁).card := by
    simp only [card_univ,Line₁,Line₂,Fintype.card_prod,Fintype.card_fin]
    omega
  have eq (j : Lane) : (fun i => u (i,j)) = (fun i => v (i,j)) := by
    apply C.first.injective
    apply uniqueOn D.nodes.y D.nodes.iy size (C.first.degree _) (C.first.degree _)
    intro i _
    rw [← C.first.localEval, ← C.first.localEval, h]
  exact funext fun i => congrFun (eq i.2) i.1

theorem dot_batch [Fintype I] (g : Coeff K) (v : Col → I → K) (u : I → K) :
    dot (batch g v) u = batch g (fun j => dot (v j) u) := by
  simp only [batch,dot,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    sum_mul,sum_add_distrib,mul_sum,mul_assoc]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j => g j * (v j.succ i * u i))]

variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
variable (p : Strategy (Game D m))

def primal (v : Tuple E) := batch (γ D m w) (fun j i => D.e (data D v j i))
def parityVec (v : Tuple E) (_ : Unit) (j : Col) := D.parity ((v j).map D.e)
def InCode (v : Tuple E) := ∀ j, D.circle.poly (fun i => D.e (data D v j i)) = (v j).map D.e
def forms := A.weight (w .masked) (points D m w)
def discrepancy (v : Tuple E) (i : Fin 7) (j : Col) :=
  D.e (T.answers i j) - dot (fun r => D.e (data D v j r)) (forms D A m w i)
def truePoly (v : Tuple E) :=
  combined (fun j => dot (primal D m w v) (forms D A m w j)) (dot (primal D m w v) A.inactive)
def firstError (v : Tuple E) :=
  T.first.val - productPoly (primal D m w v) (weights D A m w)
def secondError (v : Tuple E) := T.second.val -
  productPoly (fold (α D m w) (primal D m w v)) (dual (α D m w) (weights D A m w))

structure OpeningTests : Prop where
  parity : ∀ v, listed D T v → DirectionTest (msg D m w p .affineBatch) (γ D m w) (parityVec D v)
  values : ∀ v, listed D T v → InCode D v →
    DirectionTest (msg D m w p .affineBatch) (γ D m w) (discrepancy D A m T w v)
  kappa : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .kappa : Polys K 469 7) (claimPoly D m T w - truePoly D A m w v)
  first : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .fold₀ : Fold Line₁ K).discrepancy (firstError D A m T w v)
  second : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .fold₁ : Fold Line₂ K).discrepancy (secondError D A m T w v)
  list : ∀ v, listed D T v → v ∈ (msg D m w p .ood : Candidates E).list

theorem circle_member (C : Codes D) (tests : OpeningTests D A m T w p) (safe : Safe D m w p)
    {v c} (hv : listed D T v) (hc : mixPoly D (γ D m w) v = D.circle.poly c) :
    InCode D v ∧ primal D m w v = c := by
  have zero (_ : Unit) : batch (γ D m w) (parityVec D v ()) = 0 := by
    have eq := congrArg D.parity hc
    simp only [mixPoly,batch,map_add,map_sum,map_smul,C.parityZero] at eq
    exact eq
  have par := separate (safe .affineBatch) (tests.parity v hv) zero
  have h : InCode D v := fun j => C.inverse _ (hv.1 j) (par () j)
  refine ⟨h,circle_injective C ?_⟩
  unfold primal batch
  rw [map_add,map_sum]
  unfold InCode at h
  simp only [map_smul,h]
  exact hc

theorem true_at (v : Tuple E) :
    (truePoly D A m w v).eval (D.e (w .kappa)) = dot (primal D m w v) (weights D A m w) := by
  let f : Fin 8 → Row → K := Fin.cons A.inactive (forms D A m w)
  have eq : Fin.cons (dot (primal D m w v) A.inactive)
      (fun j => dot (primal D m w v) (forms D A m w j)) =
      (fun i => dot (primal D m w v) (f i)) := by
    ext i
    cases i using Fin.cases <;> simp [f]
  unfold truePoly combined
  rw [eq,collect]
  congr 1

theorem bindClaims (C : Codes D) (tests : OpeningTests D A m T w p)
    (fin : FinalTests D A m T w p) (safe : Safe D m w p) (acc : Accept D A m T w)
    {v} (hv : listed D T v) (code : InCode D v)
    (b : Backwards D m T w (support D m T w) (primal D m w v)) :
    ∀ i j, discrepancy D A m T w v i j = 0 := by
  have last := (lastPair D A m T w p fin safe acc).1
  rw [← b.final] at last
  have h₂ := fold_binding C.four (safe .fold₁) (tests.second v hv code) last
  rw [acc.second] at h₂
  have firstReg := tests.first v hv code
  unfold firstError at firstReg
  have h₁ := fold_binding (s := T.first.val) (a := α D m w) (u := primal D m w v)
    (w := weights D A m w) C.four (safe .fold₀) firstReg h₂
  rw [acc.first, ← true_at] at h₁
  have h := sub_eq_zero.mp (keep (safe .kappa) (tests.kappa v hv code)
    (by rw [eval_sub]; exact sub_eq_zero.mpr h₁))
  have coeff := injective_ofFn 8 h
  apply separate (safe .affineBatch) (tests.values v hv code)
  intro i
  have eq := congrFun coeff i.succ
  simp only [Fin.cons_succ,primal,dot_batch] at eq
  unfold discrepancy batch
  simp only [smul_sub,sum_sub_distrib]
  unfold batch at eq
  rw [sub_add_sub_comm]
  exact sub_eq_zero.mpr eq

/-- The three endpoint functionals, after multiplying by the common
denominator, evaluate the rational-coordinate polynomial. -/
def Pins (v : Tuple E) :=
  let t := points D m w
  ∀ j, (v j).eval t.1 = (1+t.1^2)^512 * T.answers 4 j ∧
    (v j).eval t.2.1 = (1+t.2.1^2)^512 * T.answers 5 j ∧
    (v j).eval t.2.2 = (1+t.2.2^2)^512 * T.answers 6 j

theorem uniquePin (tests : OpeningTests D A m T w p) (safe : Safe D m w p)
    {u v} (hu : listed D T u) (hv : listed D T v) (a : Pins D m T w u)
    (b : Pins D m T w v) : u = v := by
  by_contra ne
  exact safe .ood ⟨u,tests.list u hu,v,tests.list v hv,ne,
    fun j => (a j).1.trans (b j).1.symm,fun j => (a j).2.1.trans (b j).2.1.symm,
    fun j => (a j).2.2.trans (b j).2.2.symm⟩

#print axioms uniquePin
#print axioms circle_member
#print axioms bindClaims
end V2.Sound.IOP
