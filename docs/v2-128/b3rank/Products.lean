import Rank5.Pin3.Ranks

noncomputable section
namespace V2.ZK5.Packed
open Sound Concrete Concrete.Fibre Honest.Trial Eval
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

theorem transfer {K : Type} [Field K] [Algebra M K] {n : ℕ}
    {a b : Matrix (Fin n) (Fin n) M} {m : Matrix (Fin n) (Fin n) K}
    (inv : a * b = 1) (eq : ∀ i j, m i j = algebraMap M K (a i j)) :
    m * (algebraMap M K).mapMatrix b = 1 := by
  have h : m = (algebraMap M K).mapMatrix a := Matrix.ext eq
  rw [h, ← map_mul, inv, map_one]

attribute [local irreducible] maskMatrix helperMatrix maskW Base.matrix matrix select
  inverseTable traceMatrix Base.transform

theorem maskProduct :
    (maskW (artificial test)).submatrix maskRow (fun j : Fin 91 => idx j.val) *
      (algebraMap M F).mapMatrix (inverseTable 91 Mask.rhs) = 1 :=
  transfer Mask.identity maskEntries

theorem directProduct :
    (maskMatrix (artificial dTest)).submatrix (select D.rows) (select D.columns) *
      (algebraMap M F).mapMatrix (inverseTable 319 D.rhs) = 1 :=
  transfer D.identity directEntries

theorem helperProduct :
    (helperMatrix (artificial test)).submatrix (select Helper.rows) (select Helper.columns) *
      (algebraMap M G).mapMatrix (inverseTable 209 Helper.rhs) = 1 :=
  transfer Helper.identity helperEntries

private theorem undo {n : ℕ} (T A R : Matrix (Fin n) (Fin n) M)
    (h : T * A * R = 1) : A * (R * T) = 1 := by
  rw [Matrix.mul_assoc] at h
  rw [← Matrix.mul_assoc]
  exact mul_eq_one_comm.mp h

/-- For the original trace minor, include the row transformation in the inverse. -/
theorem traceProduct :
    (traceMatrix (Base.sample vector)).submatrix id (select Trace.columns) *
      (inverseTable 119 Trace.rhs * Base.transform (Base.sample vector)) = 1 := by
  have eq : (Base.matrix (Base.sample vector)).submatrix id (select Trace.columns) =
      matrix 119 Trace.lhs := Matrix.ext traceEntries
  rw [Base.identity] at eq
  have h := Trace.identity
  rw [← eq] at h
  exact undo (Base.transform (Base.sample vector))
    ((traceMatrix (Base.sample vector)).submatrix id (select Trace.columns))
    (inverseTable 119 Trace.rhs) h

#print axioms maskProduct
#print axioms directProduct
#print axioms helperProduct
#print axioms traceProduct
end V2.ZK5.Packed
