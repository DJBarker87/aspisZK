import Priv.P11.D
import Priv.P11.Helper
import Priv.P11.Mask
import Priv.P11.Trace
import Priv.P10.Products

noncomputable section
namespace V2.ZK.Packed
open Sound Concrete Concrete.Fibre Honest.Trial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

def select {n m : ℕ} [NeZero m] (v : List ℕ) (j : Fin n) : Fin m :=
  Fin.ofNat m (v.getD j.val 0)

/-- The D test uses both coordinates of each fold challenge. -/
def dTest (j : Fin 18) : F :=
  if j = 15 then 11 else if j = 17 then 13 else test j

def vector (j : Fin 65) : M := 17 + (j.val : M)^2

theorem lift {K : Type} [Field K] [Algebra M K] {n : ℕ}
    {a : Matrix (Fin n) (Fin n) M} (ha : a.det ≠ 0)
    {b : Matrix (Fin n) (Fin n) K} (eq : ∀ i j, b i j = algebraMap M K (a i j)) :
    b.det ≠ 0 := by
  have e : b = (algebraMap M K).mapMatrix a := Matrix.ext eq
  rw [e,← RingHom.map_det]
  exact (map_ne_zero (algebraMap M K)).mpr ha

attribute [local irreducible] maskMatrix helperMatrix maskW Base.matrix matrix select

theorem dMinor
    (entries : ∀ i j : Fin 319,
      maskMatrix (artificial dTest) (select D.rows i) (select D.columns j) =
        algebraMap M F (matrix 319 D.lhs i j)) :
    Dependence.Minor (maskMatrix (artificial dTest)) 319 :=
  ⟨select D.rows,select D.columns,lift D.nonzero entries⟩

theorem three
    (tr : ∀ i j : Fin 119, Base.matrix (Base.sample vector) i (select Trace.columns j) =
      matrix 119 Trace.lhs i j)
    (h : ∀ i j : Fin 209, helperMatrix (artificial test)
      (select Helper.rows i) (select Helper.columns j) = algebraMap M G (matrix 209 Helper.lhs i j))
    (m : ∀ i j : Fin 91, maskW (artificial test) (select Mask.rows i) (select Mask.columns j) =
      algebraMap M F (matrix 91 Mask.lhs i j)) :
    Base.passesTrace ∧ passes := by
  refine ⟨⟨vector,select Trace.columns,?_⟩,
    ⟨select Helper.rows,select Helper.columns,lift Helper.nonzero h⟩,
    ⟨select Mask.rows,select Mask.columns,lift Mask.nonzero m⟩⟩
  have eq : (Base.matrix (Base.sample vector)).submatrix id (select Trace.columns) =
      matrix 119 Trace.lhs := Matrix.ext tr
  rw [eq]
  exact Trace.nonzero

#print axioms lift
#print axioms dMinor
#print axioms three
end V2.ZK.Packed
