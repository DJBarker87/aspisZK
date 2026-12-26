import Priv.P10.Trace

noncomputable section
namespace V2.ZK.Concrete.Fibre.Base
open Sound Sound.RO Honest.Trial PMF
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-- The certificate may be checked one entry at a time. Each row can
use its own nonzero scale. -/
structure Products {K : Type} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (r : ℕ) where
  rows : Fin r → Fin m
  columns : Fin r → Fin n
  right : Matrix (Fin r) (Fin r) K
  diag : Fin r → K
  nz : ∀ i, diag i ≠ 0
  cells : ∀ i j, ∑ l, A (rows i) (columns l) * right l j = if i = j then diag i else 0

variable {K : Type} [Field K] {m n r : ℕ} {A : Matrix (Fin m) (Fin n) K}

theorem certified (c : Products A r) : (A.submatrix c.rows c.columns).det ≠ 0 := by
  have eq : A.submatrix c.rows c.columns * c.right = Matrix.diagonal c.diag := by
    ext i j
    rw [Matrix.mul_apply,Matrix.diagonal_apply]
    exact c.cells i j
  have nz : (Matrix.diagonal c.diag).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => c.nz i)
  rw [← eq,Matrix.det_mul] at nz
  exact (mul_ne_zero_iff.mp nz).1

attribute [local irreducible] matrix helperMatrix maskW
theorem products (x : Vec) (t : Products (matrix (sample x)) 119)
    (ht : t.rows = id) (g : Products (helperMatrix (artificial test)) 209)
    (b : Products (maskW (artificial test)) 91) : passesTrace ∧ passes := by
  have v := certified t
  rw [ht] at v
  exact ⟨⟨x,t.columns,v⟩,⟨g.rows,g.columns,certified g⟩,⟨b.rows,b.columns,certified b⟩⟩

#print axioms certified
#print axioms products
end V2.ZK.Concrete.Fibre.Base
