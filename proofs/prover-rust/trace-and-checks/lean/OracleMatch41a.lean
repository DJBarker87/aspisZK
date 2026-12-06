import ModelJoin40f

noncomputable section
open scoped BigOperators
namespace I3.Oracle41
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.EndRecord
open PTOP.ProtocolRecords
attribute [local instance] Classical.propDecidable
variable {F : Type*} [Field F]

-- Model source EarlyRows.lean:24-25 at 59dfd9aeb98; verbatim.
def mle {n : ℕ} (v : Column F n) (x : List F) : F :=
  ∑ row, (∏ i : Fin n, if row i then x.getD i.val 0 else 1-x.getD i.val 0) * v row

-- Model source EarlyRows.lean:49-53 at 59dfd9aeb98; verbatim.
def extraL {n : ℕ} (dc : Column F n →ₗ[F] Vec F 56) (a b : F) : Column F n →ₗ[F] F where
  toFun v := (∑ i : Fin 28, ((dc v ⟨i.val, by omega⟩)*a^i.val +
    (dc v ⟨28+i.val, by omega⟩)*b^i.val))
  map_add' v w := by simp [map_add, add_mul, Finset.sum_add_distrib]; ring
  map_smul' c v := by simp [map_smul, Finset.mul_sum, mul_add, mul_assoc]

-- Model source EarlyRows.lean:62-63 at 59dfd9aeb98; verbatim.
def mask {n : ℕ} (w : Fin 29 → List F → F) (C : Columns F n) (x : List F) : F :=
  ∑ l, w l x * mle (C l) x

-- Model source EarlyRows.lean:68-73 at 59dfd9aeb98; verbatim.
def oracle {n : ℕ} {Ch : Type*} (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] Vec F 56) (shift : Fin 2 → List F → List F)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (c : Ch) (eta : F)
    (C : Columns F n) (x : List F) : F :=
  mask w C x + eta * terminal ((traceClaims (row25 dc shift x C)).1) x c +
    extraL dc (x.getD (n-2) 0) (x.getD (n-1) 0) (C 28)

#check PTOP.EarlyRows.mle
#check PTOP.EarlyRows.extraL
#check PTOP.EarlyRows.mask
#check PTOP.EarlyRows.oracle
#check PTOP.LateRowsPivot.coefficient
#check PTOP.LateRowsPivot.extraCoefficients
#check mle
#check extraL
#check mask
#check oracle
end I3.Oracle41
