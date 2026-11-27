import AspisGeometryJoin
import AspisAcceptanceAlgebra

/-! The query basis is the six-bit product evaluated at the node obtained
from the stored line-z coordinate. No emitted pair-expansion loop is assumed. -/
namespace AspisRefine
open AspisV8R15.ExactTowerBase
open AspisCircleTensorBinding AspisFuture.StageD
open AspisR1 AspisR1.SecondFoldRestoration

noncomputable def finalQueryFactors {K : Type} [Field K] (node : K) : List K :=
  [doubledFactor node 0,doubledFactor node 1,doubledFactor node 2,
   doubledFactor node 3,doubledFactor node 4,doubledFactor node 5]

/-- Only six symbolic factors are multiplied. Recurrences are not unfolded. -/
theorem final_natural_basis_bits {K : Type} [Field K] (node : K) (j : Fin 64) :
    naturalLineValue node j.val = bitProd (finalQueryFactors node) j.val := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  · rw [naturalLineValue,show Nat.bitIndices 0 = [] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 1 = [0] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 2 = [1] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 3 = [0,1] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 4 = [2] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 5 = [0,2] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 6 = [1,2] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 7 = [0,1,2] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 8 = [3] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 9 = [0,3] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 10 = [1,3] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 11 = [0,1,3] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 12 = [2,3] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 13 = [0,2,3] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 14 = [1,2,3] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 15 = [0,1,2,3] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 16 = [4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 17 = [0,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 18 = [1,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 19 = [0,1,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 20 = [2,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 21 = [0,2,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 22 = [1,2,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 23 = [0,1,2,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 24 = [3,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 25 = [0,3,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 26 = [1,3,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 27 = [0,1,3,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 28 = [2,3,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 29 = [0,2,3,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 30 = [1,2,3,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 31 = [0,1,2,3,4] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 32 = [5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 33 = [0,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 34 = [1,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 35 = [0,1,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 36 = [2,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 37 = [0,2,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 38 = [1,2,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 39 = [0,1,2,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 40 = [3,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 41 = [0,3,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 42 = [1,3,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 43 = [0,1,3,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 44 = [2,3,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 45 = [0,2,3,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 46 = [1,2,3,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 47 = [0,1,2,3,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 48 = [4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 49 = [0,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 50 = [1,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 51 = [0,1,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 52 = [2,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 53 = [0,2,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 54 = [1,2,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 55 = [0,1,2,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 56 = [3,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 57 = [0,3,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 58 = [1,3,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 59 = [0,1,3,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 60 = [2,3,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 61 = [0,2,3,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 62 = [1,2,3,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring
  · rw [naturalLineValue,show Nat.bitIndices 63 = [0,1,2,3,4,5] by decide]
    simp [bitProd,finalQueryFactors] <;> ring

/-- The first query-weight node is one doubling beyond geometry.line_z. -/
theorem final_query_node (u : Fin 262144) :
    AspisV5FriReleasedLineGeometry.storedLine16X (parentIndex u) =
      2*(modelGeometry u ⟨4,by decide⟩)^2-1 := by
  have hn := storedLine17_t2_binary (parentIndex u)
  simpa [doubledFactor,modelGeometry,x2,geometry_base_map,parentIndex] using hn.symm

/-- Full requested basis identity, with the unchanged QueryResidualBridge.basis. -/
theorem final_query_basis_bitProd {K : Type} [Field K] [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (q : Fin 22 → Fin 262144) (i : Fin 22) (j : Fin 64) :
    QueryResidualBridge.basis (K := K) q i j =
      bitProd (finalQueryFactors (algebraMap M31Exact K
        (2*(modelGeometry (q i) ⟨4,by decide⟩)^2-1))) j.val := by
  unfold QueryResidualBridge.basis
  rw [final_query_node]
  exact final_natural_basis_bits _ j

#print axioms final_natural_basis_bits
#print axioms final_query_node
#print axioms final_query_basis_bitProd
end AspisRefine
