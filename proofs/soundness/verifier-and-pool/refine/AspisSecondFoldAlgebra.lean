import AspisGeometryModel
import AspisAcceptanceAlgebra

namespace AspisRefine
open AspisR1 AspisFuture.StageD
open AspisV5FriConcreteEncoderCommutation
open scoped BigOperators

/-- The four forms actually accumulated by fold-shared, before rho scaling.
iy is the inverse of the stored slot-3 coordinate, i.e. negative x1. -/
def finalSharedChannels {E : Type} [Field E] (ix iy iz : E) (v : Fin 4 → E) : Fin 4 → E :=
  ![(v 0+v 1+v 2+v 3)/4,
    ((v 0-v 1)*ix+(v 3-v 2)*iy)/4,
    (v 0+v 1-v 2-v 3)*iz/4,
    ((v 0-v 1)*ix-(v 3-v 2)*iy)*iz/4]

/-- Symbolic transport of the raw inverse entries into the model decoder.
It preserves the slot-3 sign and every factor of two. -/
theorem final_shared_radix4 {E : Type} [Field E] (x y z : E) (v : Fin 4 → E) :
    finalSharedChannels x⁻¹ (-y)⁻¹ z⁻¹ v =
      radix4Decode (2*x)⁻¹ (2*y)⁻¹ (2*z)⁻¹ v := by
  have hfour : (4:E)⁻¹ = (2:E)⁻¹*(2:E)⁻¹ := by
    rw [show (4:E) = 2*2 by ring,mul_inv_rev]
  funext k
  rcases k with ⟨k,hk⟩
  interval_cases k <;>
    simp [finalSharedChannels,radix4Decode,div_eq_mul_inv,mul_inv_rev,hfour] <;> ring

/-- Geometry's raw inverse entries, including the negative slot 3, refine
exactly the scaled inverses in the unchanged second-fold transform. -/
theorem final_shared_model_geometry {E : Type} [Field E]
    [Algebra (ZMod AspisCircleGroupOrder.P) E]
    (u : Fin 262144) (v : Fin 4 → E) :
    finalSharedChannels
      (algebraMap AspisV8R15.ExactTowerBase.M31Exact E ((modelGeometry u ⟨2,by decide⟩)⁻¹))
      (algebraMap AspisV8R15.ExactTowerBase.M31Exact E ((modelGeometry u ⟨3,by decide⟩)⁻¹))
      (algebraMap AspisV8R15.ExactTowerBase.M31Exact E ((modelGeometry u ⟨4,by decide⟩)⁻¹)) v =
      SecondFoldRestoration.transform (AspisR1.parentIndex u) v := by
  have hm : algebraMap AspisV8R15.ExactTowerBase.M31Exact E =
      (algebraMap (ZMod AspisCircleGroupOrder.P) E : AspisV8R15.ExactTowerBase.M31Exact →+* E) :=
    Subsingleton.elim _ _
  simp only [hm]
  simpa [modelGeometry,SecondFoldRestoration.transform,
    SecondFoldRestoration.inverse0,SecondFoldRestoration.inverse1,SecondFoldRestoration.inverse2,
    SecondFoldRestoration.x0,SecondFoldRestoration.x1,SecondFoldRestoration.x2,
    geometry_base_map,AspisR1.parentIndex]
    using final_shared_radix4 (SecondFoldRestoration.x0 (K := E) (AspisR1.parentIndex u))
      (SecondFoldRestoration.x1 (K := E) (AspisR1.parentIndex u))
      (SecondFoldRestoration.x2 (K := E) (AspisR1.parentIndex u)) v

def finalCubic {E : Type} [Field E] (a : E) (v : Fin 4 → E) : E :=
  v 0+a*(v 1+a*(v 2+a*v 3))

/-- Batching commutes with the exact Horner cubic used by one_tx.cubic. -/
theorem final_cubic_sum {E : Type} [Field E] {n : Nat}
    (a : E) (w : Fin n → E) (v : Fin n → Fin 4 → E) :
    (∑ i : Fin n, w i * finalCubic a (v i)) =
      finalCubic a (fun k => ∑ i : Fin n, w i*v i k) := by
  simp only [finalCubic,mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Existing curveValue uses the same coefficient order as emitted cubic. -/
theorem final_curve_cubic {E D : Type} [Field E] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D] (lanes : Fin 4 → D → E) (a : E) (x : D) :
    AspisV5FriDegreeThreeCorrelatedAgreement.curveValue lanes a x =
      finalCubic a (fun k => lanes k x) := by
  simp [AspisV5FriDegreeThreeCorrelatedAgreement.curveValue,
    AspisV5FunctionalBatching.batchedDiscrepancy,Fin.sum_univ_succ,finalCubic] <;> ring

/-- The unchanged rhs2Of/QueryResidualBridge.values side equals the cubic
of the four mathematical second-channel dots. This is the model half of
the source join; it does not assert emitted second_fold has produced them. -/
theorem final_rhs2_channel_dots {K E : Type} [Field K] [Fintype K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod AspisCircleGroupOrder.P) E]
    (e : K →+* E) (rho : K) (d : AspisR1.MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) :
    rhs2Of e rho (QueryResidualBridge.values d q) =
      finalCubic d.alpha1 (fun k => ∑ i : Fin 22, (e rho)^i.val *
        SecondFoldRestoration.channels d.V k (AspisR1.parentIndex (q i))) := by
  unfold rhs2Of QueryResidualBridge.values
  simp_rw [final_curve_cubic]
  exact final_cubic_sum (E := E) _ _ _

#print axioms final_shared_radix4
#print axioms final_shared_model_geometry
#print axioms final_cubic_sum
#print axioms final_curve_cubic
#print axioms final_rhs2_channel_dots
end AspisRefine
