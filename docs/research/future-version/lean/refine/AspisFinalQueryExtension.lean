import AspisFinalQueryBasis

namespace AspisRefine
open AspisFuture.StageD AspisR1
open AspisV8R15.ExactTowerBase
open scoped BigOperators

variable {K E : Type} [Field K] [Field E]

theorem final_bitProd_map (e : K →+* E) (ts : List K) (j : Nat) :
    bitProd (ts.map e) j = e (bitProd ts j) := by
  induction ts generalizing j with
  | nil => simp [bitProd]
  | cons t ts ih =>
    simp only [List.map_cons,bitProd,ih,map_mul]
    split_ifs <;> simp

/-- The paired polynomial expansion, with no division or nonzero premise. -/
theorem final_pair_expansion (r s a b : E) :
    (1+r*a)*(1+s*b) = 1+r*a+s*b+(r*s)*(a*b) := by ring

/-- Exact model final-query extension from the proved six-bit basis identity.
The deployed query_weight_mle_pairs execution is a separate obligation. -/
theorem final_query_weight_extension [Fintype K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (e : K →+* E) (rs : List K) (hrs : rs.length = 6)
    (rho : K) (q : Fin 22 → Fin 262144) :
    foldAll e rs (qweight e rho (AspisAcceptance.basisE e q)) 0 =
      ∑ i : Fin 22, (e rho)^i.val *
        (List.zipWith (fun r t => 1+e r*(t-1)) rs
          ((finalQueryFactors (algebraMap M31Exact K
            (2*(modelGeometry (q i) ⟨4,by decide⟩)^2-1))).map e)).prod := by
  let ts : Fin 22 → List E := fun i =>
    (finalQueryFactors (algebraMap M31Exact K
      (2*(modelGeometry (q i) ⟨4,by decide⟩)^2-1))).map e
  have hts : ∀ i, rs.length = (ts i).length := by
    intro i; simp [ts,finalQueryFactors,hrs]
  rw [foldAll_zero_eq_sum]
  have heq : (∑ j ∈ Finset.range (2^rs.length),
      qweight e rho (AspisAcceptance.basisE e q) j * eqw e rs j) =
      ∑ j ∈ Finset.range (2^rs.length),
        (∑ i : Fin 22, (e rho)^i.val * bitProd (ts i) j) * eqw e rs j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj64 : j < 64 := by simpa [hrs] using Finset.mem_range.mp hj
    congr 1
    unfold qweight
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    simp only [AspisAcceptance.basisE,dif_pos hj64,ts,final_bitProd_map]
    rw [final_query_basis_bitProd]
  rw [heq]
  exact query_weight_extension e rs 22 (fun i => (e rho)^i.val) ts hts

#print axioms final_bitProd_map
#print axioms final_pair_expansion
#print axioms final_query_weight_extension
end AspisRefine
