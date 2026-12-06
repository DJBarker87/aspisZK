import AspisFinalQuery
import AspisFinalQueryExtension

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisCircleTensorBinding AspisFuture.StageD
open scoped BigOperators

theorem final_doubled_map {K E : Type} [Field K] [Field E]
    (e : K →+* E) (x : K) (n : Nat) :
    e (doubledFactor x n) = doubledFactor (e x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [doubledFactor,map_sub,map_mul,map_pow,map_ofNat,map_one,ih]

theorem final_factors_map {K E : Type} [Field K] [Field E]
    (e : K →+* E) (x : K) : (finalQueryFactors x).map e = finalQueryFactors (e x) := by
  simp only [finalQueryFactors,List.map_cons,List.map_nil,final_doubled_map]

/-- Maps the six symbolic product factors, without evaluating a recurrence. -/
theorem final_query_product_map {E : Type} [Field E] (e : QM31Exact →+* E)
    (r : FinalChallenges) (x : M31Exact) :
    e (finalQueryProduct r x) =
      (List.zipWith (fun a t => 1+e a*(t-1)) (r.val.map absQM31)
        ((finalQueryFactors (algebraMap M31Exact QM31Exact x)).map e)).prod := by
  unfold finalQueryProduct
  rw [final_factors_map, final_challenge_values]
  simp only [finalQueryFactors,List.map_cons,List.map_nil,List.zipWith_cons_cons,
    List.zipWith_nil_left,List.prod_cons,List.prod_nil,map_mul,map_add,map_one,map_sub]

/-- The exact original qweight/basisE/foldAll model side of the source join. -/
theorem final_query_weight_model {E : Type} [Field E]
    (e : QM31Exact →+* E) (r : FinalChallenges) (rho : QM31Exact)
    (q : Fin 22 → Fin 262144) :
    foldAll e (r.val.map absQM31) (qweight e rho (AspisAcceptance.basisE e q)) 0 =
      ∑ i : Fin 22, e (rho^i.val * finalQueryProduct r (2*(modelGeometry (q i) ⟨4,by decide⟩)^2-1)) := by
  rw [final_query_weight_extension e _ (by simp) rho q]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,final_query_product_map]

/-- Construct actual geometry and execute all query pairs. The only premises
are the caller's checked query range and canonical field domains. -/
theorem final_query_geometry_fold_refines {E : Type} [Field E]
    (e : QM31Exact →+* E) (p : aspis_r1_cost_probe.verifier.Prepared)
    (queries : Array U32 22#usize)
    (hq : ∀ j : Fin 22, (queries.val.getD j.val 0#u32).val < 262144)
    (r : FinalChallenges) (cr : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val))
    (rho : CanonQM31 p.rho) :
    let q : Fin 22 → Fin 262144 := fun j => ⟨(queries.val.getD j.val 0#u32).val,hq j⟩
    ∃ g z, aspis_r1_cost_probe.verifier.QueryGeometry.for_range queries 0#usize 22#usize =
        Result.ok (.Ok g) ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.query_weight_mle_pairs p g r = Result.ok (.Ok z) ∧
      CanonQM31 z ∧ e (absQM31 z) =
        foldAll e (r.val.map absQM31) (qweight e (absQM31 p.rho) (AspisAcceptance.basisE e q)) 0 := by
  dsimp only
  have hslice : ∀ v ∈ queries.val.slice 0 22, v.val < 262144 := by
    intro v hv
    have hv' : v ∈ queries.val := List.mem_of_mem_take (by simpa [List.slice] using hv)
    obtain ⟨j,hj,hv⟩ := List.mem_iff_getElem.mp hv'
    have hj' : j < 22 := by simpa using hj
    have heq : queries.val.getD j 0#u32 = v := by simp [List.getD,List.getElem?_eq_getElem hj,hv]
    simpa only [heq] using hq ⟨j,hj'⟩
  obtain ⟨g,hg,gs,li,lz,eg⟩ := geometry_for_range_model queries 0#usize 22#usize (by simp) (by simp) hslice
  have geom (j : Fin 22) :
      CanonM31 (g.line_z.val.getD j.val aspis_core.field.M31.ZERO) ∧
      absM31 (g.line_z.val.getD j.val aspis_core.field.M31.ZERO) =
        modelGeometry ⟨(queries.val.getD j.val 0#u32).val,hq j⟩ ⟨4,by decide⟩ := by
    let i := Usize.ofNatCore j.val (by have := geometry_word_size_lower; omega)
    have ei : i.val = j.val := by simp [i,UScalar.ofNatCore_val_eq]
    obtain ⟨a,u,eu,ha,ca,cz,ez⟩ := eg i (by simpa [ei] using And.intro (Nat.zero_le j.val) j.isLt)
    have eu' : u = ⟨(queries.val.getD j.val 0#u32).val,hq j⟩ := Fin.ext (by simpa [ei] using eu)
    simpa [ei,eu'] using And.intro cz ez
  obtain ⟨z,hz,cz,ez⟩ := final_query_weight_refines p g r gs (by simpa using lz.ge)
    (fun j => (geom j).1) cr rho
  refine ⟨g,z,hg,hz,cz,?_⟩
  rw [ez,map_sum,final_query_weight_model]
  apply Finset.sum_congr rfl
  intro j _
  rw [(geom j).2]

#print axioms final_doubled_map
#print axioms final_factors_map
#print axioms final_query_product_map
#print axioms final_query_weight_model
#print axioms final_query_geometry_fold_refines
end AspisRefine
