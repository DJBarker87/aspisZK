import AspisPinnedProductQuerySum
/-! Transport the unchanged qweight model into the six-factor certificates. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase AspisFuture.StageD
open AspisRefine.Pinned
open scoped BigOperators

theorem product_zip_map {K E : Type} [Field K] [Field E]
    (e : K →+* E) (rs : List K) (ts : List E) :
    List.zipWith (fun r t => 1+e r*(t-1)) rs ts =
      List.zipWith (fun r t => 1+r*(t-1)) (rs.map e) ts := by
  induction rs generalizing ts with
  | nil => rfl
  | cons r rs ih => cases ts with
    | nil => rfl
    | cons t ts => simp only [List.map_cons,List.zipWith_cons_cons,ih]

theorem product_base_embedding (x : M31Exact) :
    LiteralOpeningView.eK (algebraMap M31Exact QM31Exact x) =
      algebraMap M31Exact WideExact x := by
  have he : LiteralOpeningView.eK.comp (algebraMap M31Exact QM31Exact) =
      algebraMap M31Exact WideExact := RingHom.ext_zmod _ _
  exact congrArg (fun e : M31Exact →+* WideExact => e x) he

attribute [local irreducible] word ProductRoundList PinnedRho
  foldAll qweight AspisAcceptance.basisE AspisRefine.modelGeometry

theorem ProductQueryWeightValue :
    foldAll LiteralOpeningView.eK (FinalRounds.map Prod.fst)
      (qweight LiteralOpeningView.eK PinnedRho
        (AspisAcceptance.basisE LiteralOpeningView.eK pinnedQueries)) 0 =
      word 1818276575 764168892 1855185814 1061128019 0 0 0 0 := by
  rw [AspisRefine.final_query_weight_extension LiteralOpeningView.eK _
    (by rw [List.length_map,FinalRoundsLength]) PinnedRho pinnedQueries]
  calc
    _ = ∑ j : Fin 22, (LiteralOpeningView.eK PinnedRho)^j.val *
        (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
          (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
            (2*(AspisRefine.modelGeometry (pinnedQueries j) ⟨4,by omega⟩)^2-1)))).prod := by
      apply Finset.sum_congr rfl
      intro j _
      rw [product_factors_map,product_base_embedding,product_zip_map,product_round_list]
    _ = _ := ProductQuerySumValue

#print axioms product_zip_map
#print axioms product_base_embedding
#print axioms ProductQueryWeightValue
end AspisRefine.PinnedArithmetic
