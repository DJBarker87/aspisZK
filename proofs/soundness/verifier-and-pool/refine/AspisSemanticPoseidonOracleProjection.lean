import AspisSemanticProjection
set_option autoImplicit false
namespace AspisRefine.Semantic
attribute [local irreducible] R0P.poseidonLeadingPair R0P.poseidonInterpolatedFullPair
  R0P.poseidonInterpolatedInternalPair R0P.poseidonInternalConstants

/-- Exact existing-model projection in the literal i/u formula, with all rounds symbolic. -/
theorem state_oracle_projection_algebra {K : Type} [Field K] (i u : K)
    (o : R0P.Openings K) (block : K) (low : Fin 16 → K) (g : Fin 4) :
    R0P.poseidonPackingFormula i u (fun k : Fin 4 => R0P.poseidonScalarResidual o block low
      ⟨4*g.val+k.val,by omega⟩) =
    let atGroup := fun (v : Fin 16 → K) (k : Fin 4) => v ⟨4*g.val+k.val,by omega⟩
    let fullLow := ([1,9,10] : List (Fin 16)).foldl (fun sum row => sum+low row) 0
    let internalLow := (List.ofFn (fun j : Fin 7 => low ⟨j.val+2,by omega⟩)).foldl (·+·) 0
    block * (low 0 * (R0P.poseidonPackingFormula i u (atGroup o.succ) -
      R0P.poseidonPackingFormula i u (atGroup (R0P.poseidonLeadingPair o.z o.xor12))) +
      fullLow * (R0P.poseidonPackingFormula i u (atGroup o.succ) -
        R0P.poseidonPackingFormula i u (atGroup (R0P.poseidonInterpolatedFullPair o.z low))) +
      internalLow * (R0P.poseidonPackingFormula i u (atGroup o.succ) -
        R0P.poseidonPackingFormula i u (atGroup (R0P.poseidonInterpolatedInternalPair o.z low)))) := by
  dsimp only [R0P.poseidonScalarResidual]
  unfold R0P.poseidonPackingFormula
  ring

#print axioms state_oracle_projection_algebra
end AspisRefine.Semantic
