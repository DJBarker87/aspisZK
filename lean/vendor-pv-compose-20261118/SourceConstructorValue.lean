import SourceConstructorSemantic
import SourceEndpointFactorFrame

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Semantic factors in the actual returning S2 constructor, after endpoint writes. -/
theorem new_semantic_factor_law {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (alpha : Array K 10#usize) (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (points : Array (Array K 10#usize) 3#usize) (w : weights.Weights)
    (hpoints : aspis_core.state_only_prefix.r0.statement_points alpha = ok points)
    (hp : ∀ k i, k < 3 → i < 10 → ValueCanonical points.val[k]!.val[i]!)
    (returned : weights.Weights.new transport.Variant.S2 alpha z = ok (core.result.Result.Ok w)) :
    w.variant = transport.Variant.S2 ∧ w.points = points ∧
      ∀ k : Fin 3, ∀ d b, SemanticFactorLaw D points w.factors k.val d b := by
  let initial : ValueFactors := Array.repeat 5#usize (Array.repeat 5#usize
    (Array.repeat 4#usize aspis_core.field.QM31.ZERO))
  obtain ⟨semantic,hsemantic,hvalues⟩ := constructor_semantic_factors word64 D mulRef points initial hp
  have h8 := index_bang alpha 8#usize (by simp)
  have h9 := index_bang alpha 9#usize (by simp)
  dsimp only [initial] at hsemantic
  simp only [weights.Weights.new,hpoints,bind_ok,h8,h9,hsemantic] at returned
  obtain ⟨final,hfinal,returned⟩ := native_bind_return _ _ _ returned
  have hframe := endpoint_semantic_frame word64 z semantic final hfinal
  simp only [weights.Weights.box_from_parts,bind_ok,Result.ok.injEq,
    core.result.Result.Ok.injEq] at returned
  cases returned
  refine ⟨rfl,rfl,?_⟩
  intro k d b
  unfold SemanticFactorLaw
  rw [hframe k]
  exact hvalues k d b

#print axioms new_semantic_factor_law
end PVSim.SourceGuard
