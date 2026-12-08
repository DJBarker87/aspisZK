import R2LAttemptCEndpointTotal
import ClientLane1g

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- The actual constructor returns an Ok weight record. This removes the
caller-return premise retained by SourceConstructorValue, without asserting
any rank/record equality or oracle property. -/
theorem weight_constructor_total {Q : Type} [CommSemiring Q]
    (platform : PlatformWord64) (D : K → Q)
    (addRef : QM31AddRefinement ValueCanonical D)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (variant : transport.Variant) (alpha : Array K 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (ca : ValuePointCanonical alpha)
    (cz : ∀ (i : Nat) (hi : i < 2),
      ValueCanonical (z.val[i]'(by simpa using hi)).x ∧
      ValueCanonical (z.val[i]'(by simpa using hi)).y) :
    ∃ w, weights.Weights.new variant alpha z=ok (.Ok w) := by
  obtain ⟨points,hpoints,cp⟩ := statement_points_canonical platform D addRef mulRef alpha ca
  let initial : ValueFactors := Array.repeat 5#usize (Array.repeat 5#usize
    (Array.repeat 4#usize aspis_core.field.QM31.ZERO))
  obtain ⟨semantic,hsemantic,_⟩ := constructor_semantic_factors platform D mulRef points initial cp
  obtain ⟨final,hfinal⟩ := endpoint_total platform D addRef mulRef z semantic cz
  have h8 := index_bang alpha 8#usize (by simp)
  have h9 := index_bang alpha 9#usize (by simp)
  simp only [show (8#usize).val=8 from rfl] at h8
  simp only [show (9#usize).val=9 from rfl] at h9
  refine ⟨{ variant := variant, factors := final, points := points, extra := Array.make 2#usize [alpha.val[8]!,alpha.val[9]!] },?_⟩
  simp only [weights.Weights.new,hpoints,bind_ok,h8,h9,hsemantic,hfinal,
    weights.Weights.box_from_parts,initial]

/-- Concrete arithmetic interpretations are supplied by the retained native
QM31 theorems, rather than left as additional payment hypotheses. -/
theorem weight_constructor_total_concrete
    (platform : PlatformWord64) (variant : transport.Variant)
    (alpha : Array K 10#usize) (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (ca : ValuePointCanonical alpha)
    (cz : ∀ (i : Nat) (hi : i < 2),
      ValueCanonical (z.val[i]'(by simpa using hi)).x ∧
      ValueCanonical (z.val[i]'(by simpa using hi)).y) :
    ∃ w, weights.Weights.new variant alpha z=ok (.Ok w) := by
  exact weight_constructor_total platform PVSim.SourceGuard.D
    concrete_qm31_add concrete_qm31_mul variant alpha z ca cz

#print axioms weight_constructor_total
#print axioms weight_constructor_total_concrete
end PTOP.R2L.C
end
