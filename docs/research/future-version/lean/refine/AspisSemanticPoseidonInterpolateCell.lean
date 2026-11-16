import AspisSemanticPoseidonInterpolateLimb
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Four independent three-product reductions reconstruct the exact tower sum. -/
theorem state_interpolate_three_value (w0 w1 w2 : aspis_core.field.QM31) (k0 k1 k2 : U32)
    (hw0 : CanonQM31 w0) (hw1 : CanonQM31 w1) (hw2 : CanonQM31 w2)
    (hk0 : k0.val<2147483647) (hk1 : k1.val<2147483647) (hk2 : k2.val<2147483647) :
    ∃ a b c d,
      interpolate_three_constant_limb w0.c0.a w1.c0.a w2.c0.a k0 k1 k2 = .ok a ∧
      interpolate_three_constant_limb w0.c0.b w1.c0.b w2.c0.b k0 k1 k2 = .ok b ∧
      interpolate_three_constant_limb w0.c1.a w1.c1.a w2.c1.a k0 k1 k2 = .ok c ∧
      interpolate_three_constant_limb w0.c1.b w1.c1.b w2.c1.b k0 k1 k2 = .ok d ∧
      CanonQM31 (⟨⟨a,b⟩,⟨c,d⟩⟩ : aspis_core.field.QM31) ∧
      absQM31 (⟨⟨a,b⟩,⟨c,d⟩⟩ : aspis_core.field.QM31) =
        absQM31 w0 * (k0.val : QM31Exact) + absQM31 w1 * (k1.val : QM31Exact) +
          absQM31 w2 * (k2.val : QM31Exact) := by
  obtain ⟨a,ha,ca,ea⟩ := state_interpolate_three_limb w0.c0.a w1.c0.a w2.c0.a k0 k1 k2 hw0.1.1 hw1.1.1 hw2.1.1 hk0 hk1 hk2
  obtain ⟨b,hb,cb,eb⟩ := state_interpolate_three_limb w0.c0.b w1.c0.b w2.c0.b k0 k1 k2 hw0.1.2 hw1.1.2 hw2.1.2 hk0 hk1 hk2
  obtain ⟨c,hc,cc,ec⟩ := state_interpolate_three_limb w0.c1.a w1.c1.a w2.c1.a k0 k1 k2 hw0.2.1 hw1.2.1 hw2.2.1 hk0 hk1 hk2
  obtain ⟨d,hd,cd,ed⟩ := state_interpolate_three_limb w0.c1.b w1.c1.b w2.c1.b k0 k1 k2 hw0.2.2 hw1.2.2 hw2.2.2 hk0 hk1 hk2
  refine ⟨a,b,c,d,ha,hb,hc,hd,⟨⟨ca,cb⟩,⟨cc,cd⟩⟩,?_⟩
  simp only [absM31] at ea eb ec ed
  ext <;> simp [absQM31,absCM31,absM31,ea,eb,ec,ed] <;> ring

#print axioms state_interpolate_three_value
end AspisRefine.Semantic
