import AspisSemanticPackedEndpoint
import R1GenericPackBasis
set_option autoImplicit false
namespace AspisRefine.Semantic
open AspisV8R15.ExactTowerBase

/-- The ordinary M31 embedding into the already retained QM31 exact tower. -/
noncomputable abbrev packingBaseEmbed : M31Exact →+* QM31Exact :=
  (algebraMap CM31Exact QM31Exact).comp (algebraMap M31Exact CM31Exact)

/-- Coordinates of the same four packing coefficients in the QM31 carrier. -/
theorem packing_exact_coordinates (a b c d : M31Exact) :
    packingBaseEmbed a + (⟨AspisWideTower.cm31I,0⟩ : QM31Exact)*packingBaseEmbed b +
      AspisWideTower.wideU*packingBaseEmbed c +
      (⟨AspisWideTower.cm31I,0⟩ : QM31Exact)*AspisWideTower.wideU*packingBaseEmbed d =
      (⟨⟨a,b⟩,⟨c,d⟩⟩ : QM31Exact) := by
  ext <;> simp [packingBaseEmbed,AspisWideTower.cm31I,AspisWideTower.wideU,
    mul_add,add_mul,mul_assoc,add_assoc]

/-- An instance of the unchanged model PackBasis, proved by coordinates. -/
noncomputable def exactPackingBasis : R0P.PackBasis packingBaseEmbed.fieldRange := by
  apply AspisR1.GenericPackBasis.ofEmbedding packingBaseEmbed
    (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
  intro a b c d h
  rw [packing_exact_coordinates] at h
  exact ⟨congrArg (fun x : QM31Exact => x.re.re) h,
    congrArg (fun x : QM31Exact => x.re.im) h,
    congrArg (fun x : QM31Exact => x.im.re) h,
    congrArg (fun x : QM31Exact => x.im.im) h⟩

theorem exactPackingBasis_i : exactPackingBasis.i=(⟨AspisWideTower.cm31I,0⟩ : QM31Exact) := rfl

theorem exactPackingBasis_u : exactPackingBasis.u=AspisWideTower.wideU := rfl

/-- The pointwise scalar packing is exactly the model's semanticPackedLane
when specialized to its Boolean-row input interface. -/
theorem semanticPackedLane_scalar (pub : R0P.Public QM31Exact) (t : R0P.Trace QM31Exact)
    (b : Fin 1024) (g : Fin 24) :
    R0P.semanticPackedLane exactPackingBasis pub t b g =
      R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k => R0P.SemSource.scalarLaneAt pub (R0P.rowOpenings t b) (R0P.rowSel b) (4*g.val+k.val)) := by
  simp only [R0P.semanticPackedLane,R0P.SemSource.scalarLaneRow_eq_at,R0P.pack4,
    exactPackingBasis_i,exactPackingBasis_u,R0P.poseidonPackingFormula]

/-- At arbitrary points the same packing is the semantic branch of laneAt. -/
theorem semantic_laneAt_scalar (pub : R0P.Public QM31Exact) (o : R0P.Openings QM31Exact)
    (sel : R0P.Sel QM31Exact) (lambda chi h1 : QM31Exact) (g : Fin 24) :
    R0P.SemSource.laneAt pub lambda chi exactPackingBasis o h1 sel ⟨4+g.val,by omega⟩ =
      R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k => R0P.SemSource.scalarLaneAt pub o sel (4*g.val+k.val)) := by
  simp only [R0P.SemSource.laneAt,show ¬4+g.val<4 from by omega,
    show 4+g.val<28 from by have := g.isLt; omega,ite_false,ite_true]
  have e : 4+g.val-4=g.val := by omega
  rw [e]
  simp only [R0P.pack4,exactPackingBasis_i,exactPackingBasis_u,R0P.poseidonPackingFormula]

#print axioms exactPackingBasis_i
#print axioms exactPackingBasis_u
#print axioms packing_exact_coordinates
#print axioms exactPackingBasis
#print axioms semanticPackedLane_scalar
#print axioms semantic_laneAt_scalar
end AspisRefine.Semantic
