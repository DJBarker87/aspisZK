import AspisSemanticPoseidonTransport
import AspisSemanticExactPacking
import R1ConcretePackBasis
import AspisSemanticMaskModel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open scoped BigOperators
variable {K L : Type} [Field K] [Field L]
attribute [local irreducible] R0P.SemSource.laneAt R0P.SemSource.selAt R0P.SemSource.eqValue
  R0P.copySelectors R0P.copyActiveLiteral AspisR1.SpendDataMap.mapPublic

 theorem map_selAt (f : K →+* L) (point : Fin 10 → K) (r : Fin 1024) :
    f (R0P.SemSource.selAt point r)=R0P.SemSource.selAt (fun j => f (point j)) r := by
  simp [R0P.SemDegree.selAt_eq_bitWeight,R0P.SemDegree.bitWeight,R0P.SemDegree.bitFactor,
    map_prod,map_sub,apply_ite]

theorem map_copySelectors (f : K →+* L) (sel : R0P.Sel K) :
    mapCopySelectors f (R0P.copySelectors sel)=R0P.copySelectors (fun j => f (sel j)) := by
  simp only [mapCopySelectors,R0P.copySelectors]
  exact congrArg₂ R0P.CopySelectors.mk
    (funext (map_g2High f sel)) (funext (map_g2Low f sel))

theorem map_pack4 (f : K →+* L) {F : Subfield K} {G : Subfield L}
    (B : R0P.PackBasis F) (B' : R0P.PackBasis G)
    (hi : f B.i=B'.i) (hu : f B.u=B'.u) (xs : Fin 4 → K) :
    f (R0P.pack4 B xs)=R0P.pack4 B' (fun j => f (xs j)) := by
  simp [R0P.pack4,map_add,map_mul,hi,hu]

/-- Lane transport is algebraic and keeps all 29 lane indices and branches. -/
theorem map_laneAt (f : K →+* L) {F : Subfield K} {G : Subfield L}
    (B : R0P.PackBasis F) (B' : R0P.PackBasis G) (hi : f B.i=B'.i) (hu : f B.u=B'.u)
    (pub : R0P.Public K) (o : R0P.Openings K) (sel : R0P.Sel K)
    (lambda chi h : K) (i : Fin 29) :
    f (R0P.SemSource.laneAt pub lambda chi B o h sel i)=
      R0P.SemSource.laneAt (AspisR1.SpendDataMap.mapPublic f pub) (f lambda) (f chi) B'
        (mapSemanticOpenings f o) (f h) (fun j => f (sel j)) i := by
  unfold R0P.SemSource.laneAt
  split_ifs
  · simp only [map_list_getD,R0P.poseidonPackedFamily,List.map_ofFn,
      map_pack4 f B B' hi hu,map_poseidonScalarResidual,map_g2SumHigh,map_g2Low,Function.comp_def]
  · simp only [map_pack4 f B B' hi hu,map_scalarLaneAt]
  · have he := congrArg Prod.fst (map_copyEvaluateWithSelectors f o.z h (R0P.copySelectors sel)
      lambda chi pub.nextPairIndex pub.variant)
    simp only [map_copySelectors] at he
    simpa only [R0P.copyFamily,List.getD_cons_zero,mapSemanticOpenings,AspisR1.SpendDataMap.mapPublic] using he

theorem map_activeAt (f : K →+* L) (point : Fin 10 → K) :
    f (R0P.SemSource.activeAt point)=R0P.SemSource.activeAt (fun j => f (point j)) := by
  unfold R0P.SemSource.activeAt
  rw [map_copyActiveLiteral,map_copySelectors]
  congr 1
  congr 1
  funext r
  exact map_selAt f point r

/-- Transport of the existing model terminal into a larger field, without
changing the basis, openings, selectors, or challenge order. -/
theorem map_terminalValue (f : K →+* L) {F : Subfield K} {G : Subfield L}
    (B : R0P.PackBasis F) (B' : R0P.PackBasis G) (hi : f B.i=B'.i) (hu : f B.u=B'.u)
    (pub : R0P.Public K) (lambda chi theta mu : K) (zc : Fin 10 → K)
    (y : Fin 3 → Fin 29 → K) (point : Fin 10 → K) :
    f (R0P.SemSource.terminalValue pub lambda chi theta mu zc B y point)=
      R0P.SemSource.terminalValue (AspisR1.SpendDataMap.mapPublic f pub)
        (f lambda) (f chi) (f theta) (f mu) (fun j => f (zc j)) B'
        (fun j l => f (y j l)) (fun j => f (point j)) := by
  have sel : (fun r => f (R0P.SemSource.selAt point r)) =
      R0P.SemSource.selAt (fun j => f (point j)) := funext (map_selAt f point)
  simp only [R0P.SemSource.terminalValue,map_add,map_mul,map_sum,map_pow,map_sub,
    map_eqValue,map_activeAt,map_laneAt f B B' hi hu,mapSemanticOpenings,sel,map_one]


theorem exactPackingBasis_wide_i : maskEmbed exactPackingBasis.i=AspisR1.ConcretePackBasis.basis.i := by
  rw [exactPackingBasis_i]
  ext <;> simp [maskEmbed,AspisR1.ConcretePackBasis.basis,AspisR1.GenericPackBasis.ofEmbedding,
    AspisR1.ConcretePackBasis.iE,AspisR1.ConcretePackBasis.uE,AspisWideTower.cm31I,AspisWideTower.wideU]

theorem exactPackingBasis_wide_u : maskEmbed exactPackingBasis.u=AspisR1.ConcretePackBasis.basis.u := by
  rw [exactPackingBasis_u]
  ext <;> simp [maskEmbed,AspisR1.ConcretePackBasis.basis,AspisR1.GenericPackBasis.ofEmbedding,
    AspisR1.ConcretePackBasis.iE,AspisR1.ConcretePackBasis.uE,AspisWideTower.cm31I,AspisWideTower.wideU]

/-- Concrete terminal transport uses the existing independent wide basis.
Both basis identities are proved here, rather than caller assumptions. -/
theorem terminalValue_wide (pub : R0P.Public AspisV8R15.ExactTowerBase.QM31Exact)
    (lambda chi theta mu : AspisV8R15.ExactTowerBase.QM31Exact)
    (zc : Fin 10 → AspisV8R15.ExactTowerBase.QM31Exact)
    (y : Fin 3 → Fin 29 → AspisV8R15.ExactTowerBase.QM31Exact)
    (point : Fin 10 → AspisV8R15.ExactTowerBase.QM31Exact) :
    maskEmbed (R0P.SemSource.terminalValue pub lambda chi theta mu zc exactPackingBasis y point)=
      R0P.SemSource.terminalValue (AspisR1.SpendDataMap.mapPublic maskEmbed pub)
        (maskEmbed lambda) (maskEmbed chi) (maskEmbed theta) (maskEmbed mu)
        (fun j => maskEmbed (zc j)) AspisR1.ConcretePackBasis.basis
        (fun j l => maskEmbed (y j l)) (fun j => maskEmbed (point j)) :=
  map_terminalValue maskEmbed exactPackingBasis AspisR1.ConcretePackBasis.basis
    exactPackingBasis_wide_i exactPackingBasis_wide_u pub lambda chi theta mu zc y point

#print axioms map_selAt
#print axioms map_copySelectors
#print axioms map_pack4
#print axioms map_laneAt
#print axioms map_activeAt
#print axioms map_terminalValue
#print axioms exactPackingBasis_wide_i
#print axioms exactPackingBasis_wide_u
#print axioms terminalValue_wide
end AspisRefine.Semantic
