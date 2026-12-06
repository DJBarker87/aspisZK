import AspisSemanticTerminalModel
import R1SpendDataMap
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open scoped BigOperators
variable {K L : Type} [Field K] [Field L]

/-- Map the three opening rows without changing their positions. -/
def mapSemanticOpenings (f : K →+* L) (o : R0P.Openings K) : R0P.Openings L :=
  ⟨fun j => f (o.z j),fun j => f (o.succ j),fun j => f (o.xor12 j)⟩

theorem map_g2High (f : K →+* L) (sel : R0P.Sel K) (j : Fin 64) :
    f (R0P.g2High sel j)=R0P.g2High (fun j => f (sel j)) j := by
  simp [R0P.g2High,map_sum]

theorem map_g2Low (f : K →+* L) (sel : R0P.Sel K) (j : Fin 16) :
    f (R0P.g2Low sel j)=R0P.g2Low (fun j => f (sel j)) j := by
  simp [R0P.g2Low,map_sum]

theorem map_g2SumHigh (f : K →+* L) (sel : R0P.Sel K) (start count : Nat) (h : start+count≤64) :
    f (R0P.g2SumHigh sel start count h)=R0P.g2SumHigh (fun j => f (sel j)) start count h := by
  simp only [R0P.g2SumHigh,R0P.g2_fold_add,zero_add,map_list_sum,List.map_ofFn,Function.comp_def,map_g2High]

theorem map_eqValue (f : K →+* L) (a b : Fin 10 → K) :
    f (R0P.SemSource.eqValue a b)=R0P.SemSource.eqValue (fun j => f (a j)) (fun j => f (b j)) := by
  simp [R0P.SemSource.eqValue,map_prod,map_sub,map_add,map_mul]

theorem map_valueReconstruct10 (f : K →+* L) (o : Fin 16 → K) :
    f (R0P.valueReconstruct10 o)=R0P.valueReconstruct10 (fun j => f (o j)) := by
  simp [R0P.valueReconstruct10,map_add]

theorem map_valueRange (f : K →+* L) (o : R0P.Openings K) :
    (R0P.valueRange o).map f=R0P.valueRange (mapSemanticOpenings f o) := by
  simp [R0P.valueRange,mapSemanticOpenings,List.map_ofFn,map_sub,map_add,map_mul,map_pow,
    map_valueReconstruct10,map_ofNat]

theorem map_pathSelector (f : K →+* L) (sel : R0P.Sel K) :
    f (R0P.pathSelector sel)=R0P.pathSelector (fun j => f (sel j)) := by
  simp [R0P.pathSelector,map_g2SumHigh,map_g2Low,map_mul,map_add]

theorem map_pathLanes (f : K →+* L) (q : K) (o : R0P.Openings K) :
    (R0P.pathLanes q o).map f=R0P.pathLanes (f q) (mapSemanticOpenings f o) := by
  simp [R0P.pathLanes,mapSemanticOpenings,List.map_ofFn,map_sub,map_mul]

theorem map_add_foldl (f : K →+* L) (xs : List K) (acc : K) :
    f (xs.foldl (·+·) acc)=(xs.map f).foldl (·+·) (f acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons,List.map_cons,ih,map_add]

theorem map_scheduleNodes (f : K →+* L) (sel : R0P.Sel K) :
    f (R0P.scheduleNodes sel)=R0P.scheduleNodes (fun j => f (sel j)) := by
  simp only [R0P.scheduleNodes,map_add_foldl,List.map_append,List.map_ofFn,Function.comp_def,map_g2High,map_zero]

theorem map_scheduleInitial (f : K →+* L) (v : R0P.Variant) (o : R0P.Openings K)
    (sel : R0P.Sel K) (j : Fin 16) :
    f (R0P.scheduleInitial v o sel j)=
      R0P.scheduleInitial v (mapSemanticOpenings f o) (fun j => f (sel j)) j := by
  cases v <;> dsimp only [R0P.scheduleInitial,R0P.scheduleVariantSelectors,mapSemanticOpenings]
  all_goals split_ifs <;> simp only [map_scheduleNodes,map_g2High,map_g2Low,
    map_add,map_mul,map_sub,map_ofNat,map_zero]

theorem map_scheduleAbsorption (f : K →+* L) (v : R0P.Variant) (o : R0P.Openings K)
    (sel : R0P.Sel K) (j : Fin 16) :
    f (R0P.scheduleAbsorption v o sel j)=
      R0P.scheduleAbsorption v (mapSemanticOpenings f o) (fun j => f (sel j)) j := by
  cases v <;> dsimp only [R0P.scheduleAbsorption,R0P.scheduleAbsorptionLiteral,
    R0P.scheduleVariantSelectors,mapSemanticOpenings]
  all_goals split_ifs <;> simp only [map_scheduleNodes,map_g2High,map_g2Low,
    map_add,map_mul,map_sub,map_ofNat,map_zero]

theorem map_scheduleFamily (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) :
    (R0P.scheduleFamily.residuals pub o sel).map f=
      R0P.scheduleFamily.residuals (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j)) := by
  simp [R0P.scheduleFamily,AspisR1.SpendDataMap.mapPublic,List.map_ofFn,
    map_scheduleInitial,map_scheduleAbsorption]

theorem map_pathFamily (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) :
    (R0P.pathFamily.residuals pub o sel).map f=
      R0P.pathFamily.residuals (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j)) := by
  simp [R0P.pathFamily,map_pathLanes,map_pathSelector]

/-- Relayer v2: the fee-partial bit cells map coordinatewise. -/
theorem map_feeBit (f : K →+* L) (o : R0P.Openings K) (b : Nat) :
    f (R0P.feeBit o b)=R0P.feeBit (mapSemanticOpenings f o) b := by
  unfold R0P.feeBit mapSemanticOpenings
  split_ifs <;> simp

theorem map_feePartialRange (f : K →+* L) (o : R0P.Openings K) :
    (R0P.feePartialRange o).map f=R0P.feePartialRange (mapSemanticOpenings f o) := by
  simp only [R0P.feePartialRange,List.map_ofFn]
  congr 1
  funext j
  simp only [Function.comp_apply]
  split_ifs <;> simp [map_sub,map_pow,map_sum,map_mul,map_feeBit,map_ofNat,mapSemanticOpenings]

theorem map_getD_zero (f : K →+* L) (xs : List K) (j : Nat) :
    f (xs.getD j 0)=(xs.map f).getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases xs[j]? <;> simp

theorem map_valueFamily (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) :
    (R0P.valueFamily.residuals pub o sel).map f=
      R0P.valueFamily.residuals (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j)) := by
  simp only [R0P.valueFamily,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
  rw [← map_valueRange f o,← map_feePartialRange f o]
  congr 1
  · congr 1
    funext j
    simp only [Function.comp_apply,map_add,map_mul,map_getD_zero]
    simp [map_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
  · simp [mapSemanticOpenings,map_sub,map_mul,map_natCast,AspisR1.SpendDataMap.mapPublic]

theorem map_occupancyFamily (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) :
    (R0P.occupancyFamily.residuals pub o sel).map f=
      R0P.occupancyFamily.residuals (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j)) := by
  cases hv : pub.variant <;>
    simp [R0P.occupancyFamily,R0P.occupancyLanesLiteral,R0P.occupancyExpected,
      AspisR1.SpendDataMap.mapPublic,mapSemanticOpenings,List.map_ofFn,map_sub,map_add,map_mul,hv]

theorem map_assetFamily (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) :
    (R0P.assetFamily.residuals pub o sel).map f=
      R0P.assetFamily.residuals (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j)) := by
  cases hv : pub.variant <;> cases ha : pub.withdrawalAmount <;>
    simp [R0P.assetFamily,R0P.assetScalarLanes,AspisR1.SpendDataMap.mapPublic,
      mapSemanticOpenings,hv,ha,map_sub,map_add,map_mul]

theorem map_digestKeys (f : K →+* L) (pub : R0P.Public K) :
    R0P.digestKeys (AspisR1.SpendDataMap.mapPublic f pub)=R0P.digestKeys pub := by
  cases hr : pub.recipient <;> simp [R0P.digestKeys,AspisR1.SpendDataMap.mapPublic,hr]

theorem map_emptyRootRightTarget (f : K →+* L) (level : Fin 20) (j : Fin 8) :
    f (R0P.emptyRootRightTarget level j)=R0P.emptyRootRightTarget level j := by
  unfold R0P.emptyRootRightTarget
  split_ifs <;> exact map_natCast f _

theorem map_digestTarget (f : K →+* L) (pub : R0P.Public K) (key : R0P.DigestKey) (j : Fin 8) :
    f (R0P.digestTarget pub key j)=R0P.digestTarget (AspisR1.SpendDataMap.mapPublic f pub) key j := by
  cases key <;> cases hr : pub.recipient <;>
    dsimp only [R0P.digestTarget,R0P.digestBitZero,AspisR1.SpendDataMap.mapPublic,
      AspisR1.SpendDataMap.digest]
  all_goals (try split_ifs) <;> simp [hr,map_emptyRootRightTarget,AspisR1.SpendDataMap.digest]

theorem map_publicDigestLanes (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) (j : Fin 8) :
    f (R0P.publicDigestLanes pub o sel j)=
      R0P.publicDigestLanes (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j)) j := by
  have fold (keys : List R0P.DigestKey) (acc : R0P.Digest K) :
      (fun j => f ((keys.foldl (fun acc key => R0P.digestAddBinding acc
        (sel (R0P.digestRow pub key)) o.z (R0P.digestStart pub key) (R0P.digestTarget pub key)) acc) j)) =
      keys.foldl (fun acc key => R0P.digestAddBinding acc
        (f (sel (R0P.digestRow pub key))) (fun j => f (o.z j))
        (R0P.digestStart pub key) (R0P.digestTarget (AspisR1.SpendDataMap.mapPublic f pub) key))
        (fun j => f (acc j)) := by
    induction keys generalizing acc with
    | nil => rfl
    | cons key keys ih =>
      simp only [List.foldl_cons,ih]
      congr 1
      funext j
      simp [R0P.digestAddBinding,map_add,map_mul,map_sub,map_digestTarget]
  unfold R0P.publicDigestLanes
  rw [map_digestKeys]
  have he := congrFun (fold (R0P.digestKeys pub) (fun _ => 0)) j
  simpa only [map_zero,mapSemanticOpenings,R0P.digestRow,R0P.digestStart,
    AspisR1.SpendDataMap.mapPublic,R0P.digestBitZero] using he

theorem map_digestFamily (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) :
    (R0P.digestFamily.residuals pub o sel).map f=
      R0P.digestFamily.residuals (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j)) := by
  simp [R0P.digestFamily,List.map_ofFn,map_publicDigestLanes]

/-- Mapping the ordered residual list preserves zero-extension at every index. -/
theorem map_list_getD (f : K →+* L) (xs : List K) (i : Nat) :
    f (xs.getD i 0)=(xs.map f).getD i 0 := by
  simp only [List.getD,List.getElem?_map]
  cases xs[i]? <;> simp [map_zero]

theorem map_scalarLaneAt (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) (i : Nat) :
    f (R0P.SemSource.scalarLaneAt pub o sel i)=
      R0P.SemSource.scalarLaneAt (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j)) i := by
  unfold R0P.SemSource.scalarLaneAt
  split_ifs <;> simp only [map_add,map_list_getD,map_scheduleFamily,map_occupancyFamily,
    map_pathFamily,map_valueFamily,map_digestFamily,map_assetFamily,map_zero]

#print axioms map_g2High
#print axioms map_g2Low
#print axioms map_g2SumHigh
#print axioms map_eqValue
#print axioms map_valueReconstruct10
#print axioms map_valueRange
#print axioms map_pathSelector
#print axioms map_pathLanes
#print axioms map_scheduleFamily
#print axioms map_pathFamily
#print axioms map_valueFamily
#print axioms map_occupancyFamily
#print axioms map_assetFamily
#print axioms map_emptyRootRightTarget
#print axioms map_digestKeys
#print axioms map_digestTarget
#print axioms map_publicDigestLanes
#print axioms map_digestFamily
#print axioms map_list_getD
#print axioms map_scalarLaneAt
end AspisRefine.Semantic
