import AspisSemanticFieldTransport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
variable {K L : Type} [Field K] [Field L]

/-- A fold map, used below with each concrete algebraic step discharged. -/
theorem map_foldl_operations {A B C : Type} (f : A → B) (op : A → C → A) (op' : B → C → B)
    (xs : List C) (init : A) (step : ∀ a c, f (op a c)=op' (f a) c) :
    f (xs.foldl op init)=xs.foldl op' (f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons,ih,step]

def mapCopySelectors (f : K →+* L) (s : R0P.CopySelectors K) : R0P.CopySelectors L :=
  ⟨fun j => f (s.high j),fun j => f (s.low j)⟩

theorem map_copySelectorRow (f : K →+* L) (s : R0P.CopySelectors K) (r : Fin 1024) :
    f (R0P.copySelectorRow s r)=R0P.copySelectorRow (mapCopySelectors f s) r := by
  simp [R0P.copySelectorRow,mapCopySelectors,map_mul]

theorem map_copySelectorMaskSum16 (f : K →+* L) (s : Fin 16 → K) (mask : Nat) :
    f (R0P.copySelectorMaskSum16 s mask)=R0P.copySelectorMaskSum16 (fun j => f (s j)) mask := by
  unfold R0P.copySelectorMaskSum16
  rw [map_foldl_operations f _ (fun sum i => if
    ((List.ofFn (fun i : Fin 16 => i)).filter (fun i => mask.testBit i.val)).length > 8
      then sum-f (s i) else sum+f (s i))]
  · simp [apply_ite]
  · intro sum i
    split_ifs <;> simp only [map_sub,map_add]

theorem map_copyActiveLiteral (f : K →+* L) (s : R0P.CopySelectors K) :
    f (R0P.copyActiveLiteral s)=R0P.copyActiveLiteral (mapCopySelectors f s) := by
  unfold R0P.copyActiveLiteral
  rw [map_foldl_operations f _ (fun sum block =>
    if R0P.copyActiveRowMasks block ≠ 0 then
      sum+f (s.high block)*R0P.copySelectorMaskSum16 (fun j => f (s.low j)) (R0P.copyActiveRowMasks block)
    else sum)]
  · simp [mapCopySelectors]
  · intro sum block
    by_cases hb : R0P.copyActiveRowMasks block ≠ 0 <;>
      simp [hb,map_add,map_mul,map_copySelectorMaskSum16]

theorem map_copyPowers (f : K →+* L) (lambda : K) (i : Fin 16) :
    f (R0P.copyPowers lambda i)=R0P.copyPowers (f lambda) i := by
  unfold R0P.copyPowers
  exact map_foldl_operations f _ _ _ _ (by intros; exact map_mul f _ _)

theorem map_copyPatternValuesLiteral (f : K →+* L) (o : Fin 16 → K) (lambda : K) (i : Fin 14) :
    f (R0P.copyPatternValuesLiteral o lambda i)=
      R0P.copyPatternValuesLiteral (fun j => f (o j)) (f lambda) i := by
  unfold R0P.copyPatternValuesLiteral
  rw [map_foldl_operations f _ (fun value limb =>
    if (R0P.copyPatterns i).kinds limb=1 then
      value+R0P.copyPowers (f lambda) limb*(f (o ((R0P.copyPatterns i).columns limb))+
        ((R0P.copyPatterns i).offsets limb : L)) else value)]
  · simp
  · intro value limb
    split_ifs <;> simp only [map_add,map_mul,map_natCast,map_copyPowers]

theorem map_copyLinkWeight (f : K →+* L) (link : R0P.CopyLink) (index : Nat) (v : R0P.Variant) :
    f (R0P.copyLinkWeight link index v)=R0P.copyLinkWeight link index v := by
  unfold R0P.copyLinkWeight
  split <;> simp [apply_ite]

def mapCopyRow (f : K →+* L) (r : R0P.CopyRowExtension K) : R0P.CopyRowExtension L :=
  ⟨fun j => f (r.producerValues j),fun j => f (r.producerWeights j),
   fun j => f (r.consumerValues j),fun j => f (r.consumerWeights j)⟩

theorem map_copyAccumulateEndpoint (f : K →+* L) (values weights : Fin 2 → K)
    (endpoint : R0P.CopyEndpoint) (tag : Nat) (weight : K) (patterns : Fin 14 → K)
    (sel : R0P.CopySelectors K) :
    (let out := R0P.copyAccumulateEndpoint values weights endpoint tag weight patterns sel
     (fun j => f (out.1 j),fun j => f (out.2 j))) =
      R0P.copyAccumulateEndpoint (fun j => f (values j)) (fun j => f (weights j))
        endpoint tag (f weight) (fun j => f (patterns j)) (mapCopySelectors f sel) := by
  apply Prod.ext <;> funext j <;> by_cases hj : j=endpoint.slot <;>
    simp [R0P.copyAccumulateEndpoint,Function.update,hj,map_add,map_mul,map_copySelectorRow]

theorem map_copyResidual (f : K →+* L) (r : R0P.CopyRowExtension K) (h chi : K) :
    f (R0P.copyResidual r h chi)=R0P.copyResidual (mapCopyRow f r) (f h) (f chi) := by
  simp [R0P.copyResidual,R0P.copyDenomProd,R0P.copyResidualUnmuted,mapCopyRow,map_sub,map_add,map_mul]

/-- Algebraic transport of the unchanged model evaluator. No emitted copy
kernel is proved here; the generated link registry remains opaque. -/
theorem map_copyEvaluateWithSelectors (f : K →+* L) (o : Fin 16 → K) (h : K)
    (sel : R0P.CopySelectors K) (lambda chi : K) (index : Nat) (v : R0P.Variant) :
    (f (R0P.copyEvaluateWithSelectors o h sel lambda chi index v).1,
     f (R0P.copyEvaluateWithSelectors o h sel lambda chi index v).2) =
    R0P.copyEvaluateWithSelectors (fun j => f (o j)) (f h) (mapCopySelectors f sel)
      (f lambda) (f chi) index v := by
  let op (r : R0P.CopyRowExtension K) (link : R0P.CopyLink) :=
    let producer := R0P.copyAccumulateEndpoint r.producerValues r.producerWeights
      link.producer link.tag (R0P.copyLinkWeight link index v) (R0P.copyPatternValuesLiteral o lambda) sel
    let consumer := R0P.copyAccumulateEndpoint r.consumerValues r.consumerWeights
      link.consumer link.tag (R0P.copyLinkWeight link index v) (R0P.copyPatternValuesLiteral o lambda) sel
    (⟨producer.1,producer.2,consumer.1,consumer.2⟩ : R0P.CopyRowExtension K)
  let op' (r : R0P.CopyRowExtension L) (link : R0P.CopyLink) :=
    let producer := R0P.copyAccumulateEndpoint r.producerValues r.producerWeights
      link.producer link.tag (R0P.copyLinkWeight link index v)
      (R0P.copyPatternValuesLiteral (fun j => f (o j)) (f lambda)) (mapCopySelectors f sel)
    let consumer := R0P.copyAccumulateEndpoint r.consumerValues r.consumerWeights
      link.consumer link.tag (R0P.copyLinkWeight link index v)
      (R0P.copyPatternValuesLiteral (fun j => f (o j)) (f lambda)) (mapCopySelectors f sel)
    (⟨producer.1,producer.2,consumer.1,consumer.2⟩ : R0P.CopyRowExtension L)
  have step : ∀ r link, mapCopyRow f (op r link)=op' (mapCopyRow f r) link := by
    intro r link
    have hp := map_copyAccumulateEndpoint f r.producerValues r.producerWeights link.producer
      link.tag (R0P.copyLinkWeight link index v) (R0P.copyPatternValuesLiteral o lambda) sel
    have hc := map_copyAccumulateEndpoint f r.consumerValues r.consumerWeights link.consumer
      link.tag (R0P.copyLinkWeight link index v) (R0P.copyPatternValuesLiteral o lambda) sel
    simp only [map_copyLinkWeight] at hp hc
    simp_rw [map_copyPatternValuesLiteral] at hp hc
    exact congrArg₂ (fun p c => (⟨p.1,p.2,c.1,c.2⟩ : R0P.CopyRowExtension L)) hp hc
  have fold := map_foldl_operations (mapCopyRow f) op op' R0P.copyLinks
    (⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩ : R0P.CopyRowExtension K) step
  have cz : mapCopyRow f (⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩ : R0P.CopyRowExtension K)=
      ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩ := by simp [mapCopyRow]
  rw [cz] at fold
  simp only [R0P.copyEvaluateWithSelectors,map_mul,map_copyActiveLiteral,map_copyResidual]
  change (_,_) = (_,_) -- retain the ordered fold in both coordinates
  rw [show mapCopyRow f (R0P.copyLinks.foldl op
    ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩)=_ from fold]

#print axioms map_foldl_operations
#print axioms map_copySelectorRow
#print axioms map_copySelectorMaskSum16
#print axioms map_copyActiveLiteral
#print axioms map_copyPowers
#print axioms map_copyPatternValuesLiteral
#print axioms map_copyLinkWeight
#print axioms map_copyAccumulateEndpoint
#print axioms map_copyResidual
#print axioms map_copyEvaluateWithSelectors
end AspisRefine.Semantic
