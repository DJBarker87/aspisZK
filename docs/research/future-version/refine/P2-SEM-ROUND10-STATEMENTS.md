# Round 10 checked statements

Complete source statements at checked hashes, with exact file:line. These are not EquationEndpoint or hsem.

## semantic_value_loop_refines

`docs/research/future-version/lean/refine/AspisSemanticSumcheckValue.lean:10`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem semantic_value_loop_refines
    (a : Array aspis_core.field.QM31 28#usize)
    (alpha : Array aspis_core.field.QM31 10#usize) (round i : Usize)
    (c : aspis_core.field.QM31) (hr : round.val < 10) (hi : i.val ≤ 28)
    (ha : ∀ j, CanonQM31 (arrayAt a j))
    (ht : CanonQM31 (arrayAt alpha ⟨round.val,by scalar_tac⟩)) (hc : CanonQM31 c) :
    ∃ z, semantic_value_loop a alpha round c i = .ok z ∧ CanonQM31 z ∧
      absQM31 z = (a.val.take i.val).foldr
        (fun x acc => acc * absQM31 (arrayAt alpha ⟨round.val,by scalar_tac⟩) + absQM31 x)
        (absQM31 c)
```

## semantic_value_refines

`docs/research/future-version/lean/refine/AspisSemanticSumcheckValue.lean:57`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem semantic_value_refines
    (a : Array aspis_core.field.QM31 28#usize)
    (alpha : Array aspis_core.field.QM31 10#usize) (round : Usize)
    (hr : round.val < 10) (ha : ∀ j, CanonQM31 (arrayAt a j))
    (ht : CanonQM31 (arrayAt alpha ⟨round.val,by scalar_tac⟩)) :
    ∃ z, semantic_value a alpha round = .ok z ∧ CanonQM31 z ∧
      absQM31 z = a.val.foldr
        (fun x acc => acc * absQM31 (arrayAt alpha ⟨round.val,by scalar_tac⟩) + absQM31 x) 0
```

## semantic_value_outside

`docs/research/future-version/lean/refine/AspisSemanticSumcheckValue.lean:72`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem semantic_value_outside
    (a : Array aspis_core.field.QM31 28#usize)
    (alpha : Array aspis_core.field.QM31 10#usize) (round : Usize) (hr : 10 ≤ round.val) :
    semantic_value a alpha round = .fail .arrayOutOfBounds
```

## boundary_channel_add

`docs/research/future-version/lean/refine/AspisSemanticSumcheckBoundary.lean:10`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem boundary_channel_add (s : U64) (x : U32) (k : Nat)
    (hk : k < 29) (hs : s.val ≤ k*4294967295) :
    (U64.wrapping_add s (UScalar.cast .U64 x)).val = s.val+x.val ∧
    (U64.wrapping_add s (UScalar.cast .U64 x)).val ≤ (k+1)*4294967295
```

## semantic_boundary_step

`docs/research/future-version/lean/refine/AspisSemanticSumcheckBoundary.lean:23`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem semantic_boundary_step
    (a : Array aspis_core.field.QM31 28#usize) (s0 s1 s2 s3 : U64) (i : Usize)
    (hi : i.val < 28) (hs : ∀ s ∈ [s0,s1,s2,s3], s.val ≤ (i.val+1)*4294967295) :
    ∃ t0 t1 t2 t3 : U64,
      semantic_boundary_loop.body a (Array.make 4#usize [s0,s1,s2,s3]) i =
        .ok (.cont (Array.make 4#usize [t0,t1,t2,t3],Usize.wrapping_add i 1#usize)) ∧
      (∀ t ∈ [t0,t1,t2,t3], t.val ≤ (i.val+2)*4294967295) ∧
      rawQ t0 t1 t2 t3 = rawQ s0 s1 s2 s3 + absQM31 (arrayAt a ⟨i.val,by scalar_tac⟩)
```

## semantic_boundary_loop_refines

`docs/research/future-version/lean/refine/AspisSemanticSumcheckBoundary.lean:53`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem semantic_boundary_loop_refines
    (a : Array aspis_core.field.QM31 28#usize) (s0 s1 s2 s3 : U64) (i : Usize)
    (hi : i.val ≤ 28) (hs : ∀ s ∈ [s0,s1,s2,s3], s.val ≤ (i.val+1)*4294967295) :
    ∃ t0 t1 t2 t3 : U64,
      semantic_boundary_loop a (Array.make 4#usize [s0,s1,s2,s3]) i =
        .ok (Array.make 4#usize [t0,t1,t2,t3]) ∧
      rawQ t0 t1 t2 t3 = rawQ s0 s1 s2 s3 + ((a.val.drop i.val).map absQM31).sum
```

## semantic_boundary_refines

`docs/research/future-version/lean/refine/AspisSemanticSumcheckBoundary.lean:88`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem semantic_boundary_refines (a : Array aspis_core.field.QM31 28#usize) :
    ∃ z, semantic_boundary a = .ok z ∧ CanonQM31 z ∧
      absQM31 z = absQM31 (arrayAt a ⟨0,by scalar_tac⟩) + (a.val.map absQM31).sum
```

## sum_monomials_horner

`docs/research/future-version/lean/refine/AspisSemanticSumcheckPolynomial.lean:12`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem sum_monomials_horner {K : Type} [CommSemiring K]
    (n : Nat) (f : Fin n → K) (x : K) :
    (∑ j : Fin n, f j*x^j.val) = (List.ofFn f).foldr (fun c acc => acc*x+c) 0
```

## semanticPolynomial_eval

`docs/research/future-version/lean/refine/AspisSemanticSumcheckPolynomial.lean:28`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem semanticPolynomial_eval (a : Array aspis_core.field.QM31 28#usize) (x : QM31Exact) :
    (semanticPolynomial a).eval x = a.val.foldr (fun c acc => acc*x+absQM31 c) 0
```

## semantic_boundary_polynomial

`docs/research/future-version/lean/refine/AspisSemanticSumcheckPolynomial.lean:39`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem semantic_boundary_polynomial (a : Array aspis_core.field.QM31 28#usize) :
    ∃ z, aspis_r1_cost_probe.r1_semantic.semantic_boundary a = .ok z ∧ CanonQM31 z ∧
      absQM31 z = (semanticPolynomial a).eval 0 + (semanticPolynomial a).eval 1
```

## semantic_value_polynomial

`docs/research/future-version/lean/refine/AspisSemanticSumcheckPolynomial.lean:59`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem semantic_value_polynomial
    (a : Array aspis_core.field.QM31 28#usize)
    (alpha : Array aspis_core.field.QM31 10#usize) (round : Usize)
    (hr : round.val < 10) (ha : ∀ j, CanonQM31 (arrayAt a j))
    (ht : CanonQM31 (arrayAt alpha ⟨round.val,by scalar_tac⟩)) :
    ∃ z, aspis_r1_cost_probe.r1_semantic.semantic_value a alpha round = .ok z ∧ CanonQM31 z ∧
      absQM31 z = (semanticPolynomial a).eval (absQM31 (arrayAt alpha ⟨round.val,by scalar_tac⟩))
```

## semanticPolynomial_map

`docs/research/future-version/lean/refine/AspisSemanticSumcheckPolynomial.lean:70`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem semanticPolynomial_map
    (a : Array aspis_core.field.QM31 28#usize)
    (xs : AspisR1.SemanticCoefficientCodec.Coefficients)
    (hx : ∀ j, algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (arrayAt a j))=(xs j).val) :
    (semanticPolynomial a).map (algebraMap QM31Exact AspisWideTower.WideExact) =
      AspisR1.SemanticCoefficientCodec.polynomial xs
```

## semantic_round_arithmetic_source

`docs/research/future-version/lean/refine/AspisSemanticSumcheckRound.lean:15`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem semantic_round_arithmetic_source (H : Oracle) (p : r1_wire.Prefix)
    (t out : T) (alpha alpha' : Array aspis_core.field.QM31 10#usize)
    (running running' : aspis_core.field.QM31) (round : Usize)
    (h : r1_semantic.semantic_round (dig H) p t alpha running round =
      .ok (.Ok (running',alpha',out))) :
    ∃ vr a q,
      r1_wire.Prefix.validated_record p (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) = .ok (.Ok vr) ∧
      r1_wire.ValidatedRecord.decode_k 28#usize vr 0#usize = .ok (.Ok a) ∧
      r1_semantic.semantic_boundary a = .ok running ∧
      CanonQM31 q ∧
      Array.update alpha round q = .ok alpha' ∧
      r1_semantic.semantic_value a alpha' round = .ok running'
```

## decode_k_low28

`docs/research/future-version/lean/refine/AspisSemanticSumcheckDecode.lean:10`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem decode_k_low28 (self : r1_wire.ValidatedRecord) (n : Nat) (hn : n ≤ 116)
    (hlen : self.framed.val.length = 5+32*n)
    (xs : Fin n → SemanticCoefficientCodec.LowWide)
    (hx : SelectedFieldSequenceCodec.decodeLow n
      (codecModelBytes (nativeSlice self.framed 5 (32*n))) = some xs)
    (off : Usize) (hoff : off.val+28 ≤ n)
    (out : Array aspis_core.field.QM31 28#usize)
    (h : r1_wire.ValidatedRecord.decode_k 28#usize self off = .ok (.Ok out)) :
    ∀ j : Fin 28, CanonQM31 (Relation.arrayAt out j) ∧
      algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
        (absQM31 (Relation.arrayAt out j)) = (xs ⟨off.val+j.val,by have := j.isLt; omega⟩).val
```

## semantic_round_wide_equations

`docs/research/future-version/lean/refine/AspisSemanticSumcheckWide.lean:16`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem semantic_round_wide_equations (H : Oracle) (p : r1_wire.Prefix)
    (t out : T) (alpha alpha' : Array aspis_core.field.QM31 10#usize)
    (running running' : aspis_core.field.QM31) (round : Usize) (hr : round.val < 10)
    (vr : r1_wire.ValidatedRecord) (xs : SemanticCoefficientCodec.Coefficients)
    (hvr : r1_wire.Prefix.validated_record p (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) = .ok (.Ok vr))
    (hlen : vr.framed.val.length = 5+32*28)
    (hxs : SelectedFieldSequenceCodec.decodeLow 28
      (codecModelBytes (Messages.nativeSlice vr.framed 5 (32*28))) = some xs)
    (h : r1_semantic.semantic_round (dig H) p t alpha running round = .ok (.Ok (running',alpha',out))) :
    CanonQM31 running ∧ CanonQM31 running' ∧
    CanonQM31 (arrayAt alpha' ⟨round.val,by scalar_tac⟩) ∧
    (SemanticCoefficientCodec.polynomial xs).eval 0 +
        (SemanticCoefficientCodec.polynomial xs).eval 1 = maskEmbed (absQM31 running) ∧
    (SemanticCoefficientCodec.polynomial xs).eval
      (maskEmbed (absQM31 (arrayAt alpha' ⟨round.val,by scalar_tac⟩))) =
        maskEmbed (absQM31 running')
```

## semantic_rounds_arithmetic_source

`docs/research/future-version/lean/refine/AspisSemanticSumcheckRounds.lean:9`

Local source-helper refinement or source control-flow projection on the full stated domain; does not establish EquationEndpoint, hsem or a security bound.

```lean
theorem semantic_rounds_arithmetic_source (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (running : aspis_core.field.QM31) (alpha : Array aspis_core.field.QM31 10#usize)
    (h : r1_semantic.semantic_rounds (dig H) p t = .ok (.Ok (running,alpha,out))) :
    ∃ vr init, ∃ (rs : Fin 11 → aspis_core.field.QM31)
      (arrays : Fin 11 → Array aspis_core.field.QM31 10#usize) (states : Fin 11 → T),
      r1_wire.Prefix.validated_record p 14#u8 = .ok (.Ok vr) ∧
      r1_wire.ValidatedRecord.decode_k 1#usize vr 0#usize = .ok (.Ok init) ∧
      Array.index_usize init 0#usize = .ok (rs 0) ∧
      arrays 0 = Array.repeat 10#usize aspis_core.field.QM31.ZERO ∧ states 0 = t ∧
      rs 10 = running ∧ arrays 10 = alpha ∧ states 10 = out ∧
      ∀ j : Fin 10, r1_semantic.semantic_round (dig H) p (states j.castSucc)
        (arrays j.castSucc) (rs j.castSucc) (Usize.ofNat j.val (by have := j.isLt; scalar_tac)) =
          .ok (.Ok (rs j.succ,arrays j.succ,states j.succ))
```

## map_g2High

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:14`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_g2High (f : K →+* L) (sel : R0P.Sel K) (j : Fin 64) :
    f (R0P.g2High sel j)=R0P.g2High (fun j => f (sel j)) j
```

## map_g2Low

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:18`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_g2Low (f : K →+* L) (sel : R0P.Sel K) (j : Fin 16) :
    f (R0P.g2Low sel j)=R0P.g2Low (fun j => f (sel j)) j
```

## map_g2SumHigh

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:22`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_g2SumHigh (f : K →+* L) (sel : R0P.Sel K) (start count : Nat) (h : start+count≤64) :
    f (R0P.g2SumHigh sel start count h)=R0P.g2SumHigh (fun j => f (sel j)) start count h
```

## map_eqValue

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:26`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_eqValue (f : K →+* L) (a b : Fin 10 → K) :
    f (R0P.SemSource.eqValue a b)=R0P.SemSource.eqValue (fun j => f (a j)) (fun j => f (b j))
```

## map_valueReconstruct10

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:30`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_valueReconstruct10 (f : K →+* L) (o : Fin 16 → K) :
    f (R0P.valueReconstruct10 o)=R0P.valueReconstruct10 (fun j => f (o j))
```

## map_valueRange

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:34`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_valueRange (f : K →+* L) (o : R0P.Openings K) :
    (R0P.valueRange o).map f=R0P.valueRange (mapSemanticOpenings f o)
```

## map_pathSelector

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:39`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_pathSelector (f : K →+* L) (sel : R0P.Sel K) :
    f (R0P.pathSelector sel)=R0P.pathSelector (fun j => f (sel j))
```

## map_pathLanes

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:43`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_pathLanes (f : K →+* L) (q : K) (o : R0P.Openings K) :
    (R0P.pathLanes q o).map f=R0P.pathLanes (f q) (mapSemanticOpenings f o)
```

## map_add_foldl

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:47`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_add_foldl (f : K →+* L) (xs : List K) (acc : K) :
    f (xs.foldl (·+·) acc)=(xs.map f).foldl (·+·) (f acc)
```

## map_scheduleNodes

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:53`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_scheduleNodes (f : K →+* L) (sel : R0P.Sel K) :
    f (R0P.scheduleNodes sel)=R0P.scheduleNodes (fun j => f (sel j))
```

## map_scheduleInitial

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:57`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_scheduleInitial (f : K →+* L) (v : R0P.Variant) (o : R0P.Openings K)
    (sel : R0P.Sel K) (j : Fin 16) :
    f (R0P.scheduleInitial v o sel j)=
      R0P.scheduleInitial v (mapSemanticOpenings f o) (fun j => f (sel j)) j
```

## map_scheduleAbsorption

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:65`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_scheduleAbsorption (f : K →+* L) (v : R0P.Variant) (o : R0P.Openings K)
    (sel : R0P.Sel K) (j : Fin 16) :
    f (R0P.scheduleAbsorption v o sel j)=
      R0P.scheduleAbsorption v (mapSemanticOpenings f o) (fun j => f (sel j)) j
```

## map_scheduleFamily

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:74`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_scheduleFamily (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) :
    (R0P.scheduleFamily.residuals pub o sel).map f=
      R0P.scheduleFamily.residuals (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j))
```

## map_pathFamily

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:82`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_pathFamily (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) :
    (R0P.pathFamily.residuals pub o sel).map f=
      R0P.pathFamily.residuals (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j))
```

## map_valueFamily

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:89`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_valueFamily (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) :
    (R0P.valueFamily.residuals pub o sel).map f=
      R0P.valueFamily.residuals (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j))
```

## map_occupancyFamily

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:99`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_occupancyFamily (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) :
    (R0P.occupancyFamily.residuals pub o sel).map f=
      R0P.occupancyFamily.residuals (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j))
```

## map_assetFamily

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:108`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_assetFamily (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) :
    (R0P.assetFamily.residuals pub o sel).map f=
      R0P.assetFamily.residuals (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j))
```

## map_digestKeys

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:117`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_digestKeys (f : K →+* L) (pub : R0P.Public K) :
    R0P.digestKeys (AspisR1.SpendDataMap.mapPublic f pub)=R0P.digestKeys pub
```

## map_emptyRootRightTarget

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:121`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_emptyRootRightTarget (f : K →+* L) (level : Fin 20) (j : Fin 8) :
    f (R0P.emptyRootRightTarget level j)=R0P.emptyRootRightTarget level j
```

## map_digestTarget

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:126`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_digestTarget (f : K →+* L) (pub : R0P.Public K) (key : R0P.DigestKey) (j : Fin 8) :
    f (R0P.digestTarget pub key j)=R0P.digestTarget (AspisR1.SpendDataMap.mapPublic f pub) key j
```

## map_publicDigestLanes

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:133`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_publicDigestLanes (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) (j : Fin 8) :
    f (R0P.publicDigestLanes pub o sel j)=
      R0P.publicDigestLanes (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j)) j
```

## map_digestFamily

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:158`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_digestFamily (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) :
    (R0P.digestFamily.residuals pub o sel).map f=
      R0P.digestFamily.residuals (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j))
```

## map_list_getD

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:166`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_list_getD (f : K →+* L) (xs : List K) (i : Nat) :
    f (xs.getD i 0)=(xs.map f).getD i 0
```

## map_scalarLaneAt

`docs/research/future-version/lean/refine/AspisSemanticFieldTransport.lean:171`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_scalarLaneAt (f : K →+* L) (pub : R0P.Public K) (o : R0P.Openings K)
    (sel : R0P.Sel K) (i : Nat) :
    f (R0P.SemSource.scalarLaneAt pub o sel i)=
      R0P.SemSource.scalarLaneAt (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j)) i
```

## map_foldl_operations

`docs/research/future-version/lean/refine/AspisSemanticCopyTransport.lean:9`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_foldl_operations {A B C : Type} (f : A → B) (op : A → C → A) (op' : B → C → B)
    (xs : List C) (init : A) (step : ∀ a c, f (op a c)=op' (f a) c) :
    f (xs.foldl op init)=xs.foldl op' (f init)
```

## map_copySelectorRow

`docs/research/future-version/lean/refine/AspisSemanticCopyTransport.lean:19`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_copySelectorRow (f : K →+* L) (s : R0P.CopySelectors K) (r : Fin 1024) :
    f (R0P.copySelectorRow s r)=R0P.copySelectorRow (mapCopySelectors f s) r
```

## map_copySelectorMaskSum16

`docs/research/future-version/lean/refine/AspisSemanticCopyTransport.lean:23`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_copySelectorMaskSum16 (f : K →+* L) (s : Fin 16 → K) (mask : Nat) :
    f (R0P.copySelectorMaskSum16 s mask)=R0P.copySelectorMaskSum16 (fun j => f (s j)) mask
```

## map_copyActiveLiteral

`docs/research/future-version/lean/refine/AspisSemanticCopyTransport.lean:33`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_copyActiveLiteral (f : K →+* L) (s : R0P.CopySelectors K) :
    f (R0P.copyActiveLiteral s)=R0P.copyActiveLiteral (mapCopySelectors f s)
```

## map_copyPowers

`docs/research/future-version/lean/refine/AspisSemanticCopyTransport.lean:45`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_copyPowers (f : K →+* L) (lambda : K) (i : Fin 16) :
    f (R0P.copyPowers lambda i)=R0P.copyPowers (f lambda) i
```

## map_copyPatternValuesLiteral

`docs/research/future-version/lean/refine/AspisSemanticCopyTransport.lean:50`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_copyPatternValuesLiteral (f : K →+* L) (o : Fin 16 → K) (lambda : K) (i : Fin 14) :
    f (R0P.copyPatternValuesLiteral o lambda i)=
      R0P.copyPatternValuesLiteral (fun j => f (o j)) (f lambda) i
```

## map_copyLinkWeight

`docs/research/future-version/lean/refine/AspisSemanticCopyTransport.lean:62`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_copyLinkWeight (f : K →+* L) (link : R0P.CopyLink) (index : Nat) (v : R0P.Variant) :
    f (R0P.copyLinkWeight link index v)=R0P.copyLinkWeight link index v
```

## map_copyAccumulateEndpoint

`docs/research/future-version/lean/refine/AspisSemanticCopyTransport.lean:71`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_copyAccumulateEndpoint (f : K →+* L) (values weights : Fin 2 → K)
    (endpoint : R0P.CopyEndpoint) (tag : Nat) (weight : K) (patterns : Fin 14 → K)
    (sel : R0P.CopySelectors K) :
    (let out := R0P.copyAccumulateEndpoint values weights endpoint tag weight patterns sel
     (fun j => f (out.1 j),fun j => f (out.2 j))) =
      R0P.copyAccumulateEndpoint (fun j => f (values j)) (fun j => f (weights j))
        endpoint tag (f weight) (fun j => f (patterns j)) (mapCopySelectors f sel)
```

## map_copyResidual

`docs/research/future-version/lean/refine/AspisSemanticCopyTransport.lean:81`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_copyResidual (f : K →+* L) (r : R0P.CopyRowExtension K) (h chi : K) :
    f (R0P.copyResidual r h chi)=R0P.copyResidual (mapCopyRow f r) (f h) (f chi)
```

## map_copyEvaluateWithSelectors

`docs/research/future-version/lean/refine/AspisSemanticCopyTransport.lean:87`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_copyEvaluateWithSelectors (f : K →+* L) (o : Fin 16 → K) (h : K)
    (sel : R0P.CopySelectors K) (lambda chi : K) (index : Nat) (v : R0P.Variant) :
    (f (R0P.copyEvaluateWithSelectors o h sel lambda chi index v).1,
     f (R0P.copyEvaluateWithSelectors o h sel lambda chi index v).2) =
    R0P.copyEvaluateWithSelectors (fun j => f (o j)) (f h) (mapCopySelectors f sel)
      (f lambda) (f chi) index v
```

## map_vecCons

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:11`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_vecCons (f : K →+* L) {n : Nat} (a : K) (tail : Fin n → K) (i : Fin (n+1)) :
    f (Matrix.vecCons a tail i)=Matrix.vecCons (f a) (fun j => f (tail j)) i
```

## map_vecEmpty

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:15`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_vecEmpty (f : K →+* L) : (fun j : Fin 0 => f (![] j))=(![] : Fin 0 → L)
```

## map_poseidonExternalInitial

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:19`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_poseidonExternalInitial (f : K →+* L) (r : Fin 4) (j : Fin 16) :
    f (R0P.poseidonExternalInitial r j)=R0P.poseidonExternalInitial r j
```

## map_poseidonExternalFinal

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:23`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_poseidonExternalFinal (f : K →+* L) (r : Fin 4) (j : Fin 16) :
    f (R0P.poseidonExternalFinal r j)=R0P.poseidonExternalFinal r j
```

## map_poseidonInternalConstants

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:27`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_poseidonInternalConstants (f : K →+* L) (j : Fin 14) :
    f (R0P.poseidonInternalConstants j)=R0P.poseidonInternalConstants j
```

## map_poseidonPow5

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:31`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_poseidonPow5 (f : K →+* L) (x : K) :
    f (R0P.poseidonPow5 x)=R0P.poseidonPow5 (f x)
```

## map_poseidonMat4

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:35`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_poseidonMat4 (f : K →+* L) (xs : Fin 4 → K) (j : Fin 4) :
    f (R0P.poseidonMat4 xs j)=R0P.poseidonMat4 (fun j => f (xs j)) j
```

## map_poseidonExternalLinear

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:39`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_poseidonExternalLinear (f : K →+* L) (xs : Fin 16 → K) (j : Fin 16) :
    f (R0P.poseidonExternalLinear xs j)=R0P.poseidonExternalLinear (fun j => f (xs j)) j
```

## map_poseidonInternalLinear

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:43`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_poseidonInternalLinear (f : K →+* L) (xs : Fin 16 → K) (j : Fin 16) :
    f (R0P.poseidonInternalLinear xs j)=R0P.poseidonInternalLinear (fun j => f (xs j)) j
```

## map_poseidonFullRound

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:50`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_poseidonFullRound (f : K →+* L) (xs cs : Fin 16 → K) (j : Fin 16) :
    f (R0P.poseidonFullRound xs cs j)=
      R0P.poseidonFullRound (fun j => f (xs j)) (fun j => f (cs j)) j
```

## map_poseidonInternalRound

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:55`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_poseidonInternalRound (f : K →+* L) (xs : Fin 16 → K) (c : K) (j : Fin 16) :
    f (R0P.poseidonInternalRound xs c j)=R0P.poseidonInternalRound (fun j => f (xs j)) (f c) j
```

## map_poseidonLeadingPair

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:59`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_poseidonLeadingPair (f : K →+* L) (xs absorption : Fin 16 → K) (j : Fin 16) :
    f (R0P.poseidonLeadingPair xs absorption j)=
      R0P.poseidonLeadingPair (fun j => f (xs j)) (fun j => f (absorption j)) j
```

## map_poseidonInterpolatedFullPair

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:65`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_poseidonInterpolatedFullPair (f : K →+* L) (xs low : Fin 16 → K) (j : Fin 16) :
    f (R0P.poseidonInterpolatedFullPair xs low j)=
      R0P.poseidonInterpolatedFullPair (fun j => f (xs j)) (fun j => f (low j)) j
```

## map_poseidonInterpolatedInternalPair

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:71`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_poseidonInterpolatedInternalPair (f : K →+* L) (xs low : Fin 16 → K) (j : Fin 16) :
    f (R0P.poseidonInterpolatedInternalPair xs low j)=
      R0P.poseidonInterpolatedInternalPair (fun j => f (xs j)) (fun j => f (low j)) j
```

## map_poseidonScalarResidual

`docs/research/future-version/lean/refine/AspisSemanticPoseidonTransport.lean:77`

Model identity preserving the named expression under the given homomorphism; does not prove a native kernel or endpoint.

```lean
theorem map_poseidonScalarResidual (f : K →+* L) (o : R0P.Openings K) (block : K)
    (low : Fin 16 → K) (j : Fin 16) :
    f (R0P.poseidonScalarResidual o block low j)=
      R0P.poseidonScalarResidual (mapSemanticOpenings f o) (f block) (fun j => f (low j)) j
```
