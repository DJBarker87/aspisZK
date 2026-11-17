# P2-SEM-B Round 5 complete checked statements

The exact compiler `#check` output below includes every explicit and implicit hypothesis. Source locations refer to the final hash-matched source. All compile attempts are preserved separately; only clean final matches appear here.

## AspisRefine.Semantic.semB_fold_observe

`docs/research/future-version/lean/refine/AspisSemBCopyFoldModel.lean:12` — mathematical/model helper.

Proves an additive fold observation rule and applies it to the literal model copy-link fold; values and weights become endpoint sums without executing a concrete field recurrence.

```lean
AspisRefine.Semantic.semB_fold_observe {α β : Type} (xs : List α) (step : β → α → β) (observe : β → QM31Exact)
  (term : α → QM31Exact) (hstep : ∀ (b : β) (a : α), observe (step b a) = observe b + term a) (initial : β) :
  observe (List.foldl step initial xs) = observe initial + (List.map term xs).sum
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_model_row_values

`docs/research/future-version/lean/refine/AspisSemBCopyFoldModel.lean:40` — mathematical/model helper.

Proves an additive fold observation rule and applies it to the literal model copy-link fold; values and weights become endpoint sums without executing a concrete field recurrence.

```lean
AspisRefine.Semantic.semB_model_row_values (patterns : Fin 14 → QM31Exact) (s : R0P.CopySelectors QM31Exact) (index : ℕ)
  (variant : R0P.Variant) (side : Bool) (slot : Fin 2) :
  semBModelValue (semBModelCopyRow patterns s index variant) side slot =
    ∑ i,
      if (semBModelEndpoint (semBModelLink i) side).slot = slot then
        R0P.copySelectorRow s (semBModelEndpoint (semBModelLink i) side).row *
          (↑(semBModelLink i).tag + patterns (semBModelEndpoint (semBModelLink i) side).pattern)
      else 0
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_model_row_weights

`docs/research/future-version/lean/refine/AspisSemBCopyFoldModel.lean:65` — mathematical/model helper.

Proves an additive fold observation rule and applies it to the literal model copy-link fold; values and weights become endpoint sums without executing a concrete field recurrence.

```lean
AspisRefine.Semantic.semB_model_row_weights (patterns : Fin 14 → QM31Exact) (s : R0P.CopySelectors QM31Exact)
  (index : ℕ) (variant : R0P.Variant) (side : Bool) (slot : Fin 2) :
  semBModelWeight (semBModelCopyRow patterns s index variant) side slot =
    ∑ i,
      if (semBModelEndpoint (semBModelLink i) side).slot = slot then
        R0P.copySelectorRow s (semBModelEndpoint (semBModelLink i) side).row *
          R0P.copyLinkWeight (semBModelLink i) index variant
      else 0
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_endpoint_model_fields

`docs/research/future-version/lean/refine/AspisSemBEndpointModel.lean:10` — mathematical/model helper.

Aligns source and model endpoint fields, selector products, pattern identifiers and side/slot groups using the frozen registry.

```lean
AspisRefine.Semantic.semB_endpoint_model_fields (i : Fin 136) (side : Bool) :
  ↑(semBNativeEndpoint i side).row = ↑(semBModelEndpoint (semBModelLink i) side).row ∧
    ↑(semBNativeEndpoint i side).slot = ↑(semBModelEndpoint (semBModelLink i) side).slot ∧
      ↑(semBNativeEndpoint i side).pattern = ↑(semBModelEndpoint (semBModelLink i) side).pattern
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_endpoint_selector_model

`docs/research/future-version/lean/refine/AspisSemBEndpointModel.lean:19` — mathematical/model helper.

Aligns source and model endpoint fields, selector products, pattern identifiers and side/slot groups using the frozen registry.

```lean
AspisRefine.Semantic.semB_endpoint_selector_model (s : Selectors) (i : Fin 136) (side : Bool) :
  absQM31 (arrayAt s.high (semBEndpointHigh i side)) *
      absQM31 (arrayAt s.low (semBGroupKey (semBEndpointGroup i side)).2) =
    R0P.copySelectorRow (absSelectors s) (semBModelEndpoint (semBModelLink i) side).row
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_endpoint_pattern_model

`docs/research/future-version/lean/refine/AspisSemBEndpointModel.lean:34` — mathematical/model helper.

Aligns source and model endpoint fields, selector products, pattern identifiers and side/slot groups using the frozen registry.

```lean
AspisRefine.Semantic.semB_endpoint_pattern_model (i : Fin 136) (side : Bool) :
  (semBPatternKey (semBEndpointPattern i side)).2.1 = (semBModelEndpoint (semBModelLink i) side).pattern
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_endpoint_group_model

`docs/research/future-version/lean/refine/AspisSemBEndpointModel.lean:40` — mathematical/model helper.

Aligns source and model endpoint fields, selector products, pattern identifiers and side/slot groups using the frozen registry.

```lean
AspisRefine.Semantic.semB_endpoint_group_model (i : Fin 136) (side chosen : Bool) (slot : Fin 2) :
  ↑(semBGroupKey (semBEndpointGroup i side)).1 = (if chosen = true then 2 else 0) + ↑slot ↔
    side = chosen ∧ (semBModelEndpoint (semBModelLink i) side).slot = slot
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.SemBFact_evaluate_with_selectors

`docs/research/future-version/lean/refine/AspisSemBEvaluate.lean:13` — complete source-to-model refinement of the named fragment/function.

Provides the exact fixed-p/lambda/chi P2-SEM round-nine consumer fact, including the literal copy_variant call and native evaluator.

```lean
AspisRefine.Semantic.SemBFact_evaluate_with_selectors (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
  (p : SemanticPublic) (lambda chi : aspis_core.field.QM31) (clam : CanonQM31 lambda) (cchi : CanonQM31 chi)
  (a : Std.Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors) :
  (∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt a j)) →
    CanonQM31 h1 →
      (∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) →
        (∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j)) →
          ∃ copy,
            compositionCopySource p a h1 lambda chi s = Result.ok copy ∧
              CanonQM31 copy.residual ∧
                CanonQM31 copy.active ∧
                  absQM31 copy.residual =
                      (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j)) (absQM31 h1) (absSelectors s)
                          (absQM31 lambda) (absQM31 chi) (↑p.transition.live_snapshot.next_pair_index)
                          (absVariant p.variant)).1 ∧
                    absQM31 copy.active = R0P.copyActiveLiteral (absSelectors s)
```

Axioms: `propext, Classical.choice, Quot.sound, core.array.Array.map`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.SemBFact_evaluate_with_selectors_native

`docs/research/future-version/lean/refine/AspisSemBEvaluateNative.lean:14` — complete source-to-model refinement of the named fragment/function.

Proves the complete native evaluator succeeds with canonical residual/active and the exact copyEvaluateWithSelectors residual and copyActiveLiteral active identities.

```lean
AspisRefine.Semantic.SemBFact_evaluate_with_selectors_native (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
  (a : Std.Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors)
  (lambda chi : aspis_core.field.QM31) (index : U64) (variant : PoolV1PairForestCompiledVariantV1)
  (ca : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt a j)) (ch1 : CanonQM31 h1)
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) (cl : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j))
  (clam : CanonQM31 lambda) (cchi : CanonQM31 chi) :
  ∃ out,
    evaluate_with_selectors a h1 s lambda chi index variant = Result.ok out ∧
      CanonQM31 out.residual ∧
        CanonQM31 out.active ∧
          absQM31 out.residual =
              (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j)) (absQM31 h1) (absSelectors s)
                  (absQM31 lambda) (absQM31 chi) (↑index) (semBCopyVariant variant)).1 ∧
            absQM31 out.active = R0P.copyActiveLiteral (absSelectors s)
```

Axioms: `propext, Classical.choice, Quot.sound, core.array.Array.map`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_finish_row_value

`docs/research/future-version/lean/refine/AspisSemBFinishRow.lean:15` — mathematical/model helper.

Relates the actual four-array-cell pairing used by the evaluator to the model row and composes the scratch and finish invariants.

```lean
AspisRefine.Semantic.semB_finish_row_value (values weights : Std.Array aspis_core.field.QM31 4#usize) (side : Bool)
  (slot : Fin 2) :
  semBModelValue (semBCopyRow (semBFinishRow values weights)) side slot =
    absQM31 (arrayAt values (semBModelGroup side slot))
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_finish_row_weight

`docs/research/future-version/lean/refine/AspisSemBFinishRow.lean:19` — mathematical/model helper.

Relates the actual four-array-cell pairing used by the evaluator to the model row and composes the scratch and finish invariants.

```lean
AspisRefine.Semantic.semB_finish_row_weight (values weights : Std.Array aspis_core.field.QM31 4#usize) (side : Bool)
  (slot : Fin 2) :
  semBModelWeight (semBCopyRow (semBFinishRow values weights)) side slot =
    absQM31 (arrayAt weights (semBModelGroup side slot))
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_finish_row_model

`docs/research/future-version/lean/refine/AspisSemBFinishRow.lean:25` — mathematical/model helper.

Relates the actual four-array-cell pairing used by the evaluator to the model row and composes the scratch and finish invariants.

```lean
AspisRefine.Semantic.semB_finish_row_model (scratch : Slice aspis_core.field.QM31) (s : Selectors)
  (patterns : Std.Array aspis_core.field.QM31 14#usize) (index : ℕ) (variant : R0P.Variant)
  (values weights : Std.Array aspis_core.field.QM31 4#usize)
  (hv :
    ∀ (j : Fin ↑4#usize),
      absQM31 (arrayAt values j) = semBTensorValueGroup s j + semBTensorPatternGroup scratch s patterns j)
  (hw : ∀ (j : Fin ↑4#usize), absQM31 (arrayAt weights j) = semBTensorWeightGroup scratch s j)
  (hs : ∀ (j : Fin 103), semBScratchAbs scratch ↑j = semBTensorSuffix s index variant 0 ↑j) :
  semBCopyRow (semBFinishRow values weights) =
    semBModelCopyRow (fun j => absQM31 (arrayAt patterns j)) (absSelectors s) index variant
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_finite_scatter

`docs/research/future-version/lean/refine/AspisSemBFiniteScatter.lean:8` — mathematical/model helper.

Proves symbolic regrouping of sparse sums over arbitrary finite carriers.

```lean
AspisRefine.Semantic.semB_finite_scatter {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] (key : α → β) (group : β → γ) (g : γ) (value : α → QM31Exact) (low : β → QM31Exact) :
  (∑ c, if group c = g then (∑ i, if key i = c then value i else 0) * low c else 0) =
    ∑ i, if group (key i) = g then value i * low (key i) else 0
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_pattern_output_interval

`docs/research/future-version/lean/refine/AspisSemBPatternRegistry.lean:6` — mathematical/model helper.

Checks the frozen pattern-output interval/group correspondence.

```lean
AspisRefine.Semantic.semB_pattern_output_interval (c : Fin 43) (g : Fin 4) :
  semBPatternOffset ⟨↑g, ⋯⟩ ≤ ↑(semBPatternOut c) ∧ ↑(semBPatternOut c) < semBPatternOffset ⟨↑g + 1, ⋯⟩ ↔
    (semBPatternKey c).1 = g
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_range_fin

`docs/research/future-version/lean/refine/AspisSemBRangeSum.lean:8` — mathematical/model helper.

Identifies bounded coordinate-range sums with fixed finite-carrier sums.

```lean
AspisRefine.Semantic.semB_range_fin (f : ℕ → QM31Exact) (start stop n : ℕ) (hn : stop ≤ n) :
  semBRange f start stop = ∑ k, if start ≤ ↑k ∧ ↑k < stop then f ↑k else 0
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_pair_sum

`docs/research/future-version/lean/refine/AspisSemBScratchModel.lean:11` — mathematical/model helper.

Identifies the scratch invariant with endpoint sums and proves its weight/pattern-cell sparsity.

```lean
AspisRefine.Semantic.semB_pair_sum (f : Fin 136 → Bool → QM31Exact) : ∑ i, (f i false + f i true) = ∑ p, f p.1 p.2
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_suffix_sum

`docs/research/future-version/lean/refine/AspisSemBScratchModel.lean:15` — mathematical/model helper.

Identifies the scratch invariant with endpoint sums and proves its weight/pattern-cell sparsity.

```lean
AspisRefine.Semantic.semB_tensor_suffix_sum (s : Selectors) (index : ℕ) (variant : R0P.Variant) (n : ℕ) :
  semBTensorSuffix s index variant 0 n =
    ∑ i, (semBTensorEndpointTerm s index variant i false n + semBTensorEndpointTerm s index variant i true n)
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_weight_cell

`docs/research/future-version/lean/refine/AspisSemBScratchModel.lean:22` — mathematical/model helper.

Identifies the scratch invariant with endpoint sums and proves its weight/pattern-cell sparsity.

```lean
AspisRefine.Semantic.semB_tensor_weight_cell (s : Selectors) (index : ℕ) (variant : R0P.Variant) (c : Fin 30) :
  semBTensorSuffix s index variant 0 (30 + ↑c) =
    ∑ i,
      ((if semBEndpointGroup i false = c then
          absQM31 (arrayAt s.high (semBEndpointHigh i false)) * R0P.copyLinkWeight (semBModelLink i) index variant
        else 0) +
        if semBEndpointGroup i true = c then
          absQM31 (arrayAt s.high (semBEndpointHigh i true)) * R0P.copyLinkWeight (semBModelLink i) index variant
        else 0)
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_pattern_cell

`docs/research/future-version/lean/refine/AspisSemBScratchModel.lean:40` — mathematical/model helper.

Identifies the scratch invariant with endpoint sums and proves its weight/pattern-cell sparsity.

```lean
AspisRefine.Semantic.semB_tensor_pattern_cell (s : Selectors) (index : ℕ) (variant : R0P.Variant) (c : Fin 43) :
  semBTensorSuffix s index variant 0 (60 + ↑c) =
    ∑ i,
      ((if semBEndpointPattern i false = c then absQM31 (arrayAt s.high (semBEndpointHigh i false)) else 0) +
        if semBEndpointPattern i true = c then absQM31 (arrayAt s.high (semBEndpointHigh i true)) else 0)
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_pack_words_sum

`docs/research/future-version/lean/refine/AspisSemBTagModel.lean:15` — mathematical/model helper.

Identifies the scalar-channel raw tag arithmetic with the tower-valued registry sum.

```lean
AspisRefine.Semantic.semB_pack_words_sum {α : Type} (xs : List α) (f : α → Fin 4 → ℕ) :
  (semBPackWords fun j => (List.map (fun x => f x j) xs).sum) = (List.map (fun x => semBPackWords (f x)) xs).sum
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_pack_words_mul

`docs/research/future-version/lean/refine/AspisSemBTagModel.lean:25` — mathematical/model helper.

Identifies the scalar-channel raw tag arithmetic with the tower-valued registry sum.

```lean
AspisRefine.Semantic.semB_pack_words_mul (x : aspis_core.field.QM31) (tag : ℕ) :
  (semBPackWords fun j => ↑(semBQMWord x j) * tag) = absQM31 x * ↑tag
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_pack_raw_term

`docs/research/future-version/lean/refine/AspisSemBTagModel.lean:34` — mathematical/model helper.

Identifies the scalar-channel raw tag arithmetic with the tower-valued registry sum.

```lean
AspisRefine.Semantic.semB_pack_raw_term (s : Selectors) (k : ℕ) :
  (semBPackWords fun j => semBTagRawTerm s j k) = semBTagModelTerm s k
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tag_dot_range

`docs/research/future-version/lean/refine/AspisSemBTagModel.lean:53` — mathematical/model helper.

Identifies the scalar-channel raw tag arithmetic with the tower-valued registry sum.

```lean
AspisRefine.Semantic.semB_tag_dot_range (s : Selectors) (c : Fin 30) :
  semBTagDotValue s c = semBRange (semBTagModelTerm s) (semBTagOffset ⟨↑c, ⋯⟩) (semBTagOffset ⟨↑c + 1, ⋯⟩)
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tag_dot_sum

`docs/research/future-version/lean/refine/AspisSemBTagSum.lean:13` — mathematical/model helper.

Identifies the complete tag dot and group tensor with endpoint sums, using the proved frozen registry permutation.

```lean
AspisRefine.Semantic.semB_tag_dot_sum (s : Selectors) (c : Fin 30) :
  semBTagDotValue s c =
    ∑ i,
      if semBTagCoordinate i = c then absQM31 (arrayAt s.high (semBTagHigh i)) * ↑↑(semBNativeLink (semBTagLink i)).tag
      else 0
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_tag_sum

`docs/research/future-version/lean/refine/AspisSemBTagSum.lean:26` — mathematical/model helper.

Identifies the complete tag dot and group tensor with endpoint sums, using the proved frozen registry permutation.

```lean
AspisRefine.Semantic.semB_tensor_tag_sum (s : Selectors) (g : Fin 4) :
  semBTensorValueGroup s g =
    ∑ p,
      if (semBGroupKey (semBEndpointGroup p.1 p.2)).1 = g then
        absQM31 (arrayAt s.high (semBEndpointHigh p.1 p.2)) * ↑↑(semBNativeLink p.1).tag *
          absQM31 (arrayAt s.low (semBGroupKey (semBEndpointGroup p.1 p.2)).2)
      else 0
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.SemBFact_copy_tensor

`docs/research/future-version/lean/refine/AspisSemBTensor.lean:20` — complete source-to-model refinement of the named fragment/function.

Proves success, canonical arrays and equality of the native allocate/build/finish fragment to the unchanged model link-fold row, with all scratch invariants discharged.

```lean
AspisRefine.Semantic.SemBFact_copy_tensor (patterns : Std.Array aspis_core.field.QM31 14#usize) (s : Selectors)
  (index : U64) (variant : PoolV1PairForestCompiledVariantV1)
  (cp : ∀ (j : Fin ↑14#usize), CanonQM31 (arrayAt patterns j))
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) (cl : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j)) :
  ∃ values weights,
    semBCopyTensorSource patterns s index variant = Result.ok (values, weights) ∧
      (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt values j)) ∧
        (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt weights j)) ∧
          semBCopyRow (semBFinishRow values weights) =
            semBModelCopyRow (fun j => absQM31 (arrayAt patterns j)) (absSelectors s) (↑index) (semBCopyVariant variant)
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.SemBFact_finish_selector_tensor_basis

`docs/research/future-version/lean/refine/AspisSemBTensorFinish.lean:19` — local emitted-source helper refinement.

Composes both source loops and the pattern finish into the complete native finish with exact coordinate sums.

```lean
AspisRefine.Semantic.SemBFact_finish_selector_tensor_basis (scratch : Slice aspis_core.field.QM31)
  (patterns : Std.Array aspis_core.field.QM31 14#usize) (s : Selectors) (hs : 103 ≤ (↑scratch).length)
  (cs : ∀ (j : Fin (↑scratch).length), CanonQM31 (↑scratch)[↑j])
  (cp : ∀ (j : Fin ↑14#usize), CanonQM31 (arrayAt patterns j))
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) (cl : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j)) :
  ∃ out,
    finish_selector_tensor_basis scratch patterns s = Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out.1 j)) ∧
        (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out.2 j)) ∧
          (∀ (j : Fin ↑4#usize),
              absQM31 (arrayAt out.1 j) = semBTensorValueGroup s j + semBTensorPatternGroup scratch s patterns j) ∧
            ∀ (j : Fin ↑4#usize), absQM31 (arrayAt out.2 j) = semBTensorWeightGroup scratch s j
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_inner

`docs/research/future-version/lean/refine/AspisSemBTensorInner.lean:17` — local emitted-source helper refinement.

Proves successful execution and canonical outputs for the whole native batched inner finish loop, including exhausted coordinates, with exact coordinate-range sums and proved no-wrap bounds.

```lean
AspisRefine.Semantic.semB_tensor_inner (scratch : Slice aspis_core.field.QM31) (s : Selectors)
  (values weights : Std.Array aspis_core.field.QM31 4#usize) (group stop coordinate : Usize) (hg : ↑group < 4)
  (he : ↑stop ≤ 30) (hs : 103 ≤ (↑scratch).length) (cv : ∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt values j))
  (cw : ∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt weights j))
  (cs : ∀ (j : Fin (↑scratch).length), CanonQM31 (↑scratch)[↑j])
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) (cl : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j)) :
  ∃ out,
    finish_selector_tensor_basis_loop0_loop0 scratch s values weights group stop coordinate = Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out.1 j)) ∧
        (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out.2 j)) ∧
          (∀ (j : Fin ↑4#usize),
              absQM31 (arrayAt out.1 j) =
                absQM31 (arrayAt values j) +
                  if ↑j = ↑group then semBRange (fun k => semBTensorTag s k * semBTensorLow s k) ↑coordinate ↑stop
                  else 0) ∧
            ∀ (j : Fin ↑4#usize),
              absQM31 (arrayAt out.2 j) =
                absQM31 (arrayAt weights j) +
                  if ↑j = ↑group then
                    semBRange (fun k => semBScratchAbs scratch (30 + k) * semBTensorLow s k) ↑coordinate ↑stop
                  else 0
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_endpoint_group_choice

`docs/research/future-version/lean/refine/AspisSemBTensorModel.lean:18` — mathematical/model helper.

Identifies tag-plus-pattern values and weights with the literal ordered model link fold, via endpoint selector/group alignment.

```lean
AspisRefine.Semantic.semB_endpoint_group_choice (i : Fin 136) (side chosen : Bool) (slot : Fin 2) :
  (semBGroupKey (semBEndpointGroup i side)).1 = semBModelGroup chosen slot ↔
    side = chosen ∧ (semBModelEndpoint (semBModelLink i) side).slot = slot
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_values_model

`docs/research/future-version/lean/refine/AspisSemBTensorModel.lean:25` — mathematical/model helper.

Identifies tag-plus-pattern values and weights with the literal ordered model link fold, via endpoint selector/group alignment.

```lean
AspisRefine.Semantic.semB_tensor_values_model (scratch : Slice aspis_core.field.QM31) (s : Selectors)
  (patterns : Std.Array aspis_core.field.QM31 14#usize) (index : ℕ) (variant : R0P.Variant) (side : Bool) (slot : Fin 2)
  (hs : ∀ (c : Fin 43), semBScratchAbs scratch (60 + ↑c) = semBTensorSuffix s index variant 0 (60 + ↑c)) :
  semBTensorValueGroup s (semBModelGroup side slot) +
      semBTensorPatternGroup scratch s patterns (semBModelGroup side slot) =
    semBModelValue (semBModelCopyRow (fun j => absQM31 (arrayAt patterns j)) (absSelectors s) index variant) side slot
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_weights_model

`docs/research/future-version/lean/refine/AspisSemBTensorModel.lean:54` — mathematical/model helper.

Identifies tag-plus-pattern values and weights with the literal ordered model link fold, via endpoint selector/group alignment.

```lean
AspisRefine.Semantic.semB_tensor_weights_model (scratch : Slice aspis_core.field.QM31) (s : Selectors)
  (patterns : Std.Array aspis_core.field.QM31 14#usize) (index : ℕ) (variant : R0P.Variant) (side : Bool) (slot : Fin 2)
  (hs : ∀ (c : Fin 30), semBScratchAbs scratch (30 + ↑c) = semBTensorSuffix s index variant 0 (30 + ↑c)) :
  semBTensorWeightGroup scratch s (semBModelGroup side slot) =
    semBModelWeight (semBModelCopyRow (fun j => absQM31 (arrayAt patterns j)) (absSelectors s) index variant) side slot
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_group_offsets

`docs/research/future-version/lean/refine/AspisSemBTensorOuter.lean:10` — local emitted-source helper refinement.

Identifies the literal group offsets/bounds and proves the complete four-group source loop with sparse per-output increments.

```lean
AspisRefine.Semantic.semB_tensor_group_offsets (j : Fin 5) :
  ↑(arrayAt COPY_GROUP_LOCAL_GROUP_OFFSETS ⟨↑j, ⋯⟩) = semBTensorGroupOffset j
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_group_bound

`docs/research/future-version/lean/refine/AspisSemBTensorOuter.lean:14` — local emitted-source helper refinement.

Identifies the literal group offsets/bounds and proves the complete four-group source loop with sparse per-output increments.

```lean
AspisRefine.Semantic.semB_tensor_group_bound (j : Fin 5) : semBTensorGroupOffset j ≤ 30
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_outer

`docs/research/future-version/lean/refine/AspisSemBTensorOuter.lean:26` — local emitted-source helper refinement.

Identifies the literal group offsets/bounds and proves the complete four-group source loop with sparse per-output increments.

```lean
AspisRefine.Semantic.semB_tensor_outer (scratch : Slice aspis_core.field.QM31) (s : Selectors)
  (values weights : Std.Array aspis_core.field.QM31 4#usize) (group : Usize) (hs : 103 ≤ (↑scratch).length)
  (cv : ∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt values j)) (cw : ∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt weights j))
  (cs : ∀ (j : Fin (↑scratch).length), CanonQM31 (↑scratch)[↑j])
  (ch : ∀ (j : Fin ↑64#usize), CanonQM31 (arrayAt s.high j)) (cl : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j)) :
  ∃ out,
    finish_selector_tensor_basis_loop0 scratch s values weights group = Result.ok out ∧
      (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out.1 j)) ∧
        (∀ (j : Fin ↑4#usize), CanonQM31 (arrayAt out.2 j)) ∧
          (∀ (j : Fin ↑4#usize),
              absQM31 (arrayAt out.1 j) =
                absQM31 (arrayAt values j) + if ↑group ≤ ↑j then semBTensorValueGroup s j else 0) ∧
            ∀ (j : Fin ↑4#usize),
              absQM31 (arrayAt out.2 j) =
                absQM31 (arrayAt weights j) + if ↑group ≤ ↑j then semBTensorWeightGroup scratch s j else 0
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_pattern_local_sum

`docs/research/future-version/lean/refine/AspisSemBTensorPatternSum.lean:15` — mathematical/model helper.

Proves both pattern regroupings: 26 scatter outputs to 43 local cells, then to original endpoints.

```lean
AspisRefine.Semantic.semB_tensor_pattern_local_sum (scratch : Slice aspis_core.field.QM31) (s : Selectors)
  (patterns : Std.Array aspis_core.field.QM31 14#usize) (g : Fin 4) :
  semBTensorPatternGroup scratch s patterns g =
    ∑ c,
      if (semBPatternKey c).1 = g then
        semBScratchAbs scratch (60 + ↑c) * absQM31 (arrayAt s.low (semBPatternKey c).2.2) *
          absQM31 (arrayAt patterns (semBPatternKey c).2.1)
      else 0
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_pattern_sum

`docs/research/future-version/lean/refine/AspisSemBTensorPatternSum.lean:43` — mathematical/model helper.

Proves both pattern regroupings: 26 scatter outputs to 43 local cells, then to original endpoints.

```lean
AspisRefine.Semantic.semB_tensor_pattern_sum (scratch : Slice aspis_core.field.QM31) (s : Selectors)
  (patterns : Std.Array aspis_core.field.QM31 14#usize) (index : ℕ) (variant : R0P.Variant) (g : Fin 4)
  (hs : ∀ (c : Fin 43), semBScratchAbs scratch (60 + ↑c) = semBTensorSuffix s index variant 0 (60 + ↑c)) :
  semBTensorPatternGroup scratch s patterns g =
    ∑ p,
      if (semBPatternKey (semBEndpointPattern p.1 p.2)).1 = g then
        absQM31 (arrayAt s.high (semBEndpointHigh p.1 p.2)) *
          (absQM31 (arrayAt s.low (semBPatternKey (semBEndpointPattern p.1 p.2)).2.2) *
            absQM31 (arrayAt patterns (semBPatternKey (semBEndpointPattern p.1 p.2)).2.1))
      else 0
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_range_split

`docs/research/future-version/lean/refine/AspisSemBTensorRange.lean:11` — mathematical/model helper.

Proves coordinate-range splitting and the at-most-four dot-window identity.

```lean
AspisRefine.Semantic.semB_range_split (f : ℕ → QM31Exact) (start count stop : ℕ) (h : start + count ≤ stop) :
  semBRange f start stop = semBRange f start (start + count) + semBRange f (start + count) stop
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_dot_window

`docs/research/future-version/lean/refine/AspisSemBTensorRange.lean:18` — mathematical/model helper.

Proves coordinate-range splitting and the at-most-four dot-window identity.

```lean
AspisRefine.Semantic.semB_dot_window (a b : Std.Array aspis_core.field.QM31 4#usize) (f g : ℕ → QM31Exact)
  (start count : ℕ) (hc : 1 ≤ count ∧ count ≤ 4)
  (ea : ∀ (j : Fin ↑4#usize), absQM31 (arrayAt a j) = if ↑j < count then f (start + ↑j) else 0)
  (eb : ∀ (j : Fin ↑4#usize), absQM31 (arrayAt b j) = if ↑j < count then g (start + ↑j) else 0) :
  (List.take count (List.ofFn fun j => absQM31 (arrayAt a j) * absQM31 (arrayAt b j))).sum =
    semBRange (fun k => f k * g k) start (start + count)
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_group_interval

`docs/research/future-version/lean/refine/AspisSemBTensorRegistry.lean:9` — mathematical/model helper.

Checks group intervals, proves tag-offset monotonicity/classification and constructs the registry-pair equivalence.

```lean
AspisRefine.Semantic.semB_tensor_group_interval (c : Fin 30) (g : Fin 4) :
  semBTensorGroupOffset ⟨↑g, ⋯⟩ ≤ ↑c ∧ ↑c < semBTensorGroupOffset ⟨↑g + 1, ⋯⟩ ↔ (semBGroupKey c).1 = g
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tag_offsets_strict

`docs/research/future-version/lean/refine/AspisSemBTensorRegistry.lean:14` — mathematical/model helper.

Checks group intervals, proves tag-offset monotonicity/classification and constructs the registry-pair equivalence.

```lean
AspisRefine.Semantic.semB_tag_offsets_strict : StrictMono semBTagOffset
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tag_interval

`docs/research/future-version/lean/refine/AspisSemBTensorRegistry.lean:16` — mathematical/model helper.

Checks group intervals, proves tag-offset monotonicity/classification and constructs the registry-pair equivalence.

```lean
AspisRefine.Semantic.semB_tag_interval (i : Fin 272) (c : Fin 30) :
  semBTagOffset ⟨↑c, ⋯⟩ ≤ ↑i ∧ ↑i < semBTagOffset ⟨↑c + 1, ⋯⟩ ↔ semBTagCoordinate i = c
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tag_pair_right_inverse

`docs/research/future-version/lean/refine/AspisSemBTensorRegistry.lean:35` — mathematical/model helper.

Checks group intervals, proves tag-offset monotonicity/classification and constructs the registry-pair equivalence.

```lean
AspisRefine.Semantic.semB_tag_pair_right_inverse (i : Fin 136) (side : Bool) :
  (semBTagLink (semBTagPosition i side), semBTagSide (semBTagPosition i side)) = (i, side)
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_scatter

`docs/research/future-version/lean/refine/AspisSemBTensorScatter.lean:16` — local emitted-source helper refinement.

Proves the native 43-coordinate scatter succeeds and computes the exact sums into 26 pattern outputs.

```lean
AspisRefine.Semantic.semB_tensor_scatter (scratch : Slice aspis_core.field.QM31) (s : Selectors)
  (a : Std.Array aspis_core.field.QM31 26#usize) (coordinate : Usize) (hs : 103 ≤ (↑scratch).length)
  (ca : ∀ (j : Fin ↑26#usize), CanonQM31 (arrayAt a j)) (cs : ∀ (j : Fin (↑scratch).length), CanonQM31 (↑scratch)[↑j])
  (cl : ∀ (j : Fin ↑16#usize), CanonQM31 (arrayAt s.low j)) :
  ∃ out,
    finish_selector_tensor_basis_loop1 scratch s a coordinate = Result.ok out ∧
      (∀ (j : Fin ↑26#usize), CanonQM31 (arrayAt out j)) ∧
        ∀ (j : Fin ↑26#usize),
          absQM31 (arrayAt out j) =
            absQM31 (arrayAt a j) + semBRange (semBTensorPatternTerm scratch s j) (↑coordinate) 43
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.

## AspisRefine.Semantic.semB_tensor_weight_sum

`docs/research/future-version/lean/refine/AspisSemBTensorWeightSum.lean:13` — mathematical/model helper.

Proves symbolic weight-coordinate regrouping of the proved scratch invariant.

```lean
AspisRefine.Semantic.semB_tensor_weight_sum (scratch : Slice aspis_core.field.QM31) (s : Selectors) (index : ℕ)
  (variant : R0P.Variant) (g : Fin 4)
  (hs : ∀ (c : Fin 30), semBScratchAbs scratch (30 + ↑c) = semBTensorSuffix s index variant 0 (30 + ↑c)) :
  semBTensorWeightGroup scratch s g =
    ∑ p,
      if (semBGroupKey (semBEndpointGroup p.1 p.2)).1 = g then
        absQM31 (arrayAt s.high (semBEndpointHigh p.1 p.2)) * R0P.copyLinkWeight (semBModelLink p.1) index variant *
          absQM31 (arrayAt s.low (semBGroupKey (semBEndpointGroup p.1 p.2)).2)
      else 0
```

Axioms: `propext, Classical.choice, Quot.sound`.

No composed verifier/spend-security or release-artifact security bound; caller field canonicality and the named contract, when present, remain premises.
