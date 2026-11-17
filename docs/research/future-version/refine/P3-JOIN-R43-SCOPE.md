# Round 43 scope and premise audit

The one deliverable is `AspisRefine.PinnedArithmetic.pinned_input_final_product_of_recorded` in `AspisPinnedFinalProduct.lean`: `AspisAcceptance.FinalCheck` on the input returned by the unchanged first-33 reader for the pinned recorded proof. It is a recorded-input model-reader certificate. It is not an emitted-verifier acceptance, source-to-model refinement for arbitrary proofs, or composed security theorem.

**Out of scope:** `FinalPartR33` and the `ModelAccepts` assembly. F1B remains **MEASURED, not proved**. Its unchanged measurement receipt is `P3-JOIN-R35-F1B.json`, attempt `F1B-program-1`, table SHA-256 `cc5f575e8a9ba98daa634ca42a6b2b128ae5e224c0dfe3d7a57ac138611e0453`. That execution was not rerun.

The sole experiment condition is the brief-authorized `RecordedAgreement H`:

```lean
∀ p ∈ AspisRefine.Pinned.recordedPairs, H p.1 = p.2
```

`AspisPinnedManifest.lean:7` defines it through `PinnedProgramAgreement.Agrees` (`AspisPinnedProgramAgreement.lean:10`). `D` and `E` are arbitrary parameters. No acceptance, semantic-equation, residual, final-product, word-width, sampler-contract, or external-library-contract hypothesis is retained. No model definition, Rust source, emitted Lean, Aeneas library, or security target was changed.

## Local mathematical premises and their concrete discharge

- `product_mul`, `product_add`, `product_sub`: one operation equality. Concrete consumers supply an eight-limb `first_muladd_remainders` certificate. Each remainder is a small closed integer computation; no tower recurrence is evaluated.
- `product_power`: a named predecessor power and one multiplication. Every concrete predecessor is a previous `ProductNode...Value` theorem; rho's base is attached by `ProductRhoWord`. Powers are never normalized as whole concrete expressions.
- `product_inverse`: a product-one equation. Both concrete circle denominators have bounded multiplication certificates giving that equation. No concrete field inverse is evaluated.
- Zero/one/power-zero cells: named applications of `product_zero_left`, `product_zero_right`, `product_one_left`, `product_one_right`, `zero_mul`, `mul_zero`, or `pow_zero`; see `P3-JOIN-R43-EXCEPTIONS.json`.
- `product_segment`: bounds on a finite index. All segment bounds are proved by `omega` for concrete indices from 0 through 64. Every step consumes a named predecessor. `ProductGroup...Tail64` uses `product_segment_empty`. These are structural proof bounds, not caller or experiment assumptions.
- Scalar/digit, point, circle, and query shape lemmas: ordinary mathematical `Field`/`Ring`/`Monoid` structures, instantiated with the unchanged concrete towers. Finite index projections and conditionals are simplified separately. Local operator-opacity attributes control elaboration only; they declare no constants or axioms and change no definitions.
- `product_parts_context`: equality of the ten semantic coordinates used by the unchanged weight model. The final reader join discharges it with `terminal_common_challenges_of_recorded` and `ProductAlphaAt`.
- `ProductPartsShape` and `ProductRelationValue`: the two circle-coordinate equalities. `pinned_product_circles_of_recorded` discharges them at the actual common view, using the recorded row-25/26 observations. `product_ordinary26_of_recorded` is a causal transcript projection under the same `RecordedAgreement H`.
- `product_circle_coordinates`: the parameter's nonzero imaginary part. `ProductParameter0Outside` and `ProductParameter1Outside` prove it from their concrete coordinates. The sampler's total fallback definition is unchanged; the actual recorded parameters take its nonzero branch.
- `pinned_product_circles_of_recorded`: a successful common-view read. The final product theorem supplies it from the unchanged `pinned_matching_read_of_recorded` result.
- `product_selected_parameters`: projections of the existing `SelectedOpeningData.data` constructor. Its parameters are not assumptions about acceptance. The final join uses the actual matching-read equality to establish the input's final word, kappa, alpha0, and alpha1.
- The rho projection comes from the same `pinned_source_input_of_recorded` witness and the unchanged `pinned_rho_tail_of_recorded`, not a separate arbitrary input.

Every new theorem's complete source statement, file/line, classification, establishment, and limits are listed in `P3-JOIN-R43-STATEMENTS.md`. All local premises above are either ordinary mathematical interfaces or are discharged in the concrete consumer. No structure, class, or contract was introduced to carry the final check.

## Symbolic construction

The unchanged `literal_read_relW_eq_optimized` theorem reduces the relation weight to its seven existing mathematical components. The inactive component uses named 64-entry segment sums, finite mask columns, and four independent low-row contractions. Point factors use named carry/coordinate/factor predecessors. The two circle inverses use product-one certificates. The query extension uses the existing six-factor basis theorem and the accepted `SecondGeometry...X2` certificates; it does not evaluate stored-domain group powers. The accepted final-message fold and six-round final claim are reused by receipt.

The final product is obtained by rewriting these independently certified factors into the unchanged `FinalCheck` definition. Neither `FinalPartR33` nor `ModelAccepts` is assembled. The theorem does not establish F1B or transfer a probability/extraction theorem to the emitted verifier.

Status: target not yet established.
