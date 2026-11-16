# Round 22 statements and hypothesis audit

All results below are mathematical/model results. None is an emitted-code refinement,
a deployed execution, full-trace completeness, or model accepted-run theorem.
No external contract or external axiom is used. Final audits are in
[P3-JOIN-R22-AXIOMS.json](P3-JOIN-R22-AXIOMS.json).

## Definitions and common scope

`HonestSpend.Data` holds only M31 asset/key/salt/owner data and three existing
32-byte subtypes. `explicitData` fills those data with zero; no key is generated
or used outside the model. `witness` has input value 2, output 1, change 1,
an all-left path with zero siblings, and a `singleOutputPair` input leaf.
`seed` constructs its anchor by `merkleRoot`, its nullifier by `nullifierHash`,
and its output change commitment by `noteCommitment`. `HonestAppend.finish`
constructs the append root and the required carried frontier from `pathPrefix`.
These hash/path terms are not evaluated. `HonestPublic.common/wire/bytes`
retain all corrected pool/domain/destination bytes; `protocolPublic` uses the
existing `SelectedTranscriptParams.publicStatement`, with its proven framing
bound and normal tag 2. All these definitions are transparent source data.

`HonestSumcheck.polys` is a noncomputable mathematical polynomial choice
recursing on the dimension, using only previous challenges. `IndDeg` says
that the current partial Boolean sum has a degree-bounded polynomial and
that every challenge restriction has the same property. It contains no
acceptance/boundary/transition/check proposition. `HonestSemanticSumcheck.degree`
discharges that algebraic premise for the existing `virtualPolyZ` and
`maskClaimsR0`, by the existing mask-degree theorem. The constructed initial
claim is the actual Boolean sum, **not yet the protocol mask claim**.
`putValues A` overwrites the low eleven columns in explicitly named value
rows, leaving other entries from arbitrary A. It is only a value-family
region; it is not the promised complete trace.

## Complete premise audit

- Append helpers are generic in `K [Field K] [DecidableEq K]`. `hi` and `hf`
  assert equality of index and snapshot-frontier data; the consumer supplies
  both by reflexivity. `finish_binding.hp` is the output-pair shape, discharged
  by reflexivity for the constructed withdrawal. It does not assume append
  binding, acceptance or a semantic endpoint.
- Spend/Public results take only `d : Data`; `explicit_spend` and
  `explicit_public_spend` have no arguments. Existing bytes32 subtype fields
  carry byte lengths only. No cryptographic, decoder, chronological-tree,
  noncollision or runtime premise is added. `LiteralProtocol.relation` is
  exactly `∃ p, parsePublic pub.pubBytes = some p ∧ Rspend p w`; it is
  independent of D. The universal-D accepted-run target remains unchanged.
- Generic sumcheck results use `K [Field K]`, dimensions/degree/data G,
  structural algebraic `hd : IndDeg d n G`, arbitrary alpha/beta and, for
  causality only, equality of the challenge prefixes `hprefix`. No accept
  proposition is a premise. The semantic specialization has no hd premise:
  its only inputs are field/subfield/PackBasis data, transport permutation,
  public, trace, pre-challenges, eta, alpha/beta and (causality only) hprefix.
  Existing PackBasis specifies algebraic field-basis data, not validity or
  acceptance. It is not constructed here for a full run.
- Value-region results use `K [Field K]` and arbitrary A/public data.
  `preserves_high.hc` selects a column outside the overwritten region;
  `range_rows.hb` selects one of the three fixed range rows and is discharged
  pointwise by the existing `value_holds_rows_iff` in `value_holds`. Neither
  assumes any family Holds. The actual residuals include both padding checks.

The generic algebra/codec preconditions are local helper obligations, not new
premises of `model_accepted_run`. Field typeclasses are the existing model
algebra, and all concrete spend data use its actual M31 field. No structure
carrying a desired proof was introduced.

## Full theorem statements

The namespace, section variables and common scope are stated for each file;
the statements are copied from the compiled sources. Each claim has the scope
above; the file descriptions state what it does and does not establish.

### AspisHonestAppend

Namespace `AspisRefine.HonestAppend`; section scope `{K : Type} [Field K] [DecidableEq K]`.

Index/frontier extensionality and forward append binding only; no valid spend or tree chronology.

[AspisHonestAppend.lean:10](../lean/refine/AspisHonestAppend.lean:10)

```lean
theorem step_congr (p q : Public K) (hi : p.nextPairIndex = q.nextPairIndex)
    (hf : p.snapshotFrontier = q.snapshotFrontier) (level : Fin 20) (cur : Digest K) :
    AppendPath.step p level cur = AppendPath.step q level cur
```

[AspisHonestAppend.lean:15](../lean/refine/AspisHonestAppend.lean:15)

```lean
theorem pathPrefix_congr (p q : Public K) (hi : p.nextPairIndex = q.nextPairIndex)
    (hf : p.snapshotFrontier = q.snapshotFrontier) (leaf : Digest K) (n : Nat) :
    AppendPath.pathPrefix p leaf n = AppendPath.pathPrefix q leaf n
```

[AspisHonestAppend.lean:34](../lean/refine/AspisHonestAppend.lean:34)

```lean
theorem finish_binding (p : Public K) (pair : Digest K)
    (hp : SpendRelation.outputPair p = some pair) :
    SpendRelation.AppendBinding (finish p pair)
```

### AspisHonestSpend

Namespace `AspisRefine.HonestSpend`; section scope `M31 := AspisV8R15.ExactTowerBase.M31Exact`.

Canonical withdrawal, actual input relation, append binding and complete Rspend from data. No full semantic trace, source or deployed run.

[AspisHonestSpend.lean:65](../lean/refine/AspisHonestSpend.lean:65)

```lean
theorem public_canonical (d : Data) : PublicOptionShape.canonical (statement d)
```

[AspisHonestSpend.lean:70](../lean/refine/AspisHonestSpend.lean:70)

```lean
theorem input_relation (d : Data) :
    InputWitnessCore.Relation (statement d) ((witness d).inputValue.val : M31)
      (witness d).sk (witness d).salt (witness d).path (witness d).pair
```

[AspisHonestSpend.lean:81](../lean/refine/AspisHonestSpend.lean:81)

```lean
theorem public_append (d : Data) : SpendRelation.AppendBinding (statement d)
```

[AspisHonestSpend.lean:85](../lean/refine/AspisHonestSpend.lean:85)

```lean
theorem honest_public_spend (d : Data) : SpendRelation.Rspend (statement d) (witness d)
```

[AspisHonestSpend.lean:92](../lean/refine/AspisHonestSpend.lean:92)

```lean
theorem output_pair_valid (d : Data) : (singleOutputPair (change d)).Valid
```

[AspisHonestSpend.lean:108](../lean/refine/AspisHonestSpend.lean:108)

```lean
theorem explicit_spend : SpendRelation.Rspend (statement explicitData) (witness explicitData)
```

### AspisHonestPublic

Namespace `AspisRefine.HonestPublic`; section scope `open AspisR1; open HonestSpend`.

Corrected public codec round trip, byte count, transcript public and literal spend relation. No stored proof or verifier acceptance.

[AspisHonestPublic.lean:28](../lean/refine/AspisHonestPublic.lean:28)

```lean
theorem toPublic_wire (d : Data) : SemanticPublicWire.toPublic (wire d) = statement d
```

[AspisHonestPublic.lean:32](../lean/refine/AspisHonestPublic.lean:32)

```lean
theorem parse_bytes (d : Data) :
    SemanticPublicWire.parsePublic (bytes d) = some (statement d)
```

[AspisHonestPublic.lean:38](../lean/refine/AspisHonestPublic.lean:38)

```lean
theorem bytes_length (d : Data) : (bytes d).length = 1524
```

[AspisHonestPublic.lean:47](../lean/refine/AspisHonestPublic.lean:47)

```lean
theorem protocolPublic_bytes (d : Data) : (protocolPublic d).pubBytes = bytes d
```

[AspisHonestPublic.lean:49](../lean/refine/AspisHonestPublic.lean:49)

```lean
theorem protocolPublic_tag (d : Data) : (protocolPublic d).tag = 2
```

[AspisHonestPublic.lean:53](../lean/refine/AspisHonestPublic.lean:53)

```lean
theorem honest_public_spend (d : Data) :
    SemanticPublicWire.parsePublic (protocolPublic d).pubBytes = some (statement d) ∧
      SpendRelation.Rspend (statement d) (witness d)
```

[AspisHonestPublic.lean:58](../lean/refine/AspisHonestPublic.lean:58)

```lean
theorem protocol_relation (d : Data) : LiteralProtocol.relation (protocolPublic d) (witness d)
```

[AspisHonestPublic.lean:62](../lean/refine/AspisHonestPublic.lean:62)

```lean
theorem explicit_public_spend :
    LiteralProtocol.relation (protocolPublic explicitData) (witness explicitData)
```

### AspisHonestSumcheck

Namespace `AspisRefine.HonestSumcheck`; section scope `{K : Type} [Field K]; open R0P.Sumcheck Polynomial`.

Forward recursive sumcheck for the correct sum and prefix causality. Mathematical choice, not an efficient prover or a model run.

[AspisHonestSumcheck.lean:17](../lean/refine/AspisHonestSumcheck.lean:17)

```lean
theorem roundPoly_degree (d n : Nat) (G : (Fin (n+1) → K) → K)
    (hd : IndDeg d (n+1) G) : (roundPoly d n G hd).natDegree ≤ d
```

[AspisHonestSumcheck.lean:21](../lean/refine/AspisHonestSumcheck.lean:21)

```lean
theorem roundPoly_eval (d n : Nat) (G : (Fin (n+1) → K) → K)
    (hd : IndDeg d (n+1) G) (x : K) :
    (roundPoly d n G hd).eval x = bsum n (fun v => G (Fin.cons x v))
```

[AspisHonestSumcheck.lean:34](../lean/refine/AspisHonestSumcheck.lean:34)

```lean
theorem honest_accept (d n : Nat) (G : (Fin n → K) → K)
    (hd : IndDeg d n G) (alpha : Fin n → K) :
    accept d n G (bsum n G) (polys d n G hd alpha) alpha
```

[AspisHonestSumcheck.lean:49](../lean/refine/AspisHonestSumcheck.lean:49)

```lean
theorem polys_causal (d n : Nat) (G : (Fin n → K) → K)
    (hd : IndDeg d n G) (alpha beta : Fin n → K) (i : Fin n)
    (hprefix : ∀ j : Fin n, j.val < i.val → alpha j = beta j) :
    polys d n G hd alpha i = polys d n G hd beta i
```

### AspisHonestSemanticSumcheck

Namespace `AspisRefine.HonestSemanticSumcheck`; section scope `{K : Type} [Field K] {F : Subfield K}; open R0P R0P.SemSource R0P.Mask R0P.Sumcheck`.

Existing-mask degree discharged and correct-sum completeness/causality, plus exact outstanding total identity. Does not prove originalTotal = 0 or actual mask-claim equality.

[AspisHonestSemanticSumcheck.lean:15](../lean/refine/AspisHonestSemanticSumcheck.lean:15)

```lean
theorem degree (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024) (pub : Public K)
    (t : Trace K) (pre : Fin 14 → K) (eta : K) :
    IndDeg 27 10 (virtualPolyZ (maskClaimsR0 B) pi pub B t pre eta)
```

[AspisHonestSemanticSumcheck.lean:27](../lean/refine/AspisHonestSemanticSumcheck.lean:27)

```lean
theorem honest_semantic_sumcheck (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024)
    (pub : Public K) (t : Trace K) (pre : Fin 14 → K) (eta : K) (alpha : Fin 10 → K) :
    accept 27 10 (virtualPolyZ (maskClaimsR0 B) pi pub B t pre eta)
      (bsum 10 (virtualPolyZ (maskClaimsR0 B) pi pub B t pre eta))
      (polys B pi pub t pre eta alpha) alpha
```

[AspisHonestSemanticSumcheck.lean:34](../lean/refine/AspisHonestSemanticSumcheck.lean:34)

```lean
theorem semantic_polys_causal (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024)
    (pub : Public K) (t : Trace K) (pre : Fin 14 → K) (eta : K)
    (alpha beta : Fin 10 → K) (i : Fin 10)
    (hprefix : ∀ j : Fin 10, j.val < i.val → alpha j = beta j) :
    polys B pi pub t pre eta alpha i = polys B pi pub t pre eta beta i
```

[AspisHonestSemanticSumcheck.lean:43](../lean/refine/AspisHonestSemanticSumcheck.lean:43)

```lean
theorem honest_initial_sum (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024)
    (pub : Public K) (t : Trace K) (pre : Fin 14 → K) (eta : K) :
    bsum 10 (virtualPolyZ (maskClaimsR0 B) pi pub B t pre eta) =
      maskTotal (maskClaimsR0 B) pi t + eta * originalTotal pub B t pre
```

### AspisHonestValueTrace

Namespace `AspisRefine.HonestValueTrace`; section scope `{K : Type} [Field K]; open R0P`.

Constructed value-region Holds including padding/conservation and values 2,1,1. Does not prove other families or that later overwrites preserve these cells.

[AspisHonestValueTrace.lean:29](../lean/refine/AspisHonestValueTrace.lean:29)

```lean
theorem preserves_high (A : Trace K) (c : Fin 29) (b : Fin 1024) (hc : 11 ≤ c.val) :
    putValues A c b = A c b
```

[AspisHonestValueTrace.lean:33](../lean/refine/AspisHonestValueTrace.lean:33)

```lean
theorem range_rows (A : Trace K) (b : Fin 1024)
    (hb : b = 1008 ∨ b = 1010 ∨ b = 1012) :
    ∀ r ∈ valueRange (rowOpenings (putValues A) b), r = 0
```

[AspisHonestValueTrace.lean:48](../lean/refine/AspisHonestValueTrace.lean:48)

```lean
theorem value_holds (pub : Public K) (A : Trace K) :
    Holds valueFamily pub (putValues A)
```

[AspisHonestValueTrace.lean:56](../lean/refine/AspisHonestValueTrace.lean:56)

```lean
theorem assigned_values (A : Trace K) :
    putValues A 10 1008 = 2 ∧ putValues A 10 1010 = 1 ∧ putValues A 10 1012 = 1
```
