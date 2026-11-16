# Round 24 statements and hypothesis audit

All results below are mathematical/model construction results. None is an emitted-source refinement, ModelAccepts, a pinned SHA/proof witness, or a security/release result. The target model_accepted_run and its decoder quantifier are unchanged. No new external axiom/contract or PlatformWord64 hypothesis is used.

## AspisHonestCoefficientDescent

Generic model algebra. Field K and finite K; coefficient descent additionally has an explicit finite subfield S and a degree/cardinality bound. The function-closure premise says only that G maps subfield-valued vectors into S. IndDeg is the existing independent degree predicate. Prefix challenge membership is explicit. No acceptance or semantic checks are premises.

Scope limit for every declaration in this module: No semantic instance, serialized run, oracle or acceptance event is proved by these generic helpers.

Source section parameters and abbreviations (inherited where Lean uses them):

```lean
variable {K : Type} [Field K] [Fintype K]
```

### `AspisRefine.HonestCoefficientDescent.coefficients_mem`

`lean/refine/AspisHonestCoefficientDescent.lean:16`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem coefficients_mem (S : Subfield K) [Fintype S] (p : K[X])
    (small : p.natDegree < Fintype.card S)
    (values : ∀ x : S, p.eval x.val ∈ S) : ∀ j, p.coeff j ∈ S
```

### `AspisRefine.HonestCoefficientDescent.bsum_mem`

`lean/refine/AspisHonestCoefficientDescent.lean:41`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem bsum_mem (S : Subfield K) (n : Nat) (G : (Fin n → K) → K)
    (closed : ∀ v, (∀ i, v i ∈ S) → G v ∈ S) : bsum n G ∈ S
```

### `AspisRefine.HonestCoefficientDescent.polys_degree`

`lean/refine/AspisHonestCoefficientDescent.lean:56`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem polys_degree (d n : Nat) (G : (Fin n → K) → K)
    (hd : IndDeg d n G) (alpha : Fin n → K) (i : Fin n) :
    (HonestSumcheck.polys d n G hd alpha i).natDegree ≤ d
```

### `AspisRefine.HonestCoefficientDescent.polys_coeff_mem`

`lean/refine/AspisHonestCoefficientDescent.lean:68`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem polys_coeff_mem (S : Subfield K) [Fintype S] (d n : Nat)
    (small : d < Fintype.card S) (G : (Fin n → K) → K)
    (hd : IndDeg d n G)
    (closed : ∀ v, (∀ i, v i ∈ S) → G v ∈ S)
    (alpha : Fin n → K) (ha : ∀ i, alpha i ∈ S) :
    ∀ i j, (HonestSumcheck.polys d n G hd alpha i).coeff j ∈ S
```

## AspisHonestPolynomialCodec

Exact wide-field codec algebra. Polynomial degree and zero imaginary coefficient conditions are explicit helper domains; honest_polynomial obtains them from independent function closure and low challenges through coefficient descent. low_card uses only the symbolic QM31 cardinality theorem and a small characteristic inequality.

Scope limit for every declaration in this module: No arbitrary semantic-function closure or full verifier acceptance is asserted.

### `AspisRefine.HonestPolynomialCodec.low_mem_iff`

`lean/refine/AspisHonestPolynomialCodec.lean:19`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem low_mem_iff (x : WideExact) : x ∈ lowField ↔ x.im = 0
```

### `AspisRefine.HonestPolynomialCodec.low_card`

`lean/refine/AspisHonestPolynomialCodec.lean:26`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem low_card : 27 < Fintype.card lowField
```

### `AspisRefine.HonestPolynomialCodec.polynomial_coefficients`

`lean/refine/AspisHonestPolynomialCodec.lean:34`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem polynomial_coefficients (p : WideExact[X]) (hd : p.natDegree ≤ 27)
    (hp : ∀ j, (p.coeff j).im = 0) : polynomial (coefficients p hp) = p
```

### `AspisRefine.HonestPolynomialCodec.serialized_readback`

`lean/refine/AspisHonestPolynomialCodec.lean:41`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem serialized_readback (p : WideExact[X]) (hd : p.natDegree ≤ 27)
    (hp : ∀ j, (p.coeff j).im = 0) :
    (decodeCoefficients (encodeCoefficients (coefficients p hp))).map polynomial = some p
```

### `AspisRefine.HonestPolynomialCodec.honest_polynomial`

`lean/refine/AspisHonestPolynomialCodec.lean:56`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem honest_polynomial (n : Nat) (G : (Fin n → WideExact) → WideExact)
    (hd : R0P.Sumcheck.IndDeg 27 n G)
    (closed : ∀ v, (∀ i, v i ∈ lowField) → G v ∈ lowField)
    (alpha : Fin n → WideExact) (ha : ∀ i, alpha i ∈ lowField) (i : Fin n) :
    polynomial (honestCoefficients n G hd closed alpha ha i) =
      HonestSumcheck.polys 27 n G hd alpha i
```

## AspisHonestMaskSubfield

Generic field/subfield closure helpers. Arguments are a subfield, packing basis with its two generators in that subfield, typed trace values and typed evaluation coordinates. eta_zero_closed fixes eta=0 explicitly and imposes no property on the public input or prefix.

Scope limit for every declaration in this module: No claim that all semantic families hold, no arbitrary-eta descent, and no realization by an oracle.

Source section parameters and abbreviations (inherited where Lean uses them):

```lean
variable {K : Type} [Field K] {F : Subfield K}
```

### `AspisRefine.HonestMaskSubfield.eqWeight_mem`

`lean/refine/AspisHonestMaskSubfield.lean:16`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem eqWeight_mem (S : Subfield K) (p : Fin 10 → K)
    (hp : ∀ i, p i ∈ S) (r : Fin 1024) : eqWeight p r ∈ S
```

### `AspisRefine.HonestMaskSubfield.honest0_mem`

`lean/refine/AspisHonestMaskSubfield.lean:25`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem honest0_mem (S : Subfield K) (t : Trace K) (ht : ∀ c r, t c r ∈ S)
    (alpha : Fin 10 → K) (ha : ∀ i, alpha i ∈ S) (c : Fin 29) :
    honestClaims t alpha 0 c ∈ S
```

### `AspisRefine.HonestMaskSubfield.maskLinear_mem`

`lean/refine/AspisHonestMaskSubfield.lean:33`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem maskLinear_mem (S : Subfield K) (family : Nat)
    (alpha : Fin 10 → K) (ha : ∀ i, alpha i ∈ S) : maskLinear family alpha ∈ S
```

### `AspisRefine.HonestMaskSubfield.towerBasis_mem`

`lean/refine/AspisHonestMaskSubfield.lean:40`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem towerBasis_mem (S : Subfield K) (B : PackBasis F)
    (hi : B.i ∈ S) (hu : B.u ∈ S) (j : Fin 4) : towerBasis B j ∈ S
```

### `AspisRefine.HonestMaskSubfield.maskValue_mem`

`lean/refine/AspisHonestMaskSubfield.lean:49`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem maskValue_mem (S : Subfield K) (B : PackBasis F)
    (hi : B.i ∈ S) (hu : B.u ∈ S)
    (c1 : Fin 16 → K) (hc1 : ∀ i, c1 i ∈ S)
    (m : Fin 10 → K) (hm : ∀ i, m i ∈ S) (g : K) (hg : g ∈ S)
    (alpha : Fin 10 → K) (ha : ∀ i, alpha i ∈ S) :
    maskValue B c1 m g alpha ∈ S
```

### `AspisRefine.HonestMaskSubfield.libra_mem`

`lean/refine/AspisHonestMaskSubfield.lean:69`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem libra_mem (S : Subfield K) (m : Fin 1024 → K) (hm : ∀ i, m i ∈ S)
    (alpha : Fin 10 → K) (ha : ∀ i, alpha i ∈ S) : libraTail m alpha ∈ S
```

### `AspisRefine.HonestMaskSubfield.eta_zero_closed`

`lean/refine/AspisHonestMaskSubfield.lean:79`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem eta_zero_closed (S : Subfield K) (B : PackBasis F)
    (hi : B.i ∈ S) (hu : B.u ∈ S) (pi : Fin 1024 ≃ Fin 1024)
    (pub : Public K) (t : Trace K) (ht : ∀ c r, t c r ∈ S) (pre : Fin 14 → K)
    (alpha : Fin 10 → K) (ha : ∀ i, alpha i ∈ S) :
    virtualPolyZ (maskClaimsR0 B) pi pub B t pre 0 alpha ∈ S
```

## AspisHonestSemanticSerialization

Generic forward sumcheck codec. Section parameters G, IndDeg 27 10 G, independent function closure, alpha and low-field alpha membership are included in every theorem that uses them. The initial claim is constructed as the Boolean sum; there is no assumed claim or acceptance. Root/recovery callback/challenges are data.

Scope limit for every declaration in this module: The semantic specialization is discharged in SelectedSerialized; this generic file alone does not instantiate a model run.

Source section parameters and abbreviations (inherited where Lean uses them):

```lean
variable (G : (Fin 10 → WideExact) → WideExact) (hd : IndDeg 27 10 G)
    (closed : ∀ v, (∀ i, v i ∈ lowField) → G v ∈ lowField)
    (alpha : Fin 10 → WideExact) (ha : ∀ i, alpha i ∈ lowField)
```

### `AspisRefine.HonestSemanticSerialization.payload_claim`

`lean/refine/AspisHonestSemanticSerialization.lean:30`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem payload_claim (root : State) :
    SemanticPayloadView.claimAt14 (payloads G hd closed alpha ha root) = bsum 10 G
```

### `AspisRefine.HonestSemanticSerialization.payload_coeff`

`lean/refine/AspisHonestSemanticSerialization.lean:34`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem payload_coeff (root : State) (i : Fin 10) :
    SemanticPayloadView.coeffAt (payloads G hd closed alpha ha root) i =
      honestCoefficients 10 G hd closed alpha ha i
```

### `AspisRefine.HonestSemanticSerialization.polynomials_read`

`lean/refine/AspisHonestSemanticSerialization.lean:41`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem polynomials_read (root : State)
    (recover : State → SemanticPayloadView.InitialWord × SemanticPayloadView.InitialWord)
    (ch : Fin 25 → WideExact) :
    R0P.Mask.semPolysZ (SemanticPayloadView.rounds recover
      (payloads G hd closed alpha ha root) ch) =
      some (HonestSumcheck.polys 27 10 G hd alpha)
```

### `AspisRefine.HonestSemanticSerialization.serialized_sumcheck`

`lean/refine/AspisHonestSemanticSerialization.lean:54`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem serialized_sumcheck (root : State) :
    accept 27 10 G (SemanticPayloadView.claimAt14 (payloads G hd closed alpha ha root))
      (fun i => polynomial (SemanticPayloadView.coeffAt
        (payloads G hd closed alpha ha root) i)) alpha
```

## AspisHonestSelectedSerialized

Concrete selected-mask instance. Packing basis is ConcretePackBasis.basis; trace cells and alpha are LowWide data. All degree and function-closure conditions are proved internally. Public/prefix, permutation, C1/C2 metadata and states are data. theta=mu=eta=0 are explicit selected values. No validity/check/acceptance hypothesis.

Scope limit for every declaration in this module: Not arbitrary-challenge completeness, a matching C2 commitment or full stored input, nor transcript/oracle consistency. compact_read reads the supplied challenge vector; the final run must bind it to challenges and the actual H.

Source section parameters and abbreviations (inherited where Lean uses them):

```lean
abbrev B := ConcretePackBasis.basis
```

### `AspisRefine.HonestSelectedSerialized.selected_challenges`

`lean/refine/AspisHonestSelectedSerialized.lean:27`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem selected_challenges (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) :
    challenges lam chi zc alpha 2 = 0 ∧ challenges lam chi zc alpha 13 = 0 ∧
      challenges lam chi zc alpha 14 = 0
```

### `AspisRefine.HonestSelectedSerialized.alpha_challenges`

`lean/refine/AspisHonestSelectedSerialized.lean:33`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem alpha_challenges (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) (j : Fin 10) :
    challenges lam chi zc alpha ⟨15+j.val, by omega⟩ = (alpha j).val
```

### `AspisRefine.HonestSelectedSerialized.closed`

`lean/refine/AspisHonestSelectedSerialized.lean:46`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem closed (pi : Fin 1024 ≃ Fin 1024) (pub : Public WideExact)
    (t : Fin 29 → Fin 1024 → LowWide) (lam chi : WideExact) (zc : Fin 10 → WideExact) :
    ∀ v, (∀ i, v i ∈ lowField) → G pi pub t lam chi zc v ∈ lowField
```

### `AspisRefine.HonestSelectedSerialized.degree`

`lean/refine/AspisHonestSelectedSerialized.lean:55`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
def degree (pi : Fin 1024 ≃ Fin 1024) (pub : Public WideExact)
    (t : Fin 29 → Fin 1024 → LowWide) (lam chi : WideExact) (zc : Fin 10 → WideExact) :
    IndDeg 27 10 (G pi pub t lam chi zc)
```

### `AspisRefine.HonestSelectedSerialized.claim_is_mask`

`lean/refine/AspisHonestSelectedSerialized.lean:67`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem claim_is_mask (pi : Fin 1024 ≃ Fin 1024) (pub : Public WideExact)
    (t : Fin 29 → Fin 1024 → LowWide) (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) (root : State) :
    SemanticPayloadView.claimAt14 (payloads pi pub t lam chi zc alpha root) =
      maskTotal (maskClaimsR0 B) pi (trace t)
```

### `AspisRefine.HonestSelectedSerialized.selected_serialized_sumcheck`

`lean/refine/AspisHonestSelectedSerialized.lean:79`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem selected_serialized_sumcheck (pi : Fin 1024 ≃ Fin 1024) (pub : Public WideExact)
    (t : Fin 29 → Fin 1024 → LowWide) (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) (root : State) :
    accept 27 10 (G pi pub t lam chi zc) (maskTotal (maskClaimsR0 B) pi (trace t))
      (fun i => polynomial (SemanticPayloadView.coeffAt
        (payloads pi pub t lam chi zc alpha root) i)) (fun i => (alpha i).val)
```

### `AspisRefine.HonestSelectedSerialized.compact_read`

`lean/refine/AspisHonestSelectedSerialized.lean:89`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem compact_read (pi : Fin 1024 ≃ Fin 1024) (pub : Public WideExact)
    (t : Fin 29 → Fin 1024 → LowWide) (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) (semanticRoot initialRoot : State)
    (a : Fin 116 → LowWide) (b : Fin 29 → LowWide)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → WideExact) (states : Fin 25 → State) :
    HonestCompactReadback.readCompact (algebraMap QM31Exact WideExact)
      (HonestCompactAssembly.storedSemantic (payloads pi pub t lam chi zc alpha semanticRoot) a b)
      initialRoot c1 c2 ch states = some (SemanticPayloadView.pairs
        (fun _ => LiteralSemanticPrefix.c2Pair (algebraMap QM31Exact WideExact) c2)
        (payloads pi pub t lam chi zc alpha semanticRoot) ch)
```

## AspisHonestHashChain

Generic field, initial state and rate-8 chunks are data; finite block indices give only the named trace support. Chosen results use HonestSpend.Data with no validity/nonzero/hash premise. Permutations remain irreducible.

Scope limit for every declaration in this module: Linked copies are proved inside each chain. Owner/note/nullifier chains are not yet placed together in the production copy registry or the linked membership trace.

Source section parameters and abbreviations (inherited where Lean uses them):

```lean
variable {K : Type} [Field K]
attribute [local irreducible] poseidonPermutation poseidonTransition
```

### `AspisRefine.HonestHashChain.initial_read`

`lean/refine/AspisHonestHashChain.lean:31`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem initial_read (initial : Fin 16 → K) (chunks : Nat → Digest K) (block : Fin 57) :
    poseidonState (trace initial chunks) block 0 = states initial chunks block.val
```

### `AspisRefine.HonestHashChain.absorption_read`

`lean/refine/AspisHonestHashChain.lean:40`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem absorption_read (initial : Fin 16 → K) (chunks : Nat → Digest K) (block : Fin 57) :
    poseidonState (trace initial chunks) block 12 =
      fun l => if h : l.val < 8 then chunks block.val ⟨l.val,h⟩ else 0
```

### `AspisRefine.HonestHashChain.absorbed_input`

`lean/refine/AspisHonestHashChain.lean:48`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem absorbed_input (initial : Fin 16 → K) (chunks : Nat → Digest K) (block : Fin 57) :
    poseidonAbsorbedInput (trace initial chunks) block =
      absorb (states initial chunks block.val) (chunks block.val)
```

### `AspisRefine.HonestHashChain.output`

`lean/refine/AspisHonestHashChain.lean:62`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem output (pub : Public K) (initial : Fin 16 → K) (chunks : Nat → Digest K)
    (block : Fin 57) :
    poseidonState (trace initial chunks) block 11 = states initial chunks (block.val+1)
```

### `AspisRefine.HonestHashChain.output_copy`

`lean/refine/AspisHonestHashChain.lean:71`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem output_copy (pub : Public K) (initial : Fin 16 → K) (chunks : Nat → Digest K)
    (block : Fin 56) :
    poseidonState (trace initial chunks) (block.castLE (by omega)) 11 =
      poseidonState (trace initial chunks) ⟨block.val+1, by omega⟩ 0
```

### `AspisRefine.HonestHashChain.owner_output`

`lean/refine/AspisHonestHashChain.lean:79`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem owner_output (pub : Public K) (sk : Digest K) :
    digestOf (poseidonState (trace (spongeInit 0x4153_0001 8) (fun _ => sk)) 0 11) =
      ownerKey sk
```

### `AspisRefine.HonestHashChain.note_output`

`lean/refine/AspisHonestHashChain.lean:92`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem note_output (pub : Public K) (pk : Digest K) (value asset : K) (salt : Digest K) :
    digestOf (poseidonState
      (trace (spongeInit 0x4153_0003 18) (noteChunks pk value asset salt)) 2 11) =
      noteCommitment pk value asset salt
```

### `AspisRefine.HonestHashChain.nullifier_output`

`lean/refine/AspisHonestHashChain.lean:99`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem nullifier_output (pub : Public K) (sk salt : Digest K) :
    digestOf (poseidonState
      (trace (spongeInit 0x4153_0002 16) (fun n => if n = 0 then sk else salt)) 1 11) =
      nullifierHash sk salt
```

### `AspisRefine.HonestHashChain.chosen_input_output`

`lean/refine/AspisHonestHashChain.lean:107`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem chosen_input_output (d : HonestSpend.Data) :
    digestOf (poseidonState
      (trace (spongeInit 0x4153_0003 18)
        (noteChunks (ownerKey d.sk) 2 d.asset d.salt)) 2 11) =
      HonestSpend.inputCommitment d
```

### `AspisRefine.HonestHashChain.chosen_nullifier_output`

`lean/refine/AspisHonestHashChain.lean:115`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem chosen_nullifier_output (d : HonestSpend.Data) :
    digestOf (poseidonState
      (trace (spongeInit 0x4153_0002 16) (fun n => if n = 0 then d.sk else d.salt)) 1 11) =
      (HonestSpend.statement d).nullifier
```

## AspisHonestNodeTrace

Generic field and arbitrary trace/left/right digest data. The sole helper domain is ScheduleNode block.val for the block being refined. Actual schedule and Poseidon fill are used.

Scope limit for every declaration in this module: No authentication, complete public-digest family, copy balance, occupancy or accepted run follows from this local node constructor.

Source section parameters and abbreviations (inherited where Lean uses them):

```lean
variable {K : Type} [Field K]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition
```

### `AspisRefine.HonestNodeTrace.initial_read`

`lean/refine/AspisHonestNodeTrace.lean:33`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem initial_read (pub : Public K) (A : Trace K) (left right : Fin 57 → Digest K)
    (block : Fin 57) (hn : ScheduleNode block.val) :
    poseidonState (trace pub A left right) block 0 = initial (right block)
```

### `AspisRefine.HonestNodeTrace.absorption_read`

`lean/refine/AspisHonestNodeTrace.lean:45`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem absorption_read (pub : Public K) (A : Trace K) (left right : Fin 57 → Digest K)
    (block : Fin 57) (hn : ScheduleNode block.val) :
    poseidonState (trace pub A left right) block 12 =
      fun l => if h : l.val < 8 then left block ⟨l.val,h⟩ else 0
```

### `AspisRefine.HonestNodeTrace.absorbed_input`

`lean/refine/AspisHonestNodeTrace.lean:60`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem absorbed_input (pub : Public K) (A : Trace K) (left right : Fin 57 → Digest K)
    (block : Fin 57) (hn : ScheduleNode block.val) :
    poseidonAbsorbedInput (trace pub A left right) block =
      fun l => if h : l.val < 8 then left block ⟨l.val,h⟩
        else if l.val = 15 then right block 7 - (1051521018 : K)
        else right block ⟨l.val-8, by omega⟩
```

### `AspisRefine.HonestNodeTrace.output`

`lean/refine/AspisHonestNodeTrace.lean:78`

Full source statement (with the section parameters above); what it establishes is exactly the conclusion shown. All hypotheses are explicit data/type assumptions or the independent helper domains identified above. The per-module scope limit applies.

```lean
theorem output (pub : Public K) (A : Trace K) (left right : Fin 57 → Digest K)
    (block : Fin 57) (hn : ScheduleNode block.val) :
    digestOf (poseidonState (trace pub A left right) block 11) =
      nodeCompress (left block) (right block)
```

Each source hash and its clean final attempt are in P3-JOIN-R24-FINAL.json; all final axioms are in P3-JOIN-R24-AXIOMS.json. Failed attempts remain in COMPILES and are excluded from final audits.

Status: target not yet established.
