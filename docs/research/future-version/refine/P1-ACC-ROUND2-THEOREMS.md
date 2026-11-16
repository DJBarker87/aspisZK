# P1-ACC Round 2 theorem statements

These are the complete source signatures, including all input hypotheses. Definitions and hypothesis meanings are audited in the Round 2 section of P1-ACC-20261116.md. All named local invariants are discharged in the enclosing caller theorem; they are not additional assumptions of prepared_new_refines or matching_data_relation_rounds.

## `wide_semiring_instances` — AspisPolynomialInstances.lean:15

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem wide_semiring_instances : wideFieldSemiring = wideDirectSemiring
```

## `polynomial_eval_field_agrees` — AspisPolynomialInstances.lean:20

Mathematical/list identity; no source-to-model or acceptance claim. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem polynomial_eval_field_agrees (p : @Polynomial WideExact wideDirectSemiring) (x : WideExact) :
    @Polynomial.eval WideExact wideFieldSemiring x p = @Polynomial.eval WideExact wideDirectSemiring x p
```

## `boundaries_direct_eval` — AspisPolynomialInstances.lean:28

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem boundaries_direct_eval (data : BoundaryData) :
    AspisOneTx.Boundaries data ↔
      (AspisR1.TwoRoundComparison.boundary data.p1 =
        AspisR1.RoundPairing.quarter *
          @Polynomial.eval WideExact wideDirectSemiring data.alpha0 data.p0 ∧
       AspisR1.TwoRoundComparison.boundary data.p0 =
        AspisR1.RoundPairing.quarter * AspisR1.JointFunctionalBinding.claimedValue
          data.Y data.c0 data.gamma data.kappa)
```

## `prepared_sampler_rows_no_wrap` — AspisPreparedBounds.lean:7

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem prepared_sampler_rows_no_wrap :
    (U8.wrapping_add 31#u8 1#u8).val = 32 ∧
    (U8.wrapping_add 30#u8 1#u8).val = 31
```

## `second_alpha_capacity_no_wrap` — AspisPreparedBounds.lean:12

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem second_alpha_capacity_no_wrap :
    (Usize.wrapping_add 32#usize 224#usize).val = 256
```

## `array_update_at` — AspisPreparedClaim.lean:14

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem array_update_at {α : Type} {N : Usize} (a : Array α N) (i : Usize)
    (hi : i.val < N.val) (x : α) :
    Array.update a i x = .ok (Aeneas.Std.Array.set a i x)
```

## `prepared_claim_loop_refines` — AspisPreparedClaim.lean:19

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem prepared_claim_loop_refines {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (hsem : CanonSem sem)
    (bytes : Slice U8) (ys : Fin 29 → WideExact) (hlen : 928 ≤ bytes.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (fieldChunk bytes l.val)) = some (ys l))
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (hg : ∀ l, CanonE (arrayAt g l))
    (k : Array aspis_core.field.wide_exact.WideExact 7#usize) (hk : ∀ j, CanonE (arrayAt k j))
    (inactive : WideExact) (n : Nat) (i : Usize) (hi : i.val+n = 6)
    (parts : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (hp : ∀ j, CanonE (arrayAt parts j))
    (ep : ∀ j : Fin 7, j.val ≤ i.val → absE (arrayAt parts j) =
      preparedPart sem ys inactive (fun l => absE (arrayAt g l)) j) :
    ∃ z, verifier.prepared_claim_loop D {start := i,«end» := 6#usize} sem bytes g k parts = .ok (.Ok z) ∧
      CanonE z ∧ absE z = ∑ j : Fin 7, absE (arrayAt k j) *
        preparedPart sem ys inactive (fun l => absE (arrayAt g l)) j
```

## `prepared_claim_refines` — AspisPreparedClaim.lean:90

Local source-to-model value refinement; not a composed verifier or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem prepared_claim_refines {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (hsem : CanonSem sem)
    (bytes : Slice U8) (ys : Fin 29 → WideExact) (hlen : 928 ≤ bytes.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (fieldChunk bytes l.val)) = some (ys l))
    (inactive kappa : aspis_core.field.wide_exact.WideExact) (hinactive : CanonE inactive)
    (SamplerFact_kappa : CanonE kappa)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (hg : ∀ l, CanonE (arrayAt g l))
    (gamma : WideExact) (eg : ∀ l : Fin 29, absE (arrayAt g l) = gamma^l.val) :
    ∃ z, verifier.prepared_claim D sem bytes inactive g kappa = .ok (.Ok z) ∧ CanonE z ∧
      absE z = AspisR1.JointFunctionalBinding.claimedValue
        (fun p l => claimY sem ys (Usize.ofNat p.val (by scalar_tac)) l) (absE inactive) gamma (absE kappa)
```

## `prepared_dot_loop_of_run` — AspisPreparedDot.lean:32

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem prepared_dot_loop_of_run {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (bytes : Slice U8)
    (ys : Fin 29 → aspis_core.field.wide_exact.WideExact)
    (hys : ∀ l : Fin 29, weights.field bytes (Usize.ofNat l.val (by scalar_tac)) = .ok (ys l))
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (point : Usize)
    (n : Nat) (i : Usize) (hi : i.val+n = 29) (dot final : EbyKDot)
    (hrun : eDotRun dot (pairTail (fun j => if h : j < 29 then arrayAt g ⟨j,h⟩ else aspis_core.field.wide_exact.WideExact.ZERO)
      (fun j => if h : j < 29 then claimScalar sem ys point ⟨j,h⟩ else aspis_core.field.QM31.ZERO) n i.val) = .ok final) :
    verifier.prepared_claim_dot_loop D {start := i, «end» := 29#usize} sem bytes g point dot =
      (do let z ← EbyKDot.finish final; .ok (.Ok z))
```

## `pairTail_ofFn` — AspisPreparedDot.lean:105

Mathematical/list identity; no source-to-model or acceptance claim. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem pairTail_ofFn (g : Nat → aspis_core.field.wide_exact.WideExact)
    (s : Nat → aspis_core.field.QM31) (n i : Nat) :
    pairTail g s n i = List.ofFn (fun j : Fin n => (g (i+j.val),s (i+j.val)))
```

## `prepared_claim_dot_refines` — AspisPreparedDot.lean:121

Local source-to-model value refinement; not a composed verifier or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem prepared_claim_dot_refines {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (hsem : CanonSem sem)
    (bytes : Slice U8) (ys : Fin 29 → WideExact)
    (hlen : 928 ≤ bytes.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (fieldChunk bytes l.val)) = some (ys l))
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (hg : ∀ l, CanonE (arrayAt g l)) (point : Usize) :
    ∃ z, verifier.prepared_claim_dot D sem bytes g point = .ok (.Ok z) ∧ CanonE z ∧
      absE z = ∑ l : Fin 29, absE (arrayAt g l) * claimY sem ys point l
```

## `matching_data_relation_rounds` — AspisPreparedModelBridge.lean:12

Local source-to-model value refinement; not a composed verifier or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem matching_data_relation_rounds (base : ModelData)
    {H : Type} (D : aspis_core.digest.Digest32 H) (sem : r1_semantic.Verified H)
    (hsem : CanonSem sem) (v : verifier.View) (ys : Fin 29 → WideExact)
    (hlen : 928 ≤ v.y1.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (fieldChunk v.y1 l.val)) = some (ys l))
    (hinactive : CanonE v.inactive) (s : PreparedSamples)
    (SamplerFact_gamma : CanonE s.gamma) (SamplerFact_kappa : CanonE s.kappa)
    (SamplerFact_alpha0 : CanonE s.alpha0) (SamplerFact_alpha1 : CanonE s.alpha1)
    (c0 c1 : Fin 7 → WideExact)
    (hb0 : Coefficients v.round0 c0) (hb1 : Coefficients v.round1 c1) :
    ∃ g claim v0 v1,
      weights.powers 29#usize s.gamma = .ok g ∧
      verifier.prepared_claim D sem v.y1 v.inactive g s.kappa = .ok (.Ok claim) ∧
      CanonE claim ∧ CanonE v0 ∧ CanonE v1 ∧
      absE v1 = @Polynomial.eval WideExact wideFieldSemiring
        (matchingData base sem v ys s c0 c1).alpha1
        (matchingData base sem v ys s c0 c1).p1 ∧
      ((verifier.finish_relation_round v.round0 s.alpha0 claim 0#usize = .ok (.Ok v0) ∧
        verifier.finish_relation_round v.round1 s.alpha1 v0 1#usize = .ok (.Ok v1)) ↔
          AspisOneTx.Boundaries (matchingData base sem v ys s c0 c1))
```

## `matching_data_poly_boundaries` — AspisPreparedModelData.lean:40

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem matching_data_poly_boundaries (base : ModelData) {H : Type}
    (sem : r1_semantic.Verified H) (v : verifier.View) (ys : Fin 29 → WideExact)
    (s : PreparedSamples) (p0 p1 : @Polynomial WideExact wideFieldSemiring) :
    AspisOneTx.Boundaries (matchingDataPoly base sem v ys s p0 p1) ↔
      RelationBoundaries (AspisR1.TwoRoundComparison.boundary p0)
        (AspisR1.TwoRoundComparison.boundary p1)
        (@Polynomial.eval WideExact wideFieldSemiring (absE s.alpha0) p0)
        (AspisR1.JointFunctionalBinding.claimedValue
          (fun j l => claimY sem ys (Usize.ofNat j.val (by scalar_tac)) l)
          (absE v.inactive) (absE s.gamma) (absE s.kappa))
```

## `prepared_model_value_fields` — AspisPreparedModelData.lean:55

Mathematical/list identity; no source-to-model or acceptance claim. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem prepared_model_value_fields (base : ModelData) {H : Type}
    (sem : r1_semantic.Verified H) (v : verifier.View) (ys : Fin 29 → WideExact)
    (s : PreparedSamples) (c0 c1 : Fin 7 → WideExact) :
    preparedModelValue sem v ys s =
      ((matchingData base sem v ys s c0 c1).gamma,
       (matchingData base sem v ys s c0 c1).kappa,
       (matchingData base sem v ys s c0 c1).alpha0,
       (matchingData base sem v ys s c0 c1).alpha1,absQM31 s.rho,
       AspisR1.JointFunctionalBinding.claimedValue
         (matchingData base sem v ys s c0 c1).Y (matchingData base sem v ys s c0 c1).c0
         (matchingData base sem v ys s c0 c1).gamma (matchingData base sem v ys s c0 c1).kappa)
```

## `array_index_at` — AspisPreparedPowers.lean:10

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem array_index_at {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_usize a i = .ok (arrayAt a ⟨i.val,hi⟩)
```

## `array_mut_at` — AspisPreparedPowers.lean:14

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem array_mut_at {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Aeneas.Std.Array.index_mut_usize a i = .ok (arrayAt a ⟨i.val,hi⟩,Aeneas.Std.Array.set a i)
```

## `arrayAt_set` — AspisPreparedPowers.lean:19

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem arrayAt_set {α : Type} {N : Usize} (a : Array α N) (i : Usize) (x : α) (j : Fin N.val) :
    arrayAt (Aeneas.Std.Array.set a i x) j = if j.val = i.val then x else arrayAt a j
```

## `small_increment` — AspisPreparedPowers.lean:24

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem small_increment (i : Usize) (hi : i.val < 29) :
    (Usize.wrapping_add i 1#usize).val = i.val+1
```

## `powers_loop_refines` — AspisPreparedPowers.lean:34

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem powers_loop_refines (N : Usize) (hN : N.val ≤ 29)
    (x : aspis_core.field.wide_exact.WideExact) (hx : CanonE x)
    (n : Nat) (i : Usize) (hi : i.val+n = N.val)
    (out : Array aspis_core.field.wide_exact.WideExact N)
    (p : aspis_core.field.wide_exact.WideExact) (hp : CanonE p)
    (ep : absE p = absE x ^ i.val)
    (hprefix : ∀ j : Fin N.val, j.val < i.val →
      CanonE (arrayAt out j) ∧ absE (arrayAt out j) = absE x ^ j.val) :
    ∃ z, weights.powers_loop x out p i = .ok z ∧
      ∀ j : Fin N.val, CanonE (arrayAt z j) ∧ absE (arrayAt z j) = absE x ^ j.val
```

## `powers_refines` — AspisPreparedPowers.lean:83

Local source-to-model value refinement; not a composed verifier or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem powers_refines (N : Usize) (hN : N.val ≤ 29)
    (x : aspis_core.field.wide_exact.WideExact) (SamplerFact_x : CanonE x) :
    ∃ z, weights.powers N x = .ok z ∧
      ∀ j : Fin N.val, CanonE (arrayAt z j) ∧ absE (arrayAt z j) = absE x ^ j.val
```

## `small_range_next` — AspisPreparedSum.lean:16

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem small_range_next (i e : Usize) (hi : i.val < e.val) (he : e.val ≤ 29) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize {start := i, «end» := e} =
      .ok (some i,{start := Usize.wrapping_add i 1#usize, «end» := e})
```

## `prepared_sum_loop_refines` — AspisPreparedSum.lean:26

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem prepared_sum_loop_refines
    (k parts : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (hk : ∀ j, CanonE (arrayAt k j)) (hp : ∀ j, CanonE (arrayAt parts j))
    (n : Nat) (i : Usize) (hi : i.val+n = 7)
    (claim : aspis_core.field.wide_exact.WideExact) (hc : CanonE claim) :
    ∃ z, verifier.prepared_claim_sum_loop {start := i, «end» := 7#usize} k parts claim = .ok z ∧
      CanonE z ∧ absE z = absE claim + sumTail (fun j =>
        absE (arrayAtNat k aspis_core.field.wide_exact.WideExact.ZERO j) *
        absE (arrayAtNat parts aspis_core.field.wide_exact.WideExact.ZERO j)) n i.val
```

## `prepared_claim_sum_refines` — AspisPreparedSum.lean:61

Local source-to-model value refinement; not a composed verifier or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem prepared_claim_sum_refines
    (k parts : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (hk : ∀ j, CanonE (arrayAt k j)) (hp : ∀ j, CanonE (arrayAt parts j)) :
    ∃ z, verifier.prepared_claim_sum k parts = .ok z ∧ CanonE z ∧
      absE z = ∑ j : Fin 7, absE (arrayAt k j) * absE (arrayAt parts j)
```

## `bind_congr_right` — AspisPreparedValues.lean:58

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem bind_congr_right {α β : Type} (p : Result α) (f g : α → Result β)
    (h : ∀ a, f a = g a) : Aeneas.Std.bind p f = Aeneas.Std.bind p g
```

## `prepared_new_split` — AspisPreparedValues.lean:63

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem prepared_new_split {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (scratch : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    verifier.Prepared.new D sem v hash scratch = (do
      let r ← preparedSamples D sem v hash
      match r with
      | .Err e => .ok (.Err e,scratch)
      | .Ok s => preparedFinish D sem v s)
```

## `prepared_finish_refines` — AspisPreparedValues.lean:102

Local source-to-model value refinement; not a composed verifier or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem prepared_finish_refines {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (hsem : CanonSem sem) (v : verifier.View)
    (ys : Fin 29 → WideExact) (hlen : 928 ≤ v.y1.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (fieldChunk v.y1 l.val)) = some (ys l))
    (hinactive : CanonE v.inactive) (s : PreparedSamples)
    (SamplerFact_gamma : CanonE s.gamma) (SamplerFact_kappa : CanonE s.kappa)
    (SamplerFact_alpha0 : CanonE s.alpha0) (SamplerFact_alpha1 : CanonE s.alpha1)
    (SamplerFact_rho : CanonQM31 s.rho) :
    ∃ p g, preparedFinish D sem v s = .ok (.Ok p,g) ∧
      CanonE p.gamma ∧ CanonE p.kappa ∧ CanonQM31 p.rho ∧
      p.gamma = s.gamma ∧ p.kappa = s.kappa ∧ p.rho = s.rho ∧
      Array.index_usize p.alpha 0#usize = .ok s.alpha0 ∧
      Array.index_usize p.alpha 1#usize = .ok s.alpha1 ∧
      CanonE s.alpha0 ∧ CanonE s.alpha1 ∧ CanonE p.claim ∧
      absE p.claim = AspisR1.JointFunctionalBinding.claimedValue
        (fun j l => claimY sem ys (Usize.ofNat j.val (by scalar_tac)) l)
        (absE v.inactive) (absE s.gamma) (absE s.kappa) ∧
      (∀ l, CanonE (arrayAt g l) ∧ absE (arrayAt g l) = absE s.gamma ^ l.val)
```

## `bind_on_ok` — AspisPreparedValues.lean:147

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem bind_on_ok {α β : Type} (p : Result α) (f g : α → Result β)
    (h : ∀ a, p = .ok a → f a = g a) : Aeneas.Std.bind p f = Aeneas.Std.bind p g
```

## `prepared_new_refines` — AspisPreparedValues.lean:182

Local source-to-model value refinement; not a composed verifier or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem prepared_new_refines (H : Oracle) (sem : r1_semantic.Verified Unit)
    (hsem : CanonSem sem) (v : verifier.View) (ys : Fin 29 → WideExact)
    (hlen : 928 ≤ v.y1.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (fieldChunk v.y1 l.val)) = some (ys l))
    (hinactive : CanonE v.inactive)
    (SamplerFact_gamma : ∀ s, preparedSamples (dig H) sem v () = .ok (.Ok s) → CanonE s.gamma)
    (SamplerFact_kappa : ∀ s, preparedSamples (dig H) sem v () = .ok (.Ok s) → CanonE s.kappa)
    (SamplerFact_alpha0 : ∀ s, preparedSamples (dig H) sem v () = .ok (.Ok s) → CanonE s.alpha0)
    (SamplerFact_alpha1 : ∀ s, preparedSamples (dig H) sem v () = .ok (.Ok s) → CanonE s.alpha1)
    (SamplerFact_rho : ∀ s, preparedSamples (dig H) sem v () = .ok (.Ok s) → CanonQM31 s.rho)
    (scratch : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    (do let r ← verifier.Prepared.new (dig H) sem v () scratch; preparedObserve r) =
      (do let r ← preparedSamples (dig H) sem v ()
          .ok (match r with | .Err e => .Err e | .Ok s => .Ok (preparedModelValue sem v ys s)))
```

## `field_index_no_wrap` — AspisRelationBytes.lean:8

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem field_index_no_wrap (i : Usize) (hi : i.val < 29) :
    (Usize.wrapping_mul i 32#usize).val = i.val * 32 ∧
    (Usize.wrapping_add i 1#usize).val = i.val + 1 ∧
    (Usize.wrapping_mul (Usize.wrapping_add i 1#usize) 32#usize).val = (i.val+1)*32
```

## `field_read_cases` — AspisRelationBytes.lean:30

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem field_read_cases (bytes : Slice U8) (i : Usize) (hi : i.val < 29) :
    weights.field bytes i =
      if (i.val+1)*32 ≤ bytes.val.length then
        (do let r ← aspis_core.field.wide_exact.WideExact.from_le_bytes (fieldChunk bytes i.val)
            core.option.Option.unwrap r)
      else Result.fail .panic
```

## `field_read_refines` — AspisRelationBytes.lean:53

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem field_read_refines (bytes : Slice U8) (i : Usize) (hi : i.val < 29)
    (hlen : (i.val+1)*32 ≤ bytes.val.length)
    (v : AspisWideTower.WideExact)
    (hcanon : AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (fieldChunk bytes i.val)) = some v) :
    ∃ z, weights.field bytes i = .ok z ∧ CanonE z ∧ absE z = v
```

## `polynomial_loop_expands` — AspisRelationDomain.lean:17

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem polynomial_loop_expands (bytes : Slice U8) (x a : aspis_core.field.wide_exact.WideExact)
    (n : Nat) (hn : n ≤ 7) (i : Usize) (hi : i.val = n) :
    verifier.polynomial_loop bytes x a i = polynomialRun bytes x a n
```

## `polynomial_whole_domain` — AspisRelationDomain.lean:57

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem polynomial_whole_domain (bytes : Slice U8) (x : aspis_core.field.wide_exact.WideExact) :
    verifier.polynomial bytes x = polynomialRun bytes x aspis_core.field.wide_exact.WideExact.ZERO 7
```

## `finish_relation_round_whole_domain` — AspisRelationDomain.lean:64

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem finish_relation_round_whole_domain (bytes : Slice U8)
    (alpha claim : aspis_core.field.wide_exact.WideExact) (round : Usize) :
    verifier.finish_relation_round bytes alpha claim round = (do
      let b0 ← weights.field bytes 0#usize
      let b4 ← weights.field bytes 4#usize
      let lhs ← aspis_core.field.wide_exact.WideExact.add b0 b4
      let rhs ← aspis_core.field.wide_exact.WideExact.mul_m31 claim weights.QUARTER
      let mismatch ← core.cmp.PartialEq.ne.trait_default
        aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact lhs rhs
      if mismatch then .ok (.Err verifier.Error.Relation)
      else do
        let z ← polynomialRun bytes alpha aspis_core.field.wide_exact.WideExact.ZERO 7
        .ok (.Ok z))
```

## `absCM31_injective_on` — AspisRelationEquality.lean:7

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem absCM31_injective_on (x y : aspis_core.field.CM31)
    (hx : CanonCM31 x) (hy : CanonCM31 y) (h : absCM31 x = absCM31 y) : x = y
```

## `absQM31_injective_on` — AspisRelationEquality.lean:13

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem absQM31_injective_on (x y : aspis_core.field.QM31)
    (hx : CanonQM31 x) (hy : CanonQM31 y) (h : absQM31 x = absQM31 y) : x = y
```

## `absE_injective_on` — AspisRelationEquality.lean:19

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem absE_injective_on (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) (h : absE x = absE y) : x = y
```

## `cm31_eq_returns` — AspisRelationEquality.lean:25

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem cm31_eq_returns (x y : aspis_core.field.CM31) :
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq x y = .ok (decide (x = y))
```

## `qm31_eq_returns` — AspisRelationEquality.lean:33

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem qm31_eq_returns (x y : aspis_core.field.QM31) :
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq x y = .ok (decide (x = y))
```

## `wide_eq_returns` — AspisRelationEquality.lean:40

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem wide_eq_returns (x y : aspis_core.field.wide_exact.WideExact) :
    aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact.eq x y = .ok (decide (x = y))
```

## `wide_ne_refines` — AspisRelationEquality.lean:48

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem wide_ne_refines (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) :
    core.cmp.PartialEq.ne.trait_default
      aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact x y =
      .ok (decide (absE x ≠ absE y))
```

## `wide_canonical_limb` — AspisRelationFieldRefine.lean:8

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem wide_canonical_limb (x : aspis_core.field.M31) :
    ∃ z, x % aspis_core.field.P = Result.ok z ∧ CanonM31 z ∧ absM31 z = absM31 x
```

## `wide_canonical_qm31` — AspisRelationFieldRefine.lean:23

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem wide_canonical_qm31 (x : aspis_core.field.QM31) :
    ∃ z, aspis_core.field.wide_exact.canonical_qm31 x = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x
```

## `wide_new_refines` — AspisRelationFieldRefine.lean:36

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem wide_new_refines (a b : aspis_core.field.QM31) :
    ∃ z, aspis_core.field.wide_exact.WideExact.new a b = Result.ok z ∧
      CanonE z ∧ absE z = (⟨absQM31 a, absQM31 b⟩ : WideExact)
```

## `wide_from_qm31_refines` — AspisRelationFieldRefine.lean:45

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem wide_from_qm31_refines (x : aspis_core.field.QM31) :
    ∃ z, aspis_core.field.wide_exact.WideExact.from_qm31 x = Result.ok z ∧
      CanonE z ∧ absE z = algebraMap QM31Exact WideExact (absQM31 x)
```

## `wide_add_refines` — AspisRelationFieldRefine.lean:53

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem wide_add_refines (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) :
    ∃ z, aspis_core.field.wide_exact.WideExact.add x y = Result.ok z ∧
      CanonE z ∧ absE z = absE x + absE y
```

## `wide_sub_refines` — AspisRelationFieldRefine.lean:63

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem wide_sub_refines (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) :
    ∃ z, aspis_core.field.wide_exact.WideExact.sub x y = Result.ok z ∧
      CanonE z ∧ absE z = absE x - absE y
```

## `wide_mul_u_refines` — AspisRelationFieldRefine.lean:74

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem wide_mul_u_refines (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ z, aspis_core.field.wide_exact.mul_u x = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x * wideU
```

## `wide_mul_refines` — AspisRelationFieldRefine.lean:82

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem wide_mul_refines (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) :
    ∃ z, aspis_core.field.wide_exact.WideExact.mul x y = Result.ok z ∧
      CanonE z ∧ absE z = absE x * absE y
```

## `wide_mul_qm31_refines` — AspisRelationFieldRefine.lean:100

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem wide_mul_qm31_refines (x : aspis_core.field.wide_exact.WideExact)
    (y : aspis_core.field.QM31) (hx : CanonE x) :
    ∃ z, aspis_core.field.wide_exact.WideExact.mul_qm31 x y = Result.ok z ∧
      CanonE z ∧ absE z = absE x * algebraMap QM31Exact WideExact (absQM31 y)
```

## `wide_mul_m31_refines` — AspisRelationFieldRefine.lean:111

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem wide_mul_m31_refines (x : aspis_core.field.wide_exact.WideExact)
    (y : aspis_core.field.M31) (hx : CanonE x) :
    ∃ z, aspis_core.field.wide_exact.WideExact.mul_m31 x y = Result.ok z ∧
      CanonE z ∧ absE z = absE x * algebraMap QM31Exact WideExact
        (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 y)))
```

## `horner_sum` — AspisRelationPolynomial.lean:15

Mathematical/list identity; no source-to-model or acceptance claim. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem horner_sum (c : Nat → WideExact) (x a : WideExact) (n : Nat) :
    horner c x a n = a*x^n + ∑ i ∈ Finset.range n, c i*x^i
```

## `polynomial_loop_refines` — AspisRelationPolynomial.lean:28

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem polynomial_loop_refines (bytes : Slice U8) (c : Fin 7 → WideExact)
    (hbytes : Coefficients bytes c) (x a : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (ha : CanonE a) (n : Nat) (hn : n ≤ 7)
    (i : Usize) (hi : i.val = n) :
    ∃ z, verifier.polynomial_loop bytes x a i = .ok z ∧ CanonE z ∧
      absE z = horner (fun j => if h : j < 7 then c ⟨j,h⟩ else 0) (absE x) (absE a) n
```

## `polynomial_refines` — AspisRelationPolynomial.lean:68

Local source-to-model value refinement; not a composed verifier or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem polynomial_refines (bytes : Slice U8) (c : Fin 7 → WideExact)
    (hbytes : Coefficients bytes c) (alpha : aspis_core.field.wide_exact.WideExact)
    (SamplerFact_alpha : CanonE alpha) :
    ∃ z, verifier.polynomial bytes alpha = .ok z ∧ CanonE z ∧
      absE z = (AspisR1.OpeningPolynomialView.polynomial c).eval (absE alpha)
```

## `quarter_refines` — AspisRelationRound.lean:10

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem quarter_refines :
    algebraMap QM31Exact WideExact
      (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 weights.QUARTER))) =
      (AspisR1.RoundPairing.quarter : WideExact)
```

## `relation_trace_no_wrap` — AspisRelationRound.lean:28

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem relation_trace_no_wrap (round : Usize) (hr : round.val ≤ 1) :
    (Usize.wrapping_mul 3#usize round).val = 3*round.val ∧
    (Usize.wrapping_add (Usize.wrapping_mul 3#usize round) 1#usize).val = 3*round.val+1 ∧
    (Usize.wrapping_add (Usize.wrapping_mul 3#usize round) 2#usize).val = 3*round.val+2
```

## `finish_relation_round_refines` — AspisRelationRound.lean:49

Local source-to-model value refinement; not a composed verifier or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem finish_relation_round_refines (bytes : Slice U8) (c : Fin 7 → WideExact)
    (hbytes : Coefficients bytes c) (alpha claim : aspis_core.field.wide_exact.WideExact)
    (SamplerFact_alpha : CanonE alpha) (hclaim : CanonE claim) (round : Usize) :
    ∃ z, CanonE z ∧
      absE z = (AspisR1.OpeningPolynomialView.polynomial c).eval (absE alpha) ∧
      verifier.finish_relation_round bytes alpha claim round =
        .ok (if AspisR1.TwoRoundComparison.boundary (AspisR1.OpeningPolynomialView.polynomial c) =
            AspisR1.RoundPairing.quarter * absE claim then .Ok z else .Err verifier.Error.Relation)
```

## `two_relation_rounds` — AspisRelationRound.lean:78

Local source-to-model value refinement; not a composed verifier or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem two_relation_rounds (b0 b1 : Slice U8) (c0 c1 : Fin 7 → WideExact)
    (hb0 : Coefficients b0 c0) (hb1 : Coefficients b1 c1)
    (alpha0 alpha1 claim : aspis_core.field.wide_exact.WideExact)
    (SamplerFact_alpha0 : CanonE alpha0) (SamplerFact_alpha1 : CanonE alpha1)
    (hclaim : CanonE claim) :
    ∃ v0 v1, CanonE v0 ∧ CanonE v1 ∧
      absE v0 = (AspisR1.OpeningPolynomialView.polynomial c0).eval (absE alpha0) ∧
      absE v1 = (AspisR1.OpeningPolynomialView.polynomial c1).eval (absE alpha1) ∧
      (verifier.finish_relation_round b0 alpha0 claim 0#usize = .ok (.Ok v0) ↔
        AspisR1.TwoRoundComparison.boundary (AspisR1.OpeningPolynomialView.polynomial c0) =
          AspisR1.RoundPairing.quarter * absE claim) ∧
      (verifier.finish_relation_round b1 alpha1 v0 1#usize = .ok (.Ok v1) ↔
        AspisR1.TwoRoundComparison.boundary (AspisR1.OpeningPolynomialView.polynomial c1) =
          AspisR1.RoundPairing.quarter * (AspisR1.OpeningPolynomialView.polynomial c0).eval (absE alpha0))
```

## `two_relation_rounds_boundaries` — AspisRelationRound.lean:108

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem two_relation_rounds_boundaries (b0 b1 : Slice U8) (c0 c1 : Fin 7 → WideExact)
    (hb0 : Coefficients b0 c0) (hb1 : Coefficients b1 c1)
    (alpha0 alpha1 claim : aspis_core.field.wide_exact.WideExact)
    (SamplerFact_alpha0 : CanonE alpha0) (SamplerFact_alpha1 : CanonE alpha1)
    (hclaim : CanonE claim) :
    ∃ v0 v1, CanonE v0 ∧ CanonE v1 ∧
      absE v0 = (AspisR1.OpeningPolynomialView.polynomial c0).eval (absE alpha0) ∧
      absE v1 = (AspisR1.OpeningPolynomialView.polynomial c1).eval (absE alpha1) ∧
      ((verifier.finish_relation_round b0 alpha0 claim 0#usize = .ok (.Ok v0) ∧
        verifier.finish_relation_round b1 alpha1 v0 1#usize = .ok (.Ok v1)) ↔
        RelationBoundaries
          (AspisR1.TwoRoundComparison.boundary (AspisR1.OpeningPolynomialView.polynomial c0))
          (AspisR1.TwoRoundComparison.boundary (AspisR1.OpeningPolynomialView.polynomial c1))
          (absE v0) (absE claim))
```

## `clone_bytes` — AspisSecondAlpha.lean:7

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem clone_bytes (bytes : List U8) :
    Aeneas.Std.List.clone core.clone.CloneU8.clone bytes = .ok ⟨bytes,rfl⟩
```

## `extend_bytes` — AspisSecondAlpha.lean:15

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem extend_bytes (v : alloc.vec.Vec U8) (s : Slice U8)
    (h : v.length+s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s =
      .ok (alloc.vec.Vec.from (v.val++s.val) (by simpa using h))
```

## `second_alpha_refines` — AspisSecondAlpha.lean:29

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem second_alpha_refines {H : Type} (D : aspis_core.digest.Digest32 H)
    (t : transcript.Transcript H) (v : verifier.View) (hlen : v.round1.val.length ≤ 224) :
    verifier.second_alpha D t v =
      match v.variant with
      | transport.Variant.S1 => .ok (aspis_core.field.wide_exact.WideExact.ZERO,t)
      | _ => match v.folded_root with
        | none => Result.fail .panic
        | some root => transcript.Transcript.scalar D t 30#u8 (secondPayload root v.round1 hlen) false
```

## `extend_bytes_overflow` — AspisSecondAlphaDomain.lean:11

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem extend_bytes_overflow (v : alloc.vec.Vec U8) (s : Slice U8)
    (h : ¬ v.length+s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = Result.fail .panic
```

## `second_alpha_whole_domain` — AspisSecondAlphaDomain.lean:18

Local source-helper theorem; not a verifier acceptance or security theorem. The exact established claim and every hypothesis are displayed below; no stronger closure is claimed.

```lean
theorem second_alpha_whole_domain {H : Type} (D : aspis_core.digest.Digest32 H)
    (t : transcript.Transcript H) (v : verifier.View) :
    verifier.second_alpha D t v =
      match v.variant with
      | transport.Variant.S1 => .ok (aspis_core.field.wide_exact.WideExact.ZERO,t)
      | _ => match v.folded_root with
        | none => Result.fail .panic
        | some root => if h : 32+v.round1.val.length ≤ Usize.max then
            transcript.Transcript.scalar D t 30#u8 (secondPayloadAny root v.round1 h) false
          else Result.fail .panic
```
