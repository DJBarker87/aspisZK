# Round 3 complete theorem statements

## AspisSamplerCanonical.lean:8 — bind_ok_inv

```lean
theorem bind_ok_inv {α β : Type} (p : Result α) (f : α → Result β) (b : β)
    (h : Aeneas.Std.bind p f = .ok b) : ∃ a, p = .ok a ∧ f a = .ok b
```

## AspisSamplerCanonical.lean:16 — scalar_sample_canonical

```lean
theorem scalar_sample_canonical (b : DigestBytes) (nz : Bool) :
    ∃ q, (if nz then sampler.gamma_sample b else sampler.ordinary_sample b) = .ok q ∧ CanonE q
```

## AspisSamplerCanonical.lean:27 — qm31_sample_canonical

```lean
theorem qm31_sample_canonical (b : DigestBytes) :
    CanonQM31 (SamplerValues.raw4 (SamplerValues.digits4 b))
```

## AspisSamplerCanonical.lean:39 — scalar_canonical

```lean
theorem scalar_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (t : transcript.Transcript H) (row : U8) (payload : Slice U8) (nz : Bool)
    (q : aspis_core.field.wide_exact.WideExact) (t' : transcript.Transcript H)
    (h : transcript.Transcript.scalar D t row payload nz = .ok (q,t')) : CanonE q
```

## AspisSamplerCanonical.lean:55 — scalar_k_canonical

```lean
theorem scalar_k_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (t : transcript.Transcript H) (row : U8) (payload : Slice U8)
    (q : aspis_core.field.QM31) (t' : transcript.Transcript H)
    (h : transcript.Transcript.scalar_k D t row payload = .ok (q,t')) : CanonQM31 q
```

## AspisPreparedSamplerFacts.lean:7 — second_alpha_canonical

```lean
theorem second_alpha_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (t : transcript.Transcript H) (v : verifier.View)
    (q : aspis_core.field.wide_exact.WideExact) (t' : transcript.Transcript H)
    (h : verifier.second_alpha D t v = .ok (q,t')) : CanonE q
```

## AspisPreparedSamplerFacts.lean:26 — prepared_end_canonical

```lean
theorem prepared_end_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (v : verifier.View) (t : transcript.Transcript H) (row : U8)
    (g k a0 a1 : aspis_core.field.wide_exact.WideExact)
    (cg : CanonE g) (ck : CanonE k) (c0 : CanonE a0) (c1 : CanonE a1)
    (s : PreparedSamples)
    (h : preparedSampleEnd D v t row g k a0 a1 = .ok (.Ok s)) :
    CanonE s.gamma ∧ CanonE s.kappa ∧ CanonE s.alpha0 ∧ CanonE s.alpha1 ∧ CanonQM31 s.rho
```

## AspisPreparedSamplerFacts.lean:45 — prepared_samples_canonical

```lean
theorem prepared_samples_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.gamma ∧ CanonE s.kappa ∧ CanonE s.alpha0 ∧ CanonE s.alpha1 ∧ CanonQM31 s.rho
```

## AspisPreparedSamplerFacts.lean:64 — SamplerFact_gamma

```lean
theorem SamplerFact_gamma {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.gamma
```

## AspisPreparedSamplerFacts.lean:69 — SamplerFact_kappa

```lean
theorem SamplerFact_kappa {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.kappa
```

## AspisPreparedSamplerFacts.lean:74 — SamplerFact_alpha0

```lean
theorem SamplerFact_alpha0 {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.alpha0
```

## AspisPreparedSamplerFacts.lean:79 — SamplerFact_alpha1

```lean
theorem SamplerFact_alpha1 {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.alpha1
```

## AspisPreparedSamplerFacts.lean:84 — SamplerFact_rho

```lean
theorem SamplerFact_rho {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonQM31 s.rho
```

## AspisPreparedCanonicalRefine.lean:8 — prepared_new_refines_canonical

```lean
theorem prepared_new_refines_canonical (H : Oracle) (sem : r1_semantic.Verified Unit)
    (hsem : CanonSem sem) (v : verifier.View) (ys : Fin 29 → WideExact)
    (hlen : 928 ≤ v.y1.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (fieldChunk v.y1 l.val)) = some (ys l))
    (hinactive : CanonE v.inactive)
    (scratch : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    (do let r ← verifier.Prepared.new (dig H) sem v () scratch; preparedObserve r) =
      (do let r ← preparedSamples (dig H) sem v ()
          .ok (match r with | .Err e => .Err e | .Ok s => .Ok (preparedModelValue sem v ys s)))
```
