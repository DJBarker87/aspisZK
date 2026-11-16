# RR-LEAN Round 2 complete theorem statements

These are model theorems, not source refinements or concrete simulator instances.
Implicit parameters in AttemptDensity are `{U H : Type} {m : Nat}`; in Operational, `{Seed : Type}`. Definitions in the cited sources determine all carriers and recursive semantics.

## AspisRRAttemptDensity.lean:30

```lean
theorem mass_nonneg (w : U → H → Fin m → ℚ) (next : U → H → Fin m → H)
    (test : H → ℚ) (hw : ∀ u h i, 0 ≤ w u h i) (ht : ∀ h, 0 ≤ test h)
    (u : U) (n : Nat) (h : H) : 0 ≤ mass w next test u n h
```

## AspisRRAttemptDensity.lean:37

```lean
theorem augmented_mass (s e : U → H → Fin m → ℚ)
    (next : U → H → Fin m → H) (test : H → ℚ) (u : U) (n : Nat) (h : H) :
    mass (fun u h i => s u h i + e u h i) next test u n h =
      mass s next test u n h + excess s e next test u n h
```

## AspisRRAttemptDensity.lean:55

```lean
theorem whole_call (r s e : U → H → Fin m → ℚ)
    (next : U → H → Fin m → H) (test : H → ℚ) (A : ℚ)
    (hA : 0 ≤ A) (hr : ∀ u h i, 0 ≤ r u h i)
    (hs : ∀ u h i, 0 ≤ s u h i) (he : ∀ u h i, 0 ≤ e u h i)
    (ht : ∀ h, 0 ≤ test h)
    (density : ∀ u h i, r u h i ≤ A * (s u h i + e u h i))
    (u : U) (n : Nat) (h : H) :
    mass r next test u n h ≤ A^n *
      (mass s next test u n h + excess s e next test u n h)
```

## AspisRRAttemptDensity.lean:85

```lean
theorem excess_zero (s : U → H → Fin m → ℚ) (next : U → H → Fin m → H)
    (test : H → ℚ) (u : U) (n : Nat) (h : H) :
    excess s (fun _ _ _ => 0) next test u n h = 0
```

## AspisRRAttemptDensity.lean:105

```lean
theorem excess_nonneg (s e : U → H → Fin m → ℚ)
    (next : U → H → Fin m → H) (test : H → ℚ)
    (hs : ∀ u h i, 0 ≤ s u h i) (he : ∀ u h i, 0 ≤ e u h i)
    (ht : ∀ h, 0 ≤ test h) (u : U) (n : Nat) (h : H) :
    0 ≤ excess s e next test u n h
```

## AspisRRAttemptDensity.lean:124

```lean
theorem whole_call_eight (r s e : U → H → Fin m → ℚ)
    (next : U → H → Fin m → H) (E : H → Prop) (δ : ℚ)
    (hδ : δ < 1) (hr : IsKernel r) (hs : IsKernel s)
    (he : ∀ u h i, 0 ≤ e u h i)
    (density : ∀ u h i, r u h i ≤ poleFactor δ * (s u h i + e u h i))
    (u : U) (h : H) :
    Pr r next E u 8 h ≤ poleFactor δ ^ 8 *
      (Pr s next E u 8 h + excess s e next (indicator E) u 8 h)
```

## AspisRRAttemptDensity.lean:137

```lean
theorem mass_le_one (s : U → H → Fin m → ℚ)
    (next : U → H → Fin m → H) (test : H → ℚ)
    (hs : IsKernel s) (ht : ∀ h, test h ≤ 1) (u : U) (n : Nat) (h : H) :
    mass s next test u n h ≤ 1
```

## AspisRRAttemptDensity.lean:151

```lean
theorem integrate_density (r s e : Fin m → ℚ) (f : Fin m → ℚ) (A ε : ℚ)
    (hA : 0 ≤ A) (he : ∀ i, 0 ≤ e i) (hf0 : ∀ i, 0 ≤ f i)
    (hf1 : ∀ i, f i ≤ 1) (herr : ∑ i, e i ≤ ε)
    (density : ∀ i, r i ≤ A * (s i + e i)) :
    ∑ i, r i * f i ≤ A * ((∑ i, s i * f i) + ε)
```

## AspisRRAttemptDensity.lean:179

```lean
theorem whole_call_linear (r s e : U → H → Fin m → ℚ)
    (next : U → H → Fin m → H) (test : H → ℚ) (A ε : ℚ)
    (hA : 1 ≤ A) (hε : 0 ≤ ε) (hr : IsKernel r) (hs : IsKernel s)
    (he : ∀ u h i, 0 ≤ e u h i) (herr : ∀ u h, ∑ i, e u h i ≤ ε)
    (ht0 : ∀ h, 0 ≤ test h) (ht1 : ∀ h, test h ≤ 1)
    (density : ∀ u h i, r u h i ≤ A * (s u h i + e u h i))
    (u : U) (n : Nat) (h : H) :
    mass r next test u n h ≤ A^n * (mass s next test u n h + (n : ℚ)*ε)
```

## AspisRRAttemptDensity.lean:227

```lean
theorem binary_law (q : ℚ) (hq : 0 ≤ q) (hq1 : q ≤ 1) : IsKernel (binary q)
```

## AspisRRAttemptDensity.lean:236

```lean
theorem binary_bottom (q : ℚ) (n : Nat) (h : Bool) :
    mass (binary q) retainBottom (fun h => if h then 1 else 0) () n h =
      if h then q^n else 0
```

## AspisRRAttemptDensity.lean:247

```lean
theorem bottom_kernel_counterexample :
    IsKernel (binary 1) ∧ IsKernel (binary (1/2)) ∧
    (∀ u h i, binary 1 u h i ≤ (2 : ℚ) * binary (1/2) u h i) ∧
    ¬ mass (binary 1) retainBottom (fun h => if h then 1 else 0) () 8 true ≤
      2 * mass (binary (1/2)) retainBottom (fun h => if h then 1 else 0) () 8 true
```

## AspisRRAttemptDensity.lean:265

```lean
theorem bottom_single_factor_counterexample :
    (0 : ℚ) ≤ 2 * (1/2) ∧ (1 : ℚ) ≤ 2 * (1/2) ∧
    (1/2 : ℚ) + 1/2 = 1 ∧
    ¬ (1 : ℚ) ≤ 2 * (1/2)^8 ∧ (1 : ℚ) = 2^8 * (1/2)^8
```

## AspisRROperational.lean:22

```lean
theorem track_eval {O : Type} (P : Program Bytes State O) (h : History)
    (oracle : Bytes → State) :
    eval oracle (track P h) =
      let r := eval oracle P
      (r.1, (r.2, ⟨r.1.foldl (fun tab av => put tab av.1 av.2) h.table,
        h.log ++ r.1, h.replies⟩))
```

## AspisRROperational.lean:34

```lean
theorem track_erase {O R : Type} (P : Program Bytes State O) (h : History)
    (k : O → Program Bytes State R) :
    bind (track P h) (fun oh => k oh.1) = bind P k
```

## AspisRROperational.lean:83

```lean
theorem call_at_boundary (j : Nat)
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (seed : Seed) (h : History) (x : Public) (w : Witness) :
    call j j entry sim seed h x w = Prove entry seed x w ∧
    call (j+1) j entry sim seed h x w =
      Prove (fun x _ seed => sim seed x h) seed x w
```

## AspisRROperational.lean:94

```lean
theorem hybrid_zero
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (noteCoins proverCoins : Nat → Seed) (adv : Adversary)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    hybridGame 0 sample entry sim noteCoins proverCoins adv j xs hs q h =
      game sample entry noteCoins proverCoins adv j xs hs q
```

## AspisRROperational.lean:163

```lean
theorem hybrid_all (cap : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (noteCoins proverCoins : Nat → Seed) (adv : Adversary)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (budget : CallLimit cap adv j) :
    hybridGame cap sample entry sim noteCoins proverCoins adv j xs hs q h =
      allSimGame sample sim noteCoins proverCoins adv j xs hs q h
```

## AspisRROperational.lean:195

```lean
theorem call_off_boundary (j k : Nat) (hk : k ≠ j)
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (seed : Seed) (h : History) (x : Public) (w : Witness) :
    call j k entry sim seed h x w = call (j+1) k entry sim seed h x w
```

## AspisRROperational.lean:214

```lean
theorem H_zero
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (noteCoins proverCoins : Nat → Seed)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (adv : Adversary) :
    H 0 sample entry sim noteCoins proverCoins D d adv =
      experiment D d (game sample entry noteCoins proverCoins adv 0 [] [] 0)
```
