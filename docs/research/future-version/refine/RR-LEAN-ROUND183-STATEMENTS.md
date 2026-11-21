# Round 183 theorem statements

All declarations are mathematical or operational model theorems. They do not refine the real program. The identification of the original interleaved product with the two-root boundary is not delivered; see RR-LEAN-ROUND183-RECORD.md.

## `capture_lazy`

Capturing a program changes only the observation, not the oracle law (model theorem, local helper).

Location: `lean/refine/AspisRR183Reference.lean:17`.

```lean
theorem capture_lazy {O : Type} (p : Program Bytes State O) (t : Table Bytes State)
    (score : View Bytes State (View Bytes State O) → ℚ) :
    lazyMean (Round87.capture p) t score = lazyMean p t (fun r => score (r.1,r))
```

## `referenceAt`

Definition: full-guard hit probability of the capped public reference at the completion K = complete t H; the right side of round 182 domination as a function of H.

Location: `lean/refine/AspisRR183Reference.lean:27`.

```lean
def referenceAt {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat) (H : Bytes → State) : ℚ :=
  let t := Round174.stagedTable coins salt labels
  let K := complete t H
  let seeds := Round168.decodeCoins coins
  lazyMean (Round182.budgetReference Q W [] (Round182.publicSuffix post (Round181.actualRoots seeds K)))
    (Round181.publicBackground K (Round181.actualRoots seeds K))
    (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧
      Round181.fullDanger seeds K labels input then (1:ℚ) else 0)
```

## `viewReference`

Definition: the reference score of an honest-pair view, taken at a completion realizing the view (choice). No claim that the realizer is unique; realizer independence is open.

Location: `lean/refine/AspisRR183Reference.lean:41`.

```lean
def viewReference {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (v : View Bytes State (Reply × Reply)) : ℚ :=
  if h : ∃ H, eval (complete (Round174.stagedTable coins salt labels) H)
      (Round174.honestPair (Round168.expand (Round168.decodeCoins coins))) = v
  then referenceAt coins salt labels post Q W h.choose else 0
```

## `suffixScore`

Definition: terminal clean-window score of the original suffix run after a honest-pair view, with the cache that view leaves behind.

Location: `lean/refine/AspisRR183Reference.lean:51`.

```lean
def suffixScore {O : Type} (coins : Fin Round168.coinCount)
    (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O) (iv : State) (Q : Nat)
    (t : Table Bytes State) (v : View Bytes State (Reply × Reply)) : ℚ :=
  lazyMean (post v.2.1 v.2.2) (Round167.cacheWrites v.1 t)
    (Round181.cleanTerminalScore labels iv Q v.1)
```

## `suffix_score_at`

Round 182 staged_terminal_capped_reference restated at the honest-pair view of a completion: pointwise domination by referenceAt (model theorem).

Location: `lean/refine/AspisRR183Reference.lean:58`.

```lean
theorem suffix_score_at {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt)
    (post : Reply → Reply → Program Bytes State O) (iv : State) (Q W : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W)
    (H : Bytes → State) :
    let t
```

## `terminal_le_view_reference`

The clean terminal score of the original interleaved phase program, for every suffix within the original first-read and distinct-window budgets, is dominated by the lazy average over the honest pair of the capped reference. Collision stays inside the score, no normalization (model theorem).

Location: `lean/refine/AspisRR183Reference.lean:93`.

```lean
theorem terminal_le_view_reference {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt)
    (post : Reply → Reply → Program Bytes State O) (iv : State) (Q W : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W) :
    lazyMean (phaseProgram coins salt (fun l r => Round87.capture (post l r)))
      (Round174.stagedTable coins salt labels) (cleanSuffixScore labels iv Q) ≤
    lazyMean (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))
      (Round174.stagedTable coins salt labels) (viewReference coins salt labels post Q W)
```

## `ViewReferenceTarget`

Definition (Prop, assumed nowhere): the averaged honest-pair lazy law of the view reference is within the three-term bound. The one remaining statement of this reduction.

Location: `lean/refine/AspisRR183Reference.lean:143`.

```lean
def ViewReferenceTarget {O : Type} (post : Reply → Reply → Program Bytes State O)
    (W Q : Nat) : Prop :=
  mean (fun coins : Fin Round168.coinCount =>
    mean (fun salt : Fin Round168.Fixed.N → State =>
      if Function.Injective salt then
        mean (fun labels : Fin Round174.B → State =>
          lazyMean (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))
            (Round174.stagedTable coins salt labels) (viewReference coins salt labels post Q W))
      else 0)) ≤ threeTerm W Q
```

## `interleaved_kernel_of_view_target`

InterleavedKernelTarget follows from ViewReferenceTarget for every suffix (conditional reduction; the suffix stays universally quantified).

Location: `lean/refine/AspisRR183Reference.lean:157`.

```lean
theorem interleaved_kernel_of_view_target (O : Type) (iv : State) (W Q : Nat)
    (target : ∀ post : Reply → Reply → Program Bytes State O, ViewReferenceTarget post W Q) :
    InterleavedKernelTarget O iv W Q
```

## `SubUniform`

Definition: one coordinate of a finite private carrier has marginal law, on the points satisfying good, dominated by the uniform law on State. Single coordinate only; nothing about joint laws.

Location: `lean/refine/AspisRR183Kernel.lean:18`.

```lean
def SubUniform {X : Type} [Fintype X] (good : X → Prop) (ρ : X → State) : Prop :=
  ∀ f : State → ℚ, (∀ s, 0 ≤ f s) → mean (fun x => if good x then f (ρ x) else 0) ≤ mean f
```

## `sub_uniform_guess`

One decoded guess per query against a sub-uniform coordinate costs at most (queries)/2^256.

Location: `lean/refine/AspisRR183Kernel.lean:21`.

```lean
theorem sub_uniform_guess {X : Type} [Fintype X] [Nonempty X] (good : X → Prop) (ρ : X → State)
    (marginal : SubUniform good ρ) (qs : List Bytes) :
    mean (fun x => if good x ∧ ∃ q ∈ qs, bytes (ρ x) = Round123.seedSuffix q then (1:ℚ) else 0) ≤
      (qs.length:ℚ)/(2:ℚ)^256
```

## `abstract_guesses`

Union estimate over n coordinates with one decoded candidate per query; overlap and repeats allowed; only marginals used.

Location: `lean/refine/AspisRR183Kernel.lean:37`.

```lean
theorem abstract_guesses {X : Type} [Fintype X] [Nonempty X] (good : X → Prop) {n : Nat}
    (ρ : Fin n → X → State) (marginal : ∀ i, SubUniform good (ρ i))
    (queries : Fin n → List Bytes) (Q : Nat) (cap : ∀ i, (queries i).length ≤ Q) :
    mean (fun x => if good x ∧ ∃ i q, q ∈ queries i ∧ bytes (ρ i x) = Round123.seedSuffix q
      then (1:ℚ) else 0) ≤ (Q:ℚ)*n/(2:ℚ)^256
```

## `abstractDanger`

Definition: label windows, seed guesses and guard guesses decoded from the same query.

Location: `lean/refine/AspisRR183Kernel.lean:73`.

```lean
def abstractDanger {X : Type} {B S G : Nat} (lab : Fin B → X → State)
    (sd : Fin S → X → State) (gd : Fin G → X → State)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (x : X) (input : Bytes) : Prop :=
  (∃ j, Round56.SuppliedLabel input (lab j x)) ∨
    (∃ i, bytes (sd i x) = Round123.seedSuffix (seedDecode i input)) ∨
    ∃ g, bytes (gd g x) = Round123.seedSuffix (guardDecode g input)
```

## `abstract_fixed_windows`

Fixed-log window bound for abstract label coordinates.

Location: `lean/refine/AspisRR183Kernel.lean:82`.

```lean
theorem abstract_fixed_windows {X : Type} [Fintype X] [Nonempty X] (good : X → Prop) {B : Nat}
    (lab : Fin B → X → State) (marginal : ∀ j, SubUniform good (lab j))
    (log : List (Bytes × State)) :
    mean (fun x => if good x ∧ ∃ input answer, (input,answer) ∈ log ∧
        ∃ j, Round56.SuppliedLabel input (lab j x) then (1:ℚ) else 0) ≤
      (Round133.W (Round167.inputReads log):ℚ)*B/(2:ℚ)^256
```

## `abstract_fixed_touch`

Fixed-log touch bound for abstract secret coordinates.

Location: `lean/refine/AspisRR183Kernel.lean:127`.

```lean
theorem abstract_fixed_touch {X : Type} [Fintype X] [Nonempty X] (good : X → Prop) {n : Nat}
    (ρ : Fin n → X → State) (marginal : ∀ i, SubUniform good (ρ i))
    (decode : Fin n → Bytes → Bytes) (log : List (Bytes × State)) :
    mean (fun x => if good x ∧ ∃ input answer, (input,answer) ∈ log ∧
        ∃ i, bytes (ρ i x) = Round123.seedSuffix (decode i input) then (1:ℚ) else 0) ≤
      (log.length:ℚ)*n/(2:ℚ)^256
```

## `abstract_three_term`

Three-term estimate with issued-length and window budgets for abstract private coordinates; carries an unnormalized good indicator (model theorem).

Location: `lean/refine/AspisRR183Kernel.lean:159`.

```lean
theorem abstract_three_term {O X : Type} [Fintype X] [Nonempty X] (good : X → Prop)
    {B S G : Nat} (W Q : Nat)
    (lab : Fin B → X → State) (sd : Fin S → X → State) (gd : Fin G → X → State)
    (labMarginal : ∀ j, SubUniform good (lab j)) (sdMarginal : ∀ i, SubUniform good (sd i))
    (gdMarginal : ∀ g, SubUniform good (gd g))
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, Round133.W (Round167.inputReads (eval (complete base H) p).1) ≤ W)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun x : X => lazyMean p base (fun r =>
      if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        abstractDanger lab sd gd seedDecode guardDecode x input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256
```

## `sub_uniform_coordinate`

Satisfiability: a coordinate projection of the uniform product law is sub-uniform.

Location: `lean/refine/AspisRR183Kernel.lean:228`.

```lean
theorem sub_uniform_coordinate {n : Nat} (i : Fin n) :
    SubUniform (fun _ : Fin n → State => True) (fun x => x i)
```

## `sub_uniform_restrict`

Restricting by an indicator preserves sub-uniformity.

Location: `lean/refine/AspisRR183Kernel.lean:235`.

```lean
theorem sub_uniform_restrict {X : Type} [Fintype X] [Nonempty X] (good : X → Prop) (ρ : X → State)
    (full : SubUniform (fun _ : X => True) ρ) : SubUniform good ρ
```

## `abstract_recovers_reference`

On Fin M -> State the abstract estimate gives round 177 reference_three_term (consistency check).

Location: `lean/refine/AspisRR183Kernel.lean:245`.

```lean
theorem abstract_recovers_reference {O : Type} (M B S G W Q : Nat)
    (labels : Fin B → Fin M) (seeds : Fin S → Fin M) (guards : Fin G → Fin M)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, Round133.W (Round167.inputReads (eval (complete base H) p).1) ≤ W)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun values : Fin M → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧
        Round177.danger labels seeds guards seedDecode guardDecode values input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256
```

## `abstract_first_three_term`

Same estimate with the first-read count from the empty table and the distinct-window count (repeats test nothing new), as round 178.

Location: `lean/refine/AspisRR183PublicReference.lean:17`.

```lean
theorem abstract_first_three_term {O X : Type} [Fintype X] [Nonempty X] (good : X → Prop)
    {B S G : Nat} (W Q : Nat)
    (lab : Fin B → X → State) (sd : Fin S → X → State) (gd : Fin G → X → State)
    (labMarginal : ∀ j, SubUniform good (lab j)) (sdMarginal : ∀ i, SubUniform good (sd i))
    (gdMarginal : ∀ g, SubUniform good (gd g))
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, Round178.distinctW (eval (complete base H) p).1 ≤ W)
    (queries : ∀ H, firstReads emptyTable (eval (complete base H) p).1 ≤ Q) :
    mean (fun x : X => lazyMean p base (fun r =>
      if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        abstractDanger lab sd gd seedDecode guardDecode x input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256
```

## `abstract_budget_reference_three_term`

The capped reference has exactly the original Q and W at every completion, so the abstract three-term estimate holds for every suffix program.

Location: `lean/refine/AspisRR183PublicReference.lean:128`.

```lean
theorem abstract_budget_reference_three_term {O X : Type} [Fintype X] [Nonempty X]
    (good : X → Prop) {B S G : Nat} (W Q : Nat)
    (lab : Fin B → X → State) (sd : Fin S → X → State) (gd : Fin G → X → State)
    (labMarginal : ∀ j, SubUniform good (lab j)) (sdMarginal : ∀ i, SubUniform good (sd i))
    (gdMarginal : ∀ g, SubUniform good (gd g))
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State) :
    mean (fun x : X => lazyMean (Round182.budgetReference Q W [] p) base (fun r =>
      if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        abstractDanger lab sd gd seedDecode guardDecode x input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256
```

## `abstract_public_reference_three_term`

Roots and public cache outside, abstract private carrier inside; exactly three terms; original Q and W.

Location: `lean/refine/AspisRR183PublicReference.lean:146`.

```lean
theorem abstract_public_reference_three_term {O X : Type} [Fintype X] [Nonempty X]
    (good : X → Prop) {B S G : Nat} (W Q : Nat)
    (lab : Fin B → X → State) (sd : Fin S → X → State) (gd : Fin G → X → State)
    (labMarginal : ∀ j, SubUniform good (lab j)) (sdMarginal : ∀ i, SubUniform good (sd i))
    (gdMarginal : ∀ g, SubUniform good (gd g))
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (post : Reply → Reply → Program Bytes State O) :
    mean (fun roots : Fin 2 → State =>
      lazyMean (Round182.publicProgram roots) emptyTable (fun pub =>
        mean (fun x : X =>
          lazyMean (Round182.budgetReference Q W [] (Round182.publicSuffix post roots))
            (Round167.cacheWrites pub.1 emptyTable) (fun r =>
              if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
                abstractDanger lab sd gd seedDecode guardDecode x input then (1:ℚ) else 0)))) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256
```
