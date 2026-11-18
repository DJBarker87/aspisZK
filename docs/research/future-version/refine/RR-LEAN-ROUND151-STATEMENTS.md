# Round 151 complete model statement inventory

Every declaration below is a MODEL theorem or finite-model helper. It establishes exactly the displayed statement; none establishes emitted-code refinement, the real program's premises, obligation 11 or 13, a join, or the endpoint. Definitions and imports in the cited sources fix all names. Every hypothesis is quantified in the signature or in the ambient binders printed for that module. The record expands the game certificate premises.

## AspisRR151Audit.lean

Source sha256: `88d3811ab77ddc13989ed70c85223a18f04ee9e2935eea0e440ff736583f9e2d`.

## AspisRR151Bounds.lean

Source sha256: `977f8e1b6f9bfed06f71edd9a24bfc9ec77fe024d5ac283ee27d7f89e7cd783b`.

Ambient binders:

```lean
variable {I A O R Z C K X L J : Type} [DecidableEq I]
variable [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
variable [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
variable [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
variable {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)] [∀ j, DecidableEq (Alph j)]
```

### placement_law

`docs/research/future-version/lean/refine/AspisRR151Bounds.lean:19`. Model scope as above.

```lean
theorem placement_law (n : Nat)
    (e : (X × ((j : J) → Alph j)) ≃ Round149.Space I A C K n)
    (f : Round149.Space I A C K n → ℚ) :
    mean (fun x => mean (fun u => f (e (x,u)))) =
      mean (fun c => mean (fun H => mean (fun u => f (c,H,u))))
```

### actual_hidden_bound

`docs/research/future-version/lean/refine/AspisRR151Bounds.lean:64`. Model scope as above.

```lean
theorem actual_hidden_bound
    (S : I → Prop) (default : A) (n P : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J) → Alph j)) ≃ Round149.Space I A C K n) (H : X → I → A)
    (g : X → ((j : J) → Alph j) → L)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → L → ((j : J) → Alph j) → Finset J)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat)
    (cert : PathCertificate S default n P pre p post det e H g actual ext coins slots windows W)
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ x u, (∑ j ∈ actual x u, (W j:ℚ)/(Fintype.card (Alph j)-(W j:ℚ))) ≤ d) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*d + Round149.mass (fun q : Round149.Space I A C K n =>
        Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1))
```

### actual_hidden_two_kind_bound

`docs/research/future-version/lean/refine/AspisRR151Bounds.lean:102`. Model scope as above.

```lean
theorem actual_hidden_two_kind_bound
    {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] [DecidableEq J₁] [DecidableEq J₂]
    (S : I → Prop) (default : A) (n P B₁ B₂ W₁ W₂ : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j)) ≃ Round149.Space I A C K n)
    (H : X → I → A) (g : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → L)
    (actual : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (ext : X → L → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (coins : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set C)
    (slots : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set Nat)
    (windows : (j : J₁ ⊕ J₂) → I → List (Alphabet A K J₁ J₂ j))
    (cert : PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (cap₁ : ∀ x u, leftCount (actual x u) ≤ B₁)
    (cap₂ : ∀ x u, rightCount (actual x u) ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      Round149.mass (fun q : Round149.Space I A C K n =>
        Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1))
```

### composed_hidden_two_kind_bound

`docs/research/future-version/lean/refine/AspisRR151Bounds.lean:131`. Model scope as above.

```lean
theorem composed_hidden_two_kind_bound
    {PA QA PK QK : Type} [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK]
    {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] [DecidableEq J₁] [DecidableEq J₂]
    (S : I → Prop) (default : A) (n P B₁ B₂ W₁ W₂ : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j)) ≃ Round149.Space I A C K n)
    (H : X → I → A) (g : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → L)
    (actual : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (ext : X → L → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (coins : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set C)
    (slots : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set Nat)
    (windows : (j : J₁ ⊕ J₂) → I → List (Alphabet A K J₁ J₂ j))
    (cert : PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (cap₁ : ∀ x u, leftCount (actual x u) ≤ B₁)
    (cap₂ : ∀ x u, rightCount (actual x u) ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K)
    (aa : PA → Round149.AnswerGraph I A C K n) (ap : QA → Round149.AnswerGraph I A C K n)
    (ka : PK → Round149.CoinGraph I A C K n) (kp : QK → Round149.CoinGraph I A C K n)
    (addressing : Round149.Addressing S default pre p aa ap ka kp) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      ((Fintype.card PA:ℚ)+(Fintype.card QA:ℚ))/Fintype.card A +
      ((Fintype.card PK:ℚ)+(Fintype.card QK:ℚ))/Fintype.card K
```

### actual_hidden_maximum_bound

`docs/research/future-version/lean/refine/AspisRR151Bounds.lean:163`. Model scope as above.

```lean
theorem actual_hidden_maximum_bound
    {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] [DecidableEq J₁] [DecidableEq J₂]
    (S : I → Prop) (default : A) (n P W₁ W₂ : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j)) ≃ Round149.Space I A C K n)
    (H : X → I → A) (g : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → L)
    (actual : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (ext : X → L → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (coins : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set C)
    (slots : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set Nat)
    (windows : (j : J₁ ⊕ J₂) → I → List (Alphabet A K J₁ J₂ j))
    (cert : PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    let B₁ := maximumInventory (fun z : X × ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) => actual z.1 z.2) true
    let B₂ := maximumInventory (fun z : X × ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) => actual z.1 z.2) false
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      Round149.mass (fun q : Round149.Space I A C K n =>
        Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1))
```

## AspisRR151Cells.lean

Source sha256: `52d08a064141802747f2ef54e7bf1f2ae1829f54b07d661480fe0a67f2731201`.

Ambient binders:

```lean
variable {J : Type} [Fintype J] [DecidableEq J] {A : J → Type}
variable [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
```

### cell_key

`docs/research/future-version/lean/refine/AspisRR151Cells.lean:18`. Model scope as above.

```lean
theorem cell_key (s : ((j : J) → A j) → Finset J) (c : Cells s) (v : (j : J) → A j) :
    Cell s (representative s c) v ↔ Quotient.mk (cellSetoid s) v = c
```

### mean_sum

`docs/research/future-version/lean/refine/AspisRR151Cells.lean:28`. Model scope as above.

```lean
theorem mean_sum {T L : Type} [Fintype T] [Fintype L] (f : L → T → ℚ) :
    mean (fun t => ∑ l, f l t) = ∑ l, mean (f l)
```

### disintegration

`docs/research/future-version/lean/refine/AspisRR151Cells.lean:34`. Model scope as above.

```lean
theorem disintegration (s : ((j : J) → A j) → Finset J) (stable : Stable s)
    (f : ((j : J) → A j) → ℚ) :
    mean f = ∑ c : Cells s, cellWeight s c *
      mean (fun z => f ((cellEquiv s stable (representative s c)) z).val)
```

### weights_sum

`docs/research/future-version/lean/refine/AspisRR151Cells.lean:47`. Model scope as above.

```lean
theorem weights_sum (s : ((j : J) → A j) → Finset J) (stable : Stable s) :
    ∑ c : Cells s, cellWeight s c = 1
```

### coordinate_mean

`docs/research/future-version/lean/refine/AspisRR151Cells.lean:53`. Model scope as above.

```lean
theorem coordinate_mean (j : J) (f : A j → ℚ) :
    mean (fun v : (j : J) → A j => f (v j)) = mean f
```

### coordinate_window

`docs/research/future-version/lean/refine/AspisRR151Cells.lean:60`. Model scope as above.

```lean
theorem coordinate_window [∀ j, DecidableEq (A j)] (j : J) (qs : List (A j))
    (W : Nat) (budget : qs.length ≤ W) (range : W < Fintype.card (A j)) :
    mean (fun v : (j : J) → A j => if v j ∈ qs then (1:ℚ) else 0) ≤
      (W:ℚ)/(Fintype.card (A j)-(W:ℚ))
```

### cell_window_bound

`docs/research/future-version/lean/refine/AspisRR151Cells.lean:70`. Model scope as above.

```lean
theorem cell_window_bound [∀ j, DecidableEq (A j)] {L I O : Type}
    (g : ((j : J) → A j) → L) (l : L)
    (actual s : ((j : J) → A j) → Finset J) (stable : Stable s)
    (agree : ∀ v, g v = l → s v = actual v)
    (safe : ((j : J) → A j) → Prop) (obs : ((j : J) → A j) → O)
    (blind : ∀ v w, g v = l → g w = l → Cell s v w → safe v → safe w → obs v = obs w)
    (log : O → List I) (windows : (j : J) → I → List (A j)) (W : J → Nat)
    (budget : ∀ v j, ((log (obs v)).flatMap (windows j)).length ≤ W j)
    (range : ∀ j, W j < Fintype.card (A j))
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ v, (∑ j ∈ actual v, (W j:ℚ)/(Fintype.card (A j)-(W j:ℚ))) ≤ d)
    (u : (j : J) → A j) :
    mean (fun z => let v
```

### selected_windows

`docs/research/future-version/lean/refine/AspisRR151Cells.lean:141`. Model scope as above.

```lean
theorem selected_windows [∀ j, DecidableEq (A j)] {L I O : Type}
    (g : ((j : J) → A j) → L) (P : Nat) (count : (classes g).card ≤ P)
    (actual : ((j : J) → A j) → Finset J)
    (ext : L → ((j : J) → A j) → Finset J)
    (stable : ∀ l, Stable (ext l)) (agree : ∀ u, ext (g u) u = actual u)
    (safe : ((j : J) → A j) → Prop) (obs : ((j : J) → A j) → O)
    (blind : ∀ u v, g u = g v → Cell (ext (g u)) u v → safe u → safe v → obs u = obs v)
    (log : O → List I) (windows : (j : J) → I → List (A j)) (W : J → Nat)
    (budget : ∀ u j, ((log (obs u)).flatMap (windows j)).length ≤ W j)
    (range : ∀ j, W j < Fintype.card (A j))
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ u, (∑ j ∈ actual u, (W j:ℚ)/(Fintype.card (A j)-(W j:ℚ))) ≤ d) :
    mean (fun u => if safe u ∧ ∃ j ∈ actual u,
      u j ∈ (log (obs u)).flatMap (windows j) then (1:ℚ) else 0) ≤ (P:ℚ)*d
```

## AspisRR151Constant.lean

Source sha256: `3789e4fc3255e7da66016041df33c12470324ff6849b430a7c4aac7172553e73`.

### block_window_map

`docs/research/future-version/lean/refine/AspisRR151Constant.lean:22`. Model scope as above.

```lean
theorem block_window_map {A K J₁ J₂ I : Type}
    (v : (j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) (wa : I → List A) (wk : I → List K) (i : I)
    (h : (∃ j, (blockEquiv v).1 j ∈ wa i) ∨ (∃ j, (blockEquiv v).2 j ∈ wk i)) :
    ∃ j, v j ∈ kindWindows wa wk j i
```

### constant_certificate

`docs/research/future-version/lean/refine/AspisRR151Constant.lean:33`. Model scope as above.

```lean
theorem constant_certificate {I A O R Z C K X J : Type} [DecidableEq I]
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)] [∀ j, DecidableEq (Alph j)]
    (S : I → Prop) (default : A) (n : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (bounded : ∀ c, Round146.Bounded n (p c))
    (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
    (coverage : ∀ c h, Coverage S det (p c) h)
    (e : (X × ((j : J) → Alph j)) ≃ Round149.Space I A C K n) (H : X → I → A)
    (baseline : ∀ x u, (e (x,u)).2.1 = H x)
    (coins : Set C) (slots : Set Nat)
    (split : ∀ x u v, Round141.SameRest coins slots (e (x,u)).1 (e (x,v)).1
      (Round141.extend default (e (x,u)).2.2) (Round141.extend default (e (x,v)).2.2))
    (ao : ∀ x, Round148.AddressOnlyOffAlias coins slots S (H x) p)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat)
    (mapCarrier : ∀ x u i, Round139.Hidden S det
      (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).2
      (Round139.freshCache S (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).1) i →
      ∃ j, u j ∈ windows j i)
    (budget : ∀ x u j, ((eval (Round139.programmed det
      (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).2 (H x))
      (post (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).2
        (eval (H x) pre).2)).1.flatMap (fun r => windows j r.1)).length ≤ W j)
    (range : ∀ j, W j < Fintype.card (Alph j)) :
    PathCertificate S default n 1 pre p post det e H (fun _ _ => ())
      (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ)
      (fun _ _ => coins) (fun _ _ => slots) windows W
```

## AspisRR151FragmentMass.lean

Source sha256: `71feefcc699d9a822ee0e27b655b36e025795a731a638f776947d8c35376481e`.

### cached_score

`docs/research/future-version/lean/refine/AspisRR151FragmentMass.lean:13`. Model scope as above.

```lean
theorem cached_score (joint : Bool) (H : I → A) (c : Fin 2 → A) (u : Nat → A) :
    Round146.score (HiddenEvent S det) (Round146.cachedGame S H u pre (honest joint c) post) =
      if u 0 ≠ target joint (c 1) ∧ u 1 = 0 then (1:ℚ) else 0
```

### tape_mass

`docs/research/future-version/lean/refine/AspisRR151FragmentMass.lean:29`. Model scope as above.

```lean
theorem tape_mass (joint : Bool) (H : I → A) (c : Fin 2 → A) :
    mean (fun u : Fin 3 → A => Round146.score (HiddenEvent S det)
      (Round146.cachedGame S H (Round141.extend 0 u) pre (honest joint c) post)) = 3/16
```

### actual_mass

`docs/research/future-version/lean/refine/AspisRR151FragmentMass.lean:48`. Model scope as above.

```lean
theorem actual_mass (joint : Bool) : mean (fun c : Fin 2 → A => mean (fun H : I → A =>
    Round146.score (HiddenEvent S det) (Round146.actual H pre (honest joint c) post))) = 3/16
```

### bad_mass

`docs/research/future-version/lean/refine/AspisRR151FragmentMass.lean:55`. Model scope as above.

```lean
theorem bad_mass (joint : Bool) : Round149.mass (fun x : Round149.Space I A (Fin 2) A 3 =>
    Round146.Bad S x.2.1 (Round141.extend 0 x.2.2) pre (honest joint x.1)) = 0
```

### evaluated

`docs/research/future-version/lean/refine/AspisRR151FragmentMass.lean:65`. Model scope as above.

```lean
theorem evaluated (joint : Bool) :
    PathCertificate S (0:A) 3 2 pre (honest joint) post det e Prod.fst
      (g joint) (actual joint) ext coins (slots joint) windows (widths 1 0) ∧
    Round149.Addressing S (0:A) pre (honest joint) emptyAnswers emptyAnswers emptyCoins emptyCoins ∧
    (∀ x u, leftCount (actual joint x u) = 1 ∧ rightCount (actual joint x u) = 1) ∧
    mean (fun c : Fin 2 → A => mean (fun H : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual H pre (honest joint c) post))) = 3/16 ∧
    (1*1/(4-1):ℚ) = 1/3 ∧ (0*1/(4-0):ℚ) = 0 ∧
    (2*(1/3+0):ℚ) = 2/3 ∧ ((0+0)/4:ℚ) = 0 ∧ ((0+0)/4:ℚ) = 0 ∧ (3/16:ℚ) ≤ 2/3
```

## AspisRR151Fragments.lean

Source sha256: `eb67f98bef3408a2d83b7271c898e96544be5b82968d18145fd97da53ed59c4b`.

### run_formula

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:31`. Model scope as above.

```lean
theorem run_formula (joint : Bool) (H : I → A) (c : Fin 2 → A) (u : Nat → A) :
    run S H u (honest joint c) = if u 0 = target joint (c 1) then
      ([(source (c 0),u 0)],some (false,c 1)) else
      ([(source (c 0),u 0),(saltSource (c 0),u 1),(leaf (c 1) (u 1),u 2)],some (true,c 1))
```

### safe

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:38`. Model scope as above.

```lean
theorem safe (joint : Bool) (H : I → A) (c : Fin 2 → A) (u : Nat → A) :
    ¬Round146.Alias S H u (honest joint c)
```

### no_pre

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:43`. Model scope as above.

```lean
theorem no_pre (joint : Bool) (H : I → A) (c : Fin 2 → A) (u : Nat → A) :
    ¬Round146.PreAny (Round139.cache (eval H pre).1) S H u (honest joint c)
```

### valid

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:48`. Model scope as above.

```lean
theorem valid (joint : Bool) (c : Fin 2 → A) : Round146.Valid (honest joint c) (fun _ => False)
```

### bounded

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:51`. Model scope as above.

```lean
theorem bounded (joint : Bool) (c : Fin 2 → A) : Round146.Bounded 3 (honest joint c)
```

### coverage

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:54`. Model scope as above.

```lean
theorem coverage (joint : Bool) (c : Fin 2 → A) (H : I → A) : Coverage S det (honest joint c) H
```

### stable

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:80`. Model scope as above.

```lean
theorem stable (x : X) (l : Bool) : Stable (ext x l)
```

### agree

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:81`. Model scope as above.

```lean
theorem agree (joint : Bool) (x : X) (u : Sample) : ext x (g joint x u) u = actual joint x u
```

### sizes

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:83`. Model scope as above.

```lean
theorem sizes (joint : Bool) (x : X) (u : Sample) :
    leftCount (actual joint x u) = 1 ∧ rightCount (actual joint x u) = 1
```

### count

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:86`. Model scope as above.

```lean
theorem count (joint : Bool) (x : X) : (Round150.classes (g joint x)).card ≤ 2
```

### split

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:89`. Model scope as above.

```lean
theorem split (joint : Bool) (x : X) (u v : Sample)
    (rest : ∀ j, j ∉ actual joint x u → v j = u j) :
    Round141.SameRest (coins x u) (slots joint x u) (ci x u) (ci x v) (ti x u) (ti x v)
```

### shape_formula

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:112`. Model scope as above.

```lean
theorem shape_formula (joint : Bool) (H : I → A) (c : Fin 2 → A) (u : Nat → A) :
    Round150.pathShape S H u (honest joint c) = if u 0 = target joint (c 1) then
      (1,[Round146.Mode.renew]) else (3,[.renew,.renew,.renew])
```

### address_only

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:118`. Model scope as above.

```lean
theorem address_only (joint : Bool) : AddressOnly coins (slots joint) ci ti (g joint) S Prod.fst (honest joint)
```

### window_map

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:146`. Model scope as above.

```lean
theorem window_map (joint : Bool) (x : X) (u : Sample) (i : I)
    (hi : Round139.Hidden S det (run S x.1 (ti x u) (honest joint (ci x u))).2
      (Round139.freshCache S (run S x.1 (ti x u) (honest joint (ci x u))).1) i) :
    ∃ j ∈ actual joint x u, u j ∈ windows j i
```

### budget

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:164`. Model scope as above.

```lean
theorem budget (joint : Bool) (x : X) (u : Sample) (j : J) :
    ((eval (Round139.programmed det (run S x.1 (ti x u) (honest joint (ci x u))).2 x.1)
      (post (run S x.1 (ti x u) (honest joint (ci x u))).2 (eval x.1 pre).2)).1.flatMap
      (fun r => windows j r.1)).length ≤ widths 1 0 j
```

### addressing

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:174`. Model scope as above.

```lean
theorem addressing (joint : Bool) : Round149.Addressing S (0:A) pre (honest joint)
    emptyAnswers emptyAnswers emptyCoins emptyCoins
```

### joint_satisfier

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:180`. Model scope as above.

```lean
theorem joint_satisfier (joint : Bool) : PathCertificate S (0:A) 3 2 pre (honest joint) post det e Prod.fst
    (g joint) (actual joint) ext coins (slots joint) windows (widths 1 0)
```

### bound_instance

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:186`. Model scope as above.

```lean
theorem bound_instance (joint : Bool) : mean (fun c : Fin 2 → A => mean (fun H : I → A =>
    Round146.score (HiddenEvent S det) (Round146.actual H pre (honest joint c) post))) ≤ 2/3
```

### jointly_dependent

`docs/research/future-version/lean/refine/AspisRR151Fragments.lean:196`. Model scope as above.

```lean
theorem jointly_dependent :
    g true ((fun _ => 0),0) (e.symm (![0,0],(fun _ => 0),fun _ => 0)).2 ≠
      g true ((fun _ => 0),1) (e.symm (![0,0],(fun _ => 0),fun _ => 0)).2 ∧
    g true ((fun _ => 0),0) (e.symm (![0,0],(fun _ => 0),fun _ => 0)).2 ≠
      g true ((fun _ => 0),0) (e.symm (![0,0],(fun _ => 0),fun _ => 1)).2
```

## AspisRR151Inventory.lean

Source sha256: `0bb15d846301a24aaadb46749b272e549df0cdb6f02b00fdd6a5231b8591c410`.

### actual_le_maximum

`docs/research/future-version/lean/refine/AspisRR151Inventory.lean:31`. Model scope as above.

```lean
theorem actual_le_maximum {T J₁ J₂ : Type} [Fintype T]
    (actual : T → Finset (J₁ ⊕ J₂)) (u : T) :
    leftCount (actual u) ≤ maximumInventory actual true ∧
    rightCount (actual u) ≤ maximumInventory actual false
```

### inventory_two

`docs/research/future-version/lean/refine/AspisRR151Inventory.lean:41`. Model scope as above.

```lean
theorem inventory_two {A K J₁ J₂ : Type} [Fintype A] [Fintype K]
    [Fintype J₁] [Fintype J₂] [DecidableEq J₁] [DecidableEq J₂]
    (s : Finset (J₁ ⊕ J₂)) (B₁ B₂ W₁ W₂ : Nat)
    (cap₁ : leftCount s ≤ B₁) (cap₂ : rightCount s ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    (∑ j ∈ s, (widths W₁ W₂ j:ℚ) /
      (Fintype.card (Alphabet A K J₁ J₂ j)-(widths W₁ W₂ j:ℚ))) ≤
      (W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))
```

## AspisRR151One.lean

Source sha256: `a1e1248dcb4e3ffb0879eb4001176fd6a82a62facd61e073724fd58962cce839`.

### run_formula

`docs/research/future-version/lean/refine/AspisRR151One.lean:37`. Model scope as above.

```lean
theorem run_formula (payload : A) (H : I → A) (c : Unit → A) (u : Nat → A) :
    run S H u (honest payload c) = if u 0 = 0 then ([(source (c ()),u 0)],some false) else
      ([(source (c ()),u 0),(frame (u 0) payload,u 1)],some true)
```

### shape_formula

`docs/research/future-version/lean/refine/AspisRR151One.lean:43`. Model scope as above.

```lean
theorem shape_formula (payload : A) (H : I → A) (c : Unit → A) (u : Nat → A) :
    Round150.pathShape S H u (honest payload c) = if u 0 = 0 then (1,[Round146.Mode.renew]) else
      (2,[.renew,.renew])
```

### safe

`docs/research/future-version/lean/refine/AspisRR151One.lean:49`. Model scope as above.

```lean
theorem safe (payload : A) (H : I → A) (c : Unit → A) (u : Nat → A) :
    ¬Round146.Alias S H u (honest payload c)
```

### no_pre

`docs/research/future-version/lean/refine/AspisRR151One.lean:53`. Model scope as above.

```lean
theorem no_pre (payload : A) (H : I → A) (c : Unit → A) (u : Nat → A) :
    ¬Round146.PreAny (Round139.cache (eval H pre).1) S H u (honest payload c)
```

### address_only

`docs/research/future-version/lean/refine/AspisRR151One.lean:58`. Model scope as above.

```lean
theorem address_only (payload : A) : AddressOnly coins slots ci ti g S Prod.fst (honest payload)
```

### map_carrier

`docs/research/future-version/lean/refine/AspisRR151One.lean:84`. Model scope as above.

```lean
theorem map_carrier (payload : A) (x : X) (v : Fin 2 → A) (i : I)
    (hi : Round139.Hidden S det (run S x.1 (ti x v) (honest payload (ci x v))).2
      (Round139.freshCache S (run S x.1 (ti x v) (honest payload (ci x v))).1) i) :
    ∃ j ∈ (Finset.univ : Finset (Fin 2)), v j ∈ windows i
```

### certificate

`docs/research/future-version/lean/refine/AspisRR151One.lean:99`. Model scope as above.

```lean
theorem certificate (payload : A) : PathCertificate S (0:A) 2 2 pre (honest payload) (post payload) det e Prod.fst
    g (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ) coins slots (fun _ => windows) (fun _ => 1)
```

### addressing

`docs/research/future-version/lean/refine/AspisRR151One.lean:121`. Model scope as above.

```lean
theorem addressing (payload : A) : Round149.Addressing S (0:A) pre (honest payload)
    emptyAnswers emptyAnswers emptyCoins emptyCoins
```

### bound_instance

`docs/research/future-version/lean/refine/AspisRR151One.lean:127`. Model scope as above.

```lean
theorem bound_instance (payload : A) : mean (fun c : Unit → A => mean (fun H : I → A =>
    Round146.score (HiddenEvent S det) (Round146.actual H pre (honest payload c) (post payload)))) ≤ 4/7
```

### cached_score

`docs/research/future-version/lean/refine/AspisRR151One.lean:136`. Model scope as above.

```lean
theorem cached_score (payload : A) (H : I → A) (c : Unit → A) (u : Nat → A) :
    Round146.score (HiddenEvent S det) (Round146.cachedGame S H u pre (honest payload c) (post payload)) =
      if u 0 = 1 then (1:ℚ) else 0
```

### actual_mass

`docs/research/future-version/lean/refine/AspisRR151One.lean:151`. Model scope as above.

```lean
theorem actual_mass (payload : A) : mean (fun c : Unit → A => mean (fun H : I → A =>
    Round146.score (HiddenEvent S det) (Round146.actual H pre (honest payload c) (post payload)))) = 1/8
```

## AspisRR151Path.lean

Source sha256: `e472a391ced1dd2bf293f3187a22e26691a6e5568567562cef529f82185c4d8c`.

Ambient binders:

```lean
variable {I A O R : Type} [DecidableEq I]
```

### within_addressOnly

`docs/research/future-version/lean/refine/AspisRR151Path.lean:33`. Model scope as above.

```lean
theorem within_addressOnly {X T C K L : Type}
    (coins : X → L → Set C) (slots : X → L → Set Nat)
    (ci : X → T → C → K) (ti : X → T → Nat → A)
    (g : X → T → L) (S : I → Prop) (H : X → I → A)
    (p : (C → K) → Round146.Code I A O)
    (ao : Round150.AddressOnlyWithin coins slots ci ti g S H p) :
    AddressOnly (fun x u => coins x (g x u)) (fun x u => slots x (g x u)) ci ti g S H p
```

### fresh_hit_bound

`docs/research/future-version/lean/refine/AspisRR151Path.lean:45`. Model scope as above.

```lean
theorem fresh_hit_bound {X C K L J : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)]
    [∀ j, DecidableEq (Alph j)]
    (g : X → ((j : J) → Alph j) → L) (P : Nat)
    (count : ∀ x, (Round150.classes (g x)).card ≤ P)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → L → ((j : J) → Alph j) → Finset J)
    (stable : ∀ x l, Stable (ext x l)) (agree : ∀ x u, ext x (g x u) u = actual x u)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (ci : X → ((j : J) → Alph j) → C → K) (ti : X → ((j : J) → Alph j) → Nat → A)
    (split : ∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
      Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v))
    (S : I → Prop) (H : X → I → A) (p : (C → K) → Round146.Code I A O)
    (ao : AddressOnly coins slots ci ti g S H p)
    (det : Option O → I → Option A) (post : X → Option O → Program I A R)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat)
    (mapCarrier : ∀ x u i,
      Round139.Hidden S det (run S (H x) (ti x u) (p (ci x u))).2
        (Round139.freshCache S (run S (H x) (ti x u) (p (ci x u))).1) i →
      ∃ j ∈ actual x u, u j ∈ windows j i)
    (budget : ∀ x u j, ((eval
      (Round139.programmed det (run S (H x) (ti x u) (p (ci x u))).2 (H x))
      (post x (run S (H x) (ti x u) (p (ci x u))).2)).1.flatMap (fun r => windows j r.1)).length ≤ W j)
    (range : ∀ j, W j < Fintype.card (Alph j))
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ x u, (∑ j ∈ actual x u, (W j:ℚ)/(Fintype.card (Alph j)-(W j:ℚ))) ≤ d) :
    mean (fun x => mean (fun u =>
      if ¬Round146.Alias S (H x) (ti x u) (p (ci x u)) ∧
        Hit S det (H x) (run S (H x) (ti x u) (p (ci x u)))
          (post x (run S (H x) (ti x u) (p (ci x u))).2) then (1:ℚ) else 0)) ≤ (P:ℚ)*d
```

## AspisRR151Reuse.lean

Source sha256: `cef8773a541b3c7bbeec6c07a2f46fb60686bfce4974b6c060467627c1519122`.

Ambient binders:

```lean
variable {I A O R Z C K V : Type} [DecidableEq I]
```

### constant_selection_certificate

`docs/research/future-version/lean/refine/AspisRR151Reuse.lean:17`. Model scope as above.

```lean
theorem constant_selection_certificate
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype V] [Nonempty V]
    (S : I → Prop) (default : A) (n B W : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (bounded : ∀ c, Round146.Bounded n (p c))
    (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
    (coverage : ∀ c H, Coverage S det (p c) H)
    (e : (V × (Fin B → A)) ≃ ((C → K) × ((I → A) × (Fin n → A))))
    (H : V → I → A)
    (baseline : ∀ x v, (e (x,v)).2.1 = H x)
    (coins : Set C) (slots : Set Nat)
    (split : ∀ x v w, Round141.SameRest coins slots
      (e (x,v)).1 (e (x,w)).1
      (Round141.extend default (e (x,v)).2.2) (Round141.extend default (e (x,w)).2.2))
    (ao : ∀ x, AddressOnlyOffAlias coins slots S (H x) p)
    (windows : I → List A)
    (mapCarrier : ∀ x (v : (Fin B → A)) i,
      Round139.Hidden S det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
        (Round139.freshCache S
          (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).1) i →
      ∃ k, v k ∈ windows i)
    (budget : ∀ x (v : (Fin B → A)),
      ((eval (Round139.programmed det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
        (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
          (eval (H x) pre).2)).1.flatMap (fun r => windows r.1)).length ≤ W)
    (range : W < Fintype.card A) :
    PathCertificate S default n 1 pre p post det e H (fun _ _ => ())
      (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ)
      (fun _ _ => coins) (fun _ _ => slots) (fun _ => windows) (fun _ => W)
```

### constant_selection_bound

`docs/research/future-version/lean/refine/AspisRR151Reuse.lean:66`. Model scope as above.

```lean
theorem constant_selection_bound
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype V] [Nonempty V]
    (S : I → Prop) (default : A) (n B W : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (bounded : ∀ c, Round146.Bounded n (p c))
    (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
    (coverage : ∀ c H, Coverage S det (p c) H)
    (e : (V × (Fin B → A)) ≃ ((C → K) × ((I → A) × (Fin n → A))))
    (H : V → I → A)
    (baseline : ∀ x v, (e (x,v)).2.1 = H x)
    (coins : Set C) (slots : Set Nat)
    (split : ∀ x v w, Round141.SameRest coins slots
      (e (x,v)).1 (e (x,w)).1
      (Round141.extend default (e (x,v)).2.2) (Round141.extend default (e (x,w)).2.2))
    (ao : ∀ x, AddressOnlyOffAlias coins slots S (H x) p)
    (windows : I → List A)
    (mapCarrier : ∀ x (v : (Fin B → A)) i,
      Round139.Hidden S det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
        (Round139.freshCache S
          (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).1) i →
      ∃ k, v k ∈ windows i)
    (budget : ∀ x (v : (Fin B → A)),
      ((eval (Round139.programmed det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
        (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
          (eval (H x) pre).2)).1.flatMap (fun r => windows r.1)).length ≤ W)
    (range : W < Fintype.card A) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual h pre (p c) post))) ≤
      (W:ℚ)*B/(Fintype.card A-(W:ℚ)) +
      Round149.mass (fun q : Round149.Space I A C K n =>
        Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1))
```

### integrated

`docs/research/future-version/lean/refine/AspisRR151Reuse.lean:122`. Model scope as above.

```lean
theorem integrated : mean (fun c : Unit → A => mean (fun h : I → A =>
    Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) ≤ 45/56
```

### evaluated

`docs/research/future-version/lean/refine/AspisRR151Reuse.lean:133`. Model scope as above.

```lean
theorem evaluated :
    mean (fun c : Unit → A => mean (fun h : I → A =>
      Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) = 1/8 ∧
    (1*(1*3/(8-1)):ℚ) = 3/7 ∧ ((1+2)/8:ℚ) = 3/8 ∧ ((0+0)/8:ℚ) = 0 ∧
    (3/7+3/8:ℚ) = 45/56 ∧ (1/8:ℚ) ≤ 45/56
```

## AspisRR151Switch.lean

Source sha256: `3299cbb481187985ddbd6efff7a51b1a71332b89bb53a8411633571938629252`.

### run_formula

`docs/research/future-version/lean/refine/AspisRR151Switch.lean:42`. Model scope as above.

```lean
theorem run_formula (H : I → A) (c : Unit → A) (u : Nat → A) :
    run S H u (honest c) = if u 0 = 0 then ([(source (c ()),u 0)],some Public.stop) else
      ([(source (c ()),u 0),(saltSource false (c ()),u 1),(saltSource true (c ()),u 2),
        (leaf false (u 1),u 3),(leaf true (u 2),u 4)],
        some (.go (u 0) (if q (u 0) then u 2 else u 1) (if q (u 0) then u 4 else u 3)))
```

### safe

`docs/research/future-version/lean/refine/AspisRR151Switch.lean:50`. Model scope as above.

```lean
theorem safe (H : I → A) (c : Unit → A) (u : Nat → A) :
    ¬Round146.Alias S H u (honest c)
```

### no_pre

`docs/research/future-version/lean/refine/AspisRR151Switch.lean:56`. Model scope as above.

```lean
theorem no_pre (H : I → A) (c : Unit → A) (u : Nat → A) :
    ¬Round146.PreAny (Round139.cache (eval H pre).1) S H u (honest c)
```

### bounded

`docs/research/future-version/lean/refine/AspisRR151Switch.lean:62`. Model scope as above.

```lean
theorem bounded (c : Unit → A) : Round146.Bounded 5 (honest c)
```

### valid

`docs/research/future-version/lean/refine/AspisRR151Switch.lean:65`. Model scope as above.

```lean
theorem valid (c : Unit → A) : Round146.Valid (honest c) (fun _ => False)
```

### coverage

`docs/research/future-version/lean/refine/AspisRR151Switch.lean:69`. Model scope as above.

```lean
theorem coverage (c : Unit → A) (H : I → A) : Coverage S det (honest c) H
```

### addressing

`docs/research/future-version/lean/refine/AspisRR151Switch.lean:80`. Model scope as above.

```lean
theorem addressing : Round149.Addressing S (0:A) pre honest
    emptyAnswers emptyAnswers emptyCoins emptyCoins
```

### bad_mass

`docs/research/future-version/lean/refine/AspisRR151Switch.lean:87`. Model scope as above.

```lean
theorem bad_mass : Round149.mass (fun x : Round149.Space I A Unit A 5 =>
    Round146.Bad S x.2.1 (Round141.extend 0 x.2.2) pre (honest x.1)) = 0
```

## AspisRR151SwitchMass.lean

Source sha256: `e3d4594903186a4a2619173346c1ce6f4a131f39a460251334c3f81bff5dab73`.

### cached_score

`docs/research/future-version/lean/refine/AspisRR151SwitchMass.lean:13`. Model scope as above.

```lean
theorem cached_score (H : I → A) (c : Unit → A) (u : Nat → A) :
    Round146.score (HiddenEvent S det) (Round146.cachedGame S H u pre (honest c) post) =
      if u 0 ≠ 0 ∧ (if q (u 0) then u 1 else u 2) = 0 then (1:ℚ) else 0
```

### tape_mass

`docs/research/future-version/lean/refine/AspisRR151SwitchMass.lean:29`. Model scope as above.

```lean
theorem tape_mass (H : I → A) (c : Unit → A) :
    mean (fun u : Fin 5 → A => Round146.score (HiddenEvent S det)
      (Round146.cachedGame S H (Round141.extend 0 u) pre (honest c) post)) = 3/16
```

### actual_mass

`docs/research/future-version/lean/refine/AspisRR151SwitchMass.lean:51`. Model scope as above.

```lean
theorem actual_mass : mean (fun c : Unit → A => mean (fun H : I → A =>
    Round146.score (HiddenEvent S det) (Round146.actual H pre (honest c) post))) = 3/16
```

### evaluated

`docs/research/future-version/lean/refine/AspisRR151SwitchMass.lean:60`. Model scope as above.

```lean
theorem evaluated :
    PathCertificate S (0:A) 5 2 pre honest post det e (fun x => x)
      g actual ext coins slots windows (widths 1 0) ∧
    Round149.Addressing S (0:A) pre honest emptyAnswers emptyAnswers emptyCoins emptyCoins ∧
    (∀ x u, leftCount (actual x u) = 1 ∧ rightCount (actual x u) = 1) ∧
    mean (fun c : Unit → A => mean (fun H : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual H pre (honest c) post))) = 3/16 ∧
    (1*1/(4-1):ℚ) = 1/3 ∧ (0*1/(4-0):ℚ) = 0 ∧
    (2*(1/3+0):ℚ) = 2/3 ∧ ((0+0)/4:ℚ) = 0 ∧ ((0+0)/4:ℚ) = 0 ∧
    (3/16:ℚ) ≤ 2/3
```

## AspisRR151SwitchPath.lean

Source sha256: `df838795824ccc0092af4719584c8149e647d428e986e78e9210b040eefc4690`.

### extension_stable

`docs/research/future-version/lean/refine/AspisRR151SwitchPath.lean:41`. Model scope as above.

```lean
theorem extension_stable (x : X) (l : Bool) : Stable (ext x l)
```

### extension_agrees

`docs/research/future-version/lean/refine/AspisRR151SwitchPath.lean:50`. Model scope as above.

```lean
theorem extension_agrees (x : X) (u : Sample) : ext x (g x u) u = actual x u
```

### actual_sizes

`docs/research/future-version/lean/refine/AspisRR151SwitchPath.lean:53`. Model scope as above.

```lean
theorem actual_sizes (x : X) (u : Sample) : leftCount (actual x u) = 1 ∧ rightCount (actual x u) = 1
```

### count

`docs/research/future-version/lean/refine/AspisRR151SwitchPath.lean:58`. Model scope as above.

```lean
theorem count (x : X) : (Round150.classes (g x)).card ≤ 2
```

### split

`docs/research/future-version/lean/refine/AspisRR151SwitchPath.lean:61`. Model scope as above.

```lean
theorem split (x : X) (u v : Sample) (rest : ∀ j, j ∉ actual x u → v j = u j) :
    Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v)
```

### shape_formula

`docs/research/future-version/lean/refine/AspisRR151SwitchPath.lean:94`. Model scope as above.

```lean
theorem shape_formula (H : I → A) (c : Unit → A) (u : Nat → A) :
    Round150.pathShape S H u (honest c) =
      if u 0 = 0 then (1,[Round146.Mode.renew]) else
        (5,[.renew,.renew,.renew,.renew,.renew])
```

### address_only

`docs/research/future-version/lean/refine/AspisRR151SwitchPath.lean:101`. Model scope as above.

```lean
theorem address_only : AddressOnly coins slots ci ti g S (fun x => x) honest
```

### window_map

`docs/research/future-version/lean/refine/AspisRR151SwitchPath.lean:153`. Model scope as above.

```lean
theorem window_map (x : X) (u : Sample) (i : I)
    (hi : Round139.Hidden S det (run S x (ti x u) (honest (ci x u))).2
      (Round139.freshCache S (run S x (ti x u) (honest (ci x u))).1) i) :
    ∃ j ∈ actual x u, u j ∈ windows j i
```

### budget

`docs/research/future-version/lean/refine/AspisRR151SwitchPath.lean:178`. Model scope as above.

```lean
theorem budget (x : X) (u : Sample) (j : J) :
    ((eval (Round139.programmed det (run S x (ti x u) (honest (ci x u))).2 x)
      (post (run S x (ti x u) (honest (ci x u))).2 (eval x pre).2)).1.flatMap
        (fun r => windows j r.1)).length ≤ widths 1 0 j
```

### joint_satisfier

`docs/research/future-version/lean/refine/AspisRR151SwitchPath.lean:185`. Model scope as above.

```lean
theorem joint_satisfier : PathCertificate S (0:A) 5 2 pre honest post det e (fun x => x)
    g actual ext coins slots windows (widths 1 0)
```

### bound_instance

`docs/research/future-version/lean/refine/AspisRR151SwitchPath.lean:191`. Model scope as above.

```lean
theorem bound_instance : mean (fun c : Unit → A => mean (fun H : I → A =>
    Round146.score (HiddenEvent S det) (Round146.actual H pre (honest c) post))) ≤ 2/3
```

## AspisRR151Violators.lean

Source sha256: `3258f5cea44f4651d8242355e4ca4c66d3ab1040152c9c95bfa48e8480089e95`.

### reachable_count

`docs/research/future-version/lean/refine/AspisRR151Violators.lean:16`. Model scope as above.

```lean
theorem reachable_count (x : X) : (Round150.classes (g x)).card = 2
```

### underdeclared_rejected

`docs/research/future-version/lean/refine/AspisRR151Violators.lean:29`. Model scope as above.

```lean
theorem underdeclared_rejected : ¬PathCertificate S (0:A) 5 1 pre honest post det e
    (fun x => x) g actual ext coins slots windows (widths 1 0)
```

### discarded

`docs/research/future-version/lean/refine/AspisRR151Violators.lean:36`. Model scope as above.

```lean
theorem discarded (x : X) (u : Sample) :
    ((trace S x (ti x u) (honest (ci x u)) (fun _ => none) 0)[5]?).map Prod.snd = none
```

### discarded_rejected

`docs/research/future-version/lean/refine/AspisRR151Violators.lean:41`. Model scope as above.

```lean
theorem discarded_rejected : ¬AddressOnly coins (fun (_ : X) (_ : Sample) => ({5} : Set Nat))
    ci ti g S (fun x => x) honest
```

### discard_mass

`docs/research/future-version/lean/refine/AspisRR151Violators.lean:48`. Model scope as above.

```lean
theorem discard_mass (x : X) : mean (fun u : Sample => if
    ((trace S x (ti x u) (honest (ci x u)) (fun _ => none) 0)[5]?).map Prod.snd ≠ some true
    then (1:ℚ) else 0) = 1
```

### wrong_stable

`docs/research/future-version/lean/refine/AspisRR151Violators.lean:54`. Model scope as above.

```lean
theorem wrong_stable (x : X) (l : Bool) : Stable (wrongExtension x l)
```

### disagreement

`docs/research/future-version/lean/refine/AspisRR151Violators.lean:56`. Model scope as above.

```lean
theorem disagreement (x : X) (u : Sample) :
    wrongExtension x (g x u) u ≠ actual x u ↔ u (.inl 0) ≠ (0:A)
```

### disagreement_mass

`docs/research/future-version/lean/refine/AspisRR151Violators.lean:61`. Model scope as above.

```lean
theorem disagreement_mass (x : X) : mean (fun u : Sample =>
    if wrongExtension x (g x u) u ≠ actual x u then (1:ℚ) else 0) = 3/4
```

### disagreement_rejected

`docs/research/future-version/lean/refine/AspisRR151Violators.lean:68`. Model scope as above.

```lean
theorem disagreement_rejected : ¬PathCertificate S (0:A) 5 2 pre honest post det e
    (fun x => x) g actual wrongExtension coins slots windows (widths 1 0)
```

### final_diagnostics

`docs/research/future-version/lean/refine/AspisRR151Violators.lean:77`. Model scope as above.

```lean
theorem final_diagnostics :
    (∀ x, (Round150.classes (g x)).card = 2) ∧
    (∀ x, mean (fun u : Sample => if wrongExtension x (g x u) u ≠ actual x u then (1:ℚ) else 0) = 3/4) ∧
    (∀ x, mean (fun u : Sample => if
      ((trace S x (ti x u) (honest (ci x u)) (fun _ => none) 0)[5]?).map Prod.snd ≠ some true
      then (1:ℚ) else 0) = 1) ∧
    mean (fun c : Unit → A => mean (fun H : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual H pre (honest c) post))) = 3/16
```

### rejected

`docs/research/future-version/lean/refine/AspisRR151Violators.lean:92`. Model scope as above.

```lean
theorem rejected : ¬AddressOnly
    (fun (_ : Unit) (_ : Fin 1 → A) => (∅ : Set Unit))
    (fun (_ : Unit) (_ : Fin 1 → A) => ({0} : Set Nat))
    Round150.Publishing.ci Round150.Publishing.ti
    (fun (_ : Unit) (_ : Fin 1 → A) => ()) leakShared (fun _ => leakH) leafLeak
```

### actual_mass

`docs/research/future-version/lean/refine/AspisRR151Violators.lean:99`. Model scope as above.

```lean
theorem actual_mass : mean (fun c : Unit → A => mean (fun H : Round148.Violators.J → A =>
    Round146.score (HiddenEvent leakShared leakDet)
      (Round146.actual H (.done ()) (leafLeak c) (fun pi _ => leakPost pi)))) = 1
```

