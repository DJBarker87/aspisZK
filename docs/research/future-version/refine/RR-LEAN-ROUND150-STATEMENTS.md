# Round 150 source-statement inventory

All items are MODEL theorems or elementary helpers. The ambient declarations
below are part of each source statement; definitions are in the cited module.
These are source signatures, not compiler output dumps. See the record for
established scope, hypothesis justifications, and explicitly unfinished items.

## AspisRR150Audit.lean

Path: `docs/research/future-version/lean/refine/AspisRR150Audit.lean`. sha256 `10cfaac56f83654f9d470458fb91e7bff601ba30227a5251eb01ddfb01d70002`.

Ambient declarations (namespace blocks apply in source order):

```lean
import AspisRR150PathTwo
import AspisRR150Reuse
import AspisRR150ClassEvidence
import AspisRR150SelectionEvidence
```

## AspisRR150ClassEvidence.lean

Path: `docs/research/future-version/lean/refine/AspisRR150ClassEvidence.lean`. sha256 `294dffb236b95ee2a18b236309867b519e4365cafa1fb3c3278d3f433240af7f`.

Ambient declarations (namespace blocks apply in source order):

```lean
import AspisRR150Guessing
import Mathlib.Tactic.FinCases
namespace AspisRR.Round150.ClassEvidence
open AspisV8R19.OracleResampling AspisGeneric
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
abbrev A := Fin 4
```

### count

`docs/research/future-version/lean/refine/AspisRR150ClassEvidence.lean:14`

```lean
theorem count : (classes g).card = 2
```

### hit_mass

`docs/research/future-version/lean/refine/AspisRR150ClassEvidence.lean:25`

```lean
theorem hit_mass : mean (fun v : Fin 1 → A =>
    if hits (choose (g v)) v 1 = true then (1:ℚ) else 0) = 1/2
```

### factor_needed

`docs/research/future-version/lean/refine/AspisRR150ClassEvidence.lean:35`

```lean
theorem factor_needed :
    (classes g).card = 2 ∧
    mean (fun v : Fin 1 → A => if hits (choose (g v)) v 1 = true then (1:ℚ) else 0) = 1/2 ∧
    ¬((1/2:ℚ) ≤ 1*1/(4-1)) ∧ (1/2:ℚ) ≤ 2*(1*1/(4-1)) ∧
    ¬((classes g).card ≤ 1)
```

### rare_class

`docs/research/future-version/lean/refine/AspisRR150ClassEvidence.lean:45`

```lean
theorem rare_class :
    mean (fun v : Fin 1 → A => if v 0 = 0 then (1:ℚ) else 0) = 1/4 ∧
    mean (fun v : Fin 1 → A => if v 0 = 0 ∧
      hits (fun _ => some (0:A)) v 1 = true then (1:ℚ) else 0) = 1/4 ∧
    (1/4:ℚ)/(1/4) = 1
```

### joint_dependence

`docs/research/future-version/lean/refine/AspisRR150ClassEvidence.lean:60`

```lean
theorem joint_dependence :
    jointClass 0 (fun _ => 0) ≠ jointClass 1 (fun _ => 0) ∧
    jointClass 0 (fun _ => 0) ≠ jointClass 0 (fun _ => 1) ∧
    (∀ x, (classes (jointClass x)).card ≤ 2)
```

## AspisRR150Fixture.lean

Path: `docs/research/future-version/lean/refine/AspisRR150Fixture.lean`. sha256 `c7c366403c8aa948371403a35398b02e5b37d5db1bc0c67728af17b56f429415`.

Ambient declarations (namespace blocks apply in source order):

```lean
import AspisRR150Path
import Mathlib.Tactic.FinCases
namespace AspisRR.Round150.FragmentOne
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 AspisGeneric
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
abbrev A := Fin 8
abbrev I := A ⊕ (A × A)
abbrev X := Fin 2 → A
```

### run_formula

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:33`

```lean
theorem run_formula (x : X) (v : Fin 2 → A) :
    run S (H x) (ti x v) (honest (ci x v)) =
      if v 1 = 0 then ([(source (v 0),v 1)],some false) else
        ([(source (v 0),v 1),(frame (v 1) (x 0),x 1)],some true)
```

### safe

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:40`

```lean
theorem safe (x : X) (v : Fin 2 → A) :
    ¬Round146.Alias S (H x) (ti x v) (honest (ci x v))
```

### count

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:46`

```lean
theorem count (x : X) : (classes (g x)).card ≤ 2
```

### rest

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:49`

```lean
theorem rest (x : X) (v w : Fin 2 → A) :
    Round141.SameRest (coins x (g x v)) (slots x (g x v))
      (ci x v) (ci x w) (ti x v) (ti x w)
```

### address_only

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:60`

```lean
theorem address_only : AddressOnlyWithin coins slots ci ti g S H honest
```

### valid

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:89`

```lean
theorem valid (c : Fin 2 → A) : Round146.Valid (honest c) (fun _ => False)
```

### bounded

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:92`

```lean
theorem bounded (c : Fin 2 → A) : Round146.Bounded 2 (honest c)
```

### coverage

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:95`

```lean
theorem coverage (x : X) (c : Fin 2 → A) : Coverage S det (honest c) (H x)
```

### window_map

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:99`

```lean
theorem window_map (x : X) (v : Fin 2 → A) (i : I)
    (hi : Round139.Hidden S det (run S (H x) (ti x v) (honest (ci x v))).2
      (Round139.freshCache S (run S (H x) (ti x v) (honest (ci x v))).1) i) :
    ∃ k, v k ∈ windows i
```

### budget

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:115`

```lean
theorem budget (x : X) (v : Fin 2 → A) :
    ((eval (Round139.programmed det (run S (H x) (ti x v) (honest (ci x v))).2 (H x))
      (post x (run S (H x) (ti x v) (honest (ci x v))).2)).1.flatMap
        (fun r => windows r.1)).length ≤ 1
```

### score_formula

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:126`

```lean
theorem score_formula (x : X) (v : Fin 2 → A) :
    score x v = if v 1 = 1 then 1 else 0
```

### exact_mass

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:132`

```lean
theorem exact_mass (x : X) : mean (score x) = 1/8
```

### bound_instance

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:140`

```lean
theorem bound_instance : mean (fun x : X => mean (score x)) ≤ 4/7
```

### sampling_law

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:163`

```lean
theorem sampling_law (test : (Fin 2 → A) → View I A (Option Bool) → ℚ) :
    mean (fun x : X => mean (fun v : Fin 2 → A =>
      test (ci x v) (run S (H x) (ti x v) (honest (ci x v))))) =
      mean (fun c : Fin 2 → A => mean (fun u : Fin 2 → A =>
        test c (run S (fun _ => 0) (Round141.extend 0 u) (honest c))))
```

### two_paths

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:179`

```lean
theorem two_paths (x : X) :
    g x (fun _ => 0) = true ∧ g x (fun _ => 1) = false ∧
    pathShape S (H x) (ti x (fun _ => 0)) (honest (ci x (fun _ => 0))) = (1,[.renew]) ∧
    pathShape S (H x) (ti x (fun _ => 1)) (honest (ci x (fun _ => 1))) = (2,[.renew,.renew])
```

### joint_satisfier

`docs/research/future-version/lean/refine/AspisRR150Fixture.lean:189`

```lean
theorem joint_satisfier :
    AddressOnlyWithin coins slots ci ti g S H honest ∧
    (∀ x, (classes (g x)).card ≤ 2) ∧
    (∀ x v w, Round141.SameRest (coins x (g x v)) (slots x (g x v))
      (ci x v) (ci x w) (ti x v) (ti x w)) ∧
    (∀ c, Round146.Valid (honest c) (fun _ => False)) ∧
    (∀ c, Round146.Bounded 2 (honest c)) ∧
    (∀ x c, Coverage S det (honest c) (H x)) ∧
    (∀ x v i, Round139.Hidden S det (run S (H x) (ti x v) (honest (ci x v))).2
      (Round139.freshCache S (run S (H x) (ti x v) (honest (ci x v))).1) i → ∃ k, v k ∈ windows i) ∧
    (∀ x v, ((eval (Round139.programmed det (run S (H x) (ti x v) (honest (ci x v))).2 (H x))
      (post x (run S (H x) (ti x v) (honest (ci x v))).2)).1.flatMap (fun r => windows r.1)).length ≤ 1) ∧
    (1 < Fintype.card A) ∧
    mean (fun x : X => mean (score x)) = 1/8 ∧
    mean (fun x : X => mean (score x)) ≤ 4/7 ∧ (1/8:ℚ) ≤ 4/7
```

## AspisRR150Guessing.lean

Path: `docs/research/future-version/lean/refine/AspisRR150Guessing.lean`. sha256 `dcf9f3d1245747e39b8e736ff058ddf69cf12076e5cf410bac3f1643899128de`.

Ambient declarations (namespace blocks apply in source order):

```lean
import AspisRR149Graphs
import AspisGenericGuessingView
namespace AspisRR.Round150
open AspisV8R19.OracleResampling AspisGeneric
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
```

### class_sum_bound

`docs/research/future-version/lean/refine/AspisRR150Guessing.lean:17`

```lean
theorem class_sum_bound {T L : Type} [Fintype T]
    (g : T → L) (E : T → Prop) (P : Nat) (d : ℚ) (nonneg : 0 ≤ d)
    (count : (classes g).card ≤ P)
    (cell : ∀ l ∈ classes g,
      mean (fun t => if g t = l ∧ E t then (1:ℚ) else 0) ≤ d) :
    mean (fun t => if E t then (1:ℚ) else 0) ≤ (P:ℚ)*d
```

### adaptive_guessing_class

`docs/research/future-version/lean/refine/AspisRR150Guessing.lean:44`

```lean
theorem adaptive_guessing_class {A X L : Type}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype X]
    (weight : X → ℚ) (positive : ∀ x, 0 ≤ weight x)
    (normalized : ∑ x, weight x = 1) (B W P : Nat)
    (g : X → (Fin B → A) → L)
    (count : ∀ x, (classes (g x)).card ≤ P)
    (choose : X → L → List A → Option A) (range : W < Fintype.card A) :
    (∑ x, weight x * mean (fun v : Fin B → A =>
      if hits (choose x (g x v)) v W = true then (1:ℚ) else 0)) ≤
      (P:ℚ)*((W:ℚ)*B/(Fintype.card A-(W:ℚ)))
```

### mean_add

`docs/research/future-version/lean/refine/AspisRR150Guessing.lean:76`

```lean
theorem mean_add {T : Type} [Fintype T] (f h : T → ℚ) :
    mean (fun t => f t + h t) = mean f + mean h
```

### adaptive_guessing_class_two

`docs/research/future-version/lean/refine/AspisRR150Guessing.lean:82`

```lean
theorem adaptive_guessing_class_two {A K X L : Type}
    [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X]
    (weight : X → ℚ) (positive : ∀ x, 0 ≤ weight x)
    (normalized : ∑ x, weight x = 1) (B₁ B₂ W₁ W₂ P : Nat)
    (g : X → ((Fin B₁ → A) × (Fin B₂ → K)) → L)
    (count : ∀ x, (classes (g x)).card ≤ P)
    (choose₁ : X → L → List A → Option A)
    (choose₂ : X → L → List K → Option K)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    (∑ x, weight x * mean (fun q : (Fin B₁ → A) × (Fin B₂ → K) =>
      if hits (choose₁ x (g x q)) q.1 W₁ = true ∨
        hits (choose₂ x (g x q)) q.2 W₂ = true then (1:ℚ) else 0)) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) +
        (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)))
```

## AspisRR150Path.lean

Path: `docs/research/future-version/lean/refine/AspisRR150Path.lean`. sha256 `ad9c6dc125a5c2ff369e9408052738d612f1ae4ea1dbb0effc37338820032019`.

Ambient declarations (namespace blocks apply in source order):

```lean
import AspisRR150Guessing
import AspisRR148Hit
namespace AspisRR.Round150
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {I A O R : Type} [DecidableEq I]
```

### offAlias_within

`docs/research/future-version/lean/refine/AspisRR150Path.lean:42`

```lean
theorem offAlias_within {X T C K : Type}
    (coins : Set C) (slots : Set Nat) (ci : X → T → C → K) (ti : X → T → Nat → A)
    (S : I → Prop) (H : X → I → A) (p : (C → K) → Round146.Code I A O)
    (ao : ∀ x, Round148.AddressOnlyOffAlias coins slots S (H x) p) :
    AddressOnlyWithin (fun (_ : X) (_ : Unit) => coins) (fun (_ : X) (_ : Unit) => slots)
      ci ti (fun _ _ => ()) S H p
```

### fresh_hit_bound

`docs/research/future-version/lean/refine/AspisRR150Path.lean:58`

```lean
theorem fresh_hit_bound {X C K L : Type} [Fintype X]
    [Fintype A] [Nonempty A] [DecidableEq A]
    (weight : X → ℚ) (positive : ∀ x, 0 ≤ weight x)
    (normalized : ∑ x, weight x = 1) (B W P : Nat)
    (coins : X → L → Set C) (slots : X → L → Set Nat)
    (ci : X → (Fin B → A) → C → K) (ti : X → (Fin B → A) → Nat → A)
    (g : X → (Fin B → A) → L) (count : ∀ x, (classes (g x)).card ≤ P)
    (split : ∀ x v w, g x v = g x w →
      Round141.SameRest (coins x (g x v)) (slots x (g x v)) (ci x v) (ci x w) (ti x v) (ti x w))
    (S : I → Prop) (H : X → I → A) (p : (C → K) → Round146.Code I A O)
    (ao : AddressOnlyWithin coins slots ci ti g S H p)
    (det : Option O → I → Option A) (post : X → Option O → Program I A R)
    (windows : I → List A)
    (mapCarrier : ∀ x v i,
      Round139.Hidden S det (run S (H x) (ti x v) (p (ci x v))).2
        (Round139.freshCache S (run S (H x) (ti x v) (p (ci x v))).1) i →
      ∃ k, v k ∈ windows i)
    (budget : ∀ x v, ((eval
      (Round139.programmed det (run S (H x) (ti x v) (p (ci x v))).2 (H x))
      (post x (run S (H x) (ti x v) (p (ci x v))).2)).1.flatMap (fun r => windows r.1)).length ≤ W)
    (range : W < Fintype.card A) :
    (∑ x, weight x * mean (fun v : Fin B → A =>
      if ¬Round146.Alias S (H x) (ti x v) (p (ci x v)) ∧
        Round139.touched (Round139.Hidden S det (run S (H x) (ti x v) (p (ci x v))).2
          (Round139.freshCache S (run S (H x) (ti x v) (p (ci x v))).1))
        (Round139.programmed det (run S (H x) (ti x v) (p (ci x v))).2 (H x))
        (post x (run S (H x) (ti x v) (p (ci x v))).2) then (1:ℚ) else 0)) ≤
      (P:ℚ)*((W:ℚ)*B/(Fintype.card A-(W:ℚ)))
```

## AspisRR150PathTwo.lean

Path: `docs/research/future-version/lean/refine/AspisRR150PathTwo.lean`. sha256 `25aa4295552f3c078443e0a7fdfe8d0e4450a12cc02ade164cd0d8567e6c9ca8`.

Ambient declarations (namespace blocks apply in source order):

```lean
import AspisRR150Path
namespace AspisRR.Round150
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {I A O R : Type} [DecidableEq I]
```

### fresh_hit_two_kind_bound

`docs/research/future-version/lean/refine/AspisRR150PathTwo.lean:14`

```lean
theorem fresh_hit_two_kind_bound {C K L : Type}
    [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (B₁ B₂ W₁ W₂ P : Nat) (coins : L → Set C) (slots : L → Set Nat)
    (ci : ((Fin B₁ → A) × (Fin B₂ → K)) → C → K)
    (ti : ((Fin B₁ → A) × (Fin B₂ → K)) → Nat → A)
    (g : ((Fin B₁ → A) × (Fin B₂ → K)) → L) (count : (classes g).card ≤ P)
    (split : ∀ v w, g v = g w →
      Round141.SameRest (coins (g v)) (slots (g v)) (ci v) (ci w) (ti v) (ti w))
    (S : I → Prop) (H : I → A) (p : (C → K) → Round146.Code I A O)
    (ao : AddressOnlyWithin (fun (_ : Unit) => coins) (fun (_ : Unit) => slots)
      (fun (_ : Unit) => ci) (fun (_ : Unit) => ti) (fun (_ : Unit) => g) S (fun _ => H) p)
    (det : Option O → I → Option A) (post : Option O → Program I A R)
    (windows₁ : I → List A) (windows₂ : I → List K)
    (mapCarrier : ∀ q i, Round139.Hidden S det (run S H (ti q) (p (ci q))).2
      (Round139.freshCache S (run S H (ti q) (p (ci q))).1) i →
      (∃ k, q.1 k ∈ windows₁ i) ∨ (∃ k, q.2 k ∈ windows₂ i))
    (budget₁ : ∀ q, ((eval (Round139.programmed det (run S H (ti q) (p (ci q))).2 H)
      (post (run S H (ti q) (p (ci q))).2)).1.flatMap (fun r => windows₁ r.1)).length ≤ W₁)
    (budget₂ : ∀ q, ((eval (Round139.programmed det (run S H (ti q) (p (ci q))).2 H)
      (post (run S H (ti q) (p (ci q))).2)).1.flatMap (fun r => windows₂ r.1)).length ≤ W₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    mean (fun q : (Fin B₁ → A) × (Fin B₂ → K) =>
      if ¬Round146.Alias S H (ti q) (p (ci q)) ∧ Hit S det H
        (run S H (ti q) (p (ci q))) (post (run S H (ti q) (p (ci q))).2) then (1:ℚ) else 0) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) +
        (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)))
```

## AspisRR150Reuse.lean

Path: `docs/research/future-version/lean/refine/AspisRR150Reuse.lean`. sha256 `f436e2458d1dcbbaf7b62372cbca03691053e7e415a5c797329dc03f9f2e8a23`.

Ambient declarations (namespace blocks apply in source order):

```lean
import AspisRR150Fixture
import AspisRR150Stable
import AspisRR149Fixture
import AspisRR148Violators
namespace AspisRR.Round150
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
namespace FragmentOne
namespace Original
open Round147.Original Round148.Original
local instance unitEquality : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
abbrev X := Round148.Original.Rest
namespace Publishing
open Round148.Violators
```

### selection_stable

`docs/research/future-version/lean/refine/AspisRR150Reuse.lean:18`

```lean
theorem selection_stable : StableSelection.Stable selected
```

### selection_size

`docs/research/future-version/lean/refine/AspisRR150Reuse.lean:20`

```lean
theorem selection_size (u : Fin 4 → A) : (selected u).card = 2
```

### discarded_mass

`docs/research/future-version/lean/refine/AspisRR150Reuse.lean:24`

```lean
theorem discarded_mass (x : X) :
    mean (fun v : Fin 2 → A => if
      ((trace S (H x) (ti x v) (honest (ci x v)) (fun _ => none) 0)[2]?).map Prod.snd ≠ some true
      then (1:ℚ) else 0) = 1
```

### discarded_rejected

`docs/research/future-version/lean/refine/AspisRR150Reuse.lean:36`

```lean
theorem discarded_rejected :
    ¬AddressOnlyWithin coins (fun (_ : X) (_ : Bool) => ({2} : Set Nat)) ci ti g S H honest
```

### address_only

`docs/research/future-version/lean/refine/AspisRR150Reuse.lean:53`

```lean
theorem address_only : AddressOnlyWithin (fun (_ : X) (_ : Unit) => coins)
    (fun (_ : X) (_ : Unit) => slots) ci ti g shared (fun x => x.1) honest
```

### count

`docs/research/future-version/lean/refine/AspisRR150Reuse.lean:56`

```lean
theorem count (x : X) : (classes (g x)).card ≤ 1
```

### selection_stable

`docs/research/future-version/lean/refine/AspisRR150Reuse.lean:61`

```lean
theorem selection_stable : StableSelection.Stable selected
```

### selection_size

`docs/research/future-version/lean/refine/AspisRR150Reuse.lean:63`

```lean
theorem selection_size (u : (Unit ⊕ Fin 9) → A) : (selected u).card = 3
```

### masses_and_bounds

`docs/research/future-version/lean/refine/AspisRR150Reuse.lean:67`

```lean
theorem masses_and_bounds :
    mean (fun c : Unit → A => mean (fun h : I → A =>
      Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) = 1/8 ∧
    Round149.mass (fun x : Round149.Space I A Unit A 9 =>
      Round146.Bad shared x.2.1 (Round141.extend 0 x.2.2) pre (honest x.1)) = 11/32 ∧
    (1/8:ℚ) ≤ 3/7+11/32 ∧ (11/32:ℚ) ≤ 3/8 ∧ (1/8:ℚ) ≤ 45/56
```

### rejected

`docs/research/future-version/lean/refine/AspisRR150Reuse.lean:80`

```lean
theorem rejected : ¬AddressOnlyWithin
    (fun (_ : Unit) (_ : Unit) => (∅ : Set Unit))
    (fun (_ : Unit) (_ : Unit) => ({0} : Set Nat)) ci ti
    (fun (_ : Unit) (_ : Fin 1 → Round147.Violators.A) => ())
    leakShared (fun _ => leakH) leafLeak
```

## AspisRR150SelectionEvidence.lean

Path: `docs/research/future-version/lean/refine/AspisRR150SelectionEvidence.lean`. sha256 `93f59984de4bcf6f75425bf93f88918fdd04ecdeed69c35832787acc0368bc03`.

Ambient declarations (namespace blocks apply in source order):

```lean
import AspisRR150Stable
import Mathlib.Tactic.FinCases
namespace AspisRR.Round150.SelectionEvidence
open AspisV8R19.OracleResampling StableSelection
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
abbrev A := Fin 4
abbrev Sample := Fin 3 → A
```

### switch_not_stable

`docs/research/future-version/lean/refine/AspisRR150SelectionEvidence.lean:21`

```lean
theorem switch_not_stable : ¬Stable actualSelect
```

### stop_stable

`docs/research/future-version/lean/refine/AspisRR150SelectionEvidence.lean:28`

```lean
theorem stop_stable : Stable stopSelect
```

### continue_stable

`docs/research/future-version/lean/refine/AspisRR150SelectionEvidence.lean:29`

```lean
theorem continue_stable : Stable continueSelect
```

### class_extensions

`docs/research/future-version/lean/refine/AspisRR150SelectionEvidence.lean:39`

```lean
theorem class_extensions :
    Stable stopSelect ∧ Stable continueSelect ∧
    (∀ u, actualSelect u = if u 0 = 0 then stopSelect u else continueSelect u) ∧
    (∀ u, (actualSelect u).card = 1)
```

### switch_masses

`docs/research/future-version/lean/refine/AspisRR150SelectionEvidence.lean:50`

```lean
theorem switch_masses :
    mean (fun u : Sample => if u 0 = 0 then (1:ℚ) else 0) = 1/4 ∧
    mean (fun u : Sample => if u 0 ≠ 0 then (1:ℚ) else 0) = 3/4 ∧
    actualSelect (fun _ => 0) = {0} ∧
    actualSelect (Function.update (fun _ => 0) 0 1) = {2}
```

### stopping_cell

`docs/research/future-version/lean/refine/AspisRR150SelectionEvidence.lean:61`

```lean
theorem stopping_cell (v : Sample) :
    Cell actualSelect (fun _ => 0) v ↔ v = fun _ => 0
```

### stopping_cell_masses

`docs/research/future-version/lean/refine/AspisRR150SelectionEvidence.lean:79`

```lean
theorem stopping_cell_masses :
    mean (fun v : Sample => if Cell actualSelect (fun _ => 0) v then (1:ℚ) else 0) = 1/64 ∧
    mean (fun v : Sample => if Cell actualSelect (fun _ => 0) v ∧ v 0 = 1 then (1:ℚ) else 0) = 0 ∧
    ¬((0:ℚ)/(1/64) = 1/4)
```

## AspisRR150Stable.lean

Path: `docs/research/future-version/lean/refine/AspisRR150Stable.lean`. sha256 `7928ef717fdab0a44713a7c7ced8dec8460d83841b870ee1bd4b87e3a3a6215d`.

Ambient declarations (namespace blocks apply in source order):

```lean
import AspisRR150Guessing
namespace AspisRR.Round150.StableSelection
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {J : Type} [Fintype J] [DecidableEq J] {A : J → Type}
variable [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
```

### patch_stable

`docs/research/future-version/lean/refine/AspisRR150Stable.lean:19`

```lean
theorem patch_stable (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u v : (j : J) → A j) (s : Finset J) (sub : s ⊆ select u) :
    select (patch u s v) = select u
```

### cylinder_stable

`docs/research/future-version/lean/refine/AspisRR150Stable.lean:39`

```lean
theorem cylinder_stable (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u v : (j : J) → A j) (rest : ∀ j, j ∉ select u → v j = u j) :
    select v = select u
```

### cell_iff

`docs/research/future-version/lean/refine/AspisRR150Stable.lean:54`

```lean
theorem cell_iff (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u v : (j : J) → A j) : Cell select u v ↔ ∀ j, j ∉ select u → v j = u j
```

### cell_equivalence

`docs/research/future-version/lean/refine/AspisRR150Stable.lean:58`

```lean
theorem cell_equivalence (select : ((j : J) → A j) → Finset J) :
    Equivalence (Cell select)
```

### cell_sampling

`docs/research/future-version/lean/refine/AspisRR150Stable.lean:91`

```lean
theorem cell_sampling (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u : (j : J) → A j) (f : ((j : J) → A j) → ℚ) :
    mean (fun v : {v // Cell select u v} => f v.val) =
      mean (fun z : (j : {j // j ∈ select u}) → A j.val =>
        f ((cellEquiv select stable u) z).val)
```

### cell_card

`docs/research/future-version/lean/refine/AspisRR150Stable.lean:98`

```lean
theorem cell_card (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u : (j : J) → A j) :
    Fintype.card {v // Cell select u v} = ∏ j : {j // j ∈ select u}, Fintype.card (A j.val)
```

### cell_weighted_sampling

`docs/research/future-version/lean/refine/AspisRR150Stable.lean:105`

```lean
theorem cell_weighted_sampling (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u : (j : J) → A j) (f : ((j : J) → A j) → ℚ) :
    mean (fun v => if Cell select u v then f v else 0) =
      ((Fintype.card {v // Cell select u v}:ℚ) / Fintype.card ((j : J) → A j)) *
      mean (fun z : (j : {j // j ∈ select u}) → A j.val =>
        f ((cellEquiv select stable u) z).val)
```

### class_restricted_sampling

`docs/research/future-version/lean/refine/AspisRR150Stable.lean:125`

```lean
theorem class_restricted_sampling
    (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u : (j : J) → A j) (E : ((j : J) → A j) → Prop)
    (f : ((j : J) → A j) → ℚ) :
    mean (fun v => if Cell select u v ∧ E v then f v else 0) =
      ((Fintype.card {v // Cell select u v}:ℚ) / Fintype.card ((j : J) → A j)) *
      mean (fun z : (j : {j // j ∈ select u}) → A j.val =>
        if E ((cellEquiv select stable u) z).val then
          f ((cellEquiv select stable u) z).val else 0)
```

### class_restricted_le

`docs/research/future-version/lean/refine/AspisRR150Stable.lean:139`

```lean
theorem class_restricted_le
    (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (u : (j : J) → A j) (E : ((j : J) → A j) → Prop)
    (f : ((j : J) → A j) → ℚ) (nonneg : ∀ v, 0 ≤ f v) :
    mean (fun v => if Cell select u v ∧ E v then f v else 0) ≤
      ((Fintype.card {v // Cell select u v}:ℚ) / Fintype.card ((j : J) → A j)) *
      mean (fun z : (j : {j // j ∈ select u}) → A j.val =>
        f ((cellEquiv select stable u) z).val)
```
