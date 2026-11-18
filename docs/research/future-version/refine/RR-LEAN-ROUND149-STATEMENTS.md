# Round 149 declaration inventory

Every result is a MODEL theorem or model helper. No emitted-source refinement is asserted. File contexts and complete theorem signatures follow; the unchanged imports and new definitions in each source fix every named predicate.


## AspisRR149Addressing.lean

Source sha256: `a367f913c73d7e79d9ba0e6572371782d9e03e73e1bef6d384d796bd59723b0d`.

```lean
namespace AspisRR.Round149
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
variable {I A C K O R : Type} [DecidableEq I] [DecidableEq C]
variable [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
  [Fintype C] [Fintype K] [Nonempty K] [DecidableEq K]
```


### mass_flat

Location: `docs/research/future-version/lean/refine/AspisRR149Addressing.lean:54`.

```lean
theorem mass_flat {n : Nat} (E : Space I A C K n → Prop) :
    mass E = mean (fun x => if E x then (1:ℚ) else 0)
```


### answer_mass

Location: `docs/research/future-version/lean/refine/AspisRR149Addressing.lean:61`.

```lean
theorem answer_mass {n : Nat} (g : AnswerGraph I A C K n) (h : AnswerErased g) :
    mass (answerEq g) = 1 / Fintype.card A
```


### coin_mass

Location: `docs/research/future-version/lean/refine/AspisRR149Addressing.lean:69`.

```lean
theorem coin_mass {n : Nat} (g : CoinGraph I A C K n) (h : CoinErased g) :
    mass (coinEq g) = 1 / Fintype.card K
```


### bad_bound

Location: `docs/research/future-version/lean/refine/AspisRR149Addressing.lean:84`.

```lean
theorem bad_bound {n : Nat} {PA QA PK QK : Type}
    [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK]
    (S : I → Prop) (default : A) (pre : Program I A R)
    (p : (C → K) → Round146.Code I A O)
    (aa : PA → AnswerGraph I A C K n) (ap : QA → AnswerGraph I A C K n)
    (ka : PK → CoinGraph I A C K n) (kp : QK → CoinGraph I A C K n)
    (h : Addressing S default pre p aa ap ka kp) :
    mass (fun x : Space I A C K n =>
      Round146.Bad S x.2.1 (Round141.extend default x.2.2) pre (p x.1)) ≤
      (Fintype.card PA:ℚ)/Fintype.card A + (Fintype.card QA:ℚ)/Fintype.card A +
      (Fintype.card PK:ℚ)/Fintype.card K + (Fintype.card QK:ℚ)/Fintype.card K
```


## AspisRR149Bounds.lean

Source sha256: `3f178d75bf6d4a7a9b4399bce0a78d73ef1b0a20ae8349014e555b196cc42a05`.

```lean
namespace AspisRR.Round149
open Round147 Round148
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
variable {I A O R Z C K V : Type} [DecidableEq I]
```


### actual_hidden_bound

Location: `docs/research/future-version/lean/refine/AspisRR149Bounds.lean:13`.

```lean
theorem actual_hidden_bound
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype C] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype V] [Nonempty V]
    {PA QA PK QK : Type} [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK]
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
    (range : W < Fintype.card A)
    (aa : PA → AnswerGraph I A C K n) (ap : QA → AnswerGraph I A C K n)
    (ka : PK → CoinGraph I A C K n) (kp : QK → CoinGraph I A C K n)
    (addressing : Addressing S default pre p aa ap ka kp) :
    mean (fun c : C → K => mean (fun base : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual base pre (p c) post))) ≤
      ((W:ℚ)*B/(Fintype.card A-(W:ℚ))) +
      ((Fintype.card PA:ℚ)/Fintype.card A + (Fintype.card QA:ℚ)/Fintype.card A +
        (Fintype.card PK:ℚ)/Fintype.card K + (Fintype.card QK:ℚ)/Fintype.card K)
```


### actual_hidden_two_kind_bound

Location: `docs/research/future-version/lean/refine/AspisRR149Bounds.lean:62`.

```lean
theorem actual_hidden_two_kind_bound
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype C] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype V] [Nonempty V]
    {PA QA PK QK : Type} [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK]
    (S : I → Prop) (default : A) (n B₁ B₂ W₁ W₂ : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (bounded : ∀ c, Round146.Bounded n (p c))
    (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
    (coverage : ∀ c H, Coverage S det (p c) H)
    (e : (V × ((Fin B₁ → A) × (Fin B₂ → K))) ≃ ((C → K) × ((I → A) × (Fin n → A))))
    (H : V → I → A)
    (baseline : ∀ x v, (e (x,v)).2.1 = H x)
    (coins : Set C) (slots : Set Nat)
    (split : ∀ x v w, Round141.SameRest coins slots
      (e (x,v)).1 (e (x,w)).1
      (Round141.extend default (e (x,v)).2.2) (Round141.extend default (e (x,w)).2.2))
    (ao : ∀ x, AddressOnlyOffAlias coins slots S (H x) p)
    (windows₁ : I → List A) (windows₂ : I → List K)
    (mapCarrier : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))) i,
      Round139.Hidden S det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
        (Round139.freshCache S
          (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).1) i →
      (∃ k, v.1 k ∈ windows₁ i) ∨ (∃ k, v.2 k ∈ windows₂ i))
    (budget₁ : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))),
      ((eval (Round139.programmed det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
        (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
          (eval (H x) pre).2)).1.flatMap (fun r => windows₁ r.1)).length ≤ W₁)
    (budget₂ : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))),
      ((eval (Round139.programmed det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
        (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
          (eval (H x) pre).2)).1.flatMap (fun r => windows₂ r.1)).length ≤ W₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K)
    (aa : PA → AnswerGraph I A C K n) (ap : QA → AnswerGraph I A C K n)
    (ka : PK → CoinGraph I A C K n) (kp : QK → CoinGraph I A C K n)
    (addressing : Addressing S default pre p aa ap ka kp) :
    mean (fun c : C → K => mean (fun base : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual base pre (p c) post))) ≤
      ((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      ((Fintype.card PA:ℚ)/Fintype.card A + (Fintype.card QA:ℚ)/Fintype.card A +
        (Fintype.card PK:ℚ)/Fintype.card K + (Fintype.card QK:ℚ)/Fintype.card K)
```


## AspisRR149Consequences.lean

Source sha256: `24a4d1078c1531d3ea6736dfe9d666186ce01497cbe98bb6395aa93540fa826c`.

```lean
namespace AspisRR.Round149
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
variable {I A C O R : Type} [DecidableEq I] [DecidableEq C]
```


### prefix_independence

Location: `docs/research/future-version/lean/refine/AspisRR149Consequences.lean:13`.

```lean
theorem prefix_independence {K : Type} {n : Nat} (pre : Program I A R)
    (c d : C → K) (H : I → A) (u v : Fin n → A) :
    (let x : Space I A C K n := (c,H,u); eval x.2.1 pre) =
    (let x : Space I A C K n := (d,H,v); eval x.2.1 pre)
```


### bad_bound_one_alphabet

Location: `docs/research/future-version/lean/refine/AspisRR149Consequences.lean:20`.

```lean
theorem bad_bound_one_alphabet
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A] [Fintype C]
    {n : Nat} {PA QA PK QK : Type}
    [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK]
    (S : I → Prop) (default : A) (pre : Program I A R)
    (p : (C → A) → Round146.Code I A O)
    (aa : PA → AnswerGraph I A C A n) (ap : QA → AnswerGraph I A C A n)
    (ka : PK → CoinGraph I A C A n) (kp : QK → CoinGraph I A C A n)
    (h : Addressing S default pre p aa ap ka kp) :
    mass (fun x : Space I A C A n =>
      Round146.Bad S x.2.1 (Round141.extend default x.2.2) pre (p x.1)) ≤
      ((Fintype.card PA:ℚ) + Fintype.card QA + Fintype.card PK + Fintype.card QK) /
        Fintype.card A
```


## AspisRR149Fixture.lean

Source sha256: `30ba527310a5dcf28e968f4bb70a861f2b7a99926144a01ac6f44a0bec45e156`.

```lean
namespace AspisRR.Round149.Original
open Round147 Round147.Original Round148.Original
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
```


### pre_formula

Location: `docs/research/future-version/lean/refine/AspisRR149Fixture.lean:22`.

```lean
theorem pre_formula (h : I → A) (s : A) (u : Fin 9 → A) :
    Round146.PreAny (Round139.cache (eval h pre).1) shared h
      (Round141.extend 0 u) (honest (fun _ => s)) ↔
      u 1 = h (.inl 1) ∨ u 2 = h (.inl 1)
```


### addressing

Location: `docs/research/future-version/lean/refine/AspisRR149Fixture.lean:32`.

```lean
theorem addressing : Addressing shared (0:A) pre honest aa ap emptyCoins emptyCoins
```


### union_bound

Location: `docs/research/future-version/lean/refine/AspisRR149Fixture.lean:50`.

```lean
theorem union_bound : mass (fun x : Space I A Unit A 9 =>
    Round146.Bad shared x.2.1 (Round141.extend 0 x.2.2) pre (honest x.1)) ≤ 3/8
```


### evaluated

Location: `docs/research/future-version/lean/refine/AspisRR149Fixture.lean:56`.

```lean
theorem evaluated : mass (fun x : Space I A Unit A 9 =>
    Round146.Bad shared x.2.1 (Round141.extend 0 x.2.2) pre (honest x.1)) = 11/32 ∧
    (11/32:ℚ) ≤ 3/8 ∧ (3/8:ℚ) < 1
```


### composed

Location: `docs/research/future-version/lean/refine/AspisRR149Fixture.lean:62`.

```lean
theorem composed : mean (fun c : Unit → A => mean (fun h : I → A =>
    Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) ≤ 45/56
```


### pair_list

Location: `docs/research/future-version/lean/refine/AspisRR149Fixture.lean:75`.

```lean
theorem pair_list (h : I → A) (s : A) (u : Nat → A)
    (j k : Fin 9) (hj : j ∈ renewing) (hk : k ∈ renewing) (order : j < k)
    (eq : ((run shared h u (honest (fun _ => s))).1[j.val]?).map Prod.fst =
      ((run shared h u (honest (fun _ => s))).1[k.val]?).map Prod.fst) :
    j = 3 ∧ k = 4 ∧ u 1 = u 2
```


### incidence_list

Location: `docs/research/future-version/lean/refine/AspisRR149Fixture.lean:83`.

```lean
theorem incidence_list (h : I → A) (s : A) (u : Nat → A)
    (k : Fin 9) (q : Fin 3) (hk : k ∈ renewing)
    (eq : ((run shared h u (honest (fun _ => s))).1[k.val]?).map Prod.fst =
      ((eval h pre).1[q.val]?).map Prod.fst) :
    (k = 3 ∨ k = 4) ∧ q = 2
```


## AspisRR149Graphs.lean

Source sha256: `6b32c02331d8a6e8d50002eb1fc62c2aa8b0d8c6f51848f49c0496ca21c6aa9d`.

```lean
namespace AspisRR.Round149
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
```


### graph_mass

Location: `docs/research/future-version/lean/refine/AspisRR149Graphs.lean:15`.

```lean
theorem graph_mass {J A : Type} [Fintype J] [DecidableEq J]
    [Fintype A] [Nonempty A] [DecidableEq A]
    (j : J) (target : (J → A) → A) (erased : Erased j target) :
    mean (fun u => if u j = target u then (1:ℚ) else 0) = 1 / Fintype.card A
```


### mean_mono

Location: `docs/research/future-version/lean/refine/AspisRR149Graphs.lean:28`.

```lean
theorem mean_mono {X : Type} [Fintype X] (f g : X → ℚ)
    (h : ∀ x, f x ≤ g x) : mean f ≤ mean g
```


### mean_sum

Location: `docs/research/future-version/lean/refine/AspisRR149Graphs.lean:33`.

```lean
theorem mean_sum {X T : Type} [Fintype X] [Fintype T] (f : T → X → ℚ) :
    mean (fun x => ∑ t, f t x) = ∑ t, mean (f t)
```


### cover_mass

Location: `docs/research/future-version/lean/refine/AspisRR149Graphs.lean:40`.

```lean
theorem cover_mass {X T : Type} [Fintype X] [Fintype T]
    (E : X → Prop) (cell : T → X → Prop)
    (cover : ∀ x, E x → ∃ t, cell t x) :
    mean (fun x => if E x then (1:ℚ) else 0) ≤
      ∑ t, mean (fun x => if cell t x then (1:ℚ) else 0)
```


## AspisRR149Violators.lean

Source sha256: `b684da253c98c01b9bca7bc16ea6d27ad6b66a8c51fbf51d4a99a803a4f1138f`.

```lean
namespace AspisRR.Round149.Violators
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
```


### alias_certain

Location: `docs/research/future-version/lean/refine/AspisRR149Violators.lean:20`.

```lean
theorem alias_certain (c : Unit → A) (H : Unit → A) (u : Fin 2 → A) :
    Round146.Alias S H (Round141.extend 0 u) (twice c)
```


### pre_certain

Location: `docs/research/future-version/lean/refine/AspisRR149Violators.lean:24`.

```lean
theorem pre_certain (c : Unit → A) (H : Unit → A) (u : Fin 1 → A) :
    Round146.PreAny (Round139.cache (eval H certainPre).1) S H
      (Round141.extend 0 u) (once c)
```


### alias_mass

Location: `docs/research/future-version/lean/refine/AspisRR149Violators.lean:30`.

```lean
theorem alias_mass : mass (fun x : Space Unit A Unit A 2 =>
    Round146.Alias S x.2.1 (Round141.extend 0 x.2.2) (twice x.1)) = 1
```


### pre_mass

Location: `docs/research/future-version/lean/refine/AspisRR149Violators.lean:33`.

```lean
theorem pre_mass : mass (fun x : Space Unit A Unit A 1 =>
    Round146.PreAny (Round139.cache (eval x.2.1 certainPre).1) S x.2.1
      (Round141.extend 0 x.2.2) (once x.1)) = 1
```


### alias_rejected

Location: `docs/research/future-version/lean/refine/AspisRR149Violators.lean:39`.

```lean
theorem alias_rejected (g : Unit → AnswerGraph Unit A Unit A 2) :
    ¬Addressing S (0:A) noPre twice g (Fin.elim0 : Fin 0 → _)
      (Fin.elim0 : Fin 0 → _) (Fin.elim0 : Fin 0 → _)
```


### pre_rejected

Location: `docs/research/future-version/lean/refine/AspisRR149Violators.lean:51`.

```lean
theorem pre_rejected (g : Unit → AnswerGraph Unit A Unit A 1) :
    ¬Addressing S (0:A) certainPre once (Fin.elim0 : Fin 0 → _) g
      (Fin.elim0 : Fin 0 → _) (Fin.elim0 : Fin 0 → _)
```


### feedback_target_rejected

Location: `docs/research/future-version/lean/refine/AspisRR149Violators.lean:64`.

```lean
theorem feedback_target_rejected : ¬Erased (0 : Fin 1) (fun u : Fin 1 → A => u 0)
```


### diagonal_alias

Location: `docs/research/future-version/lean/refine/AspisRR149Violators.lean:73`.

```lean
theorem diagonal_alias (z : A) (H : A → A) (u : Nat → A) :
    Round146.Alias (fun _ => False) H u (dependentProgram (diagonal z))
```


### dependence_masses

Location: `docs/research/future-version/lean/refine/AspisRR149Violators.lean:80`.

```lean
theorem dependence_masses :
    (∀ j : Fin 2, ∀ a : A, mean (fun z : A => if diagonal z j = a then (1:ℚ) else 0) = 1/8) ∧
    mean (fun z : A => if Round146.Alias (fun _ : A => False) (fun _ => (0:A))
      (fun _ => (0:A)) (dependentProgram (diagonal z)) then (1:ℚ) else 0) = 1 ∧
    ¬((1:ℚ) ≤ 1/8)
```


### feedback_mass

Location: `docs/research/future-version/lean/refine/AspisRR149Violators.lean:89`.

```lean
theorem feedback_mass :
    mean (fun u : Fin 1 → A => if u 0 = u 0 then (1:ℚ) else 0) = 1 ∧
    ¬((1:ℚ) ≤ 1/8)
```


### other_coordinate_erased

Location: `docs/research/future-version/lean/refine/AspisRR149Violators.lean:95`.

```lean
theorem other_coordinate_erased : Erased (0 : Fin 2) (fun c : Fin 2 → A => c 1)
```
