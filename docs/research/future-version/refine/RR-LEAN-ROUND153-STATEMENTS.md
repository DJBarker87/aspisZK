# Round 153 theorem statements

Every declaration below is a MODEL theorem. The declarations are transcribed
from the final compiled sources; their named definitions are the definitions
in those source files. No source refinement or release result is claimed.

## AspisRR153Acceptance.lean

Context:

```lean
namespace AspisRR.Round153.Bare
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round151
```

### AspisRR.Round153.Bare.joint_satisfier

Source: AspisRR153Acceptance.lean:15.

```lean
theorem joint_satisfier :
Round151.PathCertificate S (0:A) 1 1 pre honest post det e id
    (fun _ _ => ()) (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ)
    coins slots windows (widths 1 1) ∧
    (∀ (x : X) (u : U),
    E (freshView S x (ti x u) pre (honest (ci x u)) post) →
    ∃ i a, (i,a) ∈ (freshView S x (ti x u) pre (honest (ci x u)) post).2.2.1 ∧
      ∃ j ∈ (Finset.univ : Finset (Unit ⊕ Unit)), u j ∈ windows j i) ∧
    (∀ (x : X) (u : U), leftCount (Finset.univ : Finset (Unit ⊕ Unit)) ≤ 1 ∧
      rightCount (Finset.univ : Finset (Unit ⊕ Unit)) ≤ 1) ∧
    (1 < Fintype.card A ∧ 1 < Fintype.card A) ∧
    Round149.Addressing S (0:A) pre honest emptyAnswers emptyAnswers emptyCoins emptyCoins
```

### AspisRR.Round153.Bare.actual_no_hidden

Source: AspisRR153Acceptance.lean:29.

```lean
theorem actual_no_hidden (H : I → A) (c : Unit → A) :
    ¬HiddenEvent S det (Round146.actual H pre (honest c) post)
```

### AspisRR.Round153.Bare.all_masses

Source: AspisRR153Acceptance.lean:35.

```lean
theorem all_masses :
    mean (fun c : Unit → A => mean (fun H : I → A =>
      Round146.score E (Round146.actual H pre (honest c) post))) = 1/8 ∧
    mean (fun c : Unit → A => mean (fun H : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual H pre (honest c) post))) = 0 ∧
    Round149.mass (fun q : Round149.Space I A Unit A 1 =>
      Round146.Bad S q.2.1 (Round141.extend 0 q.2.2) pre (honest q.1)) = 0 ∧
    (1:ℚ)*(1*1/(8-1)+1*1/(8-1)) + (0+0)/8 + (0+0)/8 = 2/7
```

### AspisRR.Round153.Bare.uncovered_event

Source: AspisRR153Acceptance.lean:50.

```lean
theorem uncovered_event :
    ¬(∀ (x : X) (u : U),
      ∃ i a, (i,a) ∈ (freshView S x (ti x u) pre (honest (ci x u)) post).2.2.1 ∧
        ∃ j ∈ (∅ : Finset (Unit ⊕ Unit)), u j ∈ windows j i)
```

## AspisRR153Arms.lean

Context:

```lean
namespace AspisRR.Round153
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8PairedCommitment AspisR1
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open OraclePortCompactDraft OraclePortSelectedDraft
```

### AspisRR.Round153.terminal_arm

Source: AspisRR153Arms.lean:15.

```lean
theorem terminal_arm {R O Z : Type}
    (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (v : Round146.CompleteView Bytes State R O Z)
    (publication : CommitmentId → Option O → Nat → List State)
    (inputs : (Round133.terminalReads D z).map Prod.snd = v.2.2.1.map Prod.fst)
    (inventory : ∀ id label, label ∈ Round133.honestFor z id → label ∈ v.2.1.1.map Prod.snd)
    (visibility : ∀ id k, publication id v.2.1.2 k = Round132.shownFor z.2.2.2 id)
    (arm : Round56.Semantic D z (fun p _ kind call id tree =>
      Round64.PreimageAt D z p kind call id tree)) :
    ∃ id, HonestLabelWindow byteCandidates (publication id) v
```

### AspisRR.Round153.stored_arm

Source: AspisRR153Arms.lean:33.

```lean
theorem stored_arm {R O Z : Type}
    (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (v : Round146.CompleteView Bytes State R O Z)
    (publication : CommitmentId → Option O → Nat → List State)
    (issued : ∃ a, (z.2.1.1.forgery.stored,a) ∈ v.2.2.1)
    (inventory : ∀ id label, label ∈ Round133.honestFor z id → label ∈ v.2.1.1.map Prod.snd)
    (visibility : ∀ id k, publication id v.2.1.2 k = Round132.shownFor z.2.2.2 id)
    (arm : Round56.MissingLabelSHA D z) :
    ∃ id, HonestLabelWindow byteCandidates (publication id) v
```

## AspisRR153Consumer.lean

Context:

```lean
namespace AspisRR.Round153
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8PairedCommitment
```

### AspisRR.Round153.consumer_honest_included

Source: AspisRR153Consumer.lean:19.

```lean
theorem consumer_honest_included {R O Z : Type}
    (v : Round146.CompleteView Bytes State R O Z)
    (reads : List (VisitTrace.Origin × Bytes)) (honest shown : Nat → List State)
    (publication : Option O → Nat → List State)
    (inputs : reads.map Prod.snd = v.2.2.1.map Prod.fst)
    (inventory : ∀ k label, label ∈ honest k → label ∈ v.2.1.1.map Prod.snd)
    (visibility : ∀ k, publication v.2.1.2 k = shown k)
    (event : Round133.HiddenLabelQuery reads honest shown) :
    HonestLabelWindow byteCandidates publication v
```

### AspisRR.Round153.consumer_visibility

Source: AspisRR153Consumer.lean:33.

```lean
theorem consumer_visibility (calls : List (VisitTrace.Invocation PVSim.Round23.Provenance.SRun))
    (id : Repaired.CommitmentId) (label : State) :
    label ∉ Round132.shownFor calls id ↔ ¬ Round59.KnownLabel calls id label
```

### AspisRR.Round153.W1_budget

Source: AspisRR153Consumer.lean:43.

```lean
theorem W1_budget {T A : Type} [Fintype T] (logs : T → List (Bytes × A)) (t : T) :
    ((logs t).flatMap (fun r => byteCandidates r.1)).length ≤ W1 logs
```

### AspisRR.Round153.suffixW_read_lengths

Source: AspisRR153Consumer.lean:47.

```lean
theorem suffixW_read_lengths {A : Type} (log : List (Bytes × A)) (L : Nat)
    (lengths : ∀ r ∈ log, r.1.length ≤ L) : suffixW log ≤ log.length * (L-31)
```

### AspisRR.Round153.W1_read_lengths

Source: AspisRR153Consumer.lean:57.

```lean
theorem W1_read_lengths {T A : Type} [Fintype T]
    (logs : T → List (Bytes × A)) (Q L : Nat)
    (count : ∀ t, (logs t).length ≤ Q)
    (lengths : ∀ t r, r ∈ logs t → r.1.length ≤ L) : W1 logs ≤ Q * (L-31)
```

## AspisRR153Event.lean

Context:

```lean
namespace AspisRR.Round153
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round150.StableSelection Round151
variable {I A O R Z C K X L J : Type} [DecidableEq I]
variable [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
variable [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
variable [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
variable {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)] [∀ j, DecidableEq (Alph j)]
```

### AspisRR.Round153.off_bad_view

Source: AspisRR153Event.lean:43.

```lean
theorem off_bad_view (S : I → Prop) (H : I → A) (u : Nat → A)
    (pre : Program I A R) (p : Round146.Code I A O)
    (post : Option O → R → Program I A Z) (safe : ¬Round146.Bad S H u pre p) :
    Round146.cachedGame S H u pre p post = freshView S H u pre p post
```

### AspisRR.Round153.actual_event_bound

Source: AspisRR153Event.lean:66.

```lean
theorem actual_event_bound
    (S : I → Prop) (default : A) (n P : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J) → Alph j)) ≃ Round149.Space I A C K n) (H : X → I → A)
    (g : X → ((j : J) → Alph j) → L)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → L → ((j : J) → Alph j) → Finset J)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat)
    (E : Round146.CompleteView I A R O Z → Prop)
    (cert : Round151.PathCertificate S default n P pre p post det e H g actual ext coins slots windows W)
    (eventCover : ∀ x u, E (freshView S (H x)
      (Round141.extend default (e (x,u)).2.2) pre (p (e (x,u)).1) post) →
      ∃ i a, (i,a) ∈ (freshView S (H x)
        (Round141.extend default (e (x,u)).2.2) pre (p (e (x,u)).1) post).2.2.1 ∧
        ∃ j ∈ actual x u, u j ∈ windows j i)
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ x u, (∑ j ∈ actual x u, (W j:ℚ)/(Fintype.card (Alph j)-(W j:ℚ))) ≤ d) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score E (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*d + Round149.mass (fun q : Round149.Space I A C K n =>
        Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1))
```

### AspisRR.Round153.actual_event_two_kind_bound

Source: AspisRR153Event.lean:170.

```lean
theorem actual_event_two_kind_bound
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
    (E : Round146.CompleteView I A R O Z → Prop)
    (cert : Round151.PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (eventCover : ∀ x u, E (freshView S (H x)
      (Round141.extend default (e (x,u)).2.2) pre (p (e (x,u)).1) post) →
      ∃ i a, (i,a) ∈ (freshView S (H x)
        (Round141.extend default (e (x,u)).2.2) pre (p (e (x,u)).1) post).2.2.1 ∧
        ∃ j ∈ actual x u, u j ∈ windows j i)
    (cap₁ : ∀ x u, leftCount (actual x u) ≤ B₁)
    (cap₂ : ∀ x u, rightCount (actual x u) ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score E (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      Round149.mass (fun q : Round149.Space I A C K n =>
        Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1))
```

### AspisRR.Round153.composed_event_two_kind_bound

Source: AspisRR153Event.lean:205.

```lean
theorem composed_event_two_kind_bound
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
    (E : Round146.CompleteView I A R O Z → Prop)
    (cert : Round151.PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (eventCover : ∀ x u, E (freshView S (H x)
      (Round141.extend default (e (x,u)).2.2) pre (p (e (x,u)).1) post) →
      ∃ i a, (i,a) ∈ (freshView S (H x)
        (Round141.extend default (e (x,u)).2.2) pre (p (e (x,u)).1) post).2.2.1 ∧
        ∃ j ∈ actual x u, u j ∈ windows j i)
    (cap₁ : ∀ x u, leftCount (actual x u) ≤ B₁)
    (cap₂ : ∀ x u, rightCount (actual x u) ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K)
    (aa : PA → Round149.AnswerGraph I A C K n) (ap : QA → Round149.AnswerGraph I A C K n)
    (ka : PK → Round149.CoinGraph I A C K n) (kp : QK → Round149.CoinGraph I A C K n)
    (addressing : Round149.Addressing S default pre p aa ap ka kp) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score E (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      ((Fintype.card PA:ℚ)+(Fintype.card QA:ℚ))/Fintype.card A +
      ((Fintype.card PK:ℚ)+(Fintype.card QK:ℚ))/Fintype.card K
```

## AspisRR153Fixture.lean

Context:

```lean
namespace AspisRR.Round153.Bare
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round151 Round150.StableSelection
```

### AspisRR.Round153.Bare.run_formula

Source: AspisRR153Fixture.lean:42.

```lean
theorem run_formula (H : I → A) (c : Unit → A) (u : Nat → A) :
    run S H u (honest c) = ([(source (c ()),u 0)],some ())
```

### AspisRR.Round153.Bare.bounded

Source: AspisRR153Fixture.lean:46.

```lean
theorem bounded (c : Unit → A) : Round146.Bounded 1 (honest c)
```

### AspisRR.Round153.Bare.valid

Source: AspisRR153Fixture.lean:48.

```lean
theorem valid (c : Unit → A) : Round146.Valid (honest c) (fun _ => False)
```

### AspisRR.Round153.Bare.coverage

Source: AspisRR153Fixture.lean:49.

```lean
theorem coverage (c : Unit → A) (H : I → A) : Coverage S det (honest c) H
```

### AspisRR.Round153.Bare.safe

Source: AspisRR153Fixture.lean:51.

```lean
theorem safe (H : I → A) (c : Unit → A) (u : Nat → A) :
    ¬Round146.Bad S H u pre (honest c)
```

### AspisRR.Round153.Bare.address_only

Source: AspisRR153Fixture.lean:56.

```lean
theorem address_only : Round151.AddressOnly coins slots ci ti (fun _ _ => ()) S id honest
```

### AspisRR.Round153.Bare.map_carrier

Source: AspisRR153Fixture.lean:71.

```lean
theorem map_carrier (x : X) (u : U) (i : I)
    (hidden : Round139.Hidden S det (run S x (ti x u) (honest (ci x u))).2
      (Round139.freshCache S (run S x (ti x u) (honest (ci x u))).1) i) :
    ∃ j ∈ (Finset.univ : Finset (Unit ⊕ Unit)), u j ∈ windows j i
```

### AspisRR.Round153.Bare.certificate

Source: AspisRR153Fixture.lean:84.

```lean
theorem certificate : Round151.PathCertificate S (0:A) 1 1 pre honest post det e id
    (fun _ _ => ()) (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ)
    coins slots windows (widths 1 1)
```

### AspisRR.Round153.Bare.event_cover

Source: AspisRR153Fixture.lean:100.

```lean
theorem event_cover (x : X) (u : U)
    (event : E (freshView S x (ti x u) pre (honest (ci x u)) post)) :
    ∃ i a, (i,a) ∈ (freshView S x (ti x u) pre (honest (ci x u)) post).2.2.1 ∧
      ∃ j ∈ (Finset.univ : Finset (Unit ⊕ Unit)), u j ∈ windows j i
```

### AspisRR.Round153.Bare.addressing

Source: AspisRR153Fixture.lean:111.

```lean
theorem addressing : Round149.Addressing S (0:A) pre honest
    emptyAnswers emptyAnswers emptyCoins emptyCoins
```

### AspisRR.Round153.Bare.bound_instance

Source: AspisRR153Fixture.lean:117.

```lean
theorem bound_instance : mean (fun c : Unit → A => mean (fun H : I → A =>
    Round146.score E (Round146.actual H pre (honest c) post))) ≤ 2/7
```

### AspisRR.Round153.Bare.event_iff

Source: AspisRR153Fixture.lean:127.

```lean
theorem event_iff (v : Round146.CompleteView I A Unit Unit Unit) :
    E v ↔ ∃ i a label, (i,a) ∈ v.2.2.1 ∧ label ∈ v.2.1.1.map Prod.snd ∧ label ∈ candidates i
```

### AspisRR.Round153.Bare.cached_score

Source: AspisRR153Fixture.lean:135.

```lean
theorem cached_score (H : I → A) (c : Unit → A) (u : Nat → A) :
    Round146.score E (Round146.cachedGame S H u pre (honest c) post) =
      if u 0 = 0 then (1:ℚ) else 0
```

### AspisRR.Round153.Bare.actual_mass

Source: AspisRR153Fixture.lean:141.

```lean
theorem actual_mass : mean (fun c : Unit → A => mean (fun H : I → A =>
    Round146.score E (Round146.actual H pre (honest c) post))) = 1/8
```

### AspisRR.Round153.Bare.no_hidden_address

Source: AspisRR153Fixture.lean:158.

```lean
theorem no_hidden_address (H : I → A) (c : Unit → A) (u : Nat → A) :
    ¬ HiddenEvent S det (freshView S H u pre (honest c) post)
```

### AspisRR.Round153.Bare.evaluated

Source: AspisRR153Fixture.lean:163.

```lean
theorem evaluated :
    mean (fun c : Unit → A => mean (fun H : I → A => Round146.score E (Round146.actual H pre (honest c) post))) = 1/8 ∧
    (1*(1*1/(8-1)+1*1/(8-1)):ℚ) = 2/7 ∧ ((0+0)/8:ℚ) = 0 ∧
    ((0+0)/8:ℚ) = 0 ∧ (1/8:ℚ) > 0 ∧ (1/8:ℚ) ≤ 2/7
```

## AspisRR153LabelBound.lean

Context:

```lean
namespace AspisRR.Round153
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round150.StableSelection Round151
variable {I A O R Z C K X L J : Type} [DecidableEq I]
variable [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
variable [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
variable [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
variable {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)] [∀ j, DecidableEq (Alph j)]
```

### AspisRR.Round153.composed_label_window_bound

Source: AspisRR153LabelBound.lean:20.

```lean
theorem composed_label_window_bound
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
    (candidates : I → List A) (publication : Option O → Nat → List A)
    (candidateWindows : ∀ (j : J₁) i, windows (.inl j) i = candidates i)
    (cert : Round151.PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (ownership : ∀ x u k label,
      label ∈ (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).1.map Prod.snd →
      label ∉ publication (run S (H x) (Round141.extend default (e (x,u)).2.2) (p (e (x,u)).1)).2 k →
      ∃ j : J₁, Sum.inl j ∈ actual x u ∧ u (.inl j) = label)
    (cap₁ : ∀ x u, leftCount (actual x u) ≤ B₁)
    (cap₂ : ∀ x u, rightCount (actual x u) ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K)
    (aa : PA → Round149.AnswerGraph I A C K n) (ap : QA → Round149.AnswerGraph I A C K n)
    (ka : PK → Round149.CoinGraph I A C K n) (kp : QK → Round149.CoinGraph I A C K n)
    (addressing : Round149.Addressing S default pre p aa ap ka kp) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HonestLabelWindow candidates publication) (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      ((Fintype.card PA:ℚ)+(Fintype.card QA:ℚ))/Fintype.card A +
      ((Fintype.card PK:ℚ)+(Fintype.card QK:ℚ))/Fintype.card K
```

## AspisRR153Labels.lean

Context:

```lean
namespace AspisRR.Round153
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round151
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
```

### AspisRR.Round153.label_cover

Source: AspisRR153Labels.lean:23.

```lean
theorem label_cover {I A K R O Z J₁ J₂ : Type}
    (candidates : I → List A)
    (honest shown : Round146.CompleteView I A R O Z → Nat → List A)
    (v : Round146.CompleteView I A R O Z)
    (u : (j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) (selected : Finset (J₁ ⊕ J₂))
    (ownership : ∀ k label, label ∈ honest v k → label ∉ shown v k →
      ∃ j : J₁, Sum.inl j ∈ selected ∧ u (.inl j) = label)
    (event : LabelWindow candidates honest shown v) :
    ∃ i a, (i,a) ∈ v.2.2.1 ∧ ∃ j ∈ selected,
      u j ∈ Round151.kindWindows candidates (fun _ => []) j i
```

### AspisRR.Round153.decode_bytes

Source: AspisRR153Labels.lean:44.

```lean
theorem decode_bytes (label : State) : decodeWindow (bytes label) = some label
```

### AspisRR.Round153.byteCandidates_iff

Source: AspisRR153Labels.lean:50.

```lean
theorem byteCandidates_iff (input : Bytes) (label : State) :
    label ∈ byteCandidates input ↔ Round56.SuppliedLabel input label
```

### AspisRR.Round153.consumer_included

Source: AspisRR153Labels.lean:69.

```lean
theorem consumer_included {R O Z : Type}
    (v : Round146.CompleteView Bytes State R O Z)
    (reads : List (VisitTrace.Origin × Bytes)) (honest shown : Nat → List State)
    (inputs : reads.map Prod.snd = v.2.2.1.map Prod.fst)
    (event : Round133.HiddenLabelQuery reads honest shown) :
    LabelWindow byteCandidates (fun _ => honest) (fun _ => shown) v
```

### AspisRR.Round153.shown_excluded

Source: AspisRR153Labels.lean:86.

```lean
theorem shown_excluded {I A R O Z : Type} (candidates : I → List A)
    (honest shown : Round146.CompleteView I A R O Z → Nat → List A)
    (v : Round146.CompleteView I A R O Z)
    (allShown : ∀ k label, label ∈ honest v k → label ∈ shown v k) :
    ¬ LabelWindow candidates honest shown v
```

### AspisRR.Round153.suffix_budget

Source: AspisRR153Labels.lean:99.

```lean
theorem suffix_budget {A : Type} (log : List (Bytes × A)) :
    (log.flatMap (fun r => byteCandidates r.1)).length ≤ suffixW log
```

### AspisRR.Round153.suffixW_offsets

Source: AspisRR153Labels.lean:109.

```lean
theorem suffixW_offsets {A : Type} (log : List (Bytes × A)) :
    suffixW log = (log.flatMap (fun r => Round125.windows r.1)).length
```

### AspisRR.Round153.suffixW_consumer

Source: AspisRR153Labels.lean:117.

```lean
theorem suffixW_consumer {A : Type} (log : List (Bytes × A))
    (origin : VisitTrace.Origin) (eligible : Round133.QueryOrigin origin) :
    suffixW log = Round133.W (log.map (fun r => (origin,r.1)))
```

### AspisRR.Round153.consumer_budget

Source: AspisRR153Labels.lean:123.

```lean
theorem consumer_budget (reads : List (VisitTrace.Origin × Bytes)) (C_H k : Nat)
    (paid : Round132.C_H reads ≤ C_H)
    (verifier : Round133.verifierCompressions reads ≤ k * Round133.C_V) :
    Round133.W reads ≤ 64 * (C_H + k * 2276439)
```

## AspisRR153Obstruction.lean

Context:

```lean
namespace AspisRR.Round153
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round150.StableSelection Round151
variable {I A O R Z C K X L J : Type} [DecidableEq I]
variable [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
variable [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
variable [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
variable {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)] [∀ j, DecidableEq (Alph j)]
namespace AspisRR.Round153.Obstruction
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round151 Round150.StableSelection
```

### AspisRR.Round153.Obstruction.run_formula

Source: AspisRR153Obstruction.lean:78.

```lean
theorem run_formula (H : I → A) (c : Fin 0 → A) (u : Nat → A) :
    run S H u (honest c) = ([(none,u 0)],some ())
```

### AspisRR.Round153.Obstruction.event_iff

Source: AspisRR153Obstruction.lean:82.

```lean
theorem event_iff (v : Round146.CompleteView I A Unit Unit Unit) :
    E v ↔ ∃ i a label, (i,a) ∈ v.2.2.1 ∧ label ∈ v.2.1.1.map Prod.snd ∧ label ∈ candidates i
```

### AspisRR.Round153.Obstruction.safe

Source: AspisRR153Obstruction.lean:90.

```lean
theorem safe (H : I → A) (c : Fin 0 → A) (u : Nat → A) :
    ¬Round146.Bad S H u pre (honest c)
```

### AspisRR.Round153.Obstruction.fresh_event

Source: AspisRR153Obstruction.lean:95.

```lean
theorem fresh_event (H : I → A) (c : Fin 0 → A) (u : Nat → A) :
    E (freshView S H u pre (honest c) post)
```

### AspisRR.Round153.Obstruction.requested_certificate

Source: AspisRR153Obstruction.lean:103.

```lean
theorem requested_certificate : EventOnlyCertificate S (0:A) 1 1 pre honest post det E e Prod.snd
    (fun _ _ => ()) (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ)
    coins slots (fun _ => candidates) (fun _ => 1)
```

### AspisRR.Round153.Obstruction.uncovered_first_touch

Source: AspisRR153Obstruction.lean:138.

```lean
theorem uncovered_first_touch (H : I → A) (c : Fin 0 → A) (u : Nat → A) :
    Round139.Hidden S det (run S H u (honest c)).2
      (Round139.freshCache S (run S H u (honest c)).1) none ∧
    ¬ ∃ j : Fin 1, u 0 ∈ candidates none
```

### AspisRR.Round153.Obstruction.actual_event

Source: AspisRR153Obstruction.lean:144.

```lean
theorem actual_event (H : I → A) (c : Fin 0 → A) :
    E (Round146.actual H pre (honest c) post)
```

### AspisRR.Round153.Obstruction.numerical_failure

Source: AspisRR153Obstruction.lean:151.

```lean
theorem numerical_failure :
    mean (fun c : Fin 0 → A => mean (fun H : I → A => Round146.score E (Round146.actual H pre (honest c) post))) = 1 ∧
    Round149.mass (fun q : Round149.Space I A (Fin 0) A 1 =>
      Round146.Bad S q.2.1 (Round141.extend 0 q.2.2) pre (honest q.1)) = 0 ∧
    (1*(1*1/(8-1))+0:ℚ) = 1/7 ∧ ¬((1:ℚ) ≤ 1/7)
```

## AspisRR153Recovery.lean

Context:

```lean
namespace AspisRR.Round153
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round150.StableSelection Round151
variable {I A O R Z C K X L J : Type} [DecidableEq I]
variable [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
variable [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
variable [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
variable {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)] [∀ j, DecidableEq (Alph j)]
```

### AspisRR.Round153.hidden_recovered

Source: AspisRR153Recovery.lean:17.

```lean
theorem hidden_recovered
    (S : I → Prop) (default : A) (n P : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J) → Alph j)) ≃ Round149.Space I A C K n) (H : X → I → A)
    (g : X → ((j : J) → Alph j) → L)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → L → ((j : J) → Alph j) → Finset J)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat)
    (cert : Round151.PathCertificate S default n P pre p post det e H g actual ext coins slots windows W)
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ x u, (∑ j ∈ actual x u, (W j:ℚ)/(Fintype.card (Alph j)-(W j:ℚ))) ≤ d) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*d + Round149.mass (fun q : Round149.Space I A C K n =>
        Round146.Bad S q.2.1 (Round141.extend default q.2.2) pre (p q.1))
```
