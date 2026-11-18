# Round 148 — full source statements and references

All declarations below are MODEL results. Full hypotheses and proofs are
shown with repository-relative file and source line. No source attachment
or endpoint claim is made. The record audits each premise family.

## AspisRR148Audit.lean

Path: `docs/research/future-version/lean/refine/AspisRR148Audit.lean`; SHA256 `8d5ee3ef38c6cb3043d8ad79fcf6d1aa517c819a9b99ccb452d734976d5d90a9`.

```lean
  1 import AspisRR148Joint
  2 import AspisRR148Violators
  3 
  4 /-! Frozen round-148 model closure. No concrete client attachment. -/
  5 #check AspisRR.Round148.AddressOnlyOffAlias
  6 #check @AspisRR.Round148.actual_hidden_bound
  7 #check @AspisRR.Round148.actual_hidden_two_kind_bound
  8 #check AspisRR.Round148.Original.joint_satisfier
  9 #print axioms AspisRR.Round148.addressOnly_implies_offAlias
 10 #print axioms AspisRR.Round148.fresh_hit_bound
 11 #print axioms AspisRR.Round148.two_kind_window_bound
 12 #print axioms AspisRR.Round148.actual_hidden_transfer
 13 #print axioms AspisRR.Round148.actual_hidden_bound
 14 #print axioms AspisRR.Round148.actual_hidden_two_kind_bound
 15 #print axioms AspisRR.Round148.Original.strict_weakening
 16 #print axioms AspisRR.Round148.Original.equal_labels_alias
 17 #print axioms AspisRR.Round148.Original.joint_satisfier
 18 #print axioms AspisRR.Round148.Violators.publishing_offAlias
 19 #print axioms AspisRR.Round148.Violators.mode_offAlias
 20 #print axioms AspisRR.Round148.Violators.leaf_answer_offAlias
 21 #print axioms AspisRR.Round148.Violators.leaf_answer_mass
 22 #print axioms AspisRR.Round148.Violators.leaf_answer_other
 23 #print axioms AspisRR.Round147.Violators.unread_coverage
 24 #print axioms AspisRR.Round147.Violators.public_map
 25 #print axioms AspisRR.Round147.Violators.public_mass
 26 #print axioms AspisRR.Round147.Violators.publishing_mass
 27 #print axioms AspisRR.Round147.Violators.mode_mass
```

## AspisRR148Bounds.lean

Path: `docs/research/future-version/lean/refine/AspisRR148Bounds.lean`; SHA256 `8645c2e1a49b70bd0091e5c5bc4df8d2be71b977de2255d50fd30a6ac6f08ef7`.

```lean
  1 import AspisRR148Transfer
  2 
  3 set_option autoImplicit false
  4 noncomputable section
  5 namespace AspisRR.Round148
  6 open Round147
  7 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
  8 open AspisV8PairedCommitment
  9 attribute [local instance] Classical.propDecidable
 10 variable {I A O R Z C K V : Type} [DecidableEq I]
 11 
 12 private theorem avg_le {X : Type} [Fintype X] (f g : X → ℚ)
 13     (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
 14   unfold mean
 15   exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)
 16 private theorem avg_plus {X : Type} [Fintype X] (f g : X → ℚ) :
 17     mean (fun x => f x + g x) = mean f + mean g := by
 18   simp [mean,Finset.sum_add_distrib,add_div]
 19 
 20 /-- A literal finite product permutation, valid for ALL tests. This is the
 21 structural independence interface; it never assumes an event or a bound. -/
 22 theorem placement_law {T : Type} [Fintype V] [Fintype T]
 23     [Fintype C] [Fintype K] [Fintype I] [Fintype A] (n : Nat)
 24     (e : (V × T) ≃ ((C → K) × ((I → A) × (Fin n → A))))
 25     (f : ((C → K) × ((I → A) × (Fin n → A))) → ℚ) :
 26     mean (fun x => mean (fun v => f (e (x,v)))) =
 27       mean (fun c => mean (fun H => mean (fun u => f (c,(H,u))))) := by
 28   rw [← mean_prod]
 29   rw [mean_equiv e f]
 30   exact (mean_prod (fun c q => f (c,q))).trans
 31     (mean_congr (fun c => mean_prod (fun H u => f (c,(H,u)))))
 32 
 33 /-- MODEL theorem for the actual memoised game. Independent uniform coins,
 34 baseline and finite honest tape are reindexed by an explicit equivalence.
 35 Safe Hit is bounded before adding the single Alias-or-PreAny mass. All alphabets remain parameters. -/
 36 theorem actual_hidden_bound
 37     [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
 38     [Fintype C] [Fintype K] [Nonempty K] [DecidableEq K]
 39     [Fintype V] [Nonempty V]
 40     (S : I → Prop) (default : A) (n B W : Nat)
 41     (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
 42     (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
 43     (bounded : ∀ c, Round146.Bounded n (p c))
 44     (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
 45     (coverage : ∀ c H, Coverage S det (p c) H)
 46     (e : (V × (Fin B → A)) ≃ ((C → K) × ((I → A) × (Fin n → A))))
 47     (H : V → I → A)
 48     (baseline : ∀ x v, (e (x,v)).2.1 = H x)
 49     (coins : Set C) (slots : Set Nat)
 50     (split : ∀ x v w, Round141.SameRest coins slots
 51       (e (x,v)).1 (e (x,w)).1
 52       (Round141.extend default (e (x,v)).2.2) (Round141.extend default (e (x,w)).2.2))
 53     (ao : ∀ x, AddressOnlyOffAlias coins slots S (H x) p)
 54     (windows : I → List A)
 55     (mapCarrier : ∀ x (v : (Fin B → A)) i,
 56       Round139.Hidden S det
 57         (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
 58         (Round139.freshCache S
 59           (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).1) i →
 60       ∃ k, v k ∈ windows i)
 61     (budget : ∀ x (v : (Fin B → A)),
 62       ((eval (Round139.programmed det
 63         (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
 64         (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
 65           (eval (H x) pre).2)).1.flatMap (fun r => windows r.1)).length ≤ W)
 66     (range : W < Fintype.card A) :
 67     mean (fun c : C → K => mean (fun base : I → A =>
 68       Round146.score (HiddenEvent S det) (Round146.actual base pre (p c) post))) ≤
 69       ((W:ℚ)*B/(Fintype.card A-(W:ℚ))) +
 70       mean (fun c : C → K => mean (fun base : I → A => mean (fun u : Fin n → A =>
 71         Round146.score (fun _ : Unit => Round146.Bad S base (Round141.extend default u) pre (p c)) ()))) := by
 72   let f := fun (q : (C → K) × ((I → A) × (Fin n → A))) =>
 73     if ¬Round146.Alias S q.2.1 (Round141.extend default q.2.2) (p q.1) ∧
 74       Hit S det q.2.1 (run S q.2.1 (Round141.extend default q.2.2) (p q.1))
 75       (post (run S q.2.1 (Round141.extend default q.2.2) (p q.1)).2 (eval q.2.1 pre).2)
 76       then (1:ℚ) else 0
 77   have transfer := avg_le _ _ (fun c =>
 78     actual_hidden_transfer S default n pre (p c) post det (bounded c) (valid c) (coverage c))
 79   simp only [avg_plus] at transfer
 80   have law := placement_law n e f
 81   have hitBound : mean (fun x => mean (fun v : (Fin B → A) => f (e (x,v)))) ≤ (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
 82     refine (avg_le _ (fun _ : V => (W:ℚ)*B/(Fintype.card A-(W:ℚ))) (fun x => ?_)).trans (le_of_eq (mean_const _))
 83     have h := fresh_hit_bound (fun _ : Unit => (1:ℚ)) (by simp) (by simp) B W
 84       coins slots (fun _ v => (e (x,v)).1)
 85       (fun _ v => Round141.extend default (e (x,v)).2.2)
 86       (fun _ v w => split x v w) S (fun _ => H x) p (fun _ => ao x) det
 87       (fun _ pi => post pi (eval (H x) pre).2) windows
 88       (fun _ v => mapCarrier x v) (fun _ v => budget x v) range
 89     simpa only [Finset.univ_unique,Finset.sum_singleton,one_mul,f,Hit,baseline] using h
 90   rw [law] at hitBound
 91   dsimp only [f] at hitBound
 92   apply le_trans transfer
 93   exact add_le_add hitBound (le_refl _)
 94 
 95 /-- MODEL theorem for the actual memoised game. Independent uniform coins,
 96 baseline and finite honest tape are reindexed by an explicit equivalence.
 97 Safe Hit is bounded before adding the single Alias-or-PreAny mass. All alphabets remain parameters. -/
 98 theorem actual_hidden_two_kind_bound
 99     [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
100     [Fintype C] [Fintype K] [Nonempty K] [DecidableEq K]
101     [Fintype V] [Nonempty V]
102     (S : I → Prop) (default : A) (n B₁ B₂ W₁ W₂ : Nat)
103     (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
104     (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
105     (bounded : ∀ c, Round146.Bounded n (p c))
106     (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
107     (coverage : ∀ c H, Coverage S det (p c) H)
108     (e : (V × ((Fin B₁ → A) × (Fin B₂ → K))) ≃ ((C → K) × ((I → A) × (Fin n → A))))
109     (H : V → I → A)
110     (baseline : ∀ x v, (e (x,v)).2.1 = H x)
111     (coins : Set C) (slots : Set Nat)
112     (split : ∀ x v w, Round141.SameRest coins slots
113       (e (x,v)).1 (e (x,w)).1
114       (Round141.extend default (e (x,v)).2.2) (Round141.extend default (e (x,w)).2.2))
115     (ao : ∀ x, AddressOnlyOffAlias coins slots S (H x) p)
116     (windows₁ : I → List A) (windows₂ : I → List K)
117     (mapCarrier : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))) i,
118       Round139.Hidden S det
119         (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
120         (Round139.freshCache S
121           (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).1) i →
122       (∃ k, v.1 k ∈ windows₁ i) ∨ (∃ k, v.2 k ∈ windows₂ i))
123     (budget₁ : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))),
124       ((eval (Round139.programmed det
125         (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
126         (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
127           (eval (H x) pre).2)).1.flatMap (fun r => windows₁ r.1)).length ≤ W₁)
128     (budget₂ : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))),
129       ((eval (Round139.programmed det
130         (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
131         (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
132           (eval (H x) pre).2)).1.flatMap (fun r => windows₂ r.1)).length ≤ W₂)
133     (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
134     mean (fun c : C → K => mean (fun base : I → A =>
135       Round146.score (HiddenEvent S det) (Round146.actual base pre (p c) post))) ≤
136       ((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
137       mean (fun c : C → K => mean (fun base : I → A => mean (fun u : Fin n → A =>
138         Round146.score (fun _ : Unit => Round146.Bad S base (Round141.extend default u) pre (p c)) ()))) := by
139   let f := fun (q : (C → K) × ((I → A) × (Fin n → A))) =>
140     if ¬Round146.Alias S q.2.1 (Round141.extend default q.2.2) (p q.1) ∧
141       Hit S det q.2.1 (run S q.2.1 (Round141.extend default q.2.2) (p q.1))
142       (post (run S q.2.1 (Round141.extend default q.2.2) (p q.1)).2 (eval q.2.1 pre).2)
143       then (1:ℚ) else 0
144   have transfer := avg_le _ _ (fun c =>
145     actual_hidden_transfer S default n pre (p c) post det (bounded c) (valid c) (coverage c))
146   simp only [avg_plus] at transfer
147   have law := placement_law n e f
148   have hitBound : mean (fun x => mean (fun v : ((Fin B₁ → A) × (Fin B₂ → K)) => f (e (x,v)))) ≤ (W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)) := by
149     refine (avg_le _ (fun _ : V => (W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) (fun x => ?_)).trans (le_of_eq (mean_const _))
150     have h := two_kind_window_bound B₁ B₂ W₁ W₂ coins slots
151       (fun v w => (e (x,(v,w))).1)
152       (fun v w => Round141.extend default (e (x,(v,w))).2.2)
153       (fun v w v' w' => split x (v,w) (v',w')) S (H x) p (ao x) det
154       (fun pi => post pi (eval (H x) pre).2) windows₁ windows₂
155       (fun v w => mapCarrier x (v,w))
156       (fun v w => budget₁ x (v,w)) (fun v w => budget₂ x (v,w)) range₁ range₂
157     rw [← mean_prod] at h
158     simpa only [f,Hit,baseline] using h
159   rw [law] at hitBound
160   dsimp only [f] at hitBound
161   apply le_trans transfer
162   exact add_le_add hitBound (le_refl _)
163 
164 #print axioms placement_law
165 #print axioms actual_hidden_bound
166 #print axioms actual_hidden_two_kind_bound
167 end AspisRR.Round148
```

## AspisRR148Fixture.lean

Path: `docs/research/future-version/lean/refine/AspisRR148Fixture.lean`; SHA256 `4b9a0f6eef537d4af2ca95dfe7c6da101d0cfc5f6b00ea87561f34a12ba5a6d8`.

```lean
  1 import AspisRR148OffAlias
  2 import AspisRR147FixtureObstruction
  3 
  4 set_option autoImplicit false
  5 noncomputable section
  6 namespace AspisRR.Round148.Original
  7 open Round147 Round147.Original
  8 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
  9 open AspisV8PairedCommitment
 10 attribute [local instance] Classical.propDecidable
 11 
 12 theorem alias_formula (h : I → A) (s : A) (u : Nat → A) :
 13     Round146.Alias shared h u (honest (fun _ => s)) ↔ u 1 = u 2 := by
 14   by_cases hz : u 1 = 0 <;>
 15     simp [hz,Round146.Alias,Round146.Core.Alias,Round146.Core.event,
 16       Round146.lower,honest,tail,lastMode,shared,put,source,leaf,parent]
 17   all_goals aesop
 18 
 19 theorem address_only_off_alias (h : I → A) :
 20     AddressOnlyOffAlias coins slots shared h honest := by
 21   constructor
 22   · intro c d u v hr hu hv
 23     have h1 := hr.2 1 (by norm_num [slots])
 24     have h3 := hr.2 3 (by norm_num [slots])
 25     have h6 := hr.2 6 (by norm_num [slots])
 26     have h7 := hr.2 7 (by norm_num [slots])
 27     have ce : c = fun _ => c () := funext (fun j => by cases j; rfl)
 28     have de : d = fun _ => d () := funext (fun j => by cases j; rfl)
 29     rw [ce] at hu
 30     rw [de] at hv
 31     have nu := (alias_formula h (c ()) u).not.mp hu
 32     have nv := (alias_formula h (d ()) v).not.mp hv
 33     rw [ce,de]
 34     simp only [run_formula,trace_formula,nu,nv,ite_false]
 35     refine ⟨by simp only [h1,h3,h6],rfl,?_,?_,by simp only [h1]⟩
 36     · simp [shared,source,leaf,parent]
 37     · intro j hj
 38       match j with
 39       | 0 => rfl
 40       | 1 => simp [h1]
 41       | 2 => simp [slots] at hj
 42       | 3 => simp [h3]
 43       | 4 => simp [slots] at hj
 44       | 5 => simp [h3]
 45       | 6 => simp [h6]
 46       | 7 | 8 => simp [h7]
 47       | n+9 => simp
 48   · intro c u j hj
 49     have ce : c = fun _ => c () := funext (fun j => by cases j; rfl)
 50     rw [ce,trace_formula]
 51     simp only [slots,Set.mem_insert_iff,Set.mem_singleton_iff] at hj
 52     rcases hj with rfl | rfl <;> rfl
 53 
 54 /-- The tape used by the original obstruction has coincident labels. -/
 55 theorem equal_labels_alias (h : I → A) (s : A) (u : Nat → A)
 56     (eq : u 1 = u 2) : Round146.Alias shared h u (honest (fun _ => s)) :=
 57   (alias_formula h s u).mpr eq
 58 
 59 /-- Strict weakening on the literal ORIGINAL program and carrier positions. -/
 60 theorem strict_weakening :
 61     AddressOnlyOffAlias coins slots shared (fun _ => (0:A)) honest ∧
 62     ¬AddressOnly coins slots shared (fun _ => (0:A)) honest :=
 63   ⟨address_only_off_alias _,not_address_only⟩
 64 
 65 #print axioms alias_formula
 66 #print axioms address_only_off_alias
 67 #print axioms equal_labels_alias
 68 #print axioms strict_weakening
 69 end AspisRR.Round148.Original
```

## AspisRR148Hit.lean

Path: `docs/research/future-version/lean/refine/AspisRR148Hit.lean`; SHA256 `2767506258705d9f971b47b728e83ccabf1fa8c8d327fe7de473113b56d1587a`.

```lean
  1 import AspisRR148OffAlias
  2 
  3 set_option autoImplicit false
  4 noncomputable section
  5 namespace AspisRR.Round148
  6 open Round147
  7 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
  8 open AspisV8PairedCommitment
  9 open AspisRR.Round139 (touched)
 10 attribute [local instance] Classical.propDecidable
 11 variable {I A O R : Type} [DecidableEq I]
 12 
 13 theorem fresh_hit_bound {V C K : Type} [Fintype V]
 14     [DecidableEq I] [Fintype A] [Nonempty A] [DecidableEq A]
 15     (weight : V → ℚ) (positive : ∀ x, 0 ≤ weight x)
 16     (normalized : ∑ x, weight x = 1) (B W : Nat)
 17     (coinSet : Set C) (tapeSet : Set Nat)
 18     (coinInput : V → (Fin B → A) → C → K)
 19     (tapeInput : V → (Fin B → A) → Nat → A)
 20     (split : ∀ x v w, Round141.SameRest coinSet tapeSet (coinInput x v) (coinInput x w)
 21       (tapeInput x v) (tapeInput x w))
 22     (shared : I → Prop) (H : V → I → A) (p : (C → K) → Round146.Code I A O)
 23     (structureOnly : ∀ x, AddressOnlyOffAlias coinSet tapeSet shared (H x) p)
 24     (det : Option O → I → Option A) (suffix : V → Option O → Program I A R)
 25     (windows : I → List A)
 26     (mapCarrier : ∀ x v i,
 27       Round139.Hidden shared det (run shared (H x) (tapeInput x v) (p (coinInput x v))).2
 28         (Round139.freshCache shared (run shared (H x) (tapeInput x v) (p (coinInput x v))).1) i →
 29       ∃ k, v k ∈ windows i)
 30     (budget : ∀ x v,
 31       ((eval (Round139.programmed det
 32         (run shared (H x) (tapeInput x v) (p (coinInput x v))).2 (H x))
 33         (suffix x (run shared (H x) (tapeInput x v) (p (coinInput x v))).2)).1.flatMap
 34         (fun r => windows r.1)).length ≤ W)
 35     (range : W < Fintype.card A) :
 36     (∑ x, weight x * mean (fun v : Fin B → A =>
 37       if ¬Round146.Alias shared (H x) (tapeInput x v) (p (coinInput x v)) ∧
 38         touched (Round139.Hidden shared det
 39           (run shared (H x) (tapeInput x v) (p (coinInput x v))).2
 40           (Round139.freshCache shared (run shared (H x) (tapeInput x v) (p (coinInput x v))).1))
 41         (Round139.programmed det (run shared (H x) (tapeInput x v) (p (coinInput x v))).2 (H x))
 42         (suffix x (run shared (H x) (tapeInput x v) (p (coinInput x v))).2)
 43       then (1:ℚ) else 0)) ≤ (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
 44   let safe := fun x v => ¬Round146.Alias shared (H x) (tapeInput x v) (p (coinInput x v))
 45   let ref := fun x => representative (safe x)
 46   let honestRun := fun x v => run shared (H x) (tapeInput x v) (p (coinInput x v))
 47   let sim := fun x v => eval (Round139.programmed det (honestRun x v).2 (H x))
 48     (suffix x (honestRun x v).2)
 49   have blind : ∀ x v, safe x v → sim x v = sim x (ref x) := by
 50     intro x v hv
 51     have eq := ((structureOnly x).1 _ _ _ _ (split x v (ref x)) hv
 52       (representative_safe (safe x) v hv)).1
 53     dsimp only [sim,honestRun]
 54     rw [eq]
 55   have bound := Round141.hidden_window_bound weight positive normalized B W
 56     (fun x => sim x (ref x))
 57     (fun x v i => safe x v ∧ Round139.Hidden shared det (honestRun x v).2
 58       (Round139.freshCache shared (honestRun x v).1) i)
 59     windows (fun x v i hi => mapCarrier x v i hi.2) (fun x => budget x (ref x)) range
 60   convert bound using 1
 61   apply Finset.sum_congr rfl
 62   intro x _
 63   congr 1
 64   apply mean_congr
 65   intro v
 66   rw [Round141.touched_log]
 67   by_cases hv : safe x v
 68   · simp only [show (¬Round146.Alias shared (H x) (tapeInput x v)
 69         (p (coinInput x v))) = True from propext (iff_true_intro hv),true_and]
 70     change (if ∃ i a, (i,a) ∈ (sim x v).1 ∧ _ then (1:ℚ) else 0) = _
 71     simp only [blind x v hv,hv,true_and]
 72     rfl
 73   · simp only [show (¬Round146.Alias shared (H x) (tapeInput x v)
 74         (p (coinInput x v))) = False from propext (iff_false_intro hv),false_and,ite_false]
 75     simp only [show safe x v = False from propext (iff_false_intro hv),false_and,and_false,
 76       exists_const,exists_false,ite_false]
 77 
 78 /-- Two alphabets, independent blocks, at one fixed rest. The simulation is
 79 proved blind by the same structural predicate, not assumed blind. -/
 80 theorem two_kind_window_bound {C K : Type}
 81     [Fintype A] [Nonempty A] [DecidableEq A]
 82     [Fintype K] [Nonempty K] [DecidableEq K]
 83     (B₁ B₂ W₁ W₂ : Nat) (coins : Set C) (slots : Set Nat)
 84     (ci : (Fin B₁ → A) → (Fin B₂ → K) → C → K)
 85     (ti : (Fin B₁ → A) → (Fin B₂ → K) → Nat → A)
 86     (split : ∀ v w v' w', Round141.SameRest coins slots (ci v w) (ci v' w') (ti v w) (ti v' w'))
 87     (S : I → Prop) (H : I → A) (p : (C → K) → Round146.Code I A O)
 88     (ao : AddressOnlyOffAlias coins slots S H p)
 89     (det : Option O → I → Option A) (post : Option O → Program I A R)
 90     (windows₁ : I → List A) (windows₂ : I → List K)
 91     (mapCarrier : ∀ v w i,
 92       Round139.Hidden S det (run S H (ti v w) (p (ci v w))).2
 93         (Round139.freshCache S (run S H (ti v w) (p (ci v w))).1) i →
 94       (∃ k, v k ∈ windows₁ i) ∨ (∃ k, w k ∈ windows₂ i))
 95     (budget₁ : ∀ v w, ((eval (Round139.programmed det (run S H (ti v w) (p (ci v w))).2 H)
 96       (post (run S H (ti v w) (p (ci v w))).2)).1.flatMap (fun r => windows₁ r.1)).length ≤ W₁)
 97     (budget₂ : ∀ v w, ((eval (Round139.programmed det (run S H (ti v w) (p (ci v w))).2 H)
 98       (post (run S H (ti v w) (p (ci v w))).2)).1.flatMap (fun r => windows₂ r.1)).length ≤ W₂)
 99     (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
100     mean (fun v : Fin B₁ → A => mean (fun w : Fin B₂ → K =>
101       if ¬Round146.Alias S H (ti v w) (p (ci v w)) ∧
102         touched (Round139.Hidden S det (run S H (ti v w) (p (ci v w))).2
103         (Round139.freshCache S (run S H (ti v w) (p (ci v w))).1))
104         (Round139.programmed det (run S H (ti v w) (p (ci v w))).2 H)
105         (post (run S H (ti v w) (p (ci v w))).2) then (1:ℚ) else 0)) ≤
106       (W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)) := by
107   let safe := fun q : (Fin B₁ → A) × (Fin B₂ → K) =>
108     ¬Round146.Alias S H (ti q.1 q.2) (p (ci q.1 q.2))
109   let ref := representative safe
110   let sim := fun v w => eval (Round139.programmed det (run S H (ti v w) (p (ci v w))).2 H)
111     (post (run S H (ti v w) (p (ci v w))).2)
112   have blind : ∀ v w, safe (v,w) → sim v w = sim ref.1 ref.2 := by
113     intro v w hv
114     have eq := (ao.1 _ _ _ _ (split v w ref.1 ref.2) hv
115       (representative_safe safe (v,w) hv)).1
116     dsimp only [sim]
117     rw [eq]
118   have h := Round141.two_kind_window_bound B₁ B₂ W₁ W₂ (sim ref.1 ref.2)
119     (fun v w i => safe (v,w) ∧ Round139.Hidden S det (run S H (ti v w) (p (ci v w))).2
120       (Round139.freshCache S (run S H (ti v w) (p (ci v w))).1) i)
121     windows₁ windows₂ (fun v w i hi => mapCarrier v w i hi.2)
122     (budget₁ ref.1 ref.2) (budget₂ ref.1 ref.2) range₁ range₂
123   convert h using 1
124   apply mean_congr; intro v
125   apply mean_congr; intro w
126   rw [Round141.touched_log]
127   by_cases hv : safe (v,w)
128   · change (if safe (v,w) ∧ ∃ i a, (i,a) ∈ (sim v w).1 ∧ _ then (1:ℚ) else 0) = _
129     simp only [blind v w hv,hv,true_and]
130   · change (if safe (v,w) ∧ _ then (1:ℚ) else 0) = _
131     simp only [hv,false_and,and_false,exists_const,exists_false,ite_false]
132 
133 #print axioms fresh_hit_bound
134 #print axioms two_kind_window_bound
135 end AspisRR.Round148
```

## AspisRR148Joint.lean

Path: `docs/research/future-version/lean/refine/AspisRR148Joint.lean`; SHA256 `fd50926b3a296c8f02d02f2fdaf5cf5ae1e55768059b16bb919047951fd2ff33`.

```lean
  1 import AspisRR148Fixture
  2 import AspisRR148Bounds
  3 
  4 set_option autoImplicit false
  5 noncomputable section
  6 namespace AspisRR.Round148.Original
  7 open Round147 Round147.Original
  8 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
  9 open AspisV8PairedCommitment
 10 attribute [local instance] Classical.propDecidable
 11 attribute [local irreducible] mean
 12 -- Match the generic product theorem's classical index equality.
 13 local instance unitEquality : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
 14 
 15 abbrev Rest := (I → A) × (Fin 7 → A)
 16 /-- Product permutation: seed, hidden label, hidden leaf answer are the
 17 three carriers. The seven other tape slots remain in rest. -/
 18 def packing : (Rest × (Fin 3 → A)) ≃ ((Unit → A) × ((I → A) × (Fin 9 → A))) where
 19   toFun x := (fun _ => x.2 0,x.1.1,fullTape x.1.2 x.2)
 20   invFun x := ((x.2.1,![x.2.2 0,x.2.2 1,x.2.2 3,x.2.2 5,x.2.2 6,x.2.2 7,x.2.2 8]),
 21     ![x.1 (),x.2.2 2,x.2.2 4])
 22   left_inv x := by
 23     apply Prod.ext
 24     · apply Prod.ext
 25       · rfl
 26       · funext j; fin_cases j <;> rfl
 27     · funext j; fin_cases j <;> rfl
 28   right_inv x := by
 29     apply Prod.ext
 30     · funext j; cases j; rfl
 31     · apply Prod.ext
 32       · rfl
 33       · funext j; fin_cases j <;> rfl
 34 
 35 theorem sampling_law (f : ((Unit → A) × ((I → A) × (Fin 9 → A))) → ℚ) :
 36     mean (fun x : Rest => mean (fun v : Fin 3 → A => f (packing (x,v)))) =
 37       mean (fun c : Unit → A => mean (fun h : I → A => mean (fun u : Fin 9 → A => f (c,h,u)))) :=
 38   placement_law (I := I) (A := A) (C := Unit) (K := A) (V := Rest) (T := Fin 3 → A) 9 packing f
 39 
 40 theorem bound_instance :
 41     mean (fun c : Unit → A => mean (fun h : I → A =>
 42       Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) ≤
 43       3/7 + mean (fun c : Unit → A => mean (fun h : I → A => mean (fun u : Fin 9 → A =>
 44         Round146.score (fun _ : Unit => Round146.Bad shared h (Round141.extend 0 u) pre (honest c)) ()))) := by
 45   have b := actual_hidden_bound (I := I) (A := A) (C := Unit) (K := A) (V := Rest) shared (0:A) 9 3 1 pre honest post det
 46     (fun c => bounded (c ())) (fun c => valid (c ())) (fun c h => coverage h (c ()))
 47     packing (fun x : Rest => x.1) (by intros; rfl) coins slots
 48     (fun x v w => rest_product x.2 v w) (fun x => address_only_off_alias x.1) windows
 49     (fun x v => window_map x.1 x.2 v) (fun x v => budget x.1 (v 0) (tape x.2 v)) (by norm_num)
 50   norm_num at b ⊢
 51   exact b
 52 
 53 theorem actual_score (h : I → A) (s : A) :
 54     Round146.score (HiddenEvent shared det)
 55       (Round146.actual h pre (honest (fun _ => s)) post) = if s = 0 then 1 else 0 := by
 56   by_cases hm : h (source 0 s) = 0 <;>
 57     simp [Round146.score,Round146.Core.score,HiddenEvent,Round146.actual_plain,Round143.actual,
 58       Round146.erase,honest,tail,lastMode,hm,pre,post,eval,Round139.Hidden,
 59       shared,det,Round139.freshCache,Round139.cache,put,source,leaf,parent,eq_comm]
 60 
 61 theorem actual_mass : mean (fun c : Unit → A => mean (fun h : I → A =>
 62     Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) = 1/8 := by
 63   have point (c : Unit → A) (h : I → A) :
 64       Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post) =
 65         if c () = 0 then 1 else 0 := by
 66     exact actual_score h (c ())
 67   simp_rw [point,mean_const]
 68   rw [resample_cell ()]
 69   simp only [Function.update_self,mean_const]
 70   norm_num [mean]
 71 
 72 theorem bad_formula (h : I → A) (s : A) (u : Fin 9 → A) :
 73     Round146.Bad shared h (Round141.extend 0 u) pre (honest (fun _ => s)) ↔
 74       u 1 = u 2 ∨ u 1 = h (.inl 1) ∨ u 2 = h (.inl 1) := by
 75   by_cases hz : u 1 = 0 <;>
 76     simp [hz,Round146.Bad,Round146.Alias,Round146.PreAny,Round146.Core.Alias,
 77       Round146.Core.PreAny,Round146.Core.event,Round146.lower,pre,eval,honest,tail,lastMode,
 78       shared,Round139.cache,put,source,leaf,parent,Round141.extend]
 79   all_goals aesop
 80 
 81 private theorem bad_two (c : A) :
 82     mean (fun a : A => mean (fun b : A =>
 83       if a = b ∨ a = c ∨ b = c then (1:ℚ) else 0)) = 11/32 := by
 84   simp only [mean,Fin.sum_univ_succ]
 85   fin_cases c <;> norm_num
 86 
 87 theorem bad_mass : mean (fun c : Unit → A => mean (fun h : I → A => mean (fun u : Fin 9 → A =>
 88     Round146.score (fun _ : Unit => Round146.Bad shared h (Round141.extend 0 u) pre (honest c)) ()))) = 11/32 := by
 89   have point (c : Unit → A) (h : I → A) (u : Fin 9 → A) :
 90       Round146.Bad shared h (Round141.extend 0 u) pre (honest c) ↔
 91         u 1 = u 2 ∨ u 1 = h (.inl 1) ∨ u 2 = h (.inl 1) := bad_formula h (c ()) u
 92   simp only [Round146.score,Round146.Core.score,point]
 93   have inner (h : I → A) : mean (fun u : Fin 9 → A =>
 94       if u 1 = u 2 ∨ u 1 = h (.inl 1) ∨ u 2 = h (.inl 1) then (1:ℚ) else 0) = 11/32 := by
 95     rw [AspisGeneric.mean_vector_succ]
 96     change mean (fun _ : A => mean (fun v : Fin 8 → A =>
 97       if v 0 = v 1 ∨ v 0 = h (.inl 1) ∨ v 1 = h (.inl 1) then (1:ℚ) else 0)) = 11/32
 98     rw [mean_const,AspisGeneric.mean_vector_succ]
 99     change mean (fun a : A => mean (fun v : Fin 7 → A =>
100       if a = v 0 ∨ a = h (.inl 1) ∨ v 0 = h (.inl 1) then (1:ℚ) else 0)) = 11/32
101     conv_lhs => arg 1; ext a; rw [AspisGeneric.mean_vector_succ]
102     change mean (fun a : A => mean (fun b : A => mean (fun _ : Fin 6 → A =>
103       if a = b ∨ a = h (.inl 1) ∨ b = h (.inl 1) then (1:ℚ) else 0))) = 11/32
104     simp only [mean_const]
105     exact bad_two _
106   simp only [inner,mean_const]
107 
108 /-- All premise families on ONE seeded, shared-prefix, adaptive-mode MEMO
109 fixture, followed by the FINAL theorem instance and exact actual/bad masses. -/
110 theorem joint_satisfier :
111     (∀ s, Round146.Valid (honest (fun _ => s)) (fun _ => False)) ∧
112     (∀ s, Round146.Bounded 9 (honest (fun _ => s))) ∧
113     (∀ h s, Coverage shared det (honest (fun _ => s)) h) ∧
114     (∀ h, AddressOnlyOffAlias coins slots shared h honest) ∧
115     (∀ rest v w, Round141.SameRest coins slots (fun _ : Unit => v 0) (fun _ => w 0)
116       (tape rest v) (tape rest w)) ∧
117     (∀ h rest v i, Round139.Hidden shared det
118       (run shared h (tape rest v) (honest (fun _ => v 0))).2
119       (Round139.freshCache shared (run shared h (tape rest v) (honest (fun _ => v 0))).1) i →
120       ∃ k, v k ∈ windows i) ∧
121     (∀ h s u, ((eval (Round139.programmed det (run shared h u (honest (fun _ => s))).2 h)
122       (post (run shared h u (honest (fun _ => s))).2 (eval h pre).2)).1.flatMap
123         (fun r => windows r.1)).length ≤ 1) ∧
124     (1 < Fintype.card A) ∧
125     mean (fun c : Unit → A => mean (fun h : I → A => Round146.score (HiddenEvent shared det)
126       (Round146.actual h pre (honest c) post))) = 1/8 ∧
127     mean (fun c : Unit → A => mean (fun h : I → A => mean (fun u : Fin 9 → A =>
128       Round146.score (fun _ : Unit => Round146.Bad shared h (Round141.extend 0 u) pre (honest c)) ()))) = 11/32 ∧
129     mean (fun c : Unit → A => mean (fun h : I → A => Round146.score (HiddenEvent shared det)
130       (Round146.actual h pre (honest c) post))) ≤ 3/7+11/32 ∧
131     (0:ℚ) < 1/8 ∧ (1/8:ℚ) ≤ 173/224 := by
132   refine ⟨valid,bounded,coverage,address_only_off_alias,rest_product,window_map,budget,by norm_num,
133     actual_mass,bad_mass,?_,by norm_num,by norm_num⟩
134   simpa only [bad_mass] using bound_instance
135 
136 #print axioms sampling_law
137 #print axioms bound_instance
138 #print axioms actual_score
139 #print axioms actual_mass
140 #print axioms bad_formula
141 #print axioms bad_mass
142 #print axioms joint_satisfier
143 end AspisRR.Round148.Original
```

## AspisRR148OffAlias.lean

Path: `docs/research/future-version/lean/refine/AspisRR148OffAlias.lean`; SHA256 `d66adbdb9249e576ade7d8a2ecf3064f8a447d3d4c256650356f37b4866c992e`.

```lean
  1 import AspisRR147Bounds
  2 
  3 set_option autoImplicit false
  4 noncomputable section
  5 namespace AspisRR.Round148
  6 open Round147
  7 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
  8 open AspisV8PairedCommitment
  9 open AspisRR.Round139 (touched)
 10 attribute [local instance] Classical.propDecidable
 11 variable {I A O R : Type} [DecidableEq I]
 12 
 13 /-- Carrier-oblivious observations on BOTH non-Alias runs. Compare two honest runs
 14 with only designated carrier inputs changed. No suffix, Hit or probability occurs; Alias is the structural
 15 renewal-collision test from round 146. In addition to the round-141 observations, retain ORIGINAL modes.
 16 A designated tape carrier MUST actually be consumed, never a discarded slot. -/
 17 def AddressOnlyOffAlias {C K : Type} (coins : Set C) (slots : Set Nat)
 18     (S : I → Prop) (H : I → A) (p : (C → K) → Round146.Code I A O) : Prop :=
 19   (∀ c d u v, Round141.SameRest coins slots c d u v →
 20     ¬Round146.Alias S H u (p c) → ¬Round146.Alias S H v (p d) →
 21     let r := run S H u (p c)
 22     let s := run S H v (p d)
 23     r.2 = s.2 ∧ r.1.length = s.1.length ∧
 24     r.1.map (fun x => decide (S x.1)) = s.1.map (fun x => decide (S x.1)) ∧
 25     (∀ j, j ∉ slots → r.1[j]?.map Prod.snd = s.1[j]?.map Prod.snd) ∧
 26     (trace S H u (p c) (fun _ => none) 0).map Prod.fst =
 27       (trace S H v (p d) (fun _ => none) 0).map Prod.fst) ∧
 28   (∀ c u j, j ∈ slots →
 29     ((trace S H u (p c) (fun _ => none) 0)[j]?).map Prod.snd = some true)
 30 
 31 
 32 theorem addressOnly_implies_offAlias {C K : Type} (coins : Set C) (slots : Set Nat)
 33     (S : I → Prop) (H : I → A) (p : (C → K) → Round146.Code I A O)
 34     (h : AddressOnly coins slots S H p) : AddressOnlyOffAlias coins slots S H p :=
 35   ⟨fun c d u v rest _ _ => h.1 c d u v rest, h.2⟩
 36 
 37 /-- Choose one safe representative when one exists. The empty safe fibre
 38 has no event mass; it need not have a safe completion. -/
 39 def representative {X : Type} [Nonempty X] (safe : X → Prop) : X :=
 40   if h : ∃ x, safe x then Classical.choose h else Classical.choice inferInstance
 41 
 42 theorem representative_safe {X : Type} [Nonempty X] (safe : X → Prop)
 43     (x : X) (hx : safe x) : safe (representative safe) := by
 44   have h : ∃ x, safe x := ⟨x,hx⟩
 45   simp only [representative,dif_pos h]
 46   exact Classical.choose_spec h
 47 
 48 #print axioms addressOnly_implies_offAlias
 49 #print axioms representative_safe
 50 end AspisRR.Round148
```

## AspisRR148Transfer.lean

Path: `docs/research/future-version/lean/refine/AspisRR148Transfer.lean`; SHA256 `6095827cc03b2bc59804bab76b551a3a8a9b16ebaaee88611cbd5679eb107322`.

```lean
  1 import AspisRR148Hit
  2 
  3 set_option autoImplicit false
  4 noncomputable section
  5 namespace AspisRR.Round148
  6 open Round147
  7 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
  8 open AspisV8PairedCommitment
  9 open AspisRR.Round139 (touched)
 10 attribute [local instance] Classical.propDecidable
 11 variable {I A O R Z : Type} [DecidableEq I]
 12 
 13 private theorem avg_mono {X : Type} [Fintype X] (f g : X → ℚ)
 14     (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
 15   unfold mean
 16   exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)
 17 private theorem avg_add {X : Type} [Fintype X] (f g : X → ℚ) :
 18     mean (fun x => f x + g x) = mean f + mean g := by
 19   simp [mean,Finset.sum_add_distrib,add_div]
 20 
 21 
 22 /-- Keep the safe Hit branch before paying the single Bad union. -/
 23 theorem cached_hidden_le (S : I → Prop) (H : I → A) (u : Nat → A)
 24     (pre : Program I A R) (p : Round146.Code I A O)
 25     (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
 26     (cov : Coverage S det p H) :
 27     Round146.score (HiddenEvent S det) (Round146.cachedGame S H u pre p post) ≤
 28       (if ¬Round146.Alias S H u p ∧
 29         Hit S det H (run S H u p) (post (run S H u p).2 (eval H pre).2)
 30       then (1:ℚ) else 0) +
 31       Round146.score (fun _ : Unit => Round146.Bad S H u pre p) () := by
 32   by_cases hb : Round146.Bad S H u pre p
 33   · unfold Round146.score Round146.Core.score
 34     simp only [hb,ite_true]
 35     split_ifs <;> norm_num
 36   · have na : ¬Round146.Alias S H u p := fun h => hb (Or.inl h)
 37     simpa only [na,not_false_eq_true,true_and] using Round147.cached_hidden_le S H u pre p post det cov
 38 
 39 theorem actual_hidden_transfer [Fintype I] [Fintype A] [Nonempty A]
 40     (S : I → Prop) (default : A) (n : Nat)
 41     (pre : Program I A R) (p : Round146.Code I A O)
 42     (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
 43     (bound : Round146.Bounded n p) (valid : Round146.Valid p (fun _ => False))
 44     (cov : ∀ H, Coverage S det p H) :
 45     mean (fun H => Round146.score (HiddenEvent S det) (Round146.actual H pre p post)) ≤
 46       mean (fun H => mean (fun u : Fin n → A =>
 47         if ¬Round146.Alias S H (Round141.extend default u) p ∧
 48         Hit S det H (run S H (Round141.extend default u) p)
 49           (post (run S H (Round141.extend default u) p).2 (eval H pre).2) then (1:ℚ) else 0)) +
 50       mean (fun H => mean (fun u : Fin n → A =>
 51         Round146.score (fun _ : Unit => Round146.Bad S H (Round141.extend default u) pre p) ())) := by
 52   rw [Round146.retained_sampling S default n pre p post bound valid]
 53   have h := avg_mono _ _ (fun H => avg_mono _ _ (fun u : Fin n → A =>
 54     cached_hidden_le S H (Round141.extend default u) pre p post det (cov H)))
 55   simpa only [avg_add] using h
 56 
 57 #print axioms cached_hidden_le
 58 #print axioms actual_hidden_transfer
 59 end AspisRR.Round148
```

## AspisRR148Violators.lean

Path: `docs/research/future-version/lean/refine/AspisRR148Violators.lean`; SHA256 `3e1b4152522cf5b56e0a0d999d434190711e122f3ee5ad5971f1e55df1ce39ad`.

```lean
  1 import AspisRR148OffAlias
  2 import AspisRR147Violators
  3 
  4 set_option autoImplicit false
  5 noncomputable section
  6 namespace AspisRR.Round148.Violators
  7 open Round147 Round147.Violators
  8 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
  9 open AspisV8PairedCommitment
 10 attribute [local instance] Classical.propDecidable
 11 
 12 theorem publishing_safe (u : Nat → Round140.A) :
 13     ¬Round146.Alias Round140.shared Round140.H u publishing := by
 14   simp [Round146.Alias,Round146.Core.Alias,Round146.Core.event,Round146.lower,
 15     publishing,Round146.fixed,Round140.publishesLabel,Round140.shared,put]
 16   have h10 : (u 1).val ≠ 10 := by omega
 17   have h11 : (u 1).val ≠ 11 := by omega
 18   simp [h10,h11]
 19 
 20 theorem publishing_offAlias : ¬AddressOnlyOffAlias (Set.univ : Set Unit) ({1} : Set Nat)
 21     Round140.shared Round140.H (fun _ : Unit → Round140.A => publishing) := by
 22   intro h
 23   have hr : Round141.SameRest (Set.univ : Set Unit) ({1} : Set Nat)
 24       (fun _ => (0:Round140.A)) (fun _ => (0:Round140.A))
 25       (Round140.tape 0) (Round140.tape 1) := by
 26     refine ⟨by simp,?_⟩
 27     intro j hj
 28     exact Round140.tapes_same_rest 0 1 j (by simpa using hj)
 29   have eq := (h.1 _ _ _ _ hr (publishing_safe _) (publishing_safe _)).1
 30   norm_num [publishing,renew_run,Round140.publishesLabel,Round139.fresh,Round140.shared,Round140.tape] at eq
 31 
 32 theorem mode_safe (s : A) (u : Nat → A) :
 33     ¬Round146.Alias modeShared modeH u (modeProgram (fun _ => s)) := by
 34   by_cases hs : s = 0 <;>
 35     simp [Round146.Alias,Round146.Core.Alias,Round146.Core.event,Round146.lower,
 36       modeProgram,modeShared,hs,put]
 37 
 38 theorem mode_offAlias : ¬AddressOnlyOffAlias (Set.univ : Set Unit) (∅ : Set Nat)
 39     modeShared modeH modeProgram := by
 40   intro h
 41   have eq := (h.1 (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0)
 42     ⟨by simp,by simp⟩ (mode_safe _ _) (mode_safe _ _)).2.2.2.2
 43   norm_num [trace,modeProgram,modeShared,put] at eq
 44 
 45 /-- Publication of a leaf ANSWER, followed by a parent addressed by that
 46 answer. Distinct address tags make EVERY tape non-Alias. -/
 47 abbrev J := Unit ⊕ A
 48 def leafLeak (_ : Unit → A) : Round146.Code J A A :=
 49   .ask .renew (.inl ()) (fun a => .ask .renew (.inr a) (fun _ => .done a))
 50 def leakShared (_ : J) : Prop := False
 51 def leakH (_ : J) : A := 0
 52 def leakDet (pi : Option A) (j : J) : Option A :=
 53   match j with | .inl _ => pi | .inr _ => none
 54 def leakPost (pi : Option A) : Program J A A := .ask (.inr (pi.getD 0)) (fun a => .done a)
 55 def leakWindows (j : J) : List A := match j with | .inl _ => [] | .inr a => [a]
 56 
 57 theorem leak_run (c : Unit → A) (u : Nat → A) :
 58     run leakShared leakH u (leafLeak c) =
 59       ([(.inl (),u 0),(.inr (u 0),u 1)],some (u 0)) := by
 60   simp [run,Round146.direct_fresh,Round146.run,leafLeak,leakShared]
 61 
 62 theorem leak_safe (c : Unit → A) (u : Nat → A) :
 63     ¬Round146.Alias leakShared leakH u (leafLeak c) := by
 64   simp [Round146.Alias,Round146.Core.Alias,Round146.Core.event,Round146.lower,
 65     leafLeak,leakShared,put]
 66 
 67 theorem leaf_answer_offAlias : ¬AddressOnlyOffAlias (∅ : Set Unit) ({0} : Set Nat)
 68     leakShared leakH leafLeak := by
 69   let u : Nat → A := fun _ => 0
 70   let v : Nat → A := fun j => if j = 0 then 1 else 0
 71   have rest : Round141.SameRest (∅ : Set Unit) ({0} : Set Nat)
 72       (fun _ => (0:A)) (fun _ => 0) u v := by
 73     constructor
 74     · intros; rfl
 75     · intro j hj; simp only [Set.mem_singleton_iff] at hj; simp [u,v,hj]
 76   intro h
 77   have eq := (h.1 _ _ _ _ rest (leak_safe _ _) (leak_safe _ _)).1
 78   norm_num [leak_run,u,v] at eq
 79 
 80 theorem leaf_answer_mass :
 81     mean (fun u : Fin 2 → A => let r := run leakShared leakH (Round141.extend 0 u) (leafLeak (fun _ => 0))
 82       if Hit leakShared leakDet leakH r (leakPost r.2) then (1:ℚ) else 0) = 1 ∧
 83     mean (fun u : Fin 2 → A => if Round146.Bad leakShared leakH (Round141.extend 0 u)
 84       (.done ()) (leafLeak (fun _ => 0)) then (1:ℚ) else 0) = 0 ∧
 85     (1:ℚ) > 1/7 + 0 := by
 86   refine ⟨?_,?_,by norm_num⟩
 87   · simp only [leak_run]
 88     simp [Hit,leakPost,Round139.touched,Round139.Hidden,leakDet,
 89       leakShared,Round139.freshCache,Round139.cache,put,mean_const]
 90   · simp only [Round146.Bad,leak_safe,false_or]
 91     simp [Round146.PreAny,Round146.Core.PreAny,Round146.Core.event,Round146.lower,
 92       leafLeak,leakShared,Round139.cache,eval,put,mean_const]
 93 
 94 /-- Other structural premises are satisfiable for the leaf-answer leak;
 95 the failed publication premise is essential. -/
 96 theorem leaf_answer_other (c : Unit → A) :
 97     Round146.Valid (leafLeak c) (fun _ => False) ∧
 98     Round146.Bounded 2 (leafLeak c) ∧ Coverage leakShared leakDet (leafLeak c) leakH ∧
 99     (∀ u i, Round139.Hidden leakShared leakDet (run leakShared leakH u (leafLeak c)).2
100       (Round139.freshCache leakShared (run leakShared leakH u (leafLeak c)).1) i →
101       u 0 ∈ leakWindows i) ∧
102     (∀ u, ((eval (Round139.programmed leakDet (run leakShared leakH u (leafLeak c)).2 leakH)
103       (leakPost (run leakShared leakH u (leafLeak c)).2)).1.flatMap
104       (fun r => leakWindows r.1)).length ≤ 1) := by
105   refine ⟨by simp [Round146.Valid,Round146.lower,Round146.Core.Valid,leafLeak],
106     by simp [Round146.Bounded,Round146.lower,Round146.Core.Bounded,leafLeak],?_,?_,?_⟩
107   · intro u
108     constructor
109     · intro i a hi
110       cases i with
111       | inl j => cases j; simpa [leak_run,leakDet,leakShared,eq_comm] using hi
112       | inr j => simp [leakDet] at hi
113     · intro i; cases i <;> simp [leakDet,leak_run]
114   · intro u i hi
115     cases i with
116     | inl j => simp [Round139.Hidden,leakDet,leak_run] at hi
117     | inr a =>
118       simpa [Round139.Hidden,leakShared,leakDet,leak_run,Round139.freshCache,
119         Round139.cache,put,leakWindows,eq_comm] using hi
120   · intro u; simp [leakPost,eval,leakWindows,leak_run]
121 
122 -- The unchanged failures do not depend on an invariance premise.
123 #check unread_coverage
124 #check unread_mass
125 #check public_map
126 #check public_mass
127 #check publishing_mass
128 #check mode_mass
129 #print axioms publishing_safe
130 #print axioms publishing_offAlias
131 #print axioms mode_safe
132 #print axioms mode_offAlias
133 #print axioms leak_run
134 #print axioms leak_safe
135 #print axioms leaf_answer_offAlias
136 #print axioms leaf_answer_mass
137 #print axioms leaf_answer_other
138 end AspisRR.Round148.Violators
```
