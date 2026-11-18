# Round 147 — full source statements and line references

All definitions, parameters and hypotheses are preserved. Exact-source successful receipts determine validation; failed attempts receive no proof credit. Read the record for the original-fixture correction and scope.

## AspisRR147Actual.lean

SHA256: aa934c0bf5f6ca45a398c122e049fe0822567249473cdc470a679ff65743e85d

```lean
   1: import AspisRR147Hit
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round147
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: open AspisRR.Round139 (Hidden touched freshCache programmed)
   9: attribute [local instance] Classical.propDecidable
  10: variable {I A O R Z : Type} [DecidableEq I]
  11:
  12: /-- Event of the COMPLETE view: a suffix address is non-shared, present in
  13: honest reads, and absent from the publication's determined domain. -/
  14: def HiddenEvent (S : I → Prop) (det : Option O → I → Option A)
  15:     (v : Round146.CompleteView I A R O Z) : Prop :=
  16:   ∃ i a, (i,a) ∈ v.2.2.1 ∧ Hidden S det v.2.1.2 (freshCache S v.2.1.1) i
  17:
  18: def Hit (S : I → Prop) (det : Option O → I → Option A) (H : I → A)
  19:     (r : View I A (Option O)) (post : Program I A Z) : Prop :=
  20:   touched (Hidden S det r.2 (freshCache S r.1)) (programmed det r.2 H) post
  21:
  22: private theorem fold_none (log : List (I × A)) (own : Table I A) (i : I) :
  23:     Round142.replay own log i = none ↔ own i = none ∧ ∀ a, (i,a) ∉ log := by
  24:   induction log generalizing own with
  25:   | nil => simp [Round142.replay]
  26:   | cons x xs ih =>
  27:     rw [show Round142.replay own (x::xs) = Round142.replay (put own x.1 x.2) xs from rfl,ih]
  28:     by_cases h : i = x.1
  29:     · subst i
  30:       constructor
  31:       · rintro ⟨h,_⟩; simp [put] at h
  32:       · rintro ⟨_,h⟩; exact False.elim (h x.2 (by simp))
  33:     · have ne : ∀ a : A, (i,a) ≠ x := fun a e => h (congrArg Prod.fst e)
  34:       simp [put,h,ne]
  35:
  36: theorem cache_domain (log : List (I × A)) (i : I) :
  37:     Round139.cache log i ≠ none ↔ ∃ a, (i,a) ∈ log := by
  38:   have h := fold_none log (fun _ => none) i
  39:   change Round139.cache log i = none ↔ _ at h
  40:   simpa using not_congr h
  41:
  42: private theorem fresh_D (S : I → Prop) (H : I → A) (u : Nat → A)
  43:     (p : Round146.Core.Code I A O) (own D E : Table I A) (j : Nat) :
  44:     Round146.Core.fresh S H D u p own j = Round146.Core.fresh S H E u p own j := by
  45:   induction p generalizing own j with
  46:   | done o => rfl
  47:   | ask m i k ih =>
  48:     cases m with
  49:     | renew =>
  50:       simpa only [Round146.Core.fresh,Round146.Core.run,Bool.false_eq_true,ite_false] using
  51:         congrArg (fun r : View I A (Option O) => ((i,if S i then H i else u j)::r.1,r.2))
  52:           (ih _ (put own i (if S i then H i else u j)) (j+1))
  53:     | cache =>
  54:       cases hc : own i with
  55:       | none => simp [Round146.Core.fresh,Round146.Core.run,hc]
  56:       | some a =>
  57:         simpa only [Round146.Core.fresh,Round146.Core.run,hc] using
  58:           congrArg (fun r : View I A (Option O) => ((i,a)::r.1,r.2)) (ih a own (j+1))
  59:
  60: /-- For a genuine prefix, its table equals H on its entire domain.
  61: Off PreAny, that domain is disjoint from non-shared honest reads, including
  62: CACHE hits. Thus the fresh-game oracle is globally the completed fresh cache,
  63: not merely equal up to a further prefix-hit exception. -/
  64: theorem prefix_oracle (S : I → Prop) (H : I → A) (u : Nat → A)
  65:     (pre : Program I A R) (p : Round146.Code I A O)
  66:     (np : ¬Round146.PreAny (Round139.cache (eval H pre).1) S H u p) :
  67:     (fun i => if Round139.cache (eval H pre).1 i = none then
  68:       complete (freshCache S (run S H u p).1) H i
  69:       else (Round139.cache (eval H pre).1 i).getD (H i)) =
  70:       complete (freshCache S (run S H u p).1) H := by
  71:   let D := Round139.cache (eval H pre).1
  72:   have agree : complete D H = H := by
  73:     have h := Round143.eager_complete H pre (fun _ => none)
  74:     have e := Round143.eager_replay H pre (fun _ => none)
  75:     have ev := Round143.eager_eval H pre (fun _ => none)
  76:     have empty : complete (fun _ : I => (none : Option A)) H = H := by rfl
  77:     simpa only [e,ev,empty,Round142.replay,Round139.cache,D] using h
  78:   have absent := Round146.Core.prefix_untouched S H D u (Round146.emptyCode p)
  79:     (fun _ => none) 0 (by simp) np
  80:   funext i
  81:   by_cases hd : D i = none
  82:   · simp only [show Round139.cache (eval H pre).1 = D from rfl,hd,ite_true]
  83:   · have hc : freshCache S (run S H u p).1 i = none := by
  84:       by_cases hs : S i
  85:       · simp [freshCache,hs]
  86:       · have hn : Round139.cache (run S H u p).1 i = none := by
  87:           by_contra h
  88:           obtain ⟨a,ha⟩ := (cache_domain _ i).mp h
  89:           exact hd (absent i a (by
  90:             simpa only [run,Round146.fresh,fresh_D S H u (Round146.emptyCode p)
  91:               (fun _ => none) (fun _ => none) D 0] using ha) hs)
  92:         simp [freshCache,hs,hn]
  93:     have hv := congrFun agree i
  94:     simpa only [show Round139.cache (eval H pre).1 = D from rfl,hd,ite_false,
  95:       complete,hc,Option.getD_none] using hv
  96:
  97: /-- Pointwise replacement on the SAME space. The Alias disjunct of first
  98:  touch is absorbed by Bad, so no second Alias indicator is added. -/
  99: theorem cached_hidden_le (S : I → Prop) (H : I → A) (u : Nat → A)
 100:     (pre : Program I A R) (p : Round146.Code I A O)
 101:     (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
 102:     (cov : Coverage S det p H) :
 103:     Round146.score (HiddenEvent S det) (Round146.cachedGame S H u pre p post) ≤
 104:       (if Hit S det H (run S H u p) (post (run S H u p).2 (eval H pre).2) then (1:ℚ) else 0) +
 105:       Round146.score (fun _ : Unit => Round146.Bad S H u pre p) () := by
 106:   by_cases bad : Round146.Bad S H u pre p
 107:   · unfold Round146.score Round146.Core.score
 108:     simp only [bad,ite_true]
 109:     split_ifs <;> norm_num
 110:   have na : ¬Round146.Alias S H u p := fun h => bad (Or.inl h)
 111:   have np : ¬Round146.PreAny (Round139.cache (eval H pre).1) S H u p := fun h => bad (Or.inr h)
 112:   have eq := Round146.Core.off_bad S H u pre (Round146.emptyCode p) post bad
 113:   change Round146.cachedGame S H u pre p post = Round146.freshGame S H u pre p post at eq
 114:   rw [eq]
 115:   have fd := fresh_D S H u (Round146.emptyCode p) (fun _ => none)
 116:     (Round139.cache (eval H pre).1) (fun _ => none) 0
 117:   have oracle := prefix_oracle S H u pre p np
 118:   have fg : Round146.freshGame S H u pre p post =
 119:       (eval H pre,run S H u p,eval (complete (freshCache S (run S H u p).1) H)
 120:         (post (run S H u p).2 (eval H pre).2)) := by
 121:     simp only [Round146.freshGame,Round146.Core.freshGame,fd]
 122:     change (eval H pre,run S H u p,eval
 123:       (fun i => if Round139.cache (eval H pre).1 i = none then
 124:         complete (freshCache S (run S H u p).1) H i
 125:         else (Round139.cache (eval H pre).1 i).getD (H i))
 126:       (post (run S H u p).2 (eval H pre).2)) = _
 127:     rw [oracle]
 128:   rw [fg]
 129:   have first := first_touch_hit_alias S H det p cov u (post (run S H u p).2 (eval H pre).2)
 130:   have incl : HiddenEvent S det (eval H pre,run S H u p,
 131:       eval (complete (freshCache S (run S H u p).1) H)
 132:         (post (run S H u p).2 (eval H pre).2)) →
 133:       Hit S det H (run S H u p) (post (run S H u p).2 (eval H pre).2) := by
 134:     intro he
 135:     rcases first with same | hit | ha
 136:     · rw [Hit,Round141.touched_log]
 137:       simpa only [HiddenEvent,same] using he
 138:     · exact hit
 139:     · exact False.elim (na ha)
 140:   unfold Round146.score Round146.Core.score
 141:   simp only [bad,ite_false,add_zero]
 142:   split_ifs with he ht
 143:   · exact le_refl _
 144:   · exact False.elim (ht (incl he))
 145:   · norm_num
 146:   · exact le_refl _
 147:
 148: private theorem avg_mono {X : Type} [Fintype X] (f g : X → ℚ)
 149:     (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
 150:   unfold mean
 151:   exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)
 152: private theorem avg_add {X : Type} [Fintype X] (f g : X → ℚ) :
 153:     mean (fun x => f x + g x) = mean f + mean g := by
 154:   simp [mean,Finset.sum_add_distrib,add_div]
 155:
 156: /-- Strengthened event_transfer for this event. It uses exactly the accepted
 157: retained law and off_bad proof behind event_transfer, before discarding the
 158: safe-branch information. One union term, with no extra Alias mass. -/
 159: theorem actual_hidden_transfer [Fintype I] [Fintype A] [Nonempty A]
 160:     (S : I → Prop) (default : A) (n : Nat)
 161:     (pre : Program I A R) (p : Round146.Code I A O)
 162:     (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
 163:     (bound : Round146.Bounded n p) (valid : Round146.Valid p (fun _ => False))
 164:     (cov : ∀ H, Coverage S det p H) :
 165:     mean (fun H => Round146.score (HiddenEvent S det) (Round146.actual H pre p post)) ≤
 166:       mean (fun H => mean (fun u : Fin n → A =>
 167:         if Hit S det H (run S H (Round141.extend default u) p)
 168:           (post (run S H (Round141.extend default u) p).2 (eval H pre).2) then (1:ℚ) else 0)) +
 169:       mean (fun H => mean (fun u : Fin n → A =>
 170:         Round146.score (fun _ : Unit => Round146.Bad S H (Round141.extend default u) pre p) ())) := by
 171:   rw [Round146.retained_sampling S default n pre p post bound valid]
 172:   have h := avg_mono _ _ (fun H => avg_mono _ _ (fun u : Fin n → A =>
 173:     cached_hidden_le S H (Round141.extend default u) pre p post det (cov H)))
 174:   simpa only [avg_add] using h
 175:
 176: #print axioms cache_domain
 177: #print axioms prefix_oracle
 178: #print axioms cached_hidden_le
 179: #print axioms actual_hidden_transfer
 180: end AspisRR.Round147
```

## AspisRR147Audit.lean

SHA256: c275d32b356b9eada369702092aa2ced47cb6c3c17d556ec3035fe1d604a4009

```lean
   1: import AspisRR147Joint
   2: import AspisRR147Violators
   3: import AspisRR147FixtureObstruction
   4:
   5: /-! Frozen round147 import manifest and final axioms audit. Dependencies are
   6: reused from their focused exact-source X20 compiles; no library rebuild. -/
   7: #print axioms AspisRR.Round147.first_touch_hit_alias
   8: #print axioms AspisRR.Round147.programmed_blind
   9: #print axioms AspisRR.Round147.fresh_hit_bound
  10: #print axioms AspisRR.Round147.two_kind_window_bound
  11: #print axioms AspisRR.Round147.prefix_oracle
  12: #print axioms AspisRR.Round147.actual_hidden_transfer
  13: #print axioms AspisRR.Round147.actual_hidden_bound
  14: #print axioms AspisRR.Round147.actual_hidden_two_kind_bound
  15: #print axioms AspisRR.Round147.Original.not_address_only
  16: #print axioms AspisRR.Round147.Original.cache_leak_mass
  17: #print axioms AspisRR.Round147.Fixture.joint_satisfier
  18: #print axioms AspisRR.Round147.Violators.mode_mass
  19: #print axioms AspisRR.Round147.Violators.shared_bad_zero
```

## AspisRR147Bounds.lean

SHA256: a9fd65fe50f1270f6e699bc5c30dbd5e9d467d836a585262876a1b307c49f294

```lean
   1: import AspisRR147Actual
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round147
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: attribute [local instance] Classical.propDecidable
   9: variable {I A O R Z C K V : Type} [DecidableEq I]
  10:
  11: private theorem avg_le {X : Type} [Fintype X] (f g : X → ℚ)
  12:     (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  13:   unfold mean
  14:   exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)
  15: private theorem avg_plus {X : Type} [Fintype X] (f g : X → ℚ) :
  16:     mean (fun x => f x + g x) = mean f + mean g := by
  17:   simp [mean,Finset.sum_add_distrib,add_div]
  18:
  19: /-- A literal finite product permutation, valid for ALL tests. This is the
  20: structural independence interface; it never assumes an event or a bound. -/
  21: theorem placement_law {T : Type} [Fintype V] [Fintype T]
  22:     [Fintype C] [Fintype K] [Fintype I] [Fintype A] (n : Nat)
  23:     (e : (V × T) ≃ ((C → K) × ((I → A) × (Fin n → A))))
  24:     (f : ((C → K) × ((I → A) × (Fin n → A))) → ℚ) :
  25:     mean (fun x => mean (fun v => f (e (x,v)))) =
  26:       mean (fun c => mean (fun H => mean (fun u => f (c,(H,u))))) := by
  27:   rw [← mean_prod]
  28:   rw [mean_equiv e f]
  29:   exact (mean_prod (fun c q => f (c,q))).trans
  30:     (mean_congr (fun c => mean_prod (fun H u => f (c,(H,u)))))
  31:
  32: /-- MODEL theorem for the actual memoised game. Independent uniform coins,
  33: baseline and finite honest tape are reindexed by an explicit equivalence.
  34: Only one Alias-or-PreAny mass occurs. All alphabets remain parameters. -/
  35: theorem actual_hidden_bound
  36:     [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
  37:     [Fintype C] [Fintype K] [Nonempty K] [DecidableEq K]
  38:     [Fintype V] [Nonempty V]
  39:     (S : I → Prop) (default : A) (n B W : Nat)
  40:     (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
  41:     (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
  42:     (bounded : ∀ c, Round146.Bounded n (p c))
  43:     (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
  44:     (coverage : ∀ c H, Coverage S det (p c) H)
  45:     (e : (V × (Fin B → A)) ≃ ((C → K) × ((I → A) × (Fin n → A))))
  46:     (H : V → I → A)
  47:     (baseline : ∀ x v, (e (x,v)).2.1 = H x)
  48:     (coins : Set C) (slots : Set Nat)
  49:     (split : ∀ x v w, Round141.SameRest coins slots
  50:       (e (x,v)).1 (e (x,w)).1
  51:       (Round141.extend default (e (x,v)).2.2) (Round141.extend default (e (x,w)).2.2))
  52:     (ao : ∀ x, AddressOnly coins slots S (H x) p)
  53:     (windows : I → List A)
  54:     (mapCarrier : ∀ x (v : (Fin B → A)) i,
  55:       Round139.Hidden S det
  56:         (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
  57:         (Round139.freshCache S
  58:           (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).1) i →
  59:       ∃ k, v k ∈ windows i)
  60:     (budget : ∀ x (v : (Fin B → A)),
  61:       ((eval (Round139.programmed det
  62:         (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
  63:         (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
  64:           (eval (H x) pre).2)).1.flatMap (fun r => windows r.1)).length ≤ W)
  65:     (range : W < Fintype.card A) :
  66:     mean (fun c : C → K => mean (fun base : I → A =>
  67:       Round146.score (HiddenEvent S det) (Round146.actual base pre (p c) post))) ≤
  68:       ((W:ℚ)*B/(Fintype.card A-(W:ℚ))) +
  69:       mean (fun c : C → K => mean (fun base : I → A => mean (fun u : Fin n → A =>
  70:         Round146.score (fun _ : Unit => Round146.Bad S base (Round141.extend default u) pre (p c)) ()))) := by
  71:   let f := fun (q : (C → K) × ((I → A) × (Fin n → A))) =>
  72:     if Hit S det q.2.1 (run S q.2.1 (Round141.extend default q.2.2) (p q.1))
  73:       (post (run S q.2.1 (Round141.extend default q.2.2) (p q.1)).2 (eval q.2.1 pre).2)
  74:       then (1:ℚ) else 0
  75:   have transfer := avg_le _ _ (fun c =>
  76:     actual_hidden_transfer S default n pre (p c) post det (bounded c) (valid c) (coverage c))
  77:   simp only [avg_plus] at transfer
  78:   have law := placement_law n e f
  79:   have hitBound : mean (fun x => mean (fun v : (Fin B → A) => f (e (x,v)))) ≤ (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
  80:     refine (avg_le _ (fun _ : V => (W:ℚ)*B/(Fintype.card A-(W:ℚ))) (fun x => ?_)).trans (le_of_eq (mean_const _))
  81:     have h := fresh_hit_bound (fun _ : Unit => (1:ℚ)) (by simp) (by simp) B W
  82:       coins slots (fun _ v => (e (x,v)).1)
  83:       (fun _ v => Round141.extend default (e (x,v)).2.2)
  84:       (fun _ v w => split x v w) S (fun _ => H x) p (fun _ => ao x) det
  85:       (fun _ pi => post pi (eval (H x) pre).2) windows
  86:       (fun _ v => mapCarrier x v) (fun _ v => budget x v) range
  87:     simpa only [Finset.univ_unique,Finset.sum_singleton,one_mul,f,Hit,baseline] using h
  88:   rw [law] at hitBound
  89:   dsimp only [f] at hitBound
  90:   apply le_trans transfer
  91:   exact add_le_add hitBound (le_refl _)
  92:
  93: /-- MODEL theorem for the actual memoised game. Independent uniform coins,
  94: baseline and finite honest tape are reindexed by an explicit equivalence.
  95: Only one Alias-or-PreAny mass occurs. All alphabets remain parameters. -/
  96: theorem actual_hidden_two_kind_bound
  97:     [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
  98:     [Fintype C] [Fintype K] [Nonempty K] [DecidableEq K]
  99:     [Fintype V] [Nonempty V]
 100:     (S : I → Prop) (default : A) (n B₁ B₂ W₁ W₂ : Nat)
 101:     (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
 102:     (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
 103:     (bounded : ∀ c, Round146.Bounded n (p c))
 104:     (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
 105:     (coverage : ∀ c H, Coverage S det (p c) H)
 106:     (e : (V × ((Fin B₁ → A) × (Fin B₂ → K))) ≃ ((C → K) × ((I → A) × (Fin n → A))))
 107:     (H : V → I → A)
 108:     (baseline : ∀ x v, (e (x,v)).2.1 = H x)
 109:     (coins : Set C) (slots : Set Nat)
 110:     (split : ∀ x v w, Round141.SameRest coins slots
 111:       (e (x,v)).1 (e (x,w)).1
 112:       (Round141.extend default (e (x,v)).2.2) (Round141.extend default (e (x,w)).2.2))
 113:     (ao : ∀ x, AddressOnly coins slots S (H x) p)
 114:     (windows₁ : I → List A) (windows₂ : I → List K)
 115:     (mapCarrier : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))) i,
 116:       Round139.Hidden S det
 117:         (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
 118:         (Round139.freshCache S
 119:           (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).1) i →
 120:       (∃ k, v.1 k ∈ windows₁ i) ∨ (∃ k, v.2 k ∈ windows₂ i))
 121:     (budget₁ : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))),
 122:       ((eval (Round139.programmed det
 123:         (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
 124:         (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
 125:           (eval (H x) pre).2)).1.flatMap (fun r => windows₁ r.1)).length ≤ W₁)
 126:     (budget₂ : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))),
 127:       ((eval (Round139.programmed det
 128:         (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
 129:         (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
 130:           (eval (H x) pre).2)).1.flatMap (fun r => windows₂ r.1)).length ≤ W₂)
 131:     (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
 132:     mean (fun c : C → K => mean (fun base : I → A =>
 133:       Round146.score (HiddenEvent S det) (Round146.actual base pre (p c) post))) ≤
 134:       ((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
 135:       mean (fun c : C → K => mean (fun base : I → A => mean (fun u : Fin n → A =>
 136:         Round146.score (fun _ : Unit => Round146.Bad S base (Round141.extend default u) pre (p c)) ()))) := by
 137:   let f := fun (q : (C → K) × ((I → A) × (Fin n → A))) =>
 138:     if Hit S det q.2.1 (run S q.2.1 (Round141.extend default q.2.2) (p q.1))
 139:       (post (run S q.2.1 (Round141.extend default q.2.2) (p q.1)).2 (eval q.2.1 pre).2)
 140:       then (1:ℚ) else 0
 141:   have transfer := avg_le _ _ (fun c =>
 142:     actual_hidden_transfer S default n pre (p c) post det (bounded c) (valid c) (coverage c))
 143:   simp only [avg_plus] at transfer
 144:   have law := placement_law n e f
 145:   have hitBound : mean (fun x => mean (fun v : ((Fin B₁ → A) × (Fin B₂ → K)) => f (e (x,v)))) ≤ (W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)) := by
 146:     refine (avg_le _ (fun _ : V => (W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) (fun x => ?_)).trans (le_of_eq (mean_const _))
 147:     have h := two_kind_window_bound B₁ B₂ W₁ W₂ coins slots
 148:       (fun v w => (e (x,(v,w))).1)
 149:       (fun v w => Round141.extend default (e (x,(v,w))).2.2)
 150:       (fun v w v' w' => split x (v,w) (v',w')) S (H x) p (ao x) det
 151:       (fun pi => post pi (eval (H x) pre).2) windows₁ windows₂
 152:       (fun v w => mapCarrier x (v,w))
 153:       (fun v w => budget₁ x (v,w)) (fun v w => budget₂ x (v,w)) range₁ range₂
 154:     rw [← mean_prod] at h
 155:     simpa only [f,Hit,baseline] using h
 156:   rw [law] at hitBound
 157:   dsimp only [f] at hitBound
 158:   apply le_trans transfer
 159:   exact add_le_add hitBound (le_refl _)
 160:
 161: #print axioms placement_law
 162: #print axioms actual_hidden_bound
 163: #print axioms actual_hidden_two_kind_bound
 164: end AspisRR.Round147
```

## AspisRR147Fixture.lean

SHA256: ec466ad661df0c3c9d0cd8984e352c818aa9dbd77e94efe99d598cf682562a23

```lean
   1: import AspisRR147Actual
   2: import Mathlib.Tactic.FinCases
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round147.Fixture
   7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   8: open AspisV8PairedCommitment
   9: open Round146 (Code Mode)
  10: attribute [local instance] Classical.propDecidable
  11: abbrev A := Fin 8
  12: abbrev I := (Fin 2) ⊕ ((Fin 3 × A) ⊕ (A ⊕ (A × A)))
  13: abbrev Pi := (A × A × A) × (A × A × A)
  14: def source (t : Fin 3) (s : A) : I := .inr (.inl (t,s))
  15: def leaf (l : A) : I := .inr (.inr (.inl l))
  16: def parent (a b : A) : I := .inr (.inr (.inr (a,b)))
  17: def shared (i : I) : Prop := i = .inl 0
  18: def lastMode (a : A) : Mode := if a = 0 then .cache else .memo
  19: def tail (s l l1 a b root : A) : Code I A Pi :=
  20:   .ask .memo (source 2 s) (fun memo =>
  21:     .ask (lastMode l) (source 2 s) (fun _ => .done ((l,a,root),(l1,b,memo))))
  22: def honest (c : Unit → A) : Code I A Pi :=
  23:   .ask .renew (.inl 0) (fun _ =>
  24:     .ask .renew (source 0 (c ())) (fun l0 =>
  25:     .ask .renew (source 1 (c ())) (fun l1 =>
  26:     .ask .renew (leaf l0) (fun a =>
  27:     .ask .renew (leaf l1) (fun b =>
  28:     .ask .cache (leaf l0) (fun _ =>
  29:     .ask .renew (parent a b) (fun root => tail (c ()) l0 l1 a b root)))))))
  30: def pre : Program I A (A × A × A) :=
  31:   .ask (.inl 0) (fun s => .ask (.inl 1) (fun a =>
  32:     .ask (leaf a) (fun b => .done (s,a,b))))
  33: def post (_ : Option Pi) (_ : A × A × A) : Program I A A :=
  34:   .ask (source 0 0) (fun a => .done a)
  35: def det (pi : Option Pi) (i : I) : Option A :=
  36:   match pi with
  37:   | none => none
  38:   | some x => if i = leaf x.1.1 then some x.1.2.1 else
  39:       if i = leaf x.2.1 then some x.2.2.1 else
  40:       if i = parent x.1.2.1 x.2.2.1 then some x.1.2.2 else none
  41:
  42: theorem run_formula (h : I → A) (s : A) (u : Nat → A) :
  43:     run shared h u (honest (fun _ => s)) =
  44:       ([(.inl 0,h (.inl 0)),(source 0 s,u 1),(source 1 s,u 2),
  45:         (leaf (u 1),u 3),(leaf (u 2),u 4),(leaf (u 1),if u 1 = u 2 then u 4 else u 3),
  46:         (parent (u 3) (u 4),u 6),(source 2 s,u 7),(source 2 s,u 7)],
  47:         some ((u 1,u 3,u 6),(u 2,u 4,u 7))) := by
  48:   by_cases hc : u 1 = u 2 <;> by_cases hu : u 1 = 0 <;>
  49:     simp [run,Round146.direct_fresh,Round146.run,honest,tail,lastMode,hu,hc,
  50:       shared,source,leaf,parent,put]
  51:   all_goals split_ifs <;> simp_all
  52:
  53: theorem trace_formula (h : I → A) (s : A) (u : Nat → A) :
  54:     trace shared h u (honest (fun _ => s)) (fun _ => none) 0 =
  55:       [(.renew,false),(.renew,true),(.renew,true),(.renew,true),(.renew,true),
  56:         (.cache,false),(.renew,true),(.memo,true),(lastMode (u 1),false)] := by
  57:   by_cases hc : u 1 = u 2 <;> by_cases hu : u 1 = 0 <;>
  58:     simp [trace,honest,tail,lastMode,hu,hc,shared,source,leaf,parent,put]
  59:   all_goals split_ifs <;> simp_all
  60:
  61: theorem valid (s : A) : Round146.Valid (honest (fun _ => s)) (fun _ => False) := by
  62:   simp [Round146.Valid,Round146.Core.Valid,Round146.lower,honest,tail,lastMode,source,leaf,parent]
  63:   intro l0 l1 a b root
  64:   by_cases h : l0 = 0 <;> simp [h,Round146.lower,Round146.Core.Valid]
  65: theorem bounded (s : A) : Round146.Bounded 9 (honest (fun _ => s)) := by
  66:   simp [Round146.Bounded,Round146.Core.Bounded,Round146.lower,honest,tail,lastMode,source,leaf,parent]
  67:   intro l0 l1 a b root
  68:   by_cases h : l0 = 0 <;> simp [h,Round146.lower,Round146.Core.Bounded]
  69:
  70: def coins : Set Unit := Set.univ
  71: def slots : Set Nat := ∅
  72:
  73: theorem address_only (h : I → A) : AddressOnly coins slots shared h honest := by
  74:   constructor
  75:   · intro c d u v hr
  76:     have uv : u = v := funext (fun j => hr.2 j (by simp [slots]))
  77:     subst v
  78:     have ce : c = fun _ => c () := funext (fun j => by cases j; rfl)
  79:     have de : d = fun _ => d () := funext (fun j => by cases j; rfl)
  80:     rw [ce,de]
  81:     simp only [run_formula,trace_formula]
  82:     refine ⟨by trivial,by trivial,?_,?_,by trivial⟩
  83:     · simp [shared,source,leaf,parent]
  84:     · intro j _
  85:       match j with
  86:       | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  87:       | n+9 => simp
  88:   · simp [slots]
  89:
  90: theorem coverage (h : I → A) (s : A) : Coverage shared det (honest (fun _ => s)) h := by
  91:   intro u
  92:   change (∀ i a, det (run shared h u (honest (fun _ => s))).2 i = some a → _) ∧ _
  93:   have f : ∀ i a, det (run shared h u (honest (fun _ => s))).2 i = some a →
  94:       ¬shared i ∧ (i,a) ∈ (run shared h u (honest (fun _ => s))).1 := by
  95:     intro i a hd
  96:     simp only [run_formula,det] at hd
  97:     split_ifs at hd with h0 h1 hp
  98:     all_goals first
  99:       | (have ha := Option.some.inj hd; subst i; subst a;
 100:           simp [run_formula,shared,leaf,parent])
 101:       | contradiction
 102:   refine ⟨f,?_⟩
 103:   intro i
 104:   constructor
 105:   · intro hs
 106:     cases hd : det (run shared h u (honest (fun _ => s))).2 i with
 107:     | none => simp [hd] at hs
 108:     | some a => exact ⟨a,rfl,(f i a hd).2⟩
 109:   · rintro ⟨a,ha,_⟩; simp [ha]
 110:
 111: def windows : I → List A
 112:   | .inl _ => []
 113:   | .inr (.inl (_,s)) => [s]
 114:   | .inr (.inr (.inl l)) => [l]
 115:   | .inr (.inr (.inr (a,b))) => [a,b]
 116: def tape (rest : Fin 9 → A) (_ : Fin 1 → A) := Round141.extend (0:A) rest
 117:
 118: theorem rest_product (rest : Fin 9 → A) (v w : Fin 1 → A) :
 119:     Round141.SameRest coins slots (fun _ : Unit => v 0) (fun _ => w 0) (tape rest v) (tape rest w) := by
 120:   exact ⟨by simp [coins],by intros; rfl⟩
 121:
 122: theorem window_map (h : I → A) (rest : Fin 9 → A) (v : Fin 1 → A) (i : I)
 123:     (hi : Round139.Hidden shared det (run shared h (tape rest v) (honest (fun _ => v 0))).2
 124:       (Round139.freshCache shared (run shared h (tape rest v) (honest (fun _ => v 0))).1) i) :
 125:     ∃ k, v k ∈ windows i := by
 126:   obtain ⟨ns,hc,hd⟩ := hi
 127:   have read : ∃ a, (i,a) ∈ (run shared h (tape rest v) (honest (fun _ => v 0))).1 := by
 128:     apply (cache_domain _ i).mp
 129:     simpa [Round139.freshCache,ns] using hc
 130:   obtain ⟨a,read⟩ := read
 131:   have no0 : i ≠ leaf ((tape rest v) 1) := by intro e; simp [run_formula,det,e] at hd
 132:   have no1 : i ≠ leaf ((tape rest v) 2) := by
 133:     intro e
 134:     by_cases eq : (tape rest v) 2 = (tape rest v) 1 <;> simp [run_formula,det,e,eq,leaf] at hd
 135:   have nop : i ≠ parent ((tape rest v) 3) ((tape rest v) 4) := by
 136:     intro e; simp [run_formula,det,e,parent,leaf] at hd
 137:   simp only [run_formula,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at read
 138:   rcases read with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ |
 139:     ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
 140:   · exact False.elim (ns rfl)
 141:   · exact ⟨0,by simp [windows,source]⟩
 142:   · exact ⟨0,by simp [windows,source]⟩
 143:   · exact False.elim (no0 rfl)
 144:   · exact False.elim (no1 rfl)
 145:   · exact False.elim (no0 rfl)
 146:   · exact False.elim (nop rfl)
 147:   · exact ⟨0,by simp [windows,source]⟩
 148:   · exact ⟨0,by simp [windows,source]⟩
 149:
 150: theorem budget (h : I → A) (s : A) (u : Nat → A) :
 151:     ((eval (Round139.programmed det (run shared h u (honest (fun _ => s))).2 h)
 152:       (post (run shared h u (honest (fun _ => s))).2 (eval h pre).2)).1.flatMap
 153:         (fun r => windows r.1)).length ≤ 1 := by
 154:   simp [post,eval,source,windows]
 155:
 156: #print axioms run_formula
 157: #print axioms trace_formula
 158: #print axioms valid
 159: #print axioms bounded
 160: #print axioms address_only
 161: #print axioms coverage
 162: #print axioms rest_product
 163: #print axioms window_map
 164: #print axioms budget
 165: end AspisRR.Round147.Fixture
```

## AspisRR147FixtureObstruction.lean

SHA256: 54b3944d1029193b6a2c18660df302876400e683eb5d1a4439f3e559852a6796

```lean
   1: import AspisRR147Actual
   2: import Mathlib.Tactic.FinCases
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round147.Original
   7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   8: open AspisV8PairedCommitment
   9: open Round146 (Code Mode)
  10: attribute [local instance] Classical.propDecidable
  11: abbrev A := Fin 8
  12: abbrev I := (Fin 2) ⊕ ((Fin 3 × A) ⊕ (A ⊕ (A × A)))
  13: abbrev Pi := A × A × A
  14: def source (t : Fin 3) (s : A) : I := .inr (.inl (t,s))
  15: def leaf (l : A) : I := .inr (.inr (.inl l))
  16: def parent (a b : A) : I := .inr (.inr (.inr (a,b)))
  17: def shared (i : I) : Prop := i = .inl 0
  18: def lastMode (a : A) : Mode := if a = 0 then .cache else .memo
  19: def tail (s l a root : A) : Code I A Pi :=
  20:   .ask .memo (source 2 s) (fun _ =>
  21:     .ask (lastMode l) (source 2 s) (fun _ => .done (l,a,root)))
  22: def honest (c : Unit → A) : Code I A Pi :=
  23:   .ask .renew (.inl 0) (fun _ =>
  24:     .ask .renew (source 0 (c ())) (fun l0 =>
  25:     .ask .renew (source 1 (c ())) (fun l1 =>
  26:     .ask .renew (leaf l0) (fun a =>
  27:     .ask .renew (leaf l1) (fun b =>
  28:     .ask .cache (leaf l0) (fun _ =>
  29:     .ask .renew (parent a b) (fun root => tail (c ()) l0 a root)))))))
  30: def pre : Program I A (A × A × A) :=
  31:   .ask (.inl 0) (fun s => .ask (.inl 1) (fun a =>
  32:     .ask (leaf a) (fun b => .done (s,a,b))))
  33: def post (_ : Option Pi) (_ : A × A × A) : Program I A A :=
  34:   .ask (source 0 0) (fun a => .done a)
  35: def det (pi : Option Pi) (i : I) : Option A :=
  36:   match pi with
  37:   | none => none
  38:   | some x => if i = leaf x.1 then some x.2.1 else none
  39:
  40: theorem run_formula (h : I → A) (s : A) (u : Nat → A) :
  41:     run shared h u (honest (fun _ => s)) =
  42:       ([(.inl 0,h (.inl 0)),(source 0 s,u 1),(source 1 s,u 2),
  43:         (leaf (u 1),u 3),(leaf (u 2),u 4),(leaf (u 1),if u 1 = u 2 then u 4 else u 3),
  44:         (parent (u 3) (u 4),u 6),(source 2 s,u 7),(source 2 s,u 7)],
  45:         some (u 1,u 3,u 6)) := by
  46:   by_cases hc : u 1 = u 2 <;> by_cases hu : u 1 = 0 <;>
  47:     simp [run,Round146.direct_fresh,Round146.run,honest,tail,lastMode,hu,hc,
  48:       shared,source,leaf,parent,put]
  49:   all_goals split_ifs <;> simp_all
  50:
  51: theorem trace_formula (h : I → A) (s : A) (u : Nat → A) :
  52:     trace shared h u (honest (fun _ => s)) (fun _ => none) 0 =
  53:       [(.renew,false),(.renew,true),(.renew,true),(.renew,true),(.renew,true),
  54:         (.cache,false),(.renew,true),(.memo,true),(lastMode (u 1),false)] := by
  55:   by_cases hc : u 1 = u 2 <;> by_cases hu : u 1 = 0 <;>
  56:     simp [trace,honest,tail,lastMode,hu,hc,shared,source,leaf,parent,put]
  57:   all_goals split_ifs <;> simp_all
  58:
  59: theorem valid (s : A) : Round146.Valid (honest (fun _ => s)) (fun _ => False) := by
  60:   simp [Round146.Valid,Round146.Core.Valid,Round146.lower,honest,tail,lastMode,source,leaf,parent]
  61:   intro l0 l1 a b root
  62:   by_cases h : l0 = 0 <;> simp [h,Round146.lower,Round146.Core.Valid]
  63: theorem bounded (s : A) : Round146.Bounded 9 (honest (fun _ => s)) := by
  64:   simp [Round146.Bounded,Round146.Core.Bounded,Round146.lower,honest,tail,lastMode,source,leaf,parent]
  65:   intro l0 l1 a b root
  66:   by_cases h : l0 = 0 <;> simp [h,Round146.lower,Round146.Core.Bounded]
  67:
  68: def coins : Set Unit := Set.univ
  69: def slots : Set Nat := {2,4}
  70:
  71: /-- The literal round146 publication and the natural round141 carriers do
  72: NOT satisfy the requested non-carrier logged-answer clause: slot5 is a
  73: CACHE hit, and therefore cannot itself be designated a carrier. -/
  74: theorem not_address_only : ¬AddressOnly coins slots shared (fun _ => (0:A)) honest := by
  75:   let u : Nat → A := fun j => if j = 4 then 1 else 0
  76:   let v : Nat → A := fun j => if j = 2 then 1 else u j
  77:   have rest : Round141.SameRest coins slots (fun _ : Unit => (0:A)) (fun _ => 0) u v := by
  78:     refine ⟨by simp [coins],?_⟩
  79:     intro j hj
  80:     have h2 : j ≠ 2 := by intro e; subst j; simp [slots] at hj
  81:     simp [v,h2]
  82:   intro ao
  83:   have ans := (ao.1 (fun _ => 0) (fun _ => 0) u v rest).2.2.2.1 5 (by simp [slots])
  84:   norm_num [run_formula,u,v] at ans
  85:
  86: theorem cache_leak_mass :
  87:     mean (fun x : A => if
  88:       ((run shared (fun _ => 0) (fun j => if j = 2 then x else if j = 4 then 1 else 0)
  89:         (honest (fun _ => 0))).1[5]?).map Prod.snd ≠ some 0 then (1:ℚ) else 0) = 1/8 := by
  90:   norm_num [run_formula,mean,Fin.sum_univ_succ]
  91:
  92: theorem coverage (h : I → A) (s : A) : Coverage shared det (honest (fun _ => s)) h := by
  93:   intro u
  94:   change (∀ i a, det (run shared h u (honest (fun _ => s))).2 i = some a → _) ∧ _
  95:   have f : ∀ i a, det (run shared h u (honest (fun _ => s))).2 i = some a →
  96:       ¬shared i ∧ (i,a) ∈ (run shared h u (honest (fun _ => s))).1 := by
  97:     intro i a hd
  98:     simp only [run_formula,det] at hd
  99:     split_ifs at hd with hi
 100:     · have ha := Option.some.inj hd
 101:       subst i; subst a
 102:       simp [run_formula,shared,leaf]
 103:   refine ⟨f,?_⟩
 104:   intro i
 105:   constructor
 106:   · intro hs
 107:     cases hd : det (run shared h u (honest (fun _ => s))).2 i with
 108:     | none => simp [hd] at hs
 109:     | some a => exact ⟨a,rfl,(f i a hd).2⟩
 110:   · rintro ⟨a,ha,_⟩; simp [ha]
 111:
 112: def windows : I → List A
 113:   | .inl _ => []
 114:   | .inr (.inl (_,s)) => [s]
 115:   | .inr (.inr (.inl l)) => [l]
 116:   | .inr (.inr (.inr (a,b))) => [a,b]
 117: def fullTape (rest : Fin 7 → A) (v : Fin 3 → A) : Fin 9 → A :=
 118:   ![rest 0,rest 1,v 1,rest 2,v 2,rest 3,rest 4,rest 5,rest 6]
 119: def tape (rest : Fin 7 → A) (v : Fin 3 → A) := Round141.extend (0:A) (fullTape rest v)
 120:
 121: theorem rest_product (rest : Fin 7 → A) (v w : Fin 3 → A) :
 122:     Round141.SameRest coins slots (fun _ : Unit => v 0) (fun _ => w 0) (tape rest v) (tape rest w) := by
 123:   constructor
 124:   · simp [coins]
 125:   · intro j hj
 126:     match j with
 127:     | 0 | 1 | 3 | 5 | 6 | 7 | 8 => rfl
 128:     | 2 | 4 => simp [slots] at hj
 129:     | n+9 => simp [tape,Round141.extend]
 130:
 131: theorem window_map (h : I → A) (rest : Fin 7 → A) (v : Fin 3 → A) (i : I)
 132:     (hi : Round139.Hidden shared det (run shared h (tape rest v) (honest (fun _ => v 0))).2
 133:       (Round139.freshCache shared (run shared h (tape rest v) (honest (fun _ => v 0))).1) i) :
 134:     ∃ k, v k ∈ windows i := by
 135:   obtain ⟨ns,hc,hd⟩ := hi
 136:   have read : ∃ a, (i,a) ∈ (run shared h (tape rest v) (honest (fun _ => v 0))).1 := by
 137:     apply (cache_domain _ i).mp
 138:     simpa [Round139.freshCache,ns] using hc
 139:   obtain ⟨a,read⟩ := read
 140:   have ne : i ≠ leaf ((tape rest v) 1) := by
 141:     intro e; simp [run_formula,det,e] at hd
 142:   simp only [run_formula,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at read
 143:   rcases read with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ |
 144:     ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
 145:   · exact False.elim (ns rfl)
 146:   · exact ⟨0,by simp [windows,source]⟩
 147:   · exact ⟨0,by simp [windows,source]⟩
 148:   · exact False.elim (ne rfl)
 149:   · exact ⟨1,by simp [windows,leaf,tape,fullTape,Round141.extend]⟩
 150:   · exact False.elim (ne rfl)
 151:   · exact ⟨2,by simp [windows,parent,tape,fullTape,Round141.extend]⟩
 152:   · exact ⟨0,by simp [windows,source]⟩
 153:   · exact ⟨0,by simp [windows,source]⟩
 154:
 155: theorem budget (h : I → A) (s : A) (u : Nat → A) :
 156:     ((eval (Round139.programmed det (run shared h u (honest (fun _ => s))).2 h)
 157:       (post (run shared h u (honest (fun _ => s))).2 (eval h pre).2)).1.flatMap
 158:         (fun r => windows r.1)).length ≤ 1 := by
 159:   simp [post,eval,source,windows]
 160:
 161: #print axioms run_formula
 162: #print axioms trace_formula
 163: #print axioms valid
 164: #print axioms bounded
 165: #print axioms not_address_only
 166: #print axioms cache_leak_mass
 167: #print axioms coverage
 168: #print axioms rest_product
 169: #print axioms window_map
 170: #print axioms budget
 171: end AspisRR.Round147.Original
```

## AspisRR147Hit.lean

SHA256: b487afbac1354595a458e9015416f61787220dbf2f581897df3f8bb6f1ba3d48

```lean
   1: import AspisRR147Programmed
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round147
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: open AspisRR.Round139 (touched)
   9: attribute [local instance] Classical.propDecidable
  10: variable {I A O R : Type} [DecidableEq I]
  11:
  12: /-- Original modes, with a flag precisely when this ask uses its tape slot.
  13: CACHE misses abort; successful CACHE/MEMO hits discard the slot. Shared asks
  14: also discard it. The index advances on every successful ask. -/
  15: def trace (S : I → Prop) (H : I → A) (u : Nat → A) :
  16:     Round146.Code I A O → Table I A → Nat → List (Round146.Mode × Bool)
  17:   | .done _, _, _ => []
  18:   | .ask m i k, own, j =>
  19:     let hit := fun a => (m,false) :: trace S H u (k a) own (j+1)
  20:     let renew := fun _ : Unit =>
  21:       let a := if S i then H i else u j
  22:       (m,decide (¬S i)) :: trace S H u (k a) (put own i a) (j+1)
  23:     match m with
  24:     | .cache => match own i with | none => [] | some a => hit a
  25:     | .memo => match own i with | none => renew () | some a => hit a
  26:     | .renew => renew ()
  27:
  28: abbrev run (S : I → Prop) (H : I → A) (u : Nat → A) (p : Round146.Code I A O) :=
  29:   Round146.fresh S H (fun _ => none) u p
  30:
  31: /-- Structural carrier-oblivious mode selection. Compare two honest runs
  32: with only designated carrier inputs changed. No suffix, event or probability
  33: occurs. In addition to the round-141 observations, retain ORIGINAL modes.
  34: A designated tape carrier MUST actually be consumed, never a discarded slot. -/
  35: def AddressOnly {C K : Type} (coins : Set C) (slots : Set Nat)
  36:     (S : I → Prop) (H : I → A) (p : (C → K) → Round146.Code I A O) : Prop :=
  37:   (∀ c d u v, Round141.SameRest coins slots c d u v →
  38:     let r := run S H u (p c)
  39:     let s := run S H v (p d)
  40:     r.2 = s.2 ∧ r.1.length = s.1.length ∧
  41:     r.1.map (fun x => decide (S x.1)) = s.1.map (fun x => decide (S x.1)) ∧
  42:     (∀ j, j ∉ slots → r.1[j]?.map Prod.snd = s.1[j]?.map Prod.snd) ∧
  43:     (trace S H u (p c) (fun _ => none) 0).map Prod.fst =
  44:       (trace S H v (p d) (fun _ => none) 0).map Prod.fst) ∧
  45:   (∀ c u j, j ∈ slots →
  46:     ((trace S H u (p c) (fun _ => none) 0)[j]?).map Prod.snd = some true)
  47:
  48: theorem programmed_blind {C K : Type} (coins : Set C) (slots : Set Nat)
  49:     (S : I → Prop) (H : I → A) (p : (C → K) → Round146.Code I A O)
  50:     (det : Option O → I → Option A) (suffix : Option O → Program I A R)
  51:     (structureOnly : AddressOnly coins slots S H p)
  52:     (c d : C → K) (u v : Nat → A) (rest : Round141.SameRest coins slots c d u v) :
  53:     eval (Round139.programmed det (run S H u (p c)).2 H) (suffix (run S H u (p c)).2) =
  54:     eval (Round139.programmed det (run S H v (p d)).2 H) (suffix (run S H v (p d)).2) := by
  55:   rw [(structureOnly.1 c d u v rest).1]
  56:
  57: theorem fresh_hit_bound {V C K : Type} [Fintype V]
  58:     [DecidableEq I] [Fintype A] [Nonempty A] [DecidableEq A]
  59:     (weight : V → ℚ) (positive : ∀ x, 0 ≤ weight x)
  60:     (normalized : ∑ x, weight x = 1) (B W : Nat)
  61:     (coinSet : Set C) (tapeSet : Set Nat)
  62:     (coinInput : V → (Fin B → A) → C → K)
  63:     (tapeInput : V → (Fin B → A) → Nat → A)
  64:     (split : ∀ x v w, Round141.SameRest coinSet tapeSet (coinInput x v) (coinInput x w)
  65:       (tapeInput x v) (tapeInput x w))
  66:     (shared : I → Prop) (H : V → I → A) (p : (C → K) → Round146.Code I A O)
  67:     (structureOnly : ∀ x, AddressOnly coinSet tapeSet shared (H x) p)
  68:     (det : Option O → I → Option A) (suffix : V → Option O → Program I A R)
  69:     (windows : I → List A)
  70:     (mapCarrier : ∀ x v i,
  71:       Round139.Hidden shared det (run shared (H x) (tapeInput x v) (p (coinInput x v))).2
  72:         (Round139.freshCache shared (run shared (H x) (tapeInput x v) (p (coinInput x v))).1) i →
  73:       ∃ k, v k ∈ windows i)
  74:     (budget : ∀ x v,
  75:       ((eval (Round139.programmed det
  76:         (run shared (H x) (tapeInput x v) (p (coinInput x v))).2 (H x))
  77:         (suffix x (run shared (H x) (tapeInput x v) (p (coinInput x v))).2)).1.flatMap
  78:         (fun r => windows r.1)).length ≤ W)
  79:     (range : W < Fintype.card A) :
  80:     (∑ x, weight x * mean (fun v : Fin B → A =>
  81:       if touched (Round139.Hidden shared det
  82:           (run shared (H x) (tapeInput x v) (p (coinInput x v))).2
  83:           (Round139.freshCache shared (run shared (H x) (tapeInput x v) (p (coinInput x v))).1))
  84:         (Round139.programmed det (run shared (H x) (tapeInput x v) (p (coinInput x v))).2 (H x))
  85:         (suffix x (run shared (H x) (tapeInput x v) (p (coinInput x v))).2)
  86:       then (1:ℚ) else 0)) ≤ (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
  87:   let ref : Fin B → A := fun _ => Classical.choice (inferInstance : Nonempty A)
  88:   let honestRun := fun x v => run shared (H x) (tapeInput x v) (p (coinInput x v))
  89:   let sim := fun x v => eval (Round139.programmed det (honestRun x v).2 (H x))
  90:     (suffix x (honestRun x v).2)
  91:   have blind : ∀ x v, sim x v = sim x ref := by
  92:     intro x v
  93:     exact programmed_blind coinSet tapeSet shared (H x) p det (suffix x)
  94:       (structureOnly x) _ _ _ _ (split x v ref)
  95:   have bound := Round141.hidden_window_bound weight positive normalized B W
  96:     (fun x => sim x ref)
  97:     (fun x v => Round139.Hidden shared det (honestRun x v).2 (Round139.freshCache shared (honestRun x v).1))
  98:     windows mapCarrier (fun x => budget x ref) range
  99:   convert bound using 1
 100:   apply Finset.sum_congr rfl
 101:   intro x _
 102:   congr 1
 103:   apply mean_congr
 104:   intro v
 105:   change (if touched _ _ _ then (1:ℚ) else 0) = _
 106:   rw [Round141.touched_log]
 107:   change (if ∃ i a, (i,a) ∈ (sim x v).1 ∧ _ then (1:ℚ) else 0) = _
 108:   simp only [blind x v]
 109:   rfl
 110:
 111: /-- Two alphabets, independent blocks, at one fixed rest. The simulation is
 112: proved blind by the same structural predicate, not assumed blind. -/
 113: theorem two_kind_window_bound {C K : Type}
 114:     [Fintype A] [Nonempty A] [DecidableEq A]
 115:     [Fintype K] [Nonempty K] [DecidableEq K]
 116:     (B₁ B₂ W₁ W₂ : Nat) (coins : Set C) (slots : Set Nat)
 117:     (ci : (Fin B₁ → A) → (Fin B₂ → K) → C → K)
 118:     (ti : (Fin B₁ → A) → (Fin B₂ → K) → Nat → A)
 119:     (split : ∀ v w v' w', Round141.SameRest coins slots (ci v w) (ci v' w') (ti v w) (ti v' w'))
 120:     (S : I → Prop) (H : I → A) (p : (C → K) → Round146.Code I A O)
 121:     (ao : AddressOnly coins slots S H p)
 122:     (det : Option O → I → Option A) (post : Option O → Program I A R)
 123:     (windows₁ : I → List A) (windows₂ : I → List K)
 124:     (mapCarrier : ∀ v w i,
 125:       Round139.Hidden S det (run S H (ti v w) (p (ci v w))).2
 126:         (Round139.freshCache S (run S H (ti v w) (p (ci v w))).1) i →
 127:       (∃ k, v k ∈ windows₁ i) ∨ (∃ k, w k ∈ windows₂ i))
 128:     (budget₁ : ∀ v w, ((eval (Round139.programmed det (run S H (ti v w) (p (ci v w))).2 H)
 129:       (post (run S H (ti v w) (p (ci v w))).2)).1.flatMap (fun r => windows₁ r.1)).length ≤ W₁)
 130:     (budget₂ : ∀ v w, ((eval (Round139.programmed det (run S H (ti v w) (p (ci v w))).2 H)
 131:       (post (run S H (ti v w) (p (ci v w))).2)).1.flatMap (fun r => windows₂ r.1)).length ≤ W₂)
 132:     (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
 133:     mean (fun v : Fin B₁ → A => mean (fun w : Fin B₂ → K =>
 134:       if touched (Round139.Hidden S det (run S H (ti v w) (p (ci v w))).2
 135:         (Round139.freshCache S (run S H (ti v w) (p (ci v w))).1))
 136:         (Round139.programmed det (run S H (ti v w) (p (ci v w))).2 H)
 137:         (post (run S H (ti v w) (p (ci v w))).2) then (1:ℚ) else 0)) ≤
 138:       (W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)) := by
 139:   let v₀ : Fin B₁ → A := fun _ => Classical.choice inferInstance
 140:   let w₀ : Fin B₂ → K := fun _ => Classical.choice inferInstance
 141:   let sim := fun v w => eval (Round139.programmed det (run S H (ti v w) (p (ci v w))).2 H)
 142:     (post (run S H (ti v w) (p (ci v w))).2)
 143:   have blind : ∀ v w, sim v w = sim v₀ w₀ := fun v w =>
 144:     programmed_blind coins slots S H p det post ao _ _ _ _ (split v w v₀ w₀)
 145:   have h := Round141.two_kind_window_bound B₁ B₂ W₁ W₂ (sim v₀ w₀)
 146:     (fun v w => Round139.Hidden S det (run S H (ti v w) (p (ci v w))).2
 147:       (Round139.freshCache S (run S H (ti v w) (p (ci v w))).1))
 148:     windows₁ windows₂ mapCarrier (budget₁ v₀ w₀) (budget₂ v₀ w₀) range₁ range₂
 149:   convert h using 1
 150:   apply mean_congr; intro v
 151:   apply mean_congr; intro w
 152:   rw [Round141.touched_log]
 153:   change (if ∃ i a, (i,a) ∈ (sim v w).1 ∧ _ then (1:ℚ) else 0) = _
 154:   simp only [blind v w]
 155:
 156: #print axioms programmed_blind
 157: #print axioms fresh_hit_bound
 158: #print axioms two_kind_window_bound
 159: end AspisRR.Round147
```

## AspisRR147Joint.lean

SHA256: c55a176978440b131d2c636e34ca1e66a14d58961ce1515a7cf634a25e8d2b21

```lean
   1: import AspisRR147Fixture
   2: import AspisRR147Bounds
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round147.Fixture
   7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   8: open AspisV8PairedCommitment
   9: attribute [local instance] Classical.propDecidable
  10: attribute [local irreducible] mean
  11: -- Match the generic product theorem's classical index equality.
  12: local instance unitEquality : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  13:
  14: abbrev Rest := (I → A) × (Fin 9 → A)
  15: /-- All nine slots, including shared/hit discarded slots, are retained in
  16: Rest. Only the seed coin is in the block. This is a permutation, not a conditioned distribution. -/
  17: def packing : (Rest × (Fin 1 → A)) ≃ ((Unit → A) × ((I → A) × (Fin 9 → A))) where
  18:   toFun x := (fun _ => x.2 0,x.1.1,x.1.2)
  19:   invFun x := ((x.2.1,x.2.2),fun _ => x.1 ())
  20:   left_inv x := by
  21:     apply Prod.ext
  22:     · rfl
  23:     · funext j; fin_cases j; rfl
  24:   right_inv x := by
  25:     apply Prod.ext
  26:     · funext j; cases j; rfl
  27:     · rfl
  28:
  29: theorem sampling_law (f : ((Unit → A) × ((I → A) × (Fin 9 → A))) → ℚ) :
  30:     mean (fun x : Rest => mean (fun v : Fin 1 → A => f (packing (x,v)))) =
  31:       mean (fun c : Unit → A => mean (fun h : I → A => mean (fun u : Fin 9 → A => f (c,h,u)))) :=
  32:   placement_law (I := I) (A := A) (C := Unit) (K := A) (V := Rest) (T := Fin 1 → A) 9 packing f
  33:
  34: theorem bound_instance :
  35:     mean (fun c : Unit → A => mean (fun h : I → A =>
  36:       Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) ≤
  37:       1/7 + mean (fun c : Unit → A => mean (fun h : I → A => mean (fun u : Fin 9 → A =>
  38:         Round146.score (fun _ : Unit => Round146.Bad shared h (Round141.extend 0 u) pre (honest c)) ()))) := by
  39:   have b := actual_hidden_bound (I := I) (A := A) (C := Unit) (K := A) (V := Rest) shared (0:A) 9 1 1 pre honest post det
  40:     (fun c => bounded (c ())) (fun c => valid (c ())) (fun c h => coverage h (c ()))
  41:     packing (fun x : Rest => x.1) (by intros; rfl) coins slots
  42:     (fun x v w => rest_product x.2 v w) (fun x => address_only x.1) windows
  43:     (fun x v => window_map x.1 x.2 v) (fun x v => budget x.1 (v 0) (tape x.2 v)) (by norm_num)
  44:   norm_num at b ⊢
  45:   exact b
  46:
  47: theorem actual_score (h : I → A) (s : A) :
  48:     Round146.score (HiddenEvent shared det)
  49:       (Round146.actual h pre (honest (fun _ => s)) post) = if s = 0 then 1 else 0 := by
  50:   by_cases hm : h (source 0 s) = 0 <;>
  51:     simp [Round146.score,Round146.Core.score,HiddenEvent,Round146.actual_plain,Round143.actual,
  52:       Round146.erase,honest,tail,lastMode,hm,pre,post,eval,Round139.Hidden,
  53:       shared,det,Round139.freshCache,Round139.cache,put,source,leaf,parent,eq_comm]
  54:
  55: theorem actual_mass : mean (fun c : Unit → A => mean (fun h : I → A =>
  56:     Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) = 1/8 := by
  57:   have point (c : Unit → A) (h : I → A) :
  58:       Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post) =
  59:         if c () = 0 then 1 else 0 := by
  60:     exact actual_score h (c ())
  61:   simp_rw [point,mean_const]
  62:   rw [resample_cell ()]
  63:   simp only [Function.update_self,mean_const]
  64:   norm_num [mean]
  65:
  66: theorem bad_formula (h : I → A) (s : A) (u : Fin 9 → A) :
  67:     Round146.Bad shared h (Round141.extend 0 u) pre (honest (fun _ => s)) ↔
  68:       u 1 = u 2 ∨ u 1 = h (.inl 1) ∨ u 2 = h (.inl 1) := by
  69:   by_cases hz : u 1 = 0 <;>
  70:     simp [hz,Round146.Bad,Round146.Alias,Round146.PreAny,Round146.Core.Alias,
  71:       Round146.Core.PreAny,Round146.Core.event,Round146.lower,pre,eval,honest,tail,lastMode,
  72:       shared,Round139.cache,put,source,leaf,parent,Round141.extend]
  73:   all_goals aesop
  74:
  75: private theorem bad_two (c : A) :
  76:     mean (fun a : A => mean (fun b : A =>
  77:       if a = b ∨ a = c ∨ b = c then (1:ℚ) else 0)) = 11/32 := by
  78:   simp only [mean,Fin.sum_univ_succ]
  79:   fin_cases c <;> norm_num
  80:
  81: theorem bad_mass : mean (fun c : Unit → A => mean (fun h : I → A => mean (fun u : Fin 9 → A =>
  82:     Round146.score (fun _ : Unit => Round146.Bad shared h (Round141.extend 0 u) pre (honest c)) ()))) = 11/32 := by
  83:   have point (c : Unit → A) (h : I → A) (u : Fin 9 → A) :
  84:       Round146.Bad shared h (Round141.extend 0 u) pre (honest c) ↔
  85:         u 1 = u 2 ∨ u 1 = h (.inl 1) ∨ u 2 = h (.inl 1) := bad_formula h (c ()) u
  86:   simp only [Round146.score,Round146.Core.score,point]
  87:   have inner (h : I → A) : mean (fun u : Fin 9 → A =>
  88:       if u 1 = u 2 ∨ u 1 = h (.inl 1) ∨ u 2 = h (.inl 1) then (1:ℚ) else 0) = 11/32 := by
  89:     rw [AspisGeneric.mean_vector_succ]
  90:     change mean (fun _ : A => mean (fun v : Fin 8 → A =>
  91:       if v 0 = v 1 ∨ v 0 = h (.inl 1) ∨ v 1 = h (.inl 1) then (1:ℚ) else 0)) = 11/32
  92:     rw [mean_const,AspisGeneric.mean_vector_succ]
  93:     change mean (fun a : A => mean (fun v : Fin 7 → A =>
  94:       if a = v 0 ∨ a = h (.inl 1) ∨ v 0 = h (.inl 1) then (1:ℚ) else 0)) = 11/32
  95:     conv_lhs => arg 1; ext a; rw [AspisGeneric.mean_vector_succ]
  96:     change mean (fun a : A => mean (fun b : A => mean (fun _ : Fin 6 → A =>
  97:       if a = b ∨ a = h (.inl 1) ∨ b = h (.inl 1) then (1:ℚ) else 0))) = 11/32
  98:     simp only [mean_const]
  99:     exact bad_two _
 100:   simp only [inner,mean_const]
 101:
 102: /-- All premise families on ONE seeded, shared-prefix, adaptive-mode MEMO
 103: fixture, followed by the FINAL theorem instance and exact actual/bad masses. -/
 104: theorem joint_satisfier :
 105:     (∀ s, Round146.Valid (honest (fun _ => s)) (fun _ => False)) ∧
 106:     (∀ s, Round146.Bounded 9 (honest (fun _ => s))) ∧
 107:     (∀ h s, Coverage shared det (honest (fun _ => s)) h) ∧
 108:     (∀ h, AddressOnly coins slots shared h honest) ∧
 109:     (∀ rest v w, Round141.SameRest coins slots (fun _ : Unit => v 0) (fun _ => w 0)
 110:       (tape rest v) (tape rest w)) ∧
 111:     (∀ h rest v i, Round139.Hidden shared det
 112:       (run shared h (tape rest v) (honest (fun _ => v 0))).2
 113:       (Round139.freshCache shared (run shared h (tape rest v) (honest (fun _ => v 0))).1) i →
 114:       ∃ k, v k ∈ windows i) ∧
 115:     (∀ h s u, ((eval (Round139.programmed det (run shared h u (honest (fun _ => s))).2 h)
 116:       (post (run shared h u (honest (fun _ => s))).2 (eval h pre).2)).1.flatMap
 117:         (fun r => windows r.1)).length ≤ 1) ∧
 118:     (1 < Fintype.card A) ∧
 119:     mean (fun c : Unit → A => mean (fun h : I → A => Round146.score (HiddenEvent shared det)
 120:       (Round146.actual h pre (honest c) post))) = 1/8 ∧
 121:     mean (fun c : Unit → A => mean (fun h : I → A => mean (fun u : Fin 9 → A =>
 122:       Round146.score (fun _ : Unit => Round146.Bad shared h (Round141.extend 0 u) pre (honest c)) ()))) = 11/32 ∧
 123:     mean (fun c : Unit → A => mean (fun h : I → A => Round146.score (HiddenEvent shared det)
 124:       (Round146.actual h pre (honest c) post))) ≤ 1/7+11/32 ∧
 125:     (0:ℚ) < 1/8 ∧ (1/8:ℚ) ≤ 109/224 := by
 126:   refine ⟨valid,bounded,coverage,address_only,rest_product,window_map,budget,by norm_num,
 127:     actual_mass,bad_mass,?_,by norm_num,by norm_num⟩
 128:   simpa only [bad_mass] using bound_instance
 129:
 130: /-- The operations of the accepted round146 fixture are retained. Source
 131: addresses now carry the seed. The publication is explicitly richer so that
 132: no CACHE-hit answer is treated as an independent discarded-slot carrier. -/
 133: theorem fixture_shape (h : I → A) (s : A) (u : Nat → A) :
 134:     (eval h pre).1.head? = some (.inl 0,h (.inl 0)) ∧
 135:     (run shared h u (honest (fun _ => s))).1.head? = some (.inl 0,h (.inl 0)) ∧
 136:     (run shared h u (honest (fun _ => s))).1.drop 7 = [(source 2 s,u 7),(source 2 s,u 7)] ∧
 137:     lastMode 0 = .cache ∧ lastMode 1 = .memo := by
 138:   simp [pre,eval,run_formula,lastMode]
 139:
 140: #print axioms fixture_shape
 141: #print axioms sampling_law
 142: #print axioms bound_instance
 143: #print axioms actual_score
 144: #print axioms actual_mass
 145: #print axioms bad_formula
 146: #print axioms bad_mass
 147: #print axioms joint_satisfier
 148: end AspisRR.Round147.Fixture
```

## AspisRR147Programmed.lean

SHA256: bfcab4dd3a524d17e8062dd477037c8c16f59e829ecdc82d8aa8ad8ced2522e9

```lean
   1: import AspisRR146Semantics
   2: import AspisRR141FreshHit
   3: import AspisRR141TwoKinds
   4:
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round147
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   9: open AspisV8PairedCommitment
  10: open AspisRR.Round139 (touched)
  11: attribute [local instance] Classical.propDecidable
  12: variable {I A O R : Type} [DecidableEq I]
  13:
  14: /-- Coverage refers to successful logged reads, including returned CACHE
  15: answers. A CACHE-only first touch is impossible: it aborts without a log. -/
  16: def Coverage (S : I → Prop) (det : Option O → I → Option A)
  17:     (p : Round146.Code I A O) (H : I → A) : Prop :=
  18:   ∀ u, let r := Round146.fresh S H (fun _ => none) u p
  19:     (∀ i a, det r.2 i = some a → ¬S i ∧ (i,a) ∈ r.1) ∧
  20:     (∀ i, (det r.2 i).isSome ↔ ∃ a, det r.2 i = some a ∧ (i,a) ∈ r.1)
  21:
  22: namespace Core
  23: open Round146.Core
  24: private theorem replay_put_same (own : Table I A) (i : I) (a : A)
  25:     (h : own i = some a) : put own i a = own := by
  26:   funext x; by_cases hx : x = i <;> simp [put,hx,h]
  27:
  28: /-- Off Alias an earlier non-shared answer cannot be overwritten, even by
  29: an intentional own-cache hit. -/
  30: theorem preserve (S : I → Prop) (H : I → A) (u : Nat → A)
  31:     (p : Code I A O) (own : Table I A) (j : Nat) (i : I) (a : A)
  32:     (ns : ¬S i) (ha : own i = some a) (na : ¬Alias S H u p own j) :
  33:     Round142.replay own (fresh S H (fun _ => none) u p own j).1 i = some a := by
  34:   induction p generalizing own j with
  35:   | done o => exact ha
  36:   | ask m x k ih =>
  37:     cases m with
  38:     | cache =>
  39:       cases hc : own x with
  40:       | none => simpa [fresh,run,hc,Round142.replay] using ha
  41:       | some b =>
  42:         have nt : ¬Alias S H u (k b) own (j+1) := by simpa [Alias,event,hc] using na
  43:         simpa [fresh,run,hc,Round142.replay,List.foldl_cons,replay_put_same own x b hc] using
  44:           ih b own (j+1) ha nt
  45:     | renew =>
  46:       let b := if S x then H x else u j
  47:       have ne : i ≠ x := by
  48:         intro e; subst x
  49:         exact na (Or.inl ⟨ns,by simp [ha]⟩)
  50:       have ht : put own x b i = some a := by simp [put,ne,ha]
  51:       have nt : ¬Alias S H u (k b) (put own x b) (j+1) :=
  52:         fun h => na (Or.inr h)
  53:       simpa [fresh,run,b,Round142.replay,List.foldl_cons] using ih b _ (j+1) ht nt
  54:
  55: /-- Unlike the old nodup proof, this permits repeated CACHE log entries. -/
  56: theorem read_cache (S : I → Prop) (H : I → A) (u : Nat → A)
  57:     (p : Code I A O) (own : Table I A) (j : Nat) (i : I) (a : A)
  58:     (ns : ¬S i) (read : (i,a) ∈ (fresh S H (fun _ => none) u p own j).1)
  59:     (na : ¬Alias S H u p own j) :
  60:     Round142.replay own (fresh S H (fun _ => none) u p own j).1 i = some a := by
  61:   induction p generalizing own j with
  62:   | done o => simp [fresh,run] at read
  63:   | ask m x k ih =>
  64:     cases m with
  65:     | cache =>
  66:       cases hc : own x with
  67:       | none => simp [fresh,run,hc] at read
  68:       | some b =>
  69:         have nt : ¬Alias S H u (k b) own (j+1) := by simpa [Alias,event,hc] using na
  70:         simp only [fresh,run,hc,List.mem_cons,Prod.mk.injEq] at read
  71:         have h := replay_put_same own x b hc
  72:         simp only [fresh,run,hc,Round142.replay,List.foldl_cons,h]
  73:         rcases read with ⟨rfl,rfl⟩ | read
  74:         · exact preserve S H u (k a) own (j+1) i a ns hc nt
  75:         · exact ih b own (j+1) read nt
  76:     | renew =>
  77:       let b := if S x then H x else u j
  78:       have nt : ¬Alias S H u (k b) (put own x b) (j+1) := fun h => na (Or.inr h)
  79:       simp only [fresh,run,Bool.false_eq_true,ite_false,List.mem_cons,Prod.mk.injEq] at read
  80:       change Round142.replay (put own x b)
  81:         (fresh S H (fun _ => none) u (k b) (put own x b) (j+1)).1 i = some a
  82:       rcases read with ⟨rfl,h⟩ | read
  83:       · have hb : b = a := h.symm
  84:         exact preserve S H u (k b) (put own i b) (j+1) i a ns (by simp [put,hb]) nt
  85:       · exact ih b _ (j+1) read nt
  86: end Core
  87:
  88: /-- Determined mismatch is still charged only to RENEW Alias. CACHE/MEMO
  89: hits return an earlier answer, add no address and cannot create a mismatch. -/
  90: theorem mismatch_alias (S : I → Prop) (H : I → A)
  91:     (det : Option O → I → Option A) (p : Round146.Code I A O)
  92:     (coverage : Coverage S det p H) (u : Nat → A) (i : I)
  93:     (bad : Round141.Mismatch det (Round146.fresh S H (fun _ => none) u p).2
  94:       (Round139.freshCache S (Round146.fresh S H (fun _ => none) u p).1) i) :
  95:     Round146.Alias S H u p := by
  96:   by_contra na
  97:   obtain ⟨a,hd,hc⟩ := bad
  98:   obtain ⟨ns,hr⟩ := (coverage u).1 i a hd
  99:   have h := Core.read_cache S H u (Round146.emptyCode p) (fun _ => none) 0 i a ns hr na
 100:   exact hc (by simpa [Round139.freshCache,ns,Round139.cache,Round142.replay,Round146.fresh] using h)
 101:
 102: /-- Application of the round-141 arbitrary-view first-touch theorem. -/
 103: theorem first_touch_hit_alias (S : I → Prop) (H : I → A)
 104:     (det : Option O → I → Option A) (p : Round146.Code I A O)
 105:     (coverage : Coverage S det p H) (u : Nat → A) (suffix : Program I A R) :
 106:     let r := Round146.fresh S H (fun _ => none) u p
 107:     eval (complete (Round139.freshCache S r.1) H) suffix =
 108:       eval (Round139.programmed det r.2 H) suffix ∨
 109:     touched (Round139.Hidden S det r.2 (Round139.freshCache S r.1))
 110:       (Round139.programmed det r.2 H) suffix ∨ Round146.Alias S H u p := by
 111:   let r := Round146.fresh S H (fun _ => none) u p
 112:   by_cases ha : Round146.Alias S H u p
 113:   · exact Or.inr (Or.inr ha)
 114:   by_cases ht : touched (Round139.Hidden S det r.2 (Round139.freshCache S r.1))
 115:       (Round139.programmed det r.2 H) suffix
 116:   · exact Or.inr (Or.inl ht)
 117:   left
 118:   apply Round141.first_touch
 119:   rw [Round141.touched_log]
 120:   rintro ⟨i,a,hi,hb⟩
 121:   rcases hb with hh | hm
 122:   · exact ht ((Round141.touched_log _ _ _).mpr ⟨i,a,hi,hh⟩)
 123:   · exact ha (mismatch_alias S H det p coverage u i hm)
 124:
 125: #print axioms Core.preserve
 126: #print axioms Core.read_cache
 127: #print axioms mismatch_alias
 128: #print axioms first_touch_hit_alias
 129: end AspisRR.Round147
```

## AspisRR147Violators.lean

SHA256: 2fe5fb330cd50d6c31fd7ddd5f3e8bfc955052caad6f83622a7d6f46ce7246f3

```lean
   1: import AspisRR147Hit
   2: import AspisRR141Violators
   3: import AspisRR146Diagnostics
   4:
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round147.Violators
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   9: open AspisV8PairedCommitment
  10: attribute [local instance] Classical.propDecidable
  11:
  12: /-- Exact old-program embedding, including the successful publication tag. -/
  13: theorem renew_run {I A O : Type} [DecidableEq I] (S : I → Prop) (H : I → A)
  14:     (u : Nat → A) (p : Program I A O) :
  15:     run S H u (Round146.fixed (fun _ => .renew) p 0) =
  16:       ((Round139.fresh S H u p 0).1,some (Round139.fresh S H u p 0).2) := by
  17:   simpa only [run,Round146.fresh,Round146.emptyCode,Round146.fixed_run] using
  18:     Round142.renew_only S H (fun _ => none) (fun _ => none) u p 0
  19:
  20: abbrev A := Fin 8
  21: def S (_ : Nat) : Prop := False
  22: def H (_ : Nat) : A := 0
  23: def unread : Round146.Code Nat A Unit := .done ()
  24: def unreadDet (_ : Option Unit) (i : Nat) : Option A := if i = 1 then some 1 else none
  25: def query : Program Nat A A := .ask 1 (fun a => .done a)
  26:
  27: theorem unread_coverage : ¬Coverage S unreadDet unread H := by
  28:   intro h
  29:   have r := ((h (fun _ => 0)).1 1 1 (by simp [unreadDet,Round146.fresh,Round146.Core.fresh,Round146.Core.run,Round146.lower,unread])).2
  30:   simp [Round146.fresh,Round146.Core.fresh,Round146.Core.run,Round146.lower,unread] at r
  31:
  32: theorem unread_mass : mean (fun _ : Fin 1 → A =>
  33:     if eval H query ≠ eval (Round139.programmed unreadDet (some ()) H) query
  34:     then (1:ℚ) else 0) = 1 := by
  35:   norm_num [eval,H,query,Round139.programmed,unreadDet,mean_const]
  36:
  37: /-- A first CACHE attempts a name but logs no actual read. Naming it in det
  38: is therefore excluded by Coverage; it is not a new cache exception. -/
  39: def cacheOnly : Round146.Code Nat A Unit := .ask .cache 1 (fun _ => .done ())
  40: theorem cache_only : ¬Coverage S unreadDet cacheOnly H ∧
  41:     mean (fun u : Fin 1 → A => if eval H query ≠
  42:       eval (Round139.programmed unreadDet (run S H (Round141.extend 0 u) cacheOnly).2 H) query
  43:       then (1:ℚ) else 0) = 1 := by
  44:   constructor
  45:   · intro h
  46:     have r := ((h (fun _ => 0)).1 1 1 (by simp [unreadDet])).2
  47:     simp [cacheOnly,Round146.fresh,Round146.Core.fresh,Round146.Core.run,Round146.lower] at r
  48:   · norm_num [run,cacheOnly,Round146.fresh,Round146.Core.fresh,Round146.Core.run,Round146.lower,
  49:       eval,H,query,Round139.programmed,unreadDet,mean_const]
  50:
  51: /-- Literal round141 public-source violator, now a moded run. -/
  52: def publicSource := Round146.fixed (fun _ => .renew) Round141.Violators.publicSource 0
  53:
  54: theorem public_map : ¬∀ v : Fin 1 → A,
  55:     Round139.Hidden S (fun (_ : Option Unit) (_ : Nat) => none)
  56:       (run S H (fun _ => v 0) publicSource).2
  57:       (Round139.freshCache S (run S H (fun _ => v 0) publicSource).1) 10 →
  58:     ∃ k, v k ∈ Round141.Violators.publicWindows 10 := by
  59:   intro h
  60:   have bad := h (fun _ => 1) (by
  61:     norm_num [publicSource,renew_run,Round139.fresh,Round141.Violators.publicSource,
  62:       Round139.Hidden,S,Round139.freshCache,Round139.cache,put])
  63:   norm_num [Round141.Violators.publicWindows] at bad
  64:
  65: theorem public_mass : mean (fun v : Fin 1 → A =>
  66:     if Round139.touched (Round139.Hidden S (fun (_ : Option Unit) (_ : Nat) => none)
  67:         (run S H (fun _ => v 0) publicSource).2
  68:         (Round139.freshCache S (run S H (fun _ => v 0) publicSource).1))
  69:       H Round141.Violators.publicSuffix then (1:ℚ) else 0) = 1 ∧
  70:     (1:ℚ) > 1/(8-1) := by
  71:   norm_num [publicSource,renew_run,Round139.fresh,Round141.Violators.publicSource,
  72:     Round141.Violators.publicSuffix,Round139.touched,Round139.Hidden,S,Round139.freshCache,Round139.cache,put,mean_const]
  73:
  74: /-- Literal publishing violator: the publication conjunct already fails. -/
  75: def publishing := Round146.fixed (fun _ => .renew) Round140.publishesLabel 0
  76:
  77: theorem publishing_ao : ¬AddressOnly (Set.univ : Set Unit) ({1} : Set Nat)
  78:     Round140.shared Round140.H (fun _ : Unit → Round140.A => publishing) := by
  79:   intro h
  80:   have hr : Round141.SameRest (Set.univ : Set Unit) ({1} : Set Nat)
  81:       (fun _ => (0:Round140.A)) (fun _ => (0:Round140.A))
  82:       (Round140.tape 0) (Round140.tape 1) := by
  83:     refine ⟨by simp,?_⟩
  84:     intro j hj
  85:     exact Round140.tapes_same_rest 0 1 j (by simpa using hj)
  86:   have eq := (h.1 _ _ _ _ hr).1
  87:   norm_num [publishing,renew_run,Round140.publishesLabel,Round139.fresh,Round140.shared,Round140.tape] at eq
  88:
  89: theorem publishing_mass : mean (fun u : Fin 3 → Round140.A =>
  90:     let r := run Round140.shared Round140.H (Round141.extend 0 u) publishing
  91:     if Round139.touched (Round139.Hidden Round140.shared (fun (_ : Option Round140.Pi) (_ : Nat) => none)
  92:       r.2 (Round139.freshCache Round140.shared r.1)) Round140.H
  93:       (.ask (r.2.getD (0,0,0)).1.val (fun a => .done a)) then (1:ℚ) else 0) = 1 ∧
  94:     (1:ℚ) > 1/3 := by
  95:   norm_num [publishing,renew_run,Round140.publishesLabel,Round139.fresh,
  96:     Round140.shared,Round139.Hidden,Round139.freshCache,Round139.cache,put,Round139.touched,mean_const]
  97:
  98: /-- A carrier coin selects CACHE versus MEMO on a prior read and is also
  99: published. Both the original-mode and publication conjuncts fail. Merely
 100: changing modes with a fixed publication cannot defeat programmed blindness. -/
 101: def modeProgram (c : Unit → A) : Round146.Code A A A :=
 102:   .ask .renew (c ()) (fun _ =>
 103:     .ask (if c () = 0 then .cache else .memo) (c ()) (fun _ => .done (c ())))
 104: def modePost (pi : Option A) : Program A A A := .ask (pi.getD 0) (fun a => .done a)
 105: def modeShared (_ : A) : Prop := False
 106: def modeH (_ : A) : A := 0
 107:
 108: theorem mode_ao : ¬AddressOnly (Set.univ : Set Unit) (∅ : Set Nat) modeShared modeH modeProgram := by
 109:   intro h
 110:   have eq := (h.1 (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) ⟨by simp,by simp⟩).1
 111:   norm_num [run,Round146.direct_fresh,Round146.run,modeProgram,modeShared,put] at eq
 112:
 113: theorem mode_sequence :
 114:     (trace modeShared modeH (fun _ => 0) (modeProgram (fun _ => 0)) (fun _ => none) 0).map Prod.fst =
 115:       [.renew,.cache] ∧
 116:     (trace modeShared modeH (fun _ => 0) (modeProgram (fun _ => 1)) (fun _ => none) 0).map Prod.fst =
 117:       [.renew,.memo] := by simp [trace,modeProgram,modeShared,put]
 118:
 119: theorem mode_mass : mean (fun s : A =>
 120:     let r := run modeShared modeH (fun _ => 0) (modeProgram (fun _ => s))
 121:     if Round139.touched (Round139.Hidden modeShared (fun (_ : Option A) (_ : A) => none)
 122:       r.2 (Round139.freshCache modeShared r.1)) modeH (modePost r.2) then (1:ℚ) else 0) = 1 ∧
 123:     (1:ℚ) > (1:ℚ)*1/(Fintype.card A-(1:ℚ)) := by
 124:   have point (s : A) : (let r := run modeShared modeH (fun _ => 0) (modeProgram (fun _ => s))
 125:     if Round139.touched (Round139.Hidden modeShared (fun (_ : Option A) (_ : A) => none)
 126:       r.2 (Round139.freshCache modeShared r.1)) modeH (modePost r.2) then (1:ℚ) else 0) = 1 := by
 127:     by_cases hs : s = 0 <;> simp [run,Round146.direct_fresh,Round146.run,modeProgram,modeShared,
 128:       hs,put,Round139.touched,modePost,Round139.Hidden,Round139.freshCache,Round139.cache]
 129:   simp only [point,mean_const]
 130:   norm_num
 131:
 132: /-- The mode/publication violator has real own hits and a one-window map;
 133: the failure is not an invalid CACHE or an omitted address carrier. -/
 134: theorem mode_other_premises (s : A) :
 135:     Round146.Valid (modeProgram (fun _ => s)) (fun _ => False) ∧
 136:     Round146.Bounded 2 (modeProgram (fun _ => s)) ∧
 137:     (∀ u i, Round139.Hidden modeShared (fun (_ : Option A) (_ : A) => none)
 138:       (run modeShared modeH u (modeProgram (fun _ => s))).2
 139:       (Round139.freshCache modeShared (run modeShared modeH u (modeProgram (fun _ => s))).1) i → s ∈ [i]) ∧
 140:     (∀ u, ((eval modeH (modePost (run modeShared modeH u (modeProgram (fun _ => s))).2)).1.flatMap
 141:       (fun r => [r.1])).length ≤ 1) := by
 142:   by_cases hs : s = 0 <;>
 143:     simp [Round146.Valid,Round146.Core.Valid,Round146.Bounded,Round146.Core.Bounded,
 144:       Round146.lower,run,Round146.direct_fresh,Round146.run,modeProgram,modeShared,modeH,
 145:       hs,put,Round139.Hidden,Round139.freshCache,Round139.cache,modePost,eval,eq_comm]
 146:   all_goals
 147:     intro u i hi
 148:     by_contra hn
 149:     simp [hn,Ne.symm hn] at hi
 150:
 151: /-- Re-check final definitions by application to already compiled witnesses. -/
 152: theorem collision : Round146.Alias Round140.shared Round140.H (Round140.tape 0)
 153:     (Round146.fixed (fun _ => .renew) Round140.honest 0) := Round146.Diagnostics.round140_collision
 154:
 155: theorem shared_bad_zero :
 156:     mean (fun base : Unit → Bool => mean (fun u : Fin 1 → Bool =>
 157:       Round146.score (fun v => Round146.Bad Round144.Shared.shared base (Round141.extend false v)
 158:         Round144.Shared.ask (Round146.fixed Round144.Shared.modes Round144.Shared.ask 0)) u)) = 0 :=
 159:   Round146.Diagnostics.shared_witness.2
 160:
 161: #print axioms renew_run
 162: #print axioms unread_coverage
 163: #print axioms unread_mass
 164: #print axioms cache_only
 165: #print axioms public_map
 166: #print axioms public_mass
 167: #print axioms publishing_ao
 168: #print axioms publishing_mass
 169: #print axioms mode_ao
 170: #print axioms mode_sequence
 171: #print axioms mode_mass
 172: #print axioms mode_other_premises
 173: #print axioms collision
 174: #print axioms shared_bad_zero
 175: end AspisRR.Round147.Violators
```
