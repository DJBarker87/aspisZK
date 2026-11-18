# Round 147 — source statements, including unvalidated drafts

Only AspisRR147Programmed has a successful compile. Hit and Actual are unfinished drafts with NO theorem credit. The requested deliverable is incomplete; read the record.

## AspisRR147Actual.lean

SHA256: b0cfae247ec8214b40a80d655e4512bf5d9bde91fb59bbb7ac1376efaec5c777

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
  29:     · subst i; simp [put]
  30:     · simp [put,h,Ne.symm h]
  31:
  32: theorem cache_domain (log : List (I × A)) (i : I) :
  33:     Round139.cache log i ≠ none ↔ ∃ a, (i,a) ∈ log := by
  34:   have h := fold_none log (fun _ => none) i
  35:   change Round139.cache log i = none ↔ _ at h
  36:   simpa using not_congr h
  37:
  38: private theorem fresh_D (S : I → Prop) (H : I → A) (u : Nat → A)
  39:     (p : Round146.Core.Code I A O) (own D E : Table I A) (j : Nat) :
  40:     Round146.Core.fresh S H D u p own j = Round146.Core.fresh S H E u p own j := by
  41:   induction p generalizing own j with
  42:   | done o => rfl
  43:   | ask m i k ih => cases m <;>
  44:     simp only [Round146.Core.fresh,Round146.Core.run,Bool.false_eq_true,ite_false]
  45:     · rw [ih]
  46:     · cases own i <;> simp_all
  47:
  48: /-- For a genuine prefix, its table equals H on its entire domain.
  49: Off PreAny, that domain is disjoint from non-shared honest reads, including
  50: CACHE hits. Thus the fresh-game oracle is globally the completed fresh cache,
  51: not merely equal up to a further prefix-hit exception. -/
  52: theorem prefix_oracle (S : I → Prop) (H : I → A) (u : Nat → A)
  53:     (pre : Program I A R) (p : Round146.Code I A O)
  54:     (np : ¬Round146.PreAny (Round139.cache (eval H pre).1) S H u p) :
  55:     (fun i => if Round139.cache (eval H pre).1 i = none then
  56:       complete (freshCache S (run S H u p).1) H i
  57:       else (Round139.cache (eval H pre).1 i).getD (H i)) =
  58:       complete (freshCache S (run S H u p).1) H := by
  59:   let D := Round139.cache (eval H pre).1
  60:   have agree : complete D H = H := by
  61:     have h := Round143.eager_complete H pre (fun _ => none)
  62:     have e := Round143.eager_replay H pre (fun _ => none)
  63:     have ev := Round143.eager_eval H pre (fun _ => none)
  64:     simpa only [e,ev,Round139.complete_empty] using h
  65:   have absent := Round146.Core.prefix_untouched S H D u (Round146.emptyCode p)
  66:     (fun _ => none) 0 (by simp) np
  67:   funext i
  68:   by_cases hd : D i = none
  69:   · simp only [show Round139.cache (eval H pre).1 = D from rfl,hd,ite_true]
  70:   · have hc : freshCache S (run S H u p).1 i = none := by
  71:       by_cases hs : S i
  72:       · simp [freshCache,hs]
  73:       · have hn : Round139.cache (run S H u p).1 i = none := by
  74:           by_contra h
  75:           obtain ⟨a,ha⟩ := (cache_domain _ i).mp h
  76:           exact hd (absent i a (by
  77:             simpa only [run,Round146.fresh,fresh_D S H u (Round146.emptyCode p)
  78:               (fun _ => none) (fun _ => none) D 0] using ha) hs)
  79:         simp [freshCache,hs,hn]
  80:     have hv := congrFun agree i
  81:     simpa only [show Round139.cache (eval H pre).1 = D from rfl,hd,ite_false,
  82:       complete,hc,Option.getD_none] using hv
  83:
  84: /-- Pointwise replacement on the SAME space. The Alias disjunct of first
  85:  touch is absorbed by Bad, so no second Alias indicator is added. -/
  86: theorem cached_hidden_le (S : I → Prop) (H : I → A) (u : Nat → A)
  87:     (pre : Program I A R) (p : Round146.Code I A O)
  88:     (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
  89:     (cov : Coverage S det p H) :
  90:     Round146.score (HiddenEvent S det) (Round146.cachedGame S H u pre p post) ≤
  91:       (if Hit S det H (run S H u p) (post (run S H u p).2 (eval H pre).2) then (1:ℚ) else 0) +
  92:       Round146.score (fun _ : Unit => Round146.Bad S H u pre p) () := by
  93:   by_cases bad : Round146.Bad S H u pre p
  94:   · unfold Round146.score Round146.Core.score
  95:     simp only [bad,ite_true]
  96:     split_ifs <;> norm_num
  97:   have na : ¬Round146.Alias S H u p := fun h => bad (Or.inl h)
  98:   have np : ¬Round146.PreAny (Round139.cache (eval H pre).1) S H u p := fun h => bad (Or.inr h)
  99:   have eq := Round146.Core.off_bad S H u pre (Round146.emptyCode p) post bad
 100:   change Round146.cachedGame S H u pre p post = Round146.freshGame S H u pre p post at eq
 101:   rw [eq]
 102:   have fd := fresh_D S H u (Round146.emptyCode p) (fun _ => none)
 103:     (Round139.cache (eval H pre).1) (fun _ => none) 0
 104:   have oracle := prefix_oracle S H u pre p np
 105:   have fg : Round146.freshGame S H u pre p post =
 106:       (eval H pre,run S H u p,eval (complete (freshCache S (run S H u p).1) H)
 107:         (post (run S H u p).2 (eval H pre).2)) := by
 108:     simp only [Round146.freshGame,Round146.Core.freshGame,fd,← Round146.fresh]
 109:     rw [oracle]
 110:   rw [fg]
 111:   have first := first_touch_hit_alias S H det p cov u (post (run S H u p).2 (eval H pre).2)
 112:   rcases first with same | hit | alias
 113:   · unfold Round146.score Round146.Core.score HiddenEvent
 114:     simp only [bad,ite_false,add_zero]
 115:     by_cases h : Hit S det H (run S H u p) (post (run S H u p).2 (eval H pre).2)
 116:     · simp only [h,ite_true]; split_ifs <;> norm_num
 117:     · have off : ¬HiddenEvent S det (eval H pre,run S H u p,
 118:           eval (complete (freshCache S (run S H u p).1) H)
 119:             (post (run S H u p).2 (eval H pre).2)) := by
 120:         simpa only [HiddenEvent,same,Hit,Round141.touched_log] using h
 121:       simpa only [HiddenEvent] using (show
 122:         (if HiddenEvent S det (eval H pre,run S H u p,
 123:           eval (complete (freshCache S (run S H u p).1) H)
 124:             (post (run S H u p).2 (eval H pre).2)) then (1:ℚ) else 0) ≤
 125:           (if Hit S det H (run S H u p) (post (run S H u p).2 (eval H pre).2) then 1 else 0)
 126:         from by simp [off,h])
 127:   · simp only [Hit] at hit
 128:     simp [Round146.score,Round146.Core.score,hit,bad]
 129:   · exact False.elim (na alias)
 130:
 131: private theorem avg_mono {X : Type} [Fintype X] (f g : X → ℚ)
 132:     (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
 133:   unfold mean
 134:   exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)
 135: private theorem avg_add {X : Type} [Fintype X] (f g : X → ℚ) :
 136:     mean (fun x => f x + g x) = mean f + mean g := by
 137:   simp [mean,Finset.sum_add_distrib,add_div]
 138:
 139: /-- Strengthened event_transfer for this event. It uses exactly the accepted
 140: retained law and off_bad proof behind event_transfer, before discarding the
 141: safe-branch information. One union term, with no extra Alias mass. -/
 142: theorem actual_hidden_transfer [Fintype I] [Fintype A] [Nonempty A]
 143:     (S : I → Prop) (default : A) (n : Nat)
 144:     (pre : Program I A R) (p : Round146.Code I A O)
 145:     (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
 146:     (bound : Round146.Bounded n p) (valid : Round146.Valid p (fun _ => False))
 147:     (cov : ∀ H, Coverage S det p H) :
 148:     mean (fun H => Round146.score (HiddenEvent S det) (Round146.actual H pre p post)) ≤
 149:       mean (fun H => mean (fun u : Fin n → A =>
 150:         if Hit S det H (run S H (Round141.extend default u) p)
 151:           (post (run S H (Round141.extend default u) p).2 (eval H pre).2) then (1:ℚ) else 0)) +
 152:       mean (fun H => mean (fun u : Fin n → A =>
 153:         Round146.score (fun _ : Unit => Round146.Bad S H (Round141.extend default u) pre p) ())) := by
 154:   rw [Round146.retained_sampling S default n pre p post bound valid]
 155:   have h := avg_mono _ _ (fun H => avg_mono _ _ (fun u : Fin n → A =>
 156:     cached_hidden_le S H (Round141.extend default u) pre p post det (cov H)))
 157:   simpa only [avg_add] using h
 158:
 159: #print axioms cache_domain
 160: #print axioms prefix_oracle
 161: #print axioms cached_hidden_le
 162: #print axioms actual_hidden_transfer
 163: end AspisRR.Round147
```

## AspisRR147Hit.lean

SHA256: 9b71d8ceb3743b91ff76cf401b3cfe8bfe9d25eb24807b88108d4f580cbe355d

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
 154:   rw [blind]
 155:
 156: #print axioms programmed_blind
 157: #print axioms fresh_hit_bound
 158: #print axioms two_kind_window_bound
 159: end AspisRR.Round147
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
