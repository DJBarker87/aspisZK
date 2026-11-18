# Round 141 — complete source statements and definitions

Fresh-tape programmed first touch and structural carrier bounds; obligation 12 remains open. All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR141FiniteTape.lean

SHA256: 04808805fdf019b8fe53ec145c2a64d1dfa3121fe55c9d563e3b66c691ce78b0

```lean
   1: import AspisRR141Programmed
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round141
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment AspisRR.Round139 AspisGeneric
   8: attribute [local instance] Classical.propDecidable
   9: variable {I A O : Type}
  10:
  11: /-- A structural worst-case ask budget, including shared asks. -/
  12: def Bounded : Nat → Program I A O → Prop
  13:   | _, .done _ => True
  14:   | 0, .ask _ _ => False
  15:   | n+1, .ask _ k => ∀ a, Bounded n (k a)
  16:
  17: /-- Total extension of a finite sampled tape. Values beyond its length are
  18: irrelevant to a bounded program. No infinite uniform measure is postulated. -/
  19: def extend (default : A) : {n : Nat} → (Fin n → A) → Nat → A
  20:   | 0, _, _ => default
  21:   | _+1, v, 0 => v 0
  22:   | _+1, v, j+1 => extend default (fun i => v i.succ) j
  23:
  24: private theorem fresh_shift (shared : I → Prop) (H : I → A) (u : Nat → A)
  25:     (p : Program I A O) (j : Nat) :
  26:     fresh shared H u p (j+1) = fresh shared H (fun n => u (n+1)) p j := by
  27:   induction p generalizing j with
  28:   | done _ => rfl
  29:   | ask i k ih => simp only [fresh,ih]
  30:
  31: /-- Finite tape law, including shared reads, adaptive branches and early
  32: termination. Each coordinate and the external coins are sampled just once.
  33: Shared reads consume a dummy coordinate; summing it contributes mass one. -/
  34: theorem finite_tape_law [Fintype A] [Nonempty A]
  35:     (shared : I → Prop) (H : I → A) (default : A) (n : Nat)
  36:     (p : Program I A O) (bounded : Bounded n p) (test : View I A O → ℚ) :
  37:     mean (fun v : Fin n → A => test (fresh shared H (extend default v) p 0)) =
  38:       freshMean shared H p test := by
  39:   induction n generalizing p test with
  40:   | zero =>
  41:     cases p with
  42:     | done o => simp [fresh,freshMean,mean_const]
  43:     | ask i k => exact False.elim bounded
  44:   | succ n ih =>
  45:     cases p with
  46:     | done o => simp [fresh,freshMean,mean_const]
  47:     | ask i k =>
  48:       rw [mean_vector_succ]
  49:       simp only [fresh,extend,Fin.cons_zero,fresh_shift,Fin.cons_succ]
  50:       by_cases hs : shared i
  51:       · simp only [hs,ite_true,freshMean]
  52:         rw [ih (k (H i)) (bounded (H i)) (fun r => test ((i,H i)::r.1,r.2))]
  53:         exact mean_const _
  54:       · simp only [hs,ite_false,freshMean]
  55:         apply mean_congr
  56:         intro a
  57:         exact ih (k a) (bounded a) (fun r => test ((i,a)::r.1,r.2))
  58:
  59: #print axioms finite_tape_law
  60: end AspisRR.Round141
```

## AspisRR141FreshHit.lean

SHA256: 3ac71210528b1decd0774708ca9f79f7a86f2d9106d120332d23136f21382375

```lean
   1: import AspisRR141WindowGuessing
   2: import AspisRR141FiniteTape
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round141
   7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   8: open AspisV8PairedCommitment AspisRR.Round139 AspisGeneric
   9: attribute [local instance] Classical.propDecidable
  10: variable {I A O R : Type}
  11:
  12: theorem touched_log (bad : I → Prop) (H : I → A) (p : Program I A R) :
  13:     touched bad H p ↔ ∃ i a, (i,a) ∈ (eval H p).1 ∧ bad i := by
  14:   induction p with
  15:   | done _ => simp [touched,eval]
  16:   | ask i k ih =>
  17:     simp only [touched,eval,List.mem_cons,Prod.mk.injEq]
  18:     rw [ih]
  19:     constructor
  20:     · rintro (h | ⟨j,a,hj,h⟩)
  21:       · exact ⟨i,H i,Or.inl ⟨rfl,rfl⟩,h⟩
  22:       · exact ⟨j,a,Or.inr hj,h⟩
  23:     · rintro ⟨j,a,(⟨rfl,rfl⟩ | hj),h⟩
  24:       · exact Or.inl h
  25:       · exact Or.inr ⟨j,a,hj,h⟩
  26:
  27: /-- The whole fresh-Hit theorem. The coordinates in `block` are sampled once
  28: independently of `rest`; coin/tape placement is explicit data. `split` states
  29: that varying that block changes only the designated carrier coordinates.
  30: The named structural preconditions are AddressOnly, a window map and a
  31: window budget. Neither independence of the publication nor a blind suffix
  32: is assumed. Those are derived, with full suffix logs, inside this proof.
  33: Coverage is needed by first_touch_hit_alias, not by the Hit bound itself. -/
  34: theorem fresh_hit_bound {V C K : Type} [Fintype V]
  35:     [DecidableEq I] [Fintype A] [Nonempty A] [DecidableEq A]
  36:     (weight : V → ℚ) (positive : ∀ x, 0 ≤ weight x)
  37:     (normalized : ∑ x, weight x = 1) (B W : Nat)
  38:     (coinSet : Set C) (tapeSet : Set Nat)
  39:     (coinInput : V → (Fin B → A) → C → K)
  40:     (tapeInput : V → (Fin B → A) → Nat → A)
  41:     (split : ∀ x v w, SameRest coinSet tapeSet (coinInput x v) (coinInput x w)
  42:       (tapeInput x v) (tapeInput x w))
  43:     (shared : I → Prop) (H : V → I → A) (p : (C → K) → Program I A O)
  44:     (structureOnly : ∀ x, AddressOnly coinSet tapeSet shared (H x) p)
  45:     (det : O → I → Option A) (suffix : V → O → Program I A R)
  46:     (windows : I → List A)
  47:     (mapCarrier : ∀ x v i,
  48:       Hidden shared det (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).2
  49:         (freshCache shared (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).1) i →
  50:       ∃ k, v k ∈ windows i)
  51:     (budget : ∀ x v,
  52:       ((eval (programmed det
  53:         (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).2 (H x))
  54:         (suffix x (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).2)).1.flatMap
  55:         (fun r => windows r.1)).length ≤ W)
  56:     (range : W < Fintype.card A) :
  57:     (∑ x, weight x * mean (fun v : Fin B → A =>
  58:       if touched (Hidden shared det
  59:           (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).2
  60:           (freshCache shared (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).1))
  61:         (programmed det (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).2 (H x))
  62:         (suffix x (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).2)
  63:       then (1:ℚ) else 0)) ≤ (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
  64:   let ref : Fin B → A := fun _ => Classical.choice (inferInstance : Nonempty A)
  65:   let honestRun := fun x v => fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0
  66:   let sim := fun x v => eval (programmed det (honestRun x v).2 (H x))
  67:     (suffix x (honestRun x v).2)
  68:   have blind : ∀ x v, sim x v = sim x ref := by
  69:     intro x v
  70:     exact programmed_blind coinSet tapeSet shared (H x) p det (suffix x)
  71:       (structureOnly x) _ _ _ _ (split x v ref)
  72:   have bound := hidden_window_bound weight positive normalized B W
  73:     (fun x => sim x ref)
  74:     (fun x v => Hidden shared det (honestRun x v).2 (freshCache shared (honestRun x v).1))
  75:     windows mapCarrier (fun x => budget x ref) range
  76:   convert bound using 1
  77:   apply Finset.sum_congr rfl
  78:   intro x _
  79:   congr 1
  80:   apply mean_congr
  81:   intro v
  82:   change (if touched _ _ _ then (1:ℚ) else 0) = _
  83:   rw [touched_log]
  84:   change (if ∃ i a, (i,a) ∈ (sim x v).1 ∧ _ then (1:ℚ) else 0) = _
  85:   simp only [blind x v]
  86:   rfl
  87:
  88: #print axioms touched_log
  89: #print axioms fresh_hit_bound
  90: end AspisRR.Round141
```

## AspisRR141JointEvidence.lean

SHA256: 768a1a1250aa269b22fad17c71504fb9af50c47771c11bc6d3fb0da1bf057c58

```lean
   1: import AspisRR141Seeded
   2: import AspisRR141FreshHit
   3: import Mathlib.Tactic.FinCases
   4:
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round141.Seeded
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   9: open AspisV8PairedCommitment AspisRR.Round139 AspisRR.Round141 AspisGeneric
  10: attribute [local instance] Classical.propDecidable
  11:
  12: def hitScore (r : View I A Pi) : ℚ :=
  13:   if touched (Hidden shared det r.2 (freshCache shared r.1))
  14:     (programmed det r.2 H) (suffix r.2) then 1 else 0
  15:
  16: /-- Every possible fresh run has the same five-ask bound. -/
  17: theorem honest_bounded (s : A) : Bounded 5 (honest (fun _ => s)) := by
  18:   simp [Bounded,honest]
  19:
  20: private def fullTape (rest v : Fin 3 → A) : Fin 5 → A :=
  21:   ![rest 0,v 1,rest 1,v 2,rest 2]
  22:
  23: private theorem extension (rest v : Fin 3 → A) :
  24:     extend (0:A) (fullTape rest v) = tape rest v := by
  25:   funext j
  26:   match j with
  27:   | 0 => rfl
  28:   | 1 => rfl
  29:   | 2 => rfl
  30:   | 3 => rfl
  31:   | 4 => rfl
  32:   | n+5 => simp [extend,fullTape,tape]
  33:
  34: /-- A literal permutation of six independent coordinates: no encoding or
  35: conditioning. Rest: positions 0,2,4. Block: coin, positions 1,3. -/
  36: private def packing : ((Fin 3 → A) × (Fin 3 → A)) ≃ (A × (Fin 5 → A)) where
  37:   toFun x := (x.2 0,fullTape x.1 x.2)
  38:   invFun x := (![x.2 0,x.2 2,x.2 4],![x.1,x.2 1,x.2 3])
  39:   left_inv x := by
  40:     apply Prod.ext <;> funext j <;> fin_cases j <;> rfl
  41:   right_inv x := by
  42:     apply Prod.ext
  43:     · rfl
  44:     · funext j; fin_cases j <;> rfl
  45:
  46: /-- The product used by the bound is exactly uniform coins followed by the
  47: causal fresh program. This is an all-tests identity, not just a mass check. -/
  48: theorem joint_sampling_law (test : View I A Pi → ℚ) :
  49:     mean (fun rest : Fin 3 → A => mean (fun v : Fin 3 → A =>
  50:       test (run (v 0) (tape rest v)))) =
  51:     mean (fun s : A => freshMean shared H (honest (fun _ => s)) test) := by
  52:   have law := mean_equiv packing (fun x => test (run x.1 (extend (0:A) x.2)))
  53:   change mean (fun x : (Fin 3 → A) × (Fin 3 → A) =>
  54:     test (run (x.2 0) (extend (0:A) (fullTape x.1 x.2)))) =
  55:     mean (fun x : A × (Fin 5 → A) => test (run x.1 (extend (0:A) x.2))) at law
  56:   have left := mean_prod (fun (rest : Fin 3 → A) (v : Fin 3 → A) =>
  57:     test (run (v 0) (extend (0:A) (fullTape rest v))))
  58:   have right := mean_prod (fun (s : A) (v : Fin 5 → A) =>
  59:     test (run s (extend (0:A) v)))
  60:   have joint := left.symm.trans (law.trans right)
  61:   simp only [extension] at joint
  62:   apply joint.trans
  63:   apply mean_congr
  64:   intro s
  65:   exact finite_tape_law shared H 0 5 (honest (fun _ => s)) (honest_bounded s) test
  66:
  67: theorem source_guess_hit (s : A) (u : Nat → A) :
  68:     touched (Hidden shared det (run s u).2 (freshCache shared (run s u).1))
  69:       (programmed det (run s u).2 H) (suffix (run s u).2) ↔ s = 0 := by
  70:   simp [touched,suffix,Hidden,shared,det,run_formula,freshCache,cache,put,source,leaf,parent,eq_comm]
  71:
  72: /-- Nontriviality on the ACTUAL causal fresh law with the seed sampled once. -/
  73: theorem positive_hit_mass :
  74:     mean (fun s : A => freshMean shared H (honest (fun _ => s)) hitScore) = 1/8 ∧
  75:     (0:ℚ) < 1/8 := by
  76:   rw [← joint_sampling_law]
  77:   have point : ∀ rest v, hitScore (run (v 0) (tape rest v)) =
  78:       if v 0 = 0 then (1:ℚ) else 0 := by
  79:     intro rest v
  80:     simp only [hitScore,source_guess_hit]
  81:   simp_rw [point]
  82:   constructor
  83:   · rw [mean_const,mean_vector_succ]
  84:     simp only [Fin.cons_zero,mean_const]
  85:     norm_num [mean]
  86:   · norm_num
  87:
  88: /-- The bound is computed from the FINAL theorem with ALL its premises
  89: instantiated: B=3 (one seed and two private answers), W=1, |A|=8. -/
  90: theorem seeded_bound :
  91:     mean (fun s : A => freshMean shared H (honest (fun _ => s)) hitScore) ≤ 3/7 := by
  92:   rw [← joint_sampling_law]
  93:   let weight : (Fin 3 → A) → ℚ := fun _ => 1/(Fintype.card (Fin 3 → A):ℚ)
  94:   have nonneg : ∀ x, 0 ≤ weight x := by intro x; norm_num [weight]
  95:   have normalized : ∑ x, weight x = 1 := by norm_num [weight]
  96:   have bound := fresh_hit_bound weight nonneg normalized 3 1 coins slots
  97:     (fun (_ : Fin 3 → A) (v : Fin 3 → A) (_ : Unit) => v 0) tape rest_product
  98:     shared (fun _ => H) honest (fun _ => address_only) det (fun _ => suffix) windows
  99:     window_map (by intro rest v; simp [suffix,eval,windows,source]) (by norm_num)
 100:   change (∑ rest, weight rest * mean (fun v : Fin 3 → A =>
 101:     hitScore (run (v 0) (tape rest v)))) ≤ _ at bound
 102:   have same : (∑ rest, weight rest * mean (fun v : Fin 3 → A =>
 103:       hitScore (run (v 0) (tape rest v)))) =
 104:       mean (fun rest : Fin 3 → A => mean (fun v : Fin 3 → A =>
 105:         hitScore (run (v 0) (tape rest v)))) := by
 106:     change (∑ rest, (1/(Fintype.card (Fin 3 → A):ℚ)) *
 107:       mean (fun v : Fin 3 → A => hitScore (run (v 0) (tape rest v)))) =
 108:       (∑ rest, mean (fun v : Fin 3 → A => hitScore (run (v 0) (tape rest v)))) /
 109:         (Fintype.card (Fin 3 → A):ℚ)
 110:     rw [Finset.sum_div]
 111:     apply Finset.sum_congr rfl
 112:     intro rest _
 113:     ring
 114:   rw [same] at bound
 115:   norm_num at bound ⊢
 116:   exact bound
 117:
 118: /-- Explicit causal-law replacement of Round140.causal_joint_masses.
 119: The old inequality concerned removed, whose cache lookup is absent here. -/
 120: def programmedLeakScore (l : A) (r : View I A Pi) : ℚ :=
 121:   if r.2.1 = 0 ∧ r.1[1]?.map Prod.snd = some l ∧
 122:     programmed det r.2 H (leaf r.2.1) ≠ r.2.2.1 then 1 else 0
 123:
 124: theorem causal_programmed_joint_masses :
 125:     mean (fun s : A => freshMean shared H (honest (fun _ => s)) (programmedLeakScore 0)) = 0 ∧
 126:     mean (fun s : A => freshMean shared H (honest (fun _ => s)) (programmedLeakScore 1)) = 0 := by
 127:   have point : ∀ l s u, programmedLeakScore l (run s u) = 0 := by
 128:     intro l s u
 129:     simp [programmedLeakScore,run_formula,programmed,det]
 130:   constructor <;> rw [← joint_sampling_law] <;> simp only [point,mean_const]
 131:
 132: theorem suffix_window_budget (rest v : Fin 3 → A) :
 133:     ((eval (programmed det (run (v 0) (tape rest v)).2 H)
 134:       (suffix (run (v 0) (tape rest v)).2)).1.flatMap (fun r => windows r.1)).length ≤ 1 := by
 135:   simp [suffix,eval,windows,source]
 136:
 137: /-- One joint satisfier of the complete premise conjunction and its result,
 138: including Alias tapes; no no-Alias restriction appears. -/
 139: theorem joint_satisfier :
 140:     AddressOnly coins slots shared H honest ∧
 141:     (∀ s, Coverage shared det (honest (fun _ => s)) H) ∧
 142:     (∀ rest v i, hidden rest v i → ∃ k, v k ∈ windows i) ∧
 143:     (∀ rest v w, SameRest coins slots (fun _ : Unit => v 0) (fun _ : Unit => w 0)
 144:       (tape rest v) (tape rest w)) ∧
 145:     (∀ rest v, ((eval (programmed det (run (v 0) (tape rest v)).2 H)
 146:       (suffix (run (v 0) (tape rest v)).2)).1.flatMap (fun r => windows r.1)).length ≤ 1) ∧
 147:     (1 < Fintype.card A) ∧
 148:     (∀ s, Bounded 5 (honest (fun _ => s))) ∧
 149:     (mean (fun s : A => freshMean shared H (honest (fun _ => s)) hitScore) ≤ 3/7) ∧
 150:     (mean (fun s : A => freshMean shared H (honest (fun _ => s)) hitScore) = 1/8) :=
 151:   ⟨address_only,coverage,window_map,rest_product,suffix_window_budget,by norm_num,
 152:     honest_bounded,seeded_bound,positive_hit_mass.1⟩
 153:
 154: #print axioms honest_bounded
 155: #print axioms joint_sampling_law
 156: #print axioms source_guess_hit
 157: #print axioms positive_hit_mass
 158: #print axioms seeded_bound
 159: #print axioms causal_programmed_joint_masses
 160: #print axioms suffix_window_budget
 161: #print axioms joint_satisfier
 162: end AspisRR.Round141.Seeded
```

## AspisRR141Programmed.lean

SHA256: 6d3918b6a787869c34afd4691301140c0a62bb0e24d5df73014646b3293d758f

```lean
   1: import AspisRR140FreshTapeObstruction
   2:
   3: /-! Fresh experiment only. Programmed first touch supersedes the removed-oracle
   4: blindness proposal, without changing either historical definition. -/
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round141
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   9: open AspisV8PairedCommitment AspisRR.Round139
  10: attribute [local instance] Classical.propDecidable
  11: variable {I A O R : Type}
  12:
  13: /-- Missing cache entries count as disagreement too. Coverage will exclude
  14: that case; the first-touch theorem itself does not require coverage. -/
  15: def Mismatch (det : O → I → Option A) (pi : O) (c : Table I A) (i : I) : Prop :=
  16:   ∃ a, det pi i = some a ∧ c i ≠ some a
  17:
  18: theorem first_touch [DecidableEq I] (shared : I → Prop)
  19:     (det : O → I → Option A) (r : View I A O) (H : I → A)
  20:     (suffix : Program I A R)
  21:     (off : ¬touched (fun i => Hidden shared det r.2 (freshCache shared r.1) i ∨
  22:       Mismatch det r.2 (freshCache shared r.1) i)
  23:       (programmed det r.2 H) suffix) :
  24:     eval (complete (freshCache shared r.1) H) suffix =
  25:       eval (programmed det r.2 H) suffix := by
  26:   symm
  27:   apply off_run _ _ _ _ _ off
  28:   intro i hn
  29:   cases hd : det r.2 i with
  30:   | some a =>
  31:       have hc : freshCache shared r.1 i = some a := by
  32:         by_contra h
  33:         exact hn (Or.inr ⟨a,hd,h⟩)
  34:       simp [programmed,complete,hd,hc]
  35:   | none =>
  36:       have hc : freshCache shared r.1 i = none := by
  37:         by_cases hs : shared i
  38:         · simp [freshCache,hs]
  39:         · by_contra h
  40:           exact hn (Or.inl ⟨hs,h,hd⟩)
  41:       simp [programmed,complete,hd,hc]
  42:
  43: /-- Run-structural coverage: both domain membership and the claimed value
  44: are witnessed by an actual non-shared logged read. No cache or suffix occurs.
  45: The reverse direction says exactly that a designated read is in dom det;
  46: its witness is a read carrying the published value, not every renew answer
  47: at that address (those may collide). -/
  48: def Coverage (shared : I → Prop) (det : O → I → Option A)
  49:     (program : Program I A O) (H : I → A) : Prop :=
  50:   ∀ u, let r := fresh shared H u program 0
  51:     (∀ i a, det r.2 i = some a → ¬shared i ∧ (i,a) ∈ r.1) ∧
  52:     (∀ i, (det r.2 i).isSome ↔ ∃ a, det r.2 i = some a ∧ (i,a) ∈ r.1)
  53:
  54: private theorem fold_value [DecidableEq I] (log : List (I × A))
  55:     (t : Table I A) (i : I) (a : A)
  56:     (same : ∀ b, (i,b) ∈ log → b = a) :
  57:     log.foldl (fun c r => put c r.1 r.2) t i =
  58:       if (i,a) ∈ log then some a else t i := by
  59:   induction log generalizing t with
  60:   | nil => simp
  61:   | cons r log ih =>
  62:       rw [List.foldl_cons, ih (put t r.1 r.2) (fun b h => same b (by simp [h]))]
  63:       by_cases h : r.1 = i
  64:       · have hr : r.2 = a := same r.2 (by simpa only [← h, Prod.mk.eta] using (show r ∈ r :: log from List.mem_cons_self))
  65:         have eq : r = (i,a) := Prod.ext h hr
  66:         subst r
  67:         simp [put]
  68:       · have ne : (i,a) ≠ r := fun eq => h (congrArg Prod.fst eq.symm)
  69:         simp [ne,Ne.symm h,put]
  70:
  71: /-- On a non-Alias renew log a witnessed value is the last value. -/
  72: theorem cache_of_read [DecidableEq I] (shared : I → Prop)
  73:     (log : List (I × A)) (i : I) (a : A) (ns : ¬shared i)
  74:     (read : (i,a) ∈ log) (noalias : ¬Alias shared log) :
  75:     freshCache shared log i = some a := by
  76:   have nd : ((log.filter (fun r => ¬shared r.1)).map Prod.fst).Nodup := by
  77:     simpa [Alias] using noalias
  78:   have same : ∀ b, (i,b) ∈ log → b = a := by
  79:     intro b hb
  80:     have ha' : (i,a) ∈ log.filter (fun r => ¬shared r.1) := by simp [read,ns]
  81:     have hb' : (i,b) ∈ log.filter (fun r => ¬shared r.1) := by simp [hb,ns]
  82:     have inj := (List.inj_on_of_nodup_map nd) hb' ha' rfl
  83:     exact congrArg Prod.snd inj
  84:   simp [freshCache,ns,cache,fold_value log (fun _ => none) i a same,read]
  85:
  86: theorem mismatch_alias [DecidableEq I] (shared : I → Prop)
  87:     (det : O → I → Option A) (p : Program I A O) (H : I → A)
  88:     (coverage : Coverage shared det p H) (u : Nat → A) (i : I)
  89:     (bad : Mismatch det (fresh shared H u p 0).2
  90:       (freshCache shared (fresh shared H u p 0).1) i) :
  91:     Alias shared (fresh shared H u p 0).1 := by
  92:   by_contra ha
  93:   obtain ⟨a,hd,hc⟩ := bad
  94:   obtain ⟨ns,read⟩ := (coverage u).1 i a hd
  95:   exact hc (cache_of_read shared _ i a ns read ha)
  96:
  97: /-- First-touch against programmed, retaining the entire adaptive suffix log.
  98: Alias has its own disjunct and is never conditioned out of a sampling law. -/
  99: theorem first_touch_hit_alias [DecidableEq I] (shared : I → Prop)
 100:     (det : O → I → Option A) (p : Program I A O) (H : I → A)
 101:     (coverage : Coverage shared det p H) (u : Nat → A)
 102:     (suffix : Program I A R) :
 103:     eval (complete (freshCache shared (fresh shared H u p 0).1) H) suffix =
 104:       eval (programmed det (fresh shared H u p 0).2 H) suffix ∨
 105:     touched (Hidden shared det (fresh shared H u p 0).2
 106:       (freshCache shared (fresh shared H u p 0).1))
 107:       (programmed det (fresh shared H u p 0).2 H) suffix ∨
 108:     Alias shared (fresh shared H u p 0).1 := by
 109:   by_cases ha : Alias shared (fresh shared H u p 0).1
 110:   · exact Or.inr (Or.inr ha)
 111:   by_cases ht : touched (Hidden shared det (fresh shared H u p 0).2
 112:       (freshCache shared (fresh shared H u p 0).1))
 113:       (programmed det (fresh shared H u p 0).2 H) suffix
 114:   · exact Or.inr (Or.inl ht)
 115:   left
 116:   apply first_touch
 117:   have noMismatch : ∀ i, ¬Mismatch det (fresh shared H u p 0).2
 118:       (freshCache shared (fresh shared H u p 0).1) i :=
 119:     fun i h => ha (mismatch_alias shared det p H coverage u i h)
 120:   intro hb
 121:   have elimBad : ∀ q : Program I A R,
 122:       touched (fun i => Hidden shared det (fresh shared H u p 0).2
 123:         (freshCache shared (fresh shared H u p 0).1) i ∨
 124:         Mismatch det (fresh shared H u p 0).2
 125:           (freshCache shared (fresh shared H u p 0).1) i)
 126:         (programmed det (fresh shared H u p 0).2 H) q →
 127:       touched (Hidden shared det (fresh shared H u p 0).2
 128:         (freshCache shared (fresh shared H u p 0).1))
 129:         (programmed det (fresh shared H u p 0).2 H) q := by
 130:     intro q
 131:     induction q with
 132:     | done _ => exact id
 133:     | ask i k ih =>
 134:       rintro (h | h)
 135:       · exact Or.inl (h.resolve_right (noMismatch i))
 136:       · exact Or.inr (ih _ h)
 137:   exact ht (elimBad suffix hb)
 138:
 139: /-- A set of hidden coin coordinates and a set of hidden answer positions.
 140: Coins and answers need not have the same type. Equal-rest includes the SAME
 141: baseline oracle, as required by the pre_any_bound carrier condition. -/
 142: def SameRest {C : Type} (coins : Set C) (slots : Set Nat)
 143:     (c d : C → R) (u v : Nat → A) : Prop :=
 144:   (∀ j, j ∉ coins → c j = d j) ∧ ∀ j, j ∉ slots → u j = v j
 145:
 146: /-- Round140.AddressOnly generalised to carrier SETS and prover coins.
 147: Only carriers' own tape answers are masked. Addresses are deliberately free.
 148: This is structural: no suffix, cache, bad event or probability occurs. -/
 149: def AddressOnly {C K : Type} (coins : Set C) (slots : Set Nat)
 150:     (shared : I → Prop) (H : I → A) (p : (C → K) → Program I A O) : Prop :=
 151:   ∀ c d u v, SameRest coins slots c d u v →
 152:     let r := fresh shared H u (p c) 0
 153:     let s := fresh shared H v (p d) 0
 154:     r.2 = s.2 ∧ r.1.length = s.1.length ∧
 155:     r.1.map (fun x => decide (shared x.1)) = s.1.map (fun x => decide (shared x.1)) ∧
 156:     (∀ j, j ∉ slots → r.1[j]?.map Prod.snd = s.1[j]?.map Prod.snd)
 157:
 158: /-- Exact whole-run blindness. Uses publication equality, the first conjunct
 159: of AddressOnly; the other conjuncts certify the honest execution structure.
 160: The baseline and the suffix's retained state/coins are held in rest. -/
 161: theorem programmed_blind {C K : Type} (coins : Set C) (slots : Set Nat)
 162:     (shared : I → Prop) (H : I → A) (p : (C → K) → Program I A O)
 163:     (det : O → I → Option A) (suffix : O → Program I A R)
 164:     (structureOnly : AddressOnly coins slots shared H p)
 165:     (c d : C → K) (u v : Nat → A) (rest : SameRest coins slots c d u v) :
 166:     eval (programmed det (fresh shared H u (p c) 0).2 H)
 167:       (suffix (fresh shared H u (p c) 0).2) =
 168:     eval (programmed det (fresh shared H v (p d) 0).2 H)
 169:       (suffix (fresh shared H v (p d) 0).2) := by
 170:   rw [(structureOnly c d u v rest).1]
 171:
 172: #print axioms first_touch
 173: #print axioms cache_of_read
 174: #print axioms mismatch_alias
 175: #print axioms first_touch_hit_alias
 176: #print axioms programmed_blind
 177: end AspisRR.Round141
```

## AspisRR141Seeded.lean

SHA256: e81ae62ae15dffb55ecdf07b66c8f4f4ce44fa6d77cd5f7864ae58eda4d899c0

```lean
   1: import AspisRR141WindowGuessing
   2:
   3: /-! Joint example: the same two sources / salted leaves / parent / root and
   4: opening shape as Round140, now with seeded sources. An eight-element alphabet
   5: keeps B=3, W=1 non-vacuous. Coins and answers have literally the SAME type;
   6: no encoding between alphabets is assumed. -/
   7: set_option autoImplicit false
   8: noncomputable section
   9: namespace AspisRR.Round141.Seeded
  10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
  11: open AspisV8PairedCommitment AspisRR.Round139 AspisRR.Round141
  12: attribute [local instance] Classical.propDecidable
  13: abbrev A := Fin 8
  14: abbrev I := (Fin 2 × A) ⊕ (A ⊕ (A × A))
  15: abbrev Pi := A × A × A
  16:
  17: def source (tag : Fin 2) (seed : A) : I := .inl (tag,seed)
  18: def leaf (label : A) : I := .inr (.inl label)
  19: def parent (a b : A) : I := .inr (.inr (a,b))
  20: def shared : I → Prop := fun _ => False
  21: def H : I → A := fun _ => 0
  22:
  23: def honest (c : Unit → A) : Program I A Pi :=
  24:   .ask (source 0 (c ())) (fun l0 => .ask (source 1 (c ())) (fun l1 =>
  25:     .ask (leaf l0) (fun a => .ask (leaf l1) (fun b =>
  26:       .ask (parent a b) (fun root => .done (l0,a,root))))))
  27:
  28: def run (seed : A) (u : Nat → A) := fresh shared H u (honest (fun _ => seed)) 0
  29:
  30: theorem run_formula (s : A) (u : Nat → A) :
  31:     run s u = ([(source 0 s,u 0),(source 1 s,u 1),(leaf (u 0),u 2),
  32:       (leaf (u 1),u 3),(parent (u 2) (u 3),u 4)],(u 0,u 2,u 4)) := by
  33:   simp [run,honest,fresh,shared]
  34:
  35: def det (pi : Pi) (i : I) : Option A := if i = leaf pi.1 then some pi.2.1 else none
  36:
  37: def slots : Set Nat := {1,3}
  38: def coins : Set Unit := Set.univ
  39:
  40: theorem address_only : AddressOnly coins slots shared H honest := by
  41:   intro c d u v h
  42:   have h0 := h.2 0 (by simp [slots])
  43:   have h2 := h.2 2 (by simp [slots])
  44:   have h4 := h.2 4 (by simp [slots])
  45:   refine ⟨?_,?_,?_,?_⟩
  46:   · simp [honest,fresh,shared,h0,h2,h4]
  47:   · simp [honest,fresh,shared]
  48:   · rfl
  49:   · intro j hj
  50:     have hj1 : j ≠ 1 := by intro h; subst j; simp [slots] at hj
  51:     have hj3 : j ≠ 3 := by intro h; subst j; simp [slots] at hj
  52:     simp only [honest,fresh,shared]
  53:     match j with
  54:     | 0 => simp [h0]
  55:     | 1 => contradiction
  56:     | 2 => simp [h2]
  57:     | 3 => contradiction
  58:     | 4 => simp [h4]
  59:     | n+5 => simp
  60:
  61: theorem coverage (s : A) : Coverage shared det (honest (fun _ => s)) H := by
  62:   intro u
  63:   change (∀ i a, det (run s u).2 i = some a → ¬shared i ∧ (i,a) ∈ (run s u).1) ∧ _
  64:   have f : ∀ i a, det (run s u).2 i = some a → ¬shared i ∧ (i,a) ∈ (run s u).1 := by
  65:     intro i a hd
  66:     simp only [det,run_formula] at hd
  67:     split_ifs at hd with hi
  68:     · have ha := Option.some.inj hd
  69:       subst i
  70:       subst a
  71:       simp [run_formula,shared]
  72:   refine ⟨f,?_⟩
  73:   intro i
  74:   change ((det (run s u).2 i).isSome ↔ ∃ a, det (run s u).2 i = some a ∧ (i,a) ∈ (run s u).1)
  75:   constructor
  76:   · intro hs
  77:     cases hd : det (run s u).2 i with
  78:     | none => simp [hd] at hs
  79:     | some a => exact ⟨a,rfl,(f i a hd).2⟩
  80:   · rintro ⟨a,hd,_⟩
  81:     simp [hd]
  82:
  83: /-- Windows in the abstract address constructor; each is one alphabet value.
  84: The parent has two windows. Tags do not contain secret values. -/
  85: def windows : I → List A
  86:   | .inl (_,s) => [s]
  87:   | .inr (.inl l) => [l]
  88:   | .inr (.inr (a,b)) => [a,b]
  89:
  90: /-- Rest = the three public/noncarrier answers. Block = seed, hidden label,
  91: nonpublished leaf answer. Every coordinate is sampled once independently. -/
  92: def tape (rest : Fin 3 → A) (v : Fin 3 → A) (j : Nat) : A :=
  93:   if j = 0 then rest 0 else if j = 1 then v 1 else
  94:   if j = 2 then rest 1 else if j = 3 then v 2 else
  95:   if j = 4 then rest 2 else 0
  96:
  97: theorem rest_product (rest : Fin 3 → A) (v w : Fin 3 → A) :
  98:     SameRest coins slots (fun _ : Unit => v 0) (fun _ : Unit => w 0)
  99:       (tape rest v) (tape rest w) := by
 100:   constructor
 101:   · simp [coins]
 102:   · intro j hj
 103:     have h1 : j ≠ 1 := by intro h; subst j; simp [slots] at hj
 104:     have h3 : j ≠ 3 := by intro h; subst j; simp [slots] at hj
 105:     simp [tape,h1,h3]
 106:
 107: def hidden (rest : Fin 3 → A) (v : Fin 3 → A) : I → Prop :=
 108:   Hidden shared det (run (v 0) (tape rest v)).2
 109:     (freshCache shared (run (v 0) (tape rest v)).1)
 110:
 111: /-- Whole-Hidden window map, including BOTH sources, not just leaf reads. -/
 112: theorem window_map (rest : Fin 3 → A) (v : Fin 3 → A) (i : I)
 113:     (hi : hidden rest v i) : ∃ k, v k ∈ windows i := by
 114:   obtain ⟨_,hc,hd⟩ := hi
 115:   simp only [run_formula] at hc hd
 116:   simp only [det] at hd
 117:   have ne : i ≠ leaf ((tape rest v) 0) := by
 118:     intro h
 119:     simp [h] at hd
 120:   simp only [freshCache,shared,ite_false,cache,List.foldl_cons,List.foldl_nil,put] at hc
 121:   split_ifs at hc with hp hl1 hs1 hs0
 122:   · subst i
 123:     exact ⟨2,by simp [windows,parent,tape]⟩
 124:   · subst i
 125:     exact ⟨1,by simp [windows,leaf,tape]⟩
 126:   · subst i
 127:     exact ⟨0,by simp [windows,source]⟩
 128:   · subst i
 129:     exact ⟨0,by simp [windows,source]⟩
 130:   · exact False.elim (hc rfl)
 131:
 132: /-- A one-window guessing suffix, with its full oracle answer retained. -/
 133: def suffix (_ : Pi) : Program I A A := .ask (source 0 0) (fun a => .done a)
 134:
 135: theorem blind (rest : Fin 3 → A) (v w : Fin 3 → A) :
 136:     eval (programmed det (run (v 0) (tape rest v)).2 H)
 137:       (suffix (run (v 0) (tape rest v)).2) =
 138:     eval (programmed det (run (w 0) (tape rest w)).2 H)
 139:       (suffix (run (w 0) (tape rest w)).2) :=
 140:   programmed_blind coins slots shared H honest det suffix address_only
 141:     _ _ _ _ (rest_product rest v w)
 142:
 143: /-- Source reads are Hidden even when the leaves Alias. -/
 144: theorem source_hidden (s : A) (u : Nat → A) :
 145:     Hidden shared det (run s u).2 (freshCache shared (run s u).1) (source 0 s) := by
 146:   simp [Hidden,shared,det,run_formula,freshCache,cache,put,source,leaf,parent]
 147:
 148: /-- The old colliding tape still has Alias, independently of its seed. -/
 149: def collisionTape (l : A) (j : Nat) : A := if j = 1 then l else if j = 3 then 1 else 0
 150:
 151: theorem collision_is_alias (s : A) : Alias shared (run s (collisionTape 0)).1 := by
 152:   simp [Alias,shared,run_formula,collisionTape,source,leaf,parent]
 153:
 154: /-- The programmed opening ALWAYS equals the published value, including on
 155: collision. Thus Round140.causal_joint_masses is about a different oracle. -/
 156: theorem programmed_opening (s : A) (u : Nat → A) :
 157:     programmed det (run s u).2 H (leaf (u 0)) = u 2 := by
 158:   simp [programmed,det,run_formula]
 159:
 160: /-- The two joint masses in the programmed replacement are both ZERO. -/
 161: theorem repaired_joint_masses :
 162:     (∀ s u, programmed det (run s u).2 H (leaf (run s u).2.1) = (run s u).2.2.1) ∧
 163:     (∀ l : A, mean (fun s : A =>
 164:       if programmed det (run s (collisionTape l)).2 H
 165:         (leaf (run s (collisionTape l)).2.1) ≠ (run s (collisionTape l)).2.2.1
 166:       then (1:ℚ) else 0) = 0) := by
 167:   have point : ∀ s u, programmed det (run s u).2 H
 168:       (leaf (run s u).2.1) = (run s u).2.2.1 := by
 169:     intro s u
 170:     simpa only [run_formula] using programmed_opening s u
 171:   exact ⟨point,fun l => by simp [point,mean_const]⟩
 172:
 173: #print axioms run_formula
 174: #print axioms address_only
 175: #print axioms coverage
 176: #print axioms rest_product
 177: #print axioms window_map
 178: #print axioms blind
 179: #print axioms source_hidden
 180: #print axioms collision_is_alias
 181: #print axioms programmed_opening
 182: #print axioms repaired_joint_masses
 183: end AspisRR.Round141.Seeded
```

## AspisRR141TwoKinds.lean

SHA256: ff87ff286972c7a319d141495b0ae6cd297cb037e78b561bec95d81eaf49a35e

```lean
   1: import AspisRR141WindowGuessing
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round141
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment AspisRR.Round139
   8: attribute [local instance] Classical.propDecidable
   9:
  10: private theorem avg_le {T : Type} [Fintype T] (f g : T → ℚ)
  11:     (h : ∀ t, f t ≤ g t) : mean f ≤ mean g := by
  12:   unfold mean
  13:   exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun t _ => h t)) (Nat.cast_nonneg _)
  14:
  15: private theorem avg_add {T : Type} [Fintype T] (f g : T → ℚ) :
  16:     mean (fun t => f t + g t) = mean f + mean g := by
  17:   simp [mean,Finset.sum_add_distrib,add_div]
  18:
  19: /-- Different carrier alphabets are counted separately, then ADDED. This is
  20: pointwise in the independent rest (hence in its programmed full suffix run).
  21: No encoding of coins as answers, equality of cardinalities, or resampling.
  22: `W₁,W₂` count windows of the indicated kind; `B₁,B₂` count block coordinates.
  23: The arbitrary adaptive suffix has already been simulated against programmed
  24: using programmed_blind; `run` keeps that simulation's WHOLE log. -/
  25: theorem two_kind_window_bound {I T O A K : Type}
  26:     [Fintype A] [Nonempty A] [DecidableEq A]
  27:     [Fintype K] [Nonempty K] [DecidableEq K]
  28:     (B₁ B₂ W₁ W₂ : Nat) (run : View I T O)
  29:     (bad : (Fin B₁ → A) → (Fin B₂ → K) → I → Prop)
  30:     (windows₁ : I → List A) (windows₂ : I → List K)
  31:     (mapCarrier : ∀ v w i, bad v w i →
  32:       (∃ k, v k ∈ windows₁ i) ∨ (∃ k, w k ∈ windows₂ i))
  33:     (budget₁ : (run.1.flatMap (fun r => windows₁ r.1)).length ≤ W₁)
  34:     (budget₂ : (run.1.flatMap (fun r => windows₂ r.1)).length ≤ W₂)
  35:     (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
  36:     mean (fun v : Fin B₁ → A => mean (fun w : Fin B₂ → K =>
  37:       if ∃ i a, (i,a) ∈ run.1 ∧ bad v w i then (1:ℚ) else 0)) ≤
  38:       (W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) +
  39:       (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)) := by
  40:   let qs₁ := run.1.flatMap (fun r => windows₁ r.1)
  41:   let qs₂ := run.1.flatMap (fun r => windows₂ r.1)
  42:   let f := fun v : Fin B₁ → A => if ∃ k, v k ∈ qs₁ then (1:ℚ) else 0
  43:   let g := fun w : Fin B₂ → K => if ∃ k, w k ∈ qs₂ then (1:ℚ) else 0
  44:   have point : ∀ v w, (if ∃ i a, (i,a) ∈ run.1 ∧ bad v w i then (1:ℚ) else 0) ≤
  45:       f v + g w := by
  46:     intro v w
  47:     by_cases h : ∃ i a, (i,a) ∈ run.1 ∧ bad v w i
  48:     · rw [ite_eq_left h]
  49:       obtain ⟨i,a,hi,hb⟩ := h
  50:       rcases mapCarrier v w i hb with ⟨k,hk⟩ | ⟨k,hk⟩
  51:       · have hf : ∃ k, v k ∈ qs₁ := ⟨k,List.mem_flatMap.mpr ⟨(i,a),hi,hk⟩⟩
  52:         simp only [f,ite_eq_left hf,g]
  53:         split_ifs <;> norm_num
  54:       · have hg : ∃ k, w k ∈ qs₂ := ⟨k,List.mem_flatMap.mpr ⟨(i,a),hi,hk⟩⟩
  55:         simp only [g,ite_eq_left hg,f]
  56:         split_ifs <;> norm_num
  57:     · rw [ite_eq_right h]
  58:       dsimp only [f,g]
  59:       split_ifs <;> norm_num
  60:   calc
  61:     _ ≤ mean (fun v : Fin B₁ → A => mean (fun w : Fin B₂ → K => f v + g w)) :=
  62:       avg_le _ _ (fun v => avg_le _ _ (fun w => point v w))
  63:     _ = mean f + mean g := by
  64:       simp_rw [avg_add,mean_const]
  65:     _ ≤ _ := add_le_add (window_list_bound B₁ W₁ qs₁ budget₁ range₁)
  66:       (window_list_bound B₂ W₂ qs₂ budget₂ range₂)
  67:
  68: #print axioms two_kind_window_bound
  69: end AspisRR.Round141
```

## AspisRR141Violators.lean

SHA256: ec0d46761dfbc193740cce7b4e806bfce77b04760cfda2e75a583cdda90d7e8b

```lean
   1: import AspisRR141Programmed
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round141.Violators
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment AspisRR.Round139 AspisRR.Round141
   8: attribute [local instance] Classical.propDecidable
   9: abbrev A := Fin 8
  10: def shared : Nat → Prop := fun _ => False
  11: def H : Nat → A := fun _ => 0
  12:
  13: def unread : Program Nat A Unit := .done ()
  14: def unreadDet (_ : Unit) (i : Nat) : Option A := if i = 1 then some 1 else none
  15: def query : Program Nat A A := .ask 1 (fun a => .done a)
  16:
  17: theorem unread_breaks_coverage : ¬Coverage shared unreadDet unread H := by
  18:   intro h
  19:   have read := ((h (fun _ => 0)).1 1 1 (by simp [unreadDet,fresh,unread])).2
  20:   simp [fresh,unread] at read
  21:
  22: /-- No honest read, no Alias and no Hidden address, yet programming the
  23: unread determination changes the answer. Mismatch correctly includes none. -/
  24: theorem unread_diagnostic :
  25:     (¬Alias shared (fresh shared H (fun _ => 0) unread 0).1) ∧
  26:     (¬touched (Hidden shared unreadDet () (fun _ => none))
  27:       (programmed unreadDet () H) query) ∧
  28:     Mismatch unreadDet () (fun _ => none) 1 ∧
  29:     eval H query ≠ eval (programmed unreadDet () H) query := by
  30:   refine ⟨by simp [Alias,fresh,unread],?_,⟨1,by simp [unreadDet],by simp⟩,?_⟩
  31:   · simp [touched,query,Hidden]
  32:   · norm_num [eval,query,H,programmed,unreadDet]
  33:
  34: theorem unread_difference_mass :
  35:     freshMean shared H unread (fun _ => if eval H query ≠
  36:       eval (programmed unreadDet () H) query then (1:ℚ) else 0) = 1 := by
  37:   simp [freshMean,unread,unread_diagnostic.2.2.2]
  38:
  39: /-- Own-label publication breaks even the publication conjunct of the
  40: SET-valued condition. Reuse the old actual causal masses, not a rerun. -/
  41: theorem publishing_breaks_address_only :
  42:     ¬AddressOnly (Set.univ : Set Unit) ({1} : Set Nat)
  43:       AspisRR.Round140.shared AspisRR.Round140.H
  44:       (fun _ : Unit → AspisRR.Round140.A => AspisRR.Round140.publishesLabel) := by
  45:   intro h
  46:   have rest : SameRest (Set.univ : Set Unit) ({1} : Set Nat)
  47:       (fun _ => (0 : AspisRR.Round140.A)) (fun _ => (0 : AspisRR.Round140.A))
  48:       (AspisRR.Round140.tape 0) (AspisRR.Round140.tape 1) := by
  49:     refine ⟨by simp,?_⟩
  50:     intro j hj
  51:     exact AspisRR.Round140.tapes_same_rest 0 1 j (by simpa using hj)
  52:   have out := (h _ _ _ _ rest).1
  53:   norm_num [AspisRR.Round140.publishesLabel,fresh,AspisRR.Round140.shared,
  54:     AspisRR.Round140.tape] at out
  55:
  56: theorem publishing_masses :
  57:     freshMean AspisRR.Round140.shared AspisRR.Round140.H
  58:       AspisRR.Round140.publishesLabel AspisRR.Round140.publishedHitScore = 1 ∧
  59:     (1:ℚ) > (1:ℚ)*1/(Fintype.card AspisRR.Round140.A-(1:ℚ)) :=
  60:   AspisRR.Round140.published_hit_mass
  61:
  62: /-- Public constant source, independent hidden answer. No carrier occurs
  63: in its address window. Its suffix always touches this Hidden source. -/
  64: def publicSource : Program Nat A Unit := .ask 10 (fun _ => .done ())
  65: def publicWindows (_ : Nat) : List A := [0]
  66: def publicSuffix : Program Nat A A := .ask 10 (fun a => .done a)
  67:
  68: theorem public_source_breaks_map :
  69:     ¬∀ v : Fin 1 → A,
  70:       Hidden shared (fun (_ : Unit) (_ : Nat) => none) ()
  71:         (freshCache shared (fresh shared H (fun _ => v 0) publicSource 0).1) 10 →
  72:       ∃ k, v k ∈ publicWindows 10 := by
  73:   intro h
  74:   have bad := h (fun _ => 1) (by simp [Hidden,shared,freshCache,fresh,publicSource,cache,put])
  75:   norm_num [publicWindows] at bad
  76:
  77: theorem public_source_masses :
  78:     freshMean shared H publicSource (fun r =>
  79:       if touched (Hidden shared (fun (_ : Unit) (_ : Nat) => none) r.2
  80:         (freshCache shared r.1)) (programmed (fun (_ : Unit) (_ : Nat) => none) r.2 H)
  81:         publicSuffix then (1:ℚ) else 0) = 1 ∧
  82:     (1:ℚ) > (1:ℚ)*1/(Fintype.card A-(1:ℚ)) := by
  83:   norm_num [freshMean,publicSource,shared,touched,publicSuffix,Hidden,
  84:     freshCache,cache,put,mean]
  85:
  86: #print axioms unread_breaks_coverage
  87: #print axioms unread_diagnostic
  88: #print axioms unread_difference_mass
  89: #print axioms publishing_breaks_address_only
  90: #print axioms publishing_masses
  91: #print axioms public_source_breaks_map
  92: #print axioms public_source_masses
  93: end AspisRR.Round141.Violators
```

## AspisRR141WindowGuessing.lean

SHA256: f76be1526adfc2876525a3ea3cc2f4a777c0b42ff2fdbca912d5f745ecb2271a

```lean
   1: import AspisRR141Programmed
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round141
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment AspisRR.Round139 AspisGeneric
   8: attribute [local instance] Classical.propDecidable
   9: variable {I A O : Type}
  10:
  11: /-- Enumerate the windows of the WHOLE programmed suffix simulation. The
  12: simulation is blind, so this list depends only on rest, although the suffix
  13: itself can adapt to every oracle answer and keep its complete log. -/
  14: def enumerate (qs : List A) (history : List A) : Option A := qs[history.length]?
  15:
  16: private theorem past_enumerate (qs : List A) (j : Nat) (h : j ≤ qs.length) :
  17:     past (enumerate qs) j = (qs.take j).reverse := by
  18:   induction j with
  19:   | zero => simp [past]
  20:   | succ j ih =>
  21:     have hj : j < qs.length := by omega
  22:     rw [past,ih (by omega)]
  23:     simp only [enumerate,List.length_reverse,List.length_take,Nat.min_eq_left hj.le,
  24:       List.getElem?_eq_getElem hj]
  25:     rw [List.take_succ_eq_append_getElem hj,List.reverse_append]
  26:     rfl
  27:
  28: /-- The actual membership event is included in the generic first-hit event.
  29: Repetitions remain in the list and consume budget. -/
  30: theorem window_hit [Fintype A] [Nonempty A] [DecidableEq A] {B : Nat} (qs : List A) (v : Fin B → A) :
  31:     (∃ k, v k ∈ qs) → hits (enumerate qs) v qs.length = true := by
  32:   intro h
  33:   cases hh : hits (enumerate qs) v qs.length with
  34:   | true => rfl
  35:   | false =>
  36:     obtain ⟨k,hk⟩ := h
  37:     have hm := (misses_iff (enumerate qs) v qs.length).mp hh k
  38:     simp [available,past_enumerate qs qs.length (le_refl _),hk] at hm
  39:
  40: private theorem hits_mono [DecidableEq A] {B : Nat} (choose : List A → Option A)
  41:     (v : Fin B → A) (j W : Nat) (le : j ≤ W)
  42:     (hit : hits choose v j = true) : hits choose v W = true := by
  43:   obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  44:   induction d with
  45:   | zero => exact hit
  46:   | succ d ih => simp [hits,ih]
  47:
  48: /-- Fixed-list corollary of the adaptive lemma, not a fresh sampling at each
  49: window. The single block is product-uniform once. -/
  50: theorem window_list_bound [Fintype A] [Nonempty A] [DecidableEq A]
  51:     (B W : Nat) (qs : List A) (budget : qs.length ≤ W)
  52:     (range : W < Fintype.card A) :
  53:     mean (fun v : Fin B → A => if ∃ k, v k ∈ qs then (1:ℚ) else 0) ≤
  54:       (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
  55:   calc
  56:     _ ≤ mean (fun v : Fin B → A =>
  57:       if hits (enumerate qs) v W = true then (1:ℚ) else 0) := by
  58:         unfold mean
  59:         apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  60:         apply Finset.sum_le_sum
  61:         intro v _
  62:         by_cases h : ∃ k, v k ∈ qs
  63:         · rw [ite_eq_left h,ite_eq_left (hits_mono (enumerate qs) v qs.length W budget (window_hit qs v h))]
  64:         · rw [ite_eq_right h]
  65:           split_ifs <;> norm_num
  66:     _ ≤ _ := adaptive_guessing B W (enumerate qs) range
  67:
  68: /-- Direct product-space theorem. A structural window map provides one
  69: block coordinate per Hidden address, never an assumed probability bound.
  70: Publication/suffix blindness is represented by their actual rest-only
  71: simulation `run`, proved from AddressOnly by programmed_blind. -/
  72: theorem hidden_window_bound {V : Type} [Fintype V]
  73:     [Fintype A] [Nonempty A] [DecidableEq A]
  74:     (weight : V → ℚ) (positive : ∀ x, 0 ≤ weight x)
  75:     (normalized : ∑ x, weight x = 1) (B W : Nat)
  76:     (run : V → View I A O) (hidden : V → (Fin B → A) → I → Prop)
  77:     (windows : I → List A)
  78:     (mapCarrier : ∀ x v i, hidden x v i → ∃ k, v k ∈ windows i)
  79:     (budget : ∀ x, ((run x).1.flatMap (fun r => windows r.1)).length ≤ W)
  80:     (range : W < Fintype.card A) :
  81:     (∑ x, weight x * mean (fun v : Fin B → A =>
  82:       if ∃ i a, (i,a) ∈ (run x).1 ∧ hidden x v i then (1:ℚ) else 0)) ≤
  83:       (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
  84:   calc
  85:     _ ≤ ∑ x, weight x * mean (fun v : Fin B → A =>
  86:         if ∃ k, v k ∈ (run x).1.flatMap (fun r => windows r.1) then (1:ℚ) else 0) := by
  87:       apply Finset.sum_le_sum
  88:       intro x _
  89:       apply mul_le_mul_of_nonneg_left _ (positive x)
  90:       unfold mean
  91:       apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  92:       apply Finset.sum_le_sum
  93:       intro v _
  94:       by_cases h : ∃ i a, (i,a) ∈ (run x).1 ∧ hidden x v i
  95:       · have original := h
  96:         obtain ⟨i,a,hi,hb⟩ := h
  97:         obtain ⟨k,hk⟩ := mapCarrier x v i hb
  98:         have he : ∃ k, v k ∈ (run x).1.flatMap (fun r => windows r.1) :=
  99:           ⟨k,List.mem_flatMap.mpr ⟨(i,a),hi,hk⟩⟩
 100:         rw [ite_eq_left original,ite_eq_left he]
 101:       · rw [ite_eq_right h]
 102:         split_ifs <;> norm_num
 103:     _ ≤ ∑ x, weight x * ((W:ℚ)*B/(Fintype.card A-(W:ℚ))) := by
 104:       apply Finset.sum_le_sum
 105:       intro x _
 106:       exact mul_le_mul_of_nonneg_left
 107:         (window_list_bound B W _ (budget x) range) (positive x)
 108:     _ = _ := by rw [← Finset.sum_mul,normalized,one_mul]
 109:
 110: #print axioms window_hit
 111: #print axioms window_list_bound
 112: #print axioms hidden_window_bound
 113: end AspisRR.Round141
```
