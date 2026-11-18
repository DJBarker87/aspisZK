# Round 146 — complete source statements and definitions

Final per-ask RENEW/CACHE/MEMO modes, non-shared events, shared-consistent suffix, and retained sampling transfer; obligation 12 remains open. All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR146Bridge.lean

SHA256: 5cd703a650fa3bc09f1c380d05d1b985f9eeaad73d33eeb3ba44af2d5ad14ba1

```lean
   1: import AspisRR146Prefix
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round146.Core
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: open AspisRR.Round142 (Mode replay)
   9: open AspisRR.Round143 (eager eager_complete eager_eval eager_replay)
  10: attribute [local instance] Classical.propDecidable
  11: variable {I A O R Z : Type} [DecidableEq I]
  12:
  13: def overlay (own D : Table I A) : Table I A := fun i => (own i).or (D i)
  14:
  15: private theorem overlay_put (own D : Table I A) (i : I) (a : A) :
  16:     overlay (put own i a) D = put (overlay own D) i a := by
  17:   funext x; by_cases h : x = i <;> simp [overlay,put,h]
  18:
  19: /-- Exact equivalence of the cache-first sampling implementation and round142.
  20: The invariant states only that prior shared answers equal the baseline. -/
  21: theorem sample_cached (S : I → Prop) (H : I → A)
  22:     (D own : Table I A) (u : Nat → A) (p : Code I A O) (j : Nat)
  23:     (shared : ∀ i a, S i → overlay own D i = some a → a = H i) :
  24:     sample S H (fun t => u (j+t)) p (overlay own D) own j =
  25:       let r := cached S H D u p own j
  26:       (r,replay (overlay own D) r.1) := by
  27:   induction p generalizing own j with
  28:   | done o => rfl
  29:   | ask mode i k ih =>
  30:     have shift : (fun t => u (j+(t+1))) = (fun t => u ((j+1)+t)) := by
  31:       funext t; congr 1; omega
  32:     cases mode with
  33:     | cache =>
  34:       cases hc : own i with
  35:       | none => simp [sample,cached,run,hc,replay]
  36:       | some a =>
  37:         have hu : put (overlay own D) i a = overlay own D := by
  38:           funext x; by_cases h : x = i <;> simp [put,overlay,h,hc]
  39:         simpa only [sample,cached,run,hc,shift,replay,List.foldl_cons,hu] using
  40:           congrArg (fun r : View I A (Option O) × Table I A =>
  41:             (((i,a)::r.1.1,r.1.2),r.2)) (ih a own (j+1) shared)
  42:     | renew =>
  43:       let a := (overlay own D i).getD (if S i then H i else u j)
  44:       have answer : a = if S i then H i else ((own i).or (D i)).getD (u j) := by
  45:         by_cases hs : S i
  46:         · cases hc : overlay own D i with
  47:           | none => simp [a,hs,hc]
  48:           | some b => simp [a,hs,hc,shared i b hs hc]
  49:         · simp [a,overlay,hs]
  50:       have inv : ∀ x b, S x → overlay (put own i a) D x = some b → b = H x := by
  51:         intro x b hs hb
  52:         rw [overlay_put] at hb
  53:         by_cases hi : x = i
  54:         · subst x
  55:           have ha : a = H i := by simp [answer,hs]
  56:           simpa [put,ha] using hb.symm
  57:         · exact shared x b hs (by simpa [put,hi] using hb)
  58:       have h := ih a (put own i a) (j+1) inv
  59:       rw [overlay_put] at h
  60:       simp only [sample,cached,run,Nat.add_zero,shift,ite_true,← answer]
  61:       simpa only [replay,List.foldl_cons] using
  62:         congrArg (fun r : View I A (Option O) × Table I A =>
  63:           (((i,a)::r.1.1,r.1.2),r.2)) h
  64:
  65: /-- The observer retains the complete prefix view. The suffix gets the
  66: publication (including failure) and prefix state, and retains its own log. -/
  67: abbrev CompleteView (I A R O Z : Type) :=
  68:   View I A R × View I A (Option O) × View I A Z
  69:
  70: def actual (H : I → A) (pre : Program I A R) (p : Code I A O)
  71:     (post : Option O → R → Program I A Z) : CompleteView I A R O Z :=
  72:   let r := eval H pre
  73:   let h := eval H (erase p)
  74:   (r,(h.1,some h.2),eval H (post (some h.2) r.2))
  75:
  76: def cachedGame (S : I → Prop) (H : I → A) (u : Nat → A)
  77:     (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z) :
  78:     CompleteView I A R O Z :=
  79:   let r := eval H pre
  80:   let D := Round139.cache r.1
  81:   let h := cached S H D u p (fun _ => none) 0
  82:   (r,h,eval (complete (replay D h.1) H) (post h.2 r.2))
  83:
  84: /-- hop01: actual SAME-oracle prefix/honest/suffix equals independent uniform
  85: baseline and honest tape, retaining all prefix answers. No bad-event premise. -/
  86: theorem hop01 [Fintype I] [Fintype A] [Nonempty A]
  87:     (S : I → Prop) (default : A) (n : Nat)
  88:     (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z)
  89:     (bound : Bounded n p) (valid : Valid p (fun _ => False) 0)
  90:     (test : CompleteView I A R O Z → ℚ) :
  91:     mean (fun H => test (actual H pre p post)) =
  92:       mean (fun H => mean (fun u : Fin n → A =>
  93:         test (cachedGame S H (Round141.extend default u) pre p post))) := by
  94:   have law := prefix_expectation S default n pre p bound (fun _ => none)
  95:     (fun r => test (r.1,r.2.1,eval r.2.2 (post r.2.1.2 r.1.2)))
  96:   have pl (H : I → A) := plain_modes H p (fun _ => False) (fun _ => none) 0 valid
  97:     (by simp) (by simp)
  98:   simp only [complete_empty,pl] at law
  99:   rw [mean_comm] at law
 100:   refine law.trans (mean_congr fun H => mean_congr fun u => ?_)
 101:   have ec := eager_complete H pre (fun _ => none)
 102:   have ee := eager_eval H pre (fun _ => none)
 103:   have er := eager_replay H pre (fun _ => none)
 104:   have ed : (eager H pre (fun _ => none)).2 = Round139.cache (eval H pre).1 := by
 105:     rw [er,ee]; rfl
 106:   have shared : ∀ i a, S i → overlay (fun _ => none)
 107:       (Round139.cache (eval H pre).1) i = some a → a = H i := by
 108:     intro i a _ ha
 109:     have e := congrFun ec i
 110:     rw [ed] at e
 111:     change Round139.cache (eval H pre).1 i = some a at ha
 112:     simpa [complete,ha] using e
 113:   have sc := sample_cached S H (Round139.cache (eval H pre).1) (fun _ => none)
 114:     (Round141.extend default u) p 0 shared
 115:   have ov : overlay (fun _ => none) (Round139.cache (eval H pre).1) =
 116:       Round139.cache (eval H pre).1 := by
 117:     funext i; simp [overlay]
 118:   rw [ov] at sc
 119:   simpa only [pipeline,sampledView,ee,ed,complete_empty,Nat.zero_add,
 120:     cachedGame] using congrArg
 121:       (fun r : View I A (Option O) × Table I A =>
 122:         test (eval H pre,r.1,eval (complete r.2 H) (post r.1.2 (eval H pre).2))) sc
 123:
 124: #print axioms sample_cached
 125: #print axioms hop01
 126: end AspisRR.Round146.Core
```

## AspisRR146Core.lean

SHA256: 042c2a417f0b921377f6a99c4b0fb797bd0f82dfee6f9eb2a5a44051565c7761

```lean
   1: import AspisRR145Transfer
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round146.Core
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: open AspisRR.Round142 (Mode replay)
   9: attribute [local instance] Classical.propDecidable
  10: inductive Code (I A O : Type) where
  11:   | done (o : O)
  12:   | ask (mode : Mode) (i : I) (k : A → Code I A O)
  13: variable {I A O : Type} [DecidableEq I]
  14:
  15: def Bounded : Nat → Code I A O → Prop
  16:   | _, .done _ => True
  17:   | 0, .ask _ _ _ => False
  18:   | n+1, .ask _ _ k => ∀ a, Bounded n (k a)
  19:
  20:
  21: def run [DecidableEq I] (memo : Bool) (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A) :
  22:     Code I A O → Table I A → Nat → View I A (Option O)
  23:   | .done o, _, _ => ([],some o)
  24:   | .ask mode i k, own, j =>
  25:     match mode with
  26:     | .cache => match own i with
  27:       | none => ([],none)
  28:       | some a => let r := run memo shared H D u (k a) own (j+1)
  29:                   ((i,a)::r.1,r.2)
  30:     | .renew =>
  31:       let a := if shared i then H i else
  32:         if memo then ((own i).or (D i)).getD (u j) else u j
  33:       let r := run memo shared H D u (k a) (put own i a) (j+1)
  34:       ((i,a)::r.1,r.2)
  35:
  36: abbrev fresh [DecidableEq I] := @run I A O _ false
  37: abbrev cached [DecidableEq I] := @run I A O _ true
  38:
  39: /-- Revised events on the unchanged RENEW/CACHE interpreter. Only non-shared
  40: RENEW asks raise either event. CACHE remains read-own-or-fail. -/
  41: def event (test : Table I A → I → Prop) (S : I → Prop) (H : I → A) (u : Nat → A) :
  42:     Code I A O → Table I A → Nat → Prop
  43:   | .done _, _, _ => False
  44:   | .ask mode i k, own, j =>
  45:     match mode with
  46:     | .cache => match own i with
  47:       | none => False
  48:       | some a => event test S H u (k a) own (j+1)
  49:     | .renew => (¬S i ∧ test own i) ∨ event test S H u
  50:         (k (if S i then H i else u j))
  51:         (put own i (if S i then H i else u j)) (j+1)
  52:
  53: def Alias := @event I A O _ (fun own i => own i ≠ none)
  54: def PreAny (D : Table I A) := @event I A O _ (fun _ i => D i ≠ none)
  55:
  56: /-- Generalized common-space induction; the two premises are exactly the
  57: no-Alias and no-PreAny branches, with an arbitrary prior honest cache. -/
  58: theorem cached_fresh_safe (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
  59:     (p : Code I A O) (own : Table I A) (j : Nat)
  60:     (na : ¬Alias shared H u p own j)
  61:     (np : ¬PreAny D shared H u p own j) :
  62:     cached shared H D u p own j = fresh shared H D u p own j := by
  63:   induction p generalizing own j with
  64:   | done o => rfl
  65:   | ask mode i k ih =>
  66:     cases mode with
  67:     | cache =>
  68:       cases hc : own i with
  69:       | none => simp [cached,fresh,run,hc]
  70:       | some a =>
  71:         have ha : ¬Alias shared H u (k a) own (j+1) := by
  72:           simpa [Alias,event,hc] using na
  73:         have hp : ¬PreAny D shared H u (k a) own (j+1) := by
  74:           simpa [PreAny,event,hc] using np
  75:         simp only [cached,fresh,run,hc]
  76:         exact congrArg (fun r : View I A (Option O) => ((i,a)::r.1,r.2))
  77:           (ih a own (j+1) ha hp)
  78:     | renew =>
  79:       have ho : ¬shared i → own i = none := by
  80:         intro hs; by_contra h; exact na (by simp [Alias,event,h,hs])
  81:       have hd : ¬shared i → D i = none := by
  82:         intro hs; by_contra h; exact np (by simp [PreAny,event,h,hs])
  83:       have ha : ¬Alias shared H u
  84:           (k (if shared i then H i else u j))
  85:           (put own i (if shared i then H i else u j)) (j+1) := by
  86:         exact fun h => na (by simp only [Alias,event]; exact Or.inr h)
  87:       have hp : ¬PreAny D shared H u
  88:           (k (if shared i then H i else u j))
  89:           (put own i (if shared i then H i else u j)) (j+1) := by
  90:         exact fun h => np (by simp only [PreAny,event]; exact Or.inr h)
  91:       have ans : (if shared i then H i else ((own i).or (D i)).getD (u j)) =
  92:           (if shared i then H i else u j) := by
  93:         by_cases hs : shared i
  94:         · simp [hs]
  95:         · simp [hs,ho hs,hd hs]
  96:       simpa only [cached,fresh,run,Bool.false_eq_true,ite_true,ite_false,ans] using
  97:         congrArg (fun r : View I A (Option O) =>
  98:           ((i,if shared i then H i else u j)::r.1,r.2))
  99:           (ih _ _ (j+1) ha hp)
 100:
 101: theorem hop12_point (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
 102:     (p : Code I A O)
 103:     (na : ¬Alias shared H u p (fun _ => none) 0)
 104:     (np : ¬PreAny D shared H u p (fun _ => none) 0) :
 105:     cached shared H D u p (fun _ => none) 0 =
 106:       fresh shared H D u p (fun _ => none) 0 :=
 107:   cached_fresh_safe shared H D u p _ 0 na np
 108:
 109: #print axioms cached_fresh_safe
 110: #print axioms hop12_point
 111: end AspisRR.Round146.Core
```

## AspisRR146Diagnostics.lean

SHA256: a3c8f6b22a7ae54099c1936c4c6b88ba2c8db8eba8c97c6e5d3f41cc478edccb

```lean
   1: import AspisRR146Embedding
   2: import AspisRR145Evidence
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round146.Diagnostics
   7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   8: open AspisV8PairedCommitment
   9: attribute [local instance] Classical.propDecidable
  10:
  11: def S (_ : Unit) : Prop := False
  12: def pre : Program Unit Bool Bool := .ask () (fun b => .done b)
  13: def memo : Code Unit Bool Bool := .ask .memo () (fun b => .done b)
  14: def badOrder : Code Unit Bool Bool :=
  15:   .ask .cache () (fun _ => .ask .memo () (fun b => .done b))
  16:
  17: /-- The retained prefix is real, not an arbitrary inconsistent table.
  18: MEMO must first read its own run, so this first touch is PreAny. -/
  19: theorem memo_prefix_point (H : Unit → Bool) (u : Nat → Bool) :
  20:     PreAny (Round139.cache (eval H pre).1) S H u memo ∧
  21:     ¬Alias S H u memo ∧
  22:     cached S H (Round139.cache (eval H pre).1) u memo = ([((),H ())],some (H ())) ∧
  23:     fresh S H (Round139.cache (eval H pre).1) u memo = ([((),u 0)],some (u 0)) := by
  24:   simp [PreAny,Alias,Core.PreAny,Core.Alias,Core.event,lower,memo,S,
  25:     cached,fresh,Core.cached,Core.fresh,Core.run,pre,eval,Round139.cache,put]
  26:
  27: /-- PreAny mass1, Alias mass0, interpreter-difference mass1/2. -/
  28: theorem memo_prefix_masses :
  29:     mean (fun H : Unit → Bool => mean (fun u : Fin 1 → Bool =>
  30:       score (fun v => PreAny (Round139.cache (eval H pre).1) S H
  31:         (Round141.extend false v) memo) u)) = 1 ∧
  32:     mean (fun H : Unit → Bool => mean (fun u : Fin 1 → Bool =>
  33:       score (fun v => Alias S H (Round141.extend false v) memo) u)) = 0 ∧
  34:     mean (fun H : Unit → Bool => mean (fun u : Fin 1 → Bool =>
  35:       score (fun v => cached S H (Round139.cache (eval H pre).1)
  36:         (Round141.extend false v) memo ≠ fresh S H (Round139.cache (eval H pre).1)
  37:         (Round141.extend false v) memo) u)) = 1/2 := by
  38:   refine ⟨?_,?_,?_⟩
  39:   · simp [score,Core.score,(memo_prefix_point _ _).1,mean_const]
  40:   · simp [score,Core.score,(memo_prefix_point _ _).2.1,mean_const]
  41:   · have inner (H : Unit → Bool) : mean (fun u : Fin 1 → Bool =>
  42:         score (fun v => cached S H (Round139.cache (eval H pre).1)
  43:           (Round141.extend false v) memo ≠ fresh S H (Round139.cache (eval H pre).1)
  44:           (Round141.extend false v) memo) u) = 1/2 := by
  45:       simp only [(memo_prefix_point _ _).2.2.1,(memo_prefix_point _ _).2.2.2]
  46:       rw [AspisGeneric.mean_vector_succ]
  47:       simp only [Round141.extend,Fin.cons_zero,mean_const]
  48:       cases H () <;> norm_num [score,Core.score,mean,Fintype.sum_bool]
  49:     simp only [inner,mean_const]
  50:
  51: /-- Prefix entries cannot rescue CACHE before MEMO's first touch. -/
  52: theorem invalid_order (H : Unit → Bool) (u : Nat → Bool) :
  53:     ¬Valid badOrder (fun _ => False) ∧
  54:     cached S H (Round139.cache (eval H pre).1) u badOrder = ([],none) ∧
  55:     fresh S H (Round139.cache (eval H pre).1) u badOrder = ([],none) := by
  56:   simp [Valid,Core.Valid,lower,badOrder,cached,fresh,Core.cached,Core.fresh,Core.run]
  57:
  58: theorem invalid_masses :
  59:     mean (fun _ : Fin 2 → Bool => score (fun p => ¬Valid p (fun _ => False)) badOrder) = 1 ∧
  60:     mean (fun H : Unit → Bool => mean (fun u : Fin 2 → Bool =>
  61:       score (fun v => (cached S H (Round139.cache (eval H pre).1)
  62:         (Round141.extend false v) badOrder).2 = none) u)) = 1 := by
  63:   simp [score,Core.score,(invalid_order (fun _ => false) (fun _ => false)).1,
  64:     (invalid_order _ _).2.1,mean_const]
  65:
  66: def renewMemo : Code Unit Bool Bool :=
  67:   .ask .renew () (fun _ => .ask .memo () (fun b => .done b))
  68: def memoRenew : Code Unit Bool Bool :=
  69:   .ask .memo () (fun _ => .ask .renew () (fun b => .done b))
  70:
  71: /-- A MEMO after RENEW hits; a RENEW after MEMO first touch is Alias. -/
  72: theorem event_direction (H : Unit → Bool) (u : Nat → Bool) :
  73:     ¬Alias S H u renewMemo ∧ Alias S H u memoRenew ∧
  74:     fresh S H (fun _ => none) u renewMemo =
  75:       ([((),u 0),((),u 0)],some (u 0)) := by
  76:   simp [Alias,Core.Alias,Core.event,lower,renewMemo,memoRenew,S,
  77:     fresh,Core.fresh,Core.run,put]
  78:
  79: theorem direction_masses :
  80:     mean (fun u : Fin 2 → Bool => score (fun v => Alias S (fun _ => false)
  81:       (Round141.extend false v) renewMemo) u) = 0 ∧
  82:     mean (fun u : Fin 2 → Bool => score (fun v => Alias S (fun _ => false)
  83:       (Round141.extend false v) memoRenew) u) = 1 := by
  84:   simp [score,Core.score,(event_direction _ _).1,(event_direction _ _).2.1,mean_const]
  85:
  86: theorem round140_collision : Alias Round140.shared Round140.H (Round140.tape 0)
  87:     (fixed (fun _ => .renew) Round140.honest 0) := by
  88:   simpa only [Alias,Core.Alias,emptyCode,fixed_event,Round145.Alias] using
  89:     Round145.Evidence.round140_collision
  90:
  91: /-- Old shared PreAny1 is preserved; final revised Bad0 on the same witness. -/
  92: theorem shared_witness :
  93:     mean (fun base : Unit → Bool => mean (fun u : Fin 1 → Bool =>
  94:       if Round142.PreAny (Round139.cache (eval base Round144.Shared.ask).1)
  95:         Round144.Shared.modes Round144.Shared.shared base (Round141.extend false u)
  96:         Round144.Shared.ask (fun _ => none) 0 then (1:ℚ) else 0)) = 1 ∧
  97:     mean (fun base : Unit → Bool => mean (fun u : Fin 1 → Bool =>
  98:       score (fun v => Bad Round144.Shared.shared base (Round141.extend false v)
  99:         Round144.Shared.ask (fixed Round144.Shared.modes Round144.Shared.ask 0)) u)) = 0 := by
 100:   refine ⟨Round145.Evidence.shared_witness.1,?_⟩
 101:   simp [score,Core.score,Bad,Alias,PreAny,Core.Alias,Core.PreAny,emptyCode,fixed_event,
 102:     Round145.event,Round144.Shared.modes,Round144.Shared.shared,Round144.Shared.ask,
 103:     Round139.cache,eval,put,mean_const]
 104:
 105: #print axioms memo_prefix_point
 106: #print axioms memo_prefix_masses
 107: #print axioms invalid_order
 108: #print axioms invalid_masses
 109: #print axioms event_direction
 110: #print axioms direction_masses
 111: #print axioms round140_collision
 112: #print axioms shared_witness
 113: end AspisRR.Round146.Diagnostics
```

## AspisRR146Embedding.lean

SHA256: 6ece9cbaa3897e28289f6b3a24cb305ac2c24632c3adb1b731812483b5417c58

```lean
   1: import AspisRR146Modes
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round146
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: attribute [local instance] Classical.propDecidable
   9: variable {I A O : Type} [DecidableEq I]
  10:
  11: /-- The old fixed schedule is a special case, with exactly the old slots. -/
  12: def fixed (m : Nat → Round142.Mode) : Program I A O → Nat → Code I A O
  13:   | .done o, _ => .done o
  14:   | .ask i k, j => .ask (match m j with | .renew => .renew | .cache => .cache)
  15:       i (fun a => fixed m (k a) (j+1))
  16:
  17: theorem erase_fixed (m : Nat → Round142.Mode) (p : Program I A O) (j : Nat) :
  18:     erase (fixed m p j) = p := by
  19:   induction p generalizing j with
  20:   | done o => rfl
  21:   | ask i k ih => simp only [fixed,erase]; congr 1; funext a; exact ih a _
  22:
  23: theorem fixed_run (memo : Bool) (m : Nat → Round142.Mode) (S : I → Prop)
  24:     (H : I → A) (D own : Table I A) (u : Nat → A) (p : Program I A O)
  25:     (seen : I → Prop) (j : Nat) :
  26:     Core.run memo S H D u (lower (fixed m p j) seen) own j =
  27:       Round142.run memo m S H D u p own j := by
  28:   induction p generalizing own seen j with
  29:   | done o => rfl
  30:   | ask i k ih => cases hm : m j <;>
  31:       simp [fixed,hm,lower,Core.run,Round142.run,ih] <;> cases own i <;> rfl
  32:
  33: theorem fixed_event (test : Table I A → I → Prop) (m : Nat → Round142.Mode)
  34:     (S : I → Prop) (H : I → A) (u : Nat → A) (p : Program I A O)
  35:     (seen : I → Prop) (own : Table I A) (j : Nat) :
  36:     Core.event test S H u (lower (fixed m p j) seen) own j =
  37:       Round145.event test m S H u p own j := by
  38:   induction p generalizing own seen j with
  39:   | done o => rfl
  40:   | ask i k ih => cases hm : m j <;>
  41:       simp [fixed,hm,lower,Core.event,Round145.event,ih] <;> cases own i <;> rfl
  42:
  43: theorem fixed_valid (m : Nat → Round142.Mode) (p : Program I A O)
  44:     (seen : I → Prop) (j : Nat) :
  45:     Valid (fixed m p j) seen ↔ Round143.Valid m p seen j := by
  46:   induction p generalizing seen j with
  47:   | done o => rfl
  48:   | ask i k ih => cases hm : m j <;>
  49:       simp [fixed,hm,valid_renew,valid_cache,Round143.Valid,ih]
  50:
  51: theorem fixed_bound (m : Nat → Round142.Mode) (p : Program I A O)
  52:     (seen : I → Prop) (j n : Nat) :
  53:     Core.Bounded n (lower (fixed m p j) seen) ↔ Round141.Bounded n p := by
  54:   induction n generalizing p seen j with
  55:   | zero => cases p with
  56:     | done o => rfl
  57:     | ask i k => cases hm : m j <;> simp [fixed,hm,lower,Core.Bounded,Round141.Bounded]
  58:   | succ n ih => cases p with
  59:     | done o => rfl
  60:     | ask i k => cases hm : m j <;>
  61:         simp [fixed,hm,lower,Core.Bounded,Round141.Bounded,ih]
  62:
  63: /-- The accepted fixed-schedule coupling is reused by application, rather
  64: than recompiling its proof or claiming a change to its statement. -/
  65: theorem fixed_coupling (m : Nat → Round142.Mode) (S : I → Prop) (H : I → A)
  66:     (D : Table I A) (u : Nat → A) (p : Program I A O)
  67:     (na : ¬Alias S H u (fixed m p 0)) (np : ¬PreAny D S H u (fixed m p 0)) :
  68:     cached S H D u (fixed m p 0) = fresh S H D u (fixed m p 0) := by
  69:   have a : ¬Round145.Alias m S H u p (fun _ => none) 0 := by
  70:     simpa only [Alias,Core.Alias,emptyCode,fixed_event,Round145.Alias] using na
  71:   have b : ¬Round145.PreAny D m S H u p (fun _ => none) 0 := by
  72:     simpa only [PreAny,Core.PreAny,emptyCode,fixed_event,Round145.PreAny] using np
  73:   simpa only [cached,fresh,Core.cached,Core.fresh,emptyCode,fixed_run,
  74:     Round142.cached,Round142.fresh] using Round145.hop12_point m S H D u p a b
  75:
  76: #print axioms erase_fixed
  77: #print axioms fixed_run
  78: #print axioms fixed_event
  79: #print axioms fixed_valid
  80: #print axioms fixed_bound
  81: #print axioms fixed_coupling
  82: end AspisRR.Round146
```

## AspisRR146Evidence.lean

SHA256: 1d05fba6b59be2bd0f54b60f6f01c10fcc1238924efc8941e5de361bc4465997

```lean
   1: import AspisRR146Embedding
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round146.Evidence
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: open AspisRR.Round142 (replay)
   9: open AspisRR.Round141.Seeded (A I Pi source leaf parent)
  10: attribute [local instance] Classical.propDecidable
  11:
  12: /-- The added shared read is present in BOTH prefix and honest program. -/
  13: def shared (i : I) : Prop := i = source 1 7
  14: def lastMode (a : A) : Mode := if a = 0 then .cache else .memo
  15:
  16: def tail (l0 a root : A) : Code I A Pi :=
  17:   .ask .memo (source 0 6) (fun _ =>
  18:     .ask (lastMode l0) (source 0 6) (fun _ => .done (l0,a,root)))
  19:
  20: theorem tail_lower (l0 a root : A) (seen : I → Prop) :
  21:     lower (tail l0 a root) seen = if seen (source 0 6) then
  22:       .ask .cache (source 0 6) (fun _ => .ask .cache (source 0 6) (fun _ => .done (l0,a,root)))
  23:     else
  24:       .ask .renew (source 0 6) (fun _ => .ask .cache (source 0 6) (fun _ => .done (l0,a,root))) := by
  25:   by_cases hs : seen (source 0 6) <;> by_cases hl : l0 = 0 <;>
  26:     simp [tail,lastMode,lower,hs,hl]
  27:
  28: def honest : Code I A Pi :=
  29:   .ask .renew (source 1 7) (fun _ =>
  30:   .ask .renew (source 0 0) (fun l0 => .ask .renew (source 1 0) (fun l1 =>
  31:     .ask .renew (leaf l0) (fun a => .ask .renew (leaf l1) (fun b =>
  32:       .ask .cache (leaf l0) (fun _ =>
  33:         .ask .renew (parent a b) (fun root => tail l0 a root)))))))
  34:
  35: /-- The actual two branches choose different from the earlier label. -/
  36: theorem mode_depends : lastMode 0 = .cache ∧ lastMode 1 = .memo := by
  37:   decide
  38:
  39: def pre : Program I A (A × A × A) :=
  40:   .ask (source 1 7) (fun s => .ask (source 0 7) (fun a =>
  41:     .ask (leaf a) (fun b => .done (s,a,b))))
  42:
  43: def post (_ : Option Pi) (_ : A × A × A) : Program I A A :=
  44:   .ask (source 0 7) (fun a => .done a)
  45:
  46: /-- Complete-view predicate: logs, retained prefix answers, the shared
  47: answer, the honest publication, and suffix answer/log all participate. -/
  48: def E (r : CompleteView I A (A × A × A) Pi A) : Prop :=
  49:   r.1.1.length = 3 ∧ r.2.1.1.length = 9 ∧ r.2.2.1.length = 1 ∧
  50:     r.1.1.getLast? = some (leaf r.1.2.2.1,r.1.2.2.2) ∧
  51:     r.2.1.1.head? = some (source 1 7,r.1.2.1) ∧
  52:     r.2.1.2.map Prod.fst = some 0 ∧
  53:     r.2.2.2 = r.1.2.2.1 ∧
  54:     r.2.2.1.head? = some (source 0 7,r.2.2.2)
  55:
  56: theorem valid : Valid honest (fun _ => False) := by
  57:   simp [Valid,Core.Valid,lower,honest,tail,lastMode,source,leaf,parent]
  58:   intro l0 l1 a b root
  59:   by_cases h : l0 = 0 <;> simp [h,lower,Core.Valid]
  60:
  61: theorem bounded : Bounded 9 honest := by
  62:   simp [Bounded,Core.Bounded,lower,honest,tail,lastMode,source,leaf,parent]
  63:   intro l0 l1 a b root
  64:   by_cases h : l0 = 0 <;> simp [h,lower,Core.Bounded]
  65:
  66: theorem actual_score (h : I → A) :
  67:     score E (actual h pre honest post) = if h (source 0 0) = 0 then 1 else 0 := by
  68:   simp [score,Core.score,E,actual,Core.actual,erase_lower,erase,pre,post,honest,tail,lastMode,eval]
  69:
  70: theorem fresh_score (h : I → A) (u : Fin 9 → A) :
  71:     score E (freshGame shared h (Round141.extend 0 u) pre honest post) =
  72:       if u 1 = 0 then 1 else 0 := by
  73:   by_cases hu : u 1 = u 2 <;>
  74:     simp [hu,score,Core.score,E,freshGame,Core.freshGame,pre,post,eval,Core.fresh,Core.run,lower,honest,tail_lower,shared,
  75:       Round139.cache,put,source,leaf,parent,Round141.extend]
  76:
  77: theorem bad_formula (h : I → A) (u : Fin 9 → A) :
  78:     Bad shared h (Round141.extend 0 u) pre honest ↔
  79:       u 1 = u 2 ∨ u 1 = h (source 0 7) ∨ u 2 = h (source 0 7) := by
  80:   by_cases hz : u 1 = 0 <;>
  81:     simp [hz,Bad,Alias,PreAny,Core.Alias,Core.PreAny,Core.event,lower,pre,eval,honest,tail,lastMode,shared,
  82:     Round139.cache,put,source,leaf,parent,Round141.extend]
  83:   all_goals aesop
  84:
  85: private theorem uniform_atom (a : A) :
  86:     mean (fun b : A => if b = a then (1:ℚ) else 0) = 1/8 := by
  87:   simp [mean,Fintype.card_fin]
  88:
  89: /-- Tiny 8-by-8 finite check after symbolic reduction of the seven-slot run;
  90: no table or recurrence is enumerated. -/
  91: private theorem bad_two (c : A) :
  92:     mean (fun a : A => mean (fun b : A =>
  93:       if a = b ∨ a = c ∨ b = c then (1:ℚ) else 0)) = 11/32 := by
  94:   simp only [mean,Fin.sum_univ_succ]
  95:   fin_cases c <;> norm_num
  96:
  97: theorem actual_mass : mean (fun h => score E (actual h pre honest post)) = 1/8 := by
  98:   simp_rw [actual_score]
  99:   rw [resample_cell (source 0 0)]
 100:   simp only [Function.update_self,mean_const]
 101:   exact uniform_atom 0
 102:
 103: theorem fresh_mass :
 104:     mean (fun h => mean (fun u : Fin 9 → A =>
 105:       score E (freshGame shared h (Round141.extend 0 u) pre honest post))) = 1/8 := by
 106:   simp_rw [fresh_score]
 107:   have inner : mean (fun u : Fin 9 → A => if u 1 = 0 then (1:ℚ) else 0) = 1/8 := by
 108:     rw [AspisGeneric.mean_vector_succ]
 109:     change mean (fun _ : A => mean (fun v : Fin 8 → A =>
 110:       if v 0 = 0 then (1:ℚ) else 0)) = 1/8
 111:     rw [mean_const,AspisGeneric.mean_vector_succ]
 112:     simp only [Fin.cons_zero,mean_const]
 113:     exact uniform_atom 0
 114:   simp only [inner,mean_const]
 115:
 116: theorem bad_mass :
 117:     mean (fun h => mean (fun u : Fin 9 → A =>
 118:       score (fun v => Bad shared h (Round141.extend 0 v) pre honest) u)) = 11/32 := by
 119:   simp only [score,Core.score,bad_formula]
 120:   have inner (h : I → A) : mean (fun u : Fin 9 → A =>
 121:       if u 1 = u 2 ∨ u 1 = h (source 0 7) ∨ u 2 = h (source 0 7)
 122:       then (1:ℚ) else 0) = 11/32 := by
 123:     rw [AspisGeneric.mean_vector_succ]
 124:     change mean (fun _ : A => mean (fun v : Fin 8 → A =>
 125:       if v 0 = v 1 ∨ v 0 = h (source 0 7) ∨ v 1 = h (source 0 7)
 126:       then (1:ℚ) else 0)) = 11/32
 127:     rw [mean_const,AspisGeneric.mean_vector_succ]
 128:     change mean (fun a : A => mean (fun v : Fin 7 → A =>
 129:       if a = v 0 ∨ a = h (source 0 7) ∨ v 0 = h (source 0 7)
 130:       then (1:ℚ) else 0)) = 11/32
 131:     conv_lhs => arg 1; ext a; rw [AspisGeneric.mean_vector_succ]
 132:     change mean (fun a : A => mean (fun b : A => mean (fun _ : Fin 6 → A =>
 133:       if a = b ∨ a = h (source 0 7) ∨ b = h (source 0 7)
 134:       then (1:ℚ) else 0))) = 11/32
 135:     simp only [mean_const]
 136:     exact bad_two _
 137:   simp only [inner,mean_const]
 138:
 139: /-- WHOLE conjunction for the completed (1)/(4) RENEW/CACHE special case.
 140: The adaptive prefix retains three answers, CACHE follows its own RENEW,
 141: and one shared address is actually asked by both prefix and honest code.
 142: Exact law: 1/8=1/8. Corollary: 1/8 <= 1/8+11/32=15/32, Bad<1. -/
 143: theorem joint_satisfier :
 144:     Valid honest (fun _ => False) ∧ Bounded 9 honest ∧
 145:     (∀ h, SharedAgree shared h (Round139.cache (eval h pre).1)) ∧
 146:     (∀ h, (eval h pre).1.head? = some (source 1 7,h (source 1 7)) ∧
 147:       (eval h (erase honest)).1.head? = some (source 1 7,h (source 1 7))) ∧
 148:     mean (fun h => score E (actual h pre honest post)) = 1/8 ∧
 149:     mean (fun h => mean (fun u : Fin 9 → A =>
 150:       score E (cachedGame shared h (Round141.extend 0 u) pre honest post))) = 1/8 ∧
 151:     mean (fun h => mean (fun u : Fin 9 → A =>
 152:       score E (freshGame shared h (Round141.extend 0 u) pre honest post))) = 1/8 ∧
 153:     mean (fun h => mean (fun u : Fin 9 → A =>
 154:       score (fun v => Bad shared h (Round141.extend 0 v) pre honest) u)) = 11/32 ∧
 155:     (11/32:ℚ) < 1 ∧ (1/8:ℚ) ≤ 1/8+11/32 := by
 156:   refine ⟨valid,bounded,fun h => prefix_agrees shared h pre,?_,actual_mass,?_,
 157:     fresh_mass,bad_mass,by norm_num,by norm_num⟩
 158:   · intro h; simp [eval,pre,honest,erase,tail,lastMode]
 159:   · rw [← retained_sampling shared 0 9 pre honest post bounded valid]
 160:     exact actual_mass
 161:
 162: theorem transfer_instance :
 163:     mean (fun h => score E (actual h pre honest post)) ≤
 164:       mean (fun h => mean (fun u : Fin 9 → A =>
 165:         score E (freshGame shared h (Round141.extend 0 u) pre honest post))) +
 166:       mean (fun h => mean (fun u : Fin 9 → A =>
 167:         score (fun v => Bad shared h (Round141.extend 0 v) pre honest) u)) :=
 168:   event_transfer shared 0 9 pre honest post bounded valid E
 169:
 170:
 171: #print axioms tail_lower
 172: #print axioms mode_depends
 173: #print axioms valid
 174: #print axioms bounded
 175: #print axioms actual_score
 176: #print axioms fresh_score
 177: #print axioms bad_formula
 178: #print axioms actual_mass
 179: #print axioms fresh_mass
 180: #print axioms bad_mass
 181: #print axioms joint_satisfier
 182: #print axioms transfer_instance
 183: end AspisRR.Round146.Evidence
```

## AspisRR146Joint.lean

SHA256: fc207c61336958a795833da4a24b20c3c0b631f6e806a6bcdeb578a4d369a4df

```lean
   1: import AspisRR146Evidence
   2: import AspisRR146Diagnostics
   3: import AspisRR146Semantics
   4:
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round146.Evidence
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   9: open AspisV8PairedCommitment
  10: open AspisRR.Round141.Seeded (A I Pi source leaf parent)
  11: attribute [local instance] Classical.propDecidable
  12:
  13: /-- Both MEMO first touch and later hit appear in the full fresh log on
  14: EVERY tape, not merely in a successful deterministic example. -/
  15: theorem memo_hits (h : I → A) (D : Table I A) (u : Nat → A) :
  16:     (fresh shared h D u honest).1.drop 7 =
  17:       [(source 0 6,u 7),(source 0 6,u 7)] := by
  18:   by_cases hu : u 1 = u 2 <;>
  19:     simp [fresh,Core.fresh,Core.run,lower,honest,tail_lower,shared,put,source,leaf,parent,hu]
  20:
  21: def base (_ : I) : A := 0
  22: def tape (j : Fin 9) : A := if j = 1 then 1 else if j = 2 then 2 else if j = 7 then 5 else 0
  23:
  24: theorem safe_tape : ¬Bad shared base (Round141.extend 0 tape) pre honest := by
  25:   rw [bad_formula]
  26:   norm_num [tape,base]
  27:
  28: /-- The single joint instance includes all law/corollary premises, the
  29: answer-dependent mode choice, the MEMO first touch and hit, a nonbad tape
  30: satisfying the pointwise coupling/suffix conjunction, and all computed masses. -/
  31: theorem whole_joint :
  32:     Valid honest (fun _ => False) ∧ Bounded 9 honest ∧
  33:     lastMode 0 = .cache ∧ lastMode 1 = .memo ∧
  34:     (∀ h, SharedAgree shared h (Round139.cache (eval h pre).1)) ∧
  35:     (∀ h, (eval h pre).1.head? = some (source 1 7,h (source 1 7)) ∧
  36:       (eval h (erase honest)).1.head? = some (source 1 7,h (source 1 7))) ∧
  37:     (∀ h D u, (fresh shared h D u honest).1.drop 7 = [(source 0 6,u 7),(source 0 6,u 7)]) ∧
  38:     ¬Alias shared base (Round141.extend 0 tape) honest ∧
  39:     ¬PreAny (Round139.cache (eval base pre).1) shared base (Round141.extend 0 tape) honest ∧
  40:     cached shared base (Round139.cache (eval base pre).1) (Round141.extend 0 tape) honest =
  41:       fresh shared base (Round139.cache (eval base pre).1) (Round141.extend 0 tape) honest ∧
  42:     (∀ i, complete (Round142.replay (Round139.cache (eval base pre).1)
  43:       (cached shared base (Round139.cache (eval base pre).1) (Round141.extend 0 tape) honest).1) base i =
  44:       if Round139.cache (eval base pre).1 i = none then
  45:         complete (Round139.freshCache shared
  46:           (fresh shared base (Round139.cache (eval base pre).1) (Round141.extend 0 tape) honest).1) base i
  47:       else (Round139.cache (eval base pre).1 i).getD (base i)) ∧
  48:     mean (fun h => score E (actual h pre honest post)) = 1/8 ∧
  49:     mean (fun h => mean (fun u : Fin 9 → A =>
  50:       score E (cachedGame shared h (Round141.extend 0 u) pre honest post))) = 1/8 ∧
  51:     mean (fun h => mean (fun u : Fin 9 → A =>
  52:       score E (freshGame shared h (Round141.extend 0 u) pre honest post))) = 1/8 ∧
  53:     mean (fun h => mean (fun u : Fin 9 → A =>
  54:       score (fun v => Bad shared h (Round141.extend 0 v) pre honest) u)) = 11/32 ∧
  55:     (11/32:ℚ) < 1 ∧ (1/8:ℚ) ≤ 1/8+11/32 := by
  56:   have na : ¬Alias shared base (Round141.extend 0 tape) honest :=
  57:     fun h => safe_tape (Or.inl h)
  58:   have np : ¬PreAny (Round139.cache (eval base pre).1) shared base
  59:       (Round141.extend 0 tape) honest := fun h => safe_tape (Or.inr h)
  60:   refine ⟨valid,bounded,mode_depends.1,mode_depends.2,fun h => prefix_agrees shared h pre,
  61:     joint_satisfier.2.2.2.1,memo_hits,na,np,
  62:     hop12_point shared base _ _ honest na np,
  63:     suffix_oracle shared base _ _ honest (prefix_agrees shared base pre) na np,
  64:     actual_mass,?_,fresh_mass,bad_mass,by norm_num,by norm_num⟩
  65:   rw [← retained_sampling shared 0 9 pre honest post bounded valid]
  66:   exact actual_mass
  67:
  68: #print axioms memo_hits
  69: #print axioms safe_tape
  70: #print axioms whole_joint
  71: end AspisRR.Round146.Evidence
```

## AspisRR146Modes.lean

SHA256: 03472a0fee419e2b86fc6218df33329c185948efb1d95c6d835717be6b62ef77

```lean
   1: import AspisRR146Transfer
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round146
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: attribute [local instance] Classical.propDecidable
   9: variable {I A O R Z : Type} [DecidableEq I]
  10:
  11: /-- Modes are code at each ask node; a continuation may choose its next mode
  12: from any earlier answers. MEMO reads own, else samples and records. -/
  13: inductive Mode | renew | cache | memo deriving DecidableEq
  14: inductive Code (I A O : Type) where
  15:   | done (o : O)
  16:   | ask (mode : Mode) (i : I) (k : A → Code I A O)
  17:
  18: /-- Structural expansion. `seen` is the honest own domain, never the prefix
  19: cache. Every branch is expanded separately. A MEMO hit is CACHE; its first
  20: touch is RENEW. This introduces no additional asks or tape coordinates. -/
  21: def lower : Code I A O → (I → Prop) → Core.Code I A O
  22:   | .done o, _ => .done o
  23:   | .ask .cache i k, seen => .ask .cache i (fun a => lower (k a) seen)
  24:   | .ask .renew i k, seen =>
  25:       .ask .renew i (fun a => lower (k a) (fun x => x = i ∨ seen x))
  26:   | .ask .memo i k, seen => if seen i then
  27:       .ask .cache i (fun a => lower (k a) seen) else
  28:       .ask .renew i (fun a => lower (k a) (fun x => x = i ∨ seen x))
  29:
  30: def erase : Code I A O → Program I A O
  31:   | .done o => .done o
  32:   | .ask _ i k => .ask i (fun a => erase (k a))
  33:
  34: theorem erase_lower (p : Code I A O) (seen : I → Prop) :
  35:     Core.erase (lower p seen) = erase p := by
  36:   induction p generalizing seen with
  37:   | done o => rfl
  38:   | ask mode i k ih =>
  39:     cases mode <;> simp only [lower]
  40:     · simp only [Core.erase,erase]; congr 1; funext a; exact ih a _
  41:     · simp only [Core.erase,erase]; congr 1; funext a; exact ih a _
  42:     · split_ifs <;> simp only [Core.erase,erase] <;>
  43:         (congr 1; funext a; exact ih a _)
  44:
  45: /-- Transparent structural predicates: these inspect all code branches.
  46: CACHE requires a previous own read; MEMO never needs a previous read. -/
  47: def Valid (p : Code I A O) (seen : I → Prop) : Prop := Core.Valid (lower p seen) seen 0
  48: def Bounded (n : Nat) (p : Code I A O) : Prop :=
  49:   Core.Bounded n (lower p (fun _ => False))
  50:
  51: theorem valid_index (p : Core.Code I A O) (seen : I → Prop) (j t : Nat) :
  52:     Core.Valid p seen j ↔ Core.Valid p seen t := by
  53:   induction p generalizing seen j t with
  54:   | done o => rfl
  55:   | ask mode i k ih =>
  56:     cases mode with
  57:     | cache => exact and_congr_right (fun _ => forall_congr' (fun a => ih a seen (j+1) (t+1)))
  58:     | renew => exact forall_congr' (fun a => ih a (fun x => x = i ∨ seen x) (j+1) (t+1))
  59:
  60: @[simp] theorem valid_done (o : O) (seen : I → Prop) : Valid (.done o : Code I A O) seen := trivial
  61: @[simp] theorem valid_cache (i : I) (k : A → Code I A O) (seen : I → Prop) :
  62:     Valid (.ask .cache i k) seen ↔ seen i ∧ ∀ a, Valid (k a) seen := by
  63:   simp only [Valid,lower,Core.Valid]; simp_rw [valid_index (j := 1) (t := 0)]
  64: @[simp] theorem valid_renew (i : I) (k : A → Code I A O) (seen : I → Prop) :
  65:     Valid (.ask .renew i k) seen ↔ ∀ a, Valid (k a) (fun x => x = i ∨ seen x) := by
  66:   simp only [Valid,lower,Core.Valid]; simp_rw [valid_index (j := 1) (t := 0)]
  67: @[simp] theorem valid_memo (i : I) (k : A → Code I A O) (seen : I → Prop) :
  68:     Valid (.ask .memo i k) seen ↔
  69:       if seen i then ∀ a, Valid (k a) seen
  70:       else ∀ a, Valid (k a) (fun x => x = i ∨ seen x) := by
  71:   by_cases h : seen i <;> simp only [Valid,lower,h,ite_true,ite_false,Core.Valid] <;>
  72:     simp_rw [valid_index (j := 1) (t := 0)] <;> simp [h]
  73:
  74: abbrev emptyCode (p : Code I A O) := lower p (fun _ => False)
  75: def fresh (S : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A) (p : Code I A O) :=
  76:   Core.fresh S H D u (emptyCode p) (fun _ => none) 0
  77: def cached (S : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A) (p : Code I A O) :=
  78:   Core.cached S H D u (emptyCode p) (fun _ => none) 0
  79: def Alias (S : I → Prop) (H : I → A) (u : Nat → A) (p : Code I A O) : Prop :=
  80:   Core.Alias S H u (emptyCode p) (fun _ => none) 0
  81: def PreAny (D : Table I A) (S : I → Prop) (H : I → A) (u : Nat → A) (p : Code I A O) : Prop :=
  82:   Core.PreAny D S H u (emptyCode p) (fun _ => none) 0
  83: abbrev SharedAgree := @Round145.SharedAgree
  84: abbrev prefix_agrees := @Round145.prefix_agrees
  85:
  86: theorem hop12_point (S : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
  87:     (p : Code I A O) (na : ¬Alias S H u p) (np : ¬PreAny D S H u p) :
  88:     cached S H D u p = fresh S H D u p := Core.hop12_point S H D u _ na np
  89:
  90: theorem suffix_oracle (S : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
  91:     (p : Code I A O) (agree : SharedAgree S H D)
  92:     (na : ¬Alias S H u p) (np : ¬PreAny D S H u p) (i : I) :
  93:     complete (Round142.replay D (cached S H D u p).1) H i =
  94:       if D i = none then complete (Round139.freshCache S (fresh S H D u p).1) H i
  95:       else (D i).getD (H i) := Core.suffix_oracle S H D u _ agree na np i
  96:
  97: theorem plain_modes (H : I → A) (p : Code I A O) (valid : Valid p (fun _ => False)) :
  98:     Core.realModes H (emptyCode p) (fun _ => none) 0 =
  99:       ((eval H (erase p)).1,some (eval H (erase p)).2) := by
 100:   simpa only [erase_lower] using Core.plain_modes H (emptyCode p) (fun _ => False)
 101:     (fun _ => none) 0 valid (by simp) (by simp)
 102:
 103: abbrev CompleteView := Core.CompleteView
 104: abbrev score := @Core.score
 105: def actual (H : I → A) (pre : Program I A R) (p : Code I A O)
 106:     (post : Option O → R → Program I A Z) := Core.actual H pre (emptyCode p) post
 107: def cachedGame (S : I → Prop) (H : I → A) (u : Nat → A)
 108:     (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z) :=
 109:   Core.cachedGame S H u pre (emptyCode p) post
 110: def freshGame (S : I → Prop) (H : I → A) (u : Nat → A)
 111:     (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z) :=
 112:   Core.freshGame S H u pre (emptyCode p) post
 113: def Bad (S : I → Prop) (H : I → A) (u : Nat → A)
 114:     (pre : Program I A R) (p : Code I A O) : Prop :=
 115:   Alias S H u p ∨ PreAny (Round139.cache (eval H pre).1) S H u p
 116:
 117: theorem actual_plain (H : I → A) (pre : Program I A R) (p : Code I A O)
 118:     (post : Option O → R → Program I A Z) :
 119:     actual H pre p post = Round143.actual H pre (erase p) post := by
 120:   simp only [actual,Core.actual,erase_lower,Round143.actual]
 121:
 122: theorem retained_sampling [Fintype I] [Fintype A] [Nonempty A]
 123:     (S : I → Prop) (default : A) (n : Nat)
 124:     (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z)
 125:     (bound : Bounded n p) (valid : Valid p (fun _ => False))
 126:     (test : CompleteView I A R O Z → ℚ) :
 127:     mean (fun H => test (actual H pre p post)) =
 128:       mean (fun H => mean (fun u : Fin n → A =>
 129:         test (cachedGame S H (Round141.extend default u) pre p post))) :=
 130:   Core.retained_sampling S default n pre (emptyCode p) post bound valid test
 131:
 132: theorem event_transfer [Fintype I] [Fintype A] [Nonempty A]
 133:     (S : I → Prop) (default : A) (n : Nat)
 134:     (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z)
 135:     (bound : Bounded n p) (valid : Valid p (fun _ => False))
 136:     (E : CompleteView I A R O Z → Prop) :
 137:     mean (fun H => score E (actual H pre p post)) ≤
 138:       mean (fun H => mean (fun u : Fin n → A =>
 139:         score E (freshGame S H (Round141.extend default u) pre p post))) +
 140:       mean (fun H => mean (fun u : Fin n → A =>
 141:         score (fun v => Bad S H (Round141.extend default v) pre p) u)) :=
 142:   Core.event_transfer S default n pre (emptyCode p) post bound valid E
 143:
 144: #print axioms Core.shared_answers
 145: #print axioms Core.full_log_completion
 146: #print axioms valid_index
 147: #print axioms erase_lower
 148: #print axioms valid_done
 149: #print axioms valid_cache
 150: #print axioms valid_renew
 151: #print axioms valid_memo
 152: #print axioms hop12_point
 153: #print axioms suffix_oracle
 154: #print axioms plain_modes
 155: #print axioms actual_plain
 156: #print axioms retained_sampling
 157: #print axioms event_transfer
 158: end AspisRR.Round146
```

## AspisRR146Prefix.lean

SHA256: ea07fd974d287359f0c4192a5de5f3bc85a17c3f4c8acfd8c67369b7eaa7e450

```lean
   1: import AspisRR146Sampling
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round146.Core
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: open AspisRR.Round142 (Mode replay)
   9: open AspisRR.Round143 (eager eager_complete eager_eval eager_replay)
  10: attribute [local instance] Classical.propDecidable
  11: variable {I A O R : Type} [DecidableEq I]
  12:
  13: private theorem put_complete (D : Table I A) (H : I → A) (i : I) :
  14:     complete (put D i (complete D H i)) H = complete D H := by
  15:   funext x; by_cases h : x = i <;> simp [complete,put,h]
  16:
  17: private theorem eager_congr (H K : I → A) (pre : Program I A R) (D : Table I A)
  18:     (eq : complete D H = complete D K) : eager H pre D = eager K pre D := by
  19:   induction pre generalizing D with
  20:   | done _ => rfl
  21:   | ask i k ih =>
  22:     have he : complete (put D i (complete D K i)) H =
  23:         complete (put D i (complete D K i)) K := by
  24:       rw [← eq,put_complete,eq,put_complete]
  25:     simp only [eager,eq]
  26:     exact congrArg (fun r : View I A R × Table I A =>
  27:       (((i,complete D K i)::r.1.1,r.1.2),r.2)) (ih _ _ he)
  28:
  29: def pipeline (S : I → Prop) (pre : Program I A R)
  30:     (p : Code I A O) (D : Table I A) (u : Nat → A) (H : I → A) :=
  31:   let r := eager H pre D
  32:   (r.1,sampledView S H u p r.2 (fun _ => none) 0)
  33:
  34: private theorem pipeline_congr (S : I → Prop)
  35:     (pre : Program I A R) (p : Code I A O) (D : Table I A)
  36:     (u : Nat → A) (H K : I → A) (eq : complete D H = complete D K) :
  37:     pipeline S pre p D u H = pipeline S pre p D u K := by
  38:   have he := eager_congr H K pre D eq
  39:   have hf : complete (eager K pre D).2 H = complete (eager K pre D).2 K := by
  40:     rw [← he,eager_complete,he,eager_complete]; exact eq
  41:   simp only [pipeline,he]
  42:   rw [sample_congr S p _ _ u 0 H K hf]
  43:
  44: /-- Deferred sampling after any adaptive prefix; its entire log and arbitrary
  45: retained state are visible to the test. No prefix budget or freshness premise. -/
  46: theorem prefix_expectation [Fintype I] [Fintype A] [Nonempty A]
  47:     (S : I → Prop) (default : A) (n : Nat)
  48:     (pre : Program I A R) (p : Code I A O) (bound : Bounded n p)
  49:     (D : Table I A)
  50:     (test : View I A R × (View I A (Option O) × (I → A)) → ℚ) :
  51:     mean (fun H => test (eval (complete D H) pre,
  52:       realModes (complete D H) p (fun _ => none) 0,complete D H)) =
  53:       mean (fun u : Fin n → A => mean (fun H =>
  54:         test (pipeline S pre p D (Round141.extend default u) H))) := by
  55:   induction pre generalizing D test with
  56:   | done r =>
  57:     exact cached_expectation S default n p bound D (fun _ => none) 0
  58:       (fun z => test (([],r),z))
  59:   | ask i k ih =>
  60:     cases hd : D i with
  61:     | some a =>
  62:       have hu : put D i a = D := by
  63:         funext x; by_cases h : x = i <;> simp [put,h,hd]
  64:       simpa only [eval,complete,hd,Option.getD_some,pipeline,eager,hu] using
  65:         ih a D (fun z => test (((i,a)::z.1.1,z.1.2),z.2))
  66:     | none =>
  67:       have left : mean (fun H => test (eval (complete D H) (.ask i k),
  68:           realModes (complete D H) p (fun _ => none) 0,complete D H)) =
  69:           mean (fun a => mean (fun H => test
  70:             (((i,a)::(eval (complete (put D i a) H) (k a)).1,
  71:               (eval (complete (put D i a) H) (k a)).2),
  72:               realModes (complete (put D i a) H) p (fun _ => none) 0,
  73:               complete (put D i a) H))) := by
  74:         rw [resample_cell i]
  75:         apply mean_congr; intro a
  76:         apply mean_congr; intro H
  77:         rw [complete_resample D H i a hd]
  78:         simp only [eval,complete_put_at]
  79:       rw [left]
  80:       have step (a : A) := ih a (put D i a)
  81:         (fun z => test (((i,a)::z.1.1,z.1.2),z.2))
  82:       simp_rw [step]
  83:       rw [mean_comm (fun a (u : Fin n → A) => _)]
  84:       apply mean_congr; intro u
  85:       symm
  86:       rw [resample_cell i]
  87:       apply mean_congr; intro a
  88:       apply mean_congr; intro H
  89:       have eq : complete (put D i a) (Function.update H i a) =
  90:           complete (put D i a) H := by
  91:         funext x; by_cases h : x = i <;> simp [complete,put,h]
  92:       have pc := pipeline_congr S (k a) p (put D i a)
  93:         (Round141.extend default u) _ _ eq
  94:       simpa only [pipeline,eager,complete,hd,Option.getD_none,Function.update_self] using
  95:         congrArg (fun z : View I A R × (View I A (Option O) × (I → A)) =>
  96:           test (((i,a)::z.1.1,z.1.2),z.2)) pc
  97:
  98: #print axioms eager_complete
  99: #print axioms eager_eval
 100: #print axioms eager_replay
 101: #print axioms prefix_expectation
 102: end AspisRR.Round146.Core
```

## AspisRR146Sampling.lean

SHA256: 4859c08b96177bbe1307450316a0819f1404fb75a1e51d9f9146274aa14fab8e

```lean
   1: import AspisRR146Core
   2: import AspisV8R19.OracleFiniteSupport
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round146.Core
   7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   8: open AspisV8PairedCommitment AspisGeneric
   9: open AspisRR.Round142 (Mode replay)
  10: attribute [local instance] Classical.propDecidable
  11: variable {I A O R : Type} [DecidableEq I]
  12:
  13: def erase : Code I A O → Program I A O
  14:   | .done o => .done o
  15:   | .ask _ i k => .ask i (fun a => erase (k a))
  16:
  17: /-- Deterministic modes with baseline reads at every RENEW, including prefix
  18: hits. CACHE uses the honest own table and aborts on a miss. -/
  19: def realModes (H : I → A) :
  20:     Code I A O → Table I A → Nat → View I A (Option O)
  21:   | .done o, _, _ => ([],some o)
  22:   | .ask mode i k, own, j => match mode with
  23:     | .cache => match own i with
  24:       | none => ([],none)
  25:       | some a => let r := realModes H (k a) own (j+1)
  26:                   ((i,a)::r.1,r.2)
  27:     | .renew => let a := H i
  28:                 let r := realModes H (k a) (put own i a) (j+1)
  29:                 ((i,a)::r.1,r.2)
  30:
  31: /-- A structural sufficient condition: every CACHE input has already occurred
  32: at a RENEW, on every answer branch. No oracle or distribution law is assumed. -/
  33: def Valid : Code I A O → (I → Prop) → Nat → Prop
  34:   | .done _, _, _ => True
  35:   | .ask mode i k, seen, j => match mode with
  36:     | .cache => seen i ∧ ∀ a, Valid (k a) seen (j+1)
  37:     | .renew => ∀ a, Valid (k a) (fun x => x = i ∨ seen x) (j+1)
  38:
  39: /-- Generalized cache consistency bridge. In the actual game a prefix hit is
  40: just H i; prefix entries do not make an otherwise invalid CACHE valid. -/
  41: theorem plain_modes (H : I → A) (p : Code I A O)
  42:     (seen : I → Prop) (own : Table I A) (j : Nat)
  43:     (valid : Valid p seen j)
  44:     (dom : ∀ i, seen i → own i ≠ none)
  45:     (consistent : ∀ i a, own i = some a → a = H i) :
  46:     realModes H p own j = ((eval H (erase p)).1,some (eval H (erase p)).2) := by
  47:   induction p generalizing seen own j with
  48:   | done o => rfl
  49:   | ask mode i k ih =>
  50:     cases mode with
  51:     | cache =>
  52:       have hv : seen i ∧ ∀ a, Valid (k a) seen (j+1) := by
  53:         simpa [Valid] using valid
  54:       cases hc : own i with
  55:       | none => exact False.elim (dom i hv.1 hc)
  56:       | some a =>
  57:         have ha := consistent i a hc
  58:         subst a
  59:         simpa [realModes,erase,eval,hc] using
  60:           congrArg (fun r : View I A (Option O) => ((i,H i)::r.1,r.2))
  61:             (ih (H i) seen own (j+1) (hv.2 _) dom consistent)
  62:     | renew =>
  63:       have hv : ∀ a, Valid (k a) (fun x => x = i ∨ seen x) (j+1) := by
  64:         simpa [Valid] using valid
  65:       have hd : ∀ x, x = i ∨ seen x → put own i (H i) x ≠ none := by
  66:         intro x hx; rcases hx with rfl | hx
  67:         · simp [put]
  68:         · by_cases h : x = i <;> simp [put,h,dom x hx]
  69:       have hc : ∀ x a, put own i (H i) x = some a → a = H x := by
  70:         intro x a h; by_cases hi : x = i
  71:         · subst x; simpa [put] using h.symm
  72:         · exact consistent x a (by simpa [put,hi] using h)
  73:       simpa [realModes,erase,eval] using
  74:         congrArg (fun r : View I A (Option O) => ((i,H i)::r.1,r.2))
  75:           (ih (H i) _ _ (j+1) (hv _) hd hc)
  76:
  77: /-- Cache-first auxiliary interpreter. It consumes one coordinate on EVERY
  78: successful ask, including shared and CACHE asks, matching round142 exactly.
  79: The final table includes the initial prefix, never only the honest reads. -/
  80: def sample (S : I → Prop) (H : I → A) (u : Nat → A) :
  81:     Code I A O → Table I A → Table I A → Nat → View I A (Option O) × Table I A
  82:   | .done o, D, _, _ => (([],some o),D)
  83:   | .ask mode i k, D, own, j => match mode with
  84:     | .cache => match own i with
  85:       | none => (([],none),D)
  86:       | some a => let r := sample S H (fun t => u (t+1)) (k a) D own (j+1)
  87:                   (((i,a)::r.1.1,r.1.2),r.2)
  88:     | .renew =>
  89:       let a := (D i).getD (if S i then H i else u 0)
  90:       let r := sample S H (fun t => u (t+1)) (k a) (put D i a) (put own i a) (j+1)
  91:       (((i,a)::r.1.1,r.1.2),r.2)
  92:
  93: def sampledView (S : I → Prop) (H : I → A) (u : Nat → A)
  94:     (p : Code I A O) (D own : Table I A) (j : Nat) :=
  95:   let r := sample S H u p D own j
  96:   (r.1,complete r.2 H)
  97:
  98: private theorem complete_put (D : Table I A) (H : I → A) (i : I) (a : A) :
  99:     complete (put D i a) H = Function.update (complete D H) i a := by
 100:   funext x; by_cases h : x = i <;> simp [complete,put,h]
 101:
 102: private theorem cached_coordinate (D : Table I A) (H : I → A) (i : I) (a v : A) :
 103:     complete (put D i a) (Function.update H i v) = complete (put D i a) H := by
 104:   funext x; by_cases h : x = i <;> simp [complete,put,h]
 105:
 106: /-- Only the completed cache matters, including for shared reads. -/
 107: theorem sample_congr (S : I → Prop) (p : Code I A O)
 108:     (D own : Table I A) (u : Nat → A) (j : Nat) (H K : I → A)
 109:     (eq : complete D H = complete D K) :
 110:     sampledView S H u p D own j = sampledView S K u p D own j := by
 111:   induction p generalizing D own u j with
 112:   | done o => exact congrArg (fun f => (([],some o),f)) eq
 113:   | ask mode i k ih =>
 114:     cases mode with
 115:     | cache =>
 116:       cases hc : own i with
 117:       | none => simpa [sampledView,sample,hc] using
 118:           congrArg (fun f : I → A => ((([],none) : View I A (Option O)),f)) eq
 119:       | some a =>
 120:         simpa [sampledView,sample,hc] using
 121:           congrArg (fun r : View I A (Option O) × (I → A) =>
 122:             (((i,a)::r.1.1,r.1.2),r.2)) (ih a D own _ (j+1) eq)
 123:     | renew =>
 124:       have hb : (D i).getD (if S i then H i else u 0) =
 125:           (D i).getD (if S i then K i else u 0) := by
 126:         cases hc : D i with
 127:         | some a => simp [hc]
 128:         | none =>
 129:           have he := congrFun eq i
 130:           simp only [complete,hc,Option.getD_none] at he
 131:           simp [hc,he]
 132:       have he (a : A) : complete (put D i a) H = complete (put D i a) K := by
 133:         rw [complete_put,complete_put,eq]
 134:       simp only [sampledView,sample,hb]
 135:       exact congrArg (fun r : View I A (Option O) × (I → A) =>
 136:         (((i,(D i).getD (if S i then K i else u 0))::r.1.1,r.1.2),r.2))
 137:         (ih _ _ _ _ (j+1) (he _))
 138:
 139: /-- The new content beyond empty_oracle_law is retention of the final oracle.
 140: resample_cell is reused; no second finite-oracle uniformity proof is made. -/
 141: theorem cached_expectation [Fintype I] [Fintype A] [Nonempty A]
 142:     (S : I → Prop) (default : A) (n : Nat)
 143:     (p : Code I A O) (bound : Bounded n p)
 144:     (D own : Table I A) (j : Nat)
 145:     (test : View I A (Option O) × (I → A) → ℚ) :
 146:     mean (fun H => test (realModes (complete D H) p own j,complete D H)) =
 147:       mean (fun u : Fin n → A => mean (fun H =>
 148:         test (sampledView S H (Round141.extend default u) p D own j))) := by
 149:   induction n generalizing p D own j test with
 150:   | zero =>
 151:     cases p with
 152:     | done o => simp [realModes,sampledView,sample,mean_const]
 153:     | ask mode i k => exact False.elim bound
 154:   | succ n ih =>
 155:     cases p with
 156:     | done o => simp [realModes,sampledView,sample,mean_const]
 157:     | ask mode i k =>
 158:       rw [mean_vector_succ]
 159:       have tail (u : Fin n → A) (a : A) :
 160:           (fun t => Round141.extend default (Fin.cons a u) (t+1)) = Round141.extend default u := by
 161:         funext t; simp [Round141.extend]
 162:       cases mode with
 163:       | cache =>
 164:         cases hc : own i with
 165:         | none => simp [realModes,sampledView,sample,hc,mean_const]
 166:         | some a =>
 167:           simp only [realModes,sampledView,sample,hc,tail]
 168:           have step := ih (k a) (bound a) D own (j+1)
 169:             (fun r => test (((i,a)::r.1.1,r.1.2),r.2))
 170:           simpa only [sampledView,mean_const] using step
 171:       | renew =>
 172:         cases hd : D i with
 173:         | some a =>
 174:           have hu : put D i a = D := by
 175:             funext x; by_cases h : x = i <;> simp [put,h,hd]
 176:           simp only [realModes,sampledView,sample,complete,hd,Option.getD_some,tail,hu]
 177:           have step := ih (k a) (bound a) D (put own i a) (j+1)
 178:             (fun r => test (((i,a)::r.1.1,r.1.2),r.2))
 179:           simpa only [sampledView,mean_const] using step
 180:         | none =>
 181:           let D' := fun a => put D i a
 182:           have left : mean (fun H => test
 183:               (realModes (complete D H) (.ask .renew i k) own j,complete D H)) =
 184:               mean (fun a => mean (fun H => test
 185:                 (((i,a)::(realModes (complete (D' a) H) (k a) (put own i a) (j+1)).1,
 186:                   (realModes (complete (D' a) H) (k a) (put own i a) (j+1)).2),
 187:                   complete (D' a) H))) := by
 188:             rw [resample_cell i]
 189:             apply mean_congr; intro a
 190:             apply mean_congr; intro H
 191:             rw [complete_resample D H i a hd]
 192:             simp [realModes,complete_put_at,D']
 193:           rw [left]
 194:           have step (a : A) := ih (k a) (bound a) (D' a) (put own i a) (j+1)
 195:             (fun r => test (((i,a)::r.1.1,r.1.2),r.2))
 196:           simp_rw [step]
 197:           simp only [sampledView,sample,hd,Option.getD_none,tail,Round141.extend,Fin.cons_zero,Fin.cons_succ]
 198:           by_cases hs : S i
 199:           · simp only [hs,ite_true,mean_const]
 200:             rw [mean_comm (fun a (u : Fin n → A) => _)]
 201:             apply mean_congr; intro u
 202:             symm
 203:             rw [resample_cell i]
 204:             apply mean_congr; intro a
 205:             apply mean_congr; intro H
 206:             simp only [Function.update_self]
 207:             exact congrArg (fun r : View I A (Option O) × (I → A) =>
 208:               test (((i,a)::r.1.1,r.1.2),r.2))
 209:               (sample_congr S (k a) (D' a) (put own i a)
 210:                 (Round141.extend default u) (j+1) _ _ (cached_coordinate D H i a a))
 211:           · simp only [hs,ite_false]
 212:             rfl
 213:
 214: #print axioms plain_modes
 215: #print axioms sample_congr
 216: #print axioms cached_expectation
 217: end AspisRR.Round146.Core
```

## AspisRR146Semantics.lean

SHA256: 16167a233baa85ba4d5458cde93000cc5bce9f834813c6851a4d43b6fb2a2a11

```lean
   1: import AspisRR146Modes
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round146
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: attribute [local instance] Classical.propDecidable
   9: variable {I A O : Type} [DecidableEq I]
  10:
  11: /-- Direct operational definition, independent of the structural expansion.
  12: MEMO checks ONLY own. On a miss it has exactly RENEW's behaviour. -/
  13: def run (memo : Bool) (S : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A) :
  14:     Code I A O → Table I A → Nat → View I A (Option O)
  15:   | .done o, _, _ => ([],some o)
  16:   | .ask mode i k, own, j =>
  17:     let hit := fun a => let r := run memo S H D u (k a) own (j+1)
  18:                        ((i,a)::r.1,r.2)
  19:     let renew := fun _ : Unit =>
  20:       let a := if S i then H i else
  21:         if memo then ((own i).or (D i)).getD (u j) else u j
  22:       let r := run memo S H D u (k a) (put own i a) (j+1)
  23:       ((i,a)::r.1,r.2)
  24:     match mode with
  25:     | .cache => match own i with | none => ([],none) | some a => hit a
  26:     | .memo => match own i with | none => renew () | some a => hit a
  27:     | .renew => renew ()
  28:
  29: /-- Exact own-domain invariant; no prefix table occurs in this statement. -/
  30: private theorem domain_put (seen : I → Prop) (own : Table I A)
  31:     (dom : ∀ x, seen x ↔ own x ≠ none) (i : I) (a : A) :
  32:     ∀ x, (x = i ∨ seen x) ↔ put own i a x ≠ none := by
  33:   intro x; by_cases h : x = i <;> simp [put,h,dom]
  34:
  35: theorem run_lower (memo : Bool) (S : I → Prop) (H : I → A) (D : Table I A)
  36:     (u : Nat → A) (p : Code I A O) (seen : I → Prop) (own : Table I A) (j : Nat)
  37:     (dom : ∀ x, seen x ↔ own x ≠ none) :
  38:     run memo S H D u p own j = Core.run memo S H D u (lower p seen) own j := by
  39:   induction p generalizing seen own j with
  40:   | done o => rfl
  41:   | ask mode i k ih =>
  42:     cases mode with
  43:     | cache =>
  44:       cases hc : own i with
  45:       | none => simp [run,lower,Core.run,hc]
  46:       | some a => simp [run,lower,Core.run,hc,ih a seen own (j+1) dom]
  47:     | renew =>
  48:       simp only [run,lower,Core.run]
  49:       rw [ih _ _ _ (j+1) (domain_put seen own dom i _)]
  50:     | memo =>
  51:       cases hc : own i with
  52:       | none =>
  53:         have hs : ¬seen i := by simpa [hc] using (dom i)
  54:         simp only [run,hc,lower,hs,ite_false,Core.run]
  55:         rw [ih _ _ _ (j+1) (domain_put seen own dom i _)]
  56:       | some a =>
  57:         have hs : seen i := (dom i).mpr (by simp [hc])
  58:         simp [run,lower,Core.run,hc,hs,ih a seen own (j+1) dom]
  59:
  60: /-- Every program, including invalid CACHE aborts, has the direct semantics. -/
  61: theorem direct_fresh (S : I → Prop) (H : I → A) (D : Table I A)
  62:     (u : Nat → A) (p : Code I A O) :
  63:     fresh S H D u p = run false S H D u p (fun _ => none) 0 :=
  64:   (run_lower false S H D u p (fun _ => False) (fun _ => none) 0 (by simp)).symm
  65:
  66: theorem direct_cached (S : I → Prop) (H : I → A) (D : Table I A)
  67:     (u : Nat → A) (p : Code I A O) :
  68:     cached S H D u p = run true S H D u p (fun _ => none) 0 :=
  69:   (run_lower true S H D u p (fun _ => False) (fun _ => none) 0 (by simp)).symm
  70:
  71: #print axioms run_lower
  72: #print axioms direct_fresh
  73: #print axioms direct_cached
  74: end AspisRR.Round146
```

## AspisRR146Suffix.lean

SHA256: 3d4640aaea145aee99b6568fedd83ab08eb62a8310ff82afa4f8c7f7d68751d3

```lean
   1: import AspisRR146Core
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round146.Core
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: open AspisRR.Round142 (Mode replay)
   9: attribute [local instance] Classical.propDecidable
  10: variable {I A O : Type} [DecidableEq I]
  11:
  12: open AspisRR.Round145 (SharedAgree prefix_agrees)
  13:
  14: /-- Any shared answer in the full fresh log is H, including CACHE reads.
  15: The invariant says only that earlier shared honest answers were H. -/
  16: theorem shared_answers (S : I → Prop) (H : I → A)
  17:     (D : Table I A) (u : Nat → A) (p : Code I A O)
  18:     (own : Table I A) (j : Nat)
  19:     (inv : ∀ i a, S i → own i = some a → a = H i) :
  20:     ∀ i a, (i,a) ∈ (fresh S H D u p own j).1 → S i → a = H i := by
  21:   induction p generalizing own j with
  22:   | done o => simp [fresh,run]
  23:   | ask mode x k ih =>
  24:     cases mode with
  25:     | cache =>
  26:       cases hc : own x with
  27:       | none => simp [fresh,run,hc]
  28:       | some b =>
  29:         intro i a hr hs
  30:         simp only [fresh,run,hc,List.mem_cons,Prod.mk.injEq] at hr
  31:         rcases hr with ⟨rfl,rfl⟩ | hr
  32:         · exact inv i a hs hc
  33:         · exact ih b own (j+1) inv i a hr hs
  34:     | renew =>
  35:       let b := if S x then H x else u j
  36:       have inv' : ∀ i a, S i → put own x b i = some a → a = H i := by
  37:         intro i a hs he
  38:         by_cases hi : i = x
  39:         · subst i; simpa [put,b,hs] using he.symm
  40:         · exact inv i a hs (by simpa [put,hi] using he)
  41:       intro i a hr hs
  42:       simp only [fresh,run,Bool.false_eq_true,ite_false,List.mem_cons,Prod.mk.injEq] at hr
  43:       rcases hr with ⟨rfl,rfl⟩ | hr
  44:       · simp [hs]
  45:       · exact ih b _ (j+1) inv' i a hr hs
  46:
  47: private theorem replay_constant (log : List (I × A)) (D : Table I A)
  48:     (i : I) (a : A) (init : D i = none ∨ D i = some a)
  49:     (same : ∀ b, (i,b) ∈ log → b = a) :
  50:     replay D log i = none ∨ replay D log i = some a := by
  51:   induction log generalizing D with
  52:   | nil => exact init
  53:   | cons r log ih =>
  54:     apply ih (put D r.1 r.2)
  55:     · by_cases h : i = r.1
  56:       · right
  57:         have hv := same r.2 (by simp [h])
  58:         simp [put,h,hv]
  59:       · simpa [put,h] using init
  60:     · intro b hb; exact same b (by simp [hb])
  61:
  62: /-- STOP5: replaying the FULL fresh log and the non-shared-only overlay
  63: complete to the same H. No no-Alias or no-PreAny premise is needed. -/
  64: theorem full_log_completion (S : I → Prop) (H : I → A)
  65:     (D : Table I A) (u : Nat → A) (p : Code I A O) :
  66:     complete (Round139.cache (fresh S H D u p (fun _ => none) 0).1) H =
  67:       complete (Round139.freshCache S (fresh S H D u p (fun _ => none) 0).1) H := by
  68:   funext i
  69:   by_cases hs : S i
  70:   · have same := shared_answers S H D u p (fun _ => none) 0 (by simp) i
  71:     have hc := replay_constant (fresh S H D u p (fun _ => none) 0).1
  72:       (fun _ => none) i (H i) (Or.inl rfl) (fun a h => same a h hs)
  73:     change Round139.cache _ i = none ∨ Round139.cache _ i = some (H i) at hc
  74:     rcases hc with hc | hc <;> simp [complete,Round139.freshCache,hs,hc]
  75:   · simp [complete,Round139.freshCache,hs]
  76:
  77: /-- Revised no-PreAny protects non-shared prefix entries. -/
  78: theorem prefix_untouched (S : I → Prop) (H : I → A)
  79:     (D : Table I A) (u : Nat → A) (p : Code I A O) (own : Table I A) (j : Nat)
  80:     (inv : ∀ i, ¬S i → own i ≠ none → D i = none)
  81:     (np : ¬PreAny D S H u p own j) :
  82:     ∀ i a, (i,a) ∈ (fresh S H D u p own j).1 → ¬S i → D i = none := by
  83:   induction p generalizing own j with
  84:   | done o => simp [fresh,run]
  85:   | ask mode x k ih =>
  86:     cases mode with
  87:     | cache =>
  88:       cases hc : own x with
  89:       | none => simp [fresh,run,hc]
  90:       | some b =>
  91:         have np' : ¬PreAny D S H u (k b) own (j+1) := by
  92:           simpa [PreAny,event,hc] using np
  93:         intro i a hr hs
  94:         simp only [fresh,run,hc,List.mem_cons,Prod.mk.injEq] at hr
  95:         rcases hr with ⟨rfl,rfl⟩ | hr
  96:         · exact inv i hs (by simp [hc])
  97:         · exact ih b own (j+1) inv np' i a hr hs
  98:     | renew =>
  99:       have hd : ¬S x → D x = none := by
 100:         intro hs; by_contra h; exact np (by simp [PreAny,event,h,hs])
 101:       let b := if S x then H x else u j
 102:       have np' : ¬PreAny D S H u (k b) (put own x b) (j+1) := by
 103:         exact fun h => np (by simp only [PreAny,event]; exact Or.inr h)
 104:       have inv' : ∀ i, ¬S i → put own x b i ≠ none → D i = none := by
 105:         intro i hs hi
 106:         by_cases hx : i = x
 107:         · simpa [hx] using hd (by simpa [hx] using hs)
 108:         · apply inv i hs; simpa [put,hx] using hi
 109:       intro i a hr hs
 110:       simp only [fresh,run,Bool.false_eq_true,ite_false,List.mem_cons,Prod.mk.injEq] at hr
 111:       rcases hr with ⟨rfl,rfl⟩ | hr
 112:       · exact hd hs
 113:       · exact ih b _ (j+1) inv' np' i a hr hs
 114:
 115: private theorem replay_absent (log : List (I × A)) (D : Table I A)
 116:     (i : I) (absent : ∀ a, (i,a) ∉ log) : replay D log i = D i := by
 117:   induction log generalizing D with
 118:   | nil => rfl
 119:   | cons r log ih =>
 120:     have hn : i ≠ r.1 := by intro h; exact absent r.2 (by simp [h])
 121:     simpa [replay,List.foldl_cons,put,hn] using
 122:       ih (put D r.1 r.2) (fun a h => absent a (by simp [h]))
 123:
 124: /-- Repaired round142 suffix formula. Shared prefix entries are allowed to
 125: be touched because their values already agree with H. -/
 126: theorem suffix_oracle (S : I → Prop) (H : I → A)
 127:     (D : Table I A) (u : Nat → A) (p : Code I A O)
 128:     (agree : SharedAgree S H D)
 129:     (na : ¬Alias S H u p (fun _ => none) 0)
 130:     (np : ¬PreAny D S H u p (fun _ => none) 0) (i : I) :
 131:     complete (replay D (cached S H D u p (fun _ => none) 0).1) H i =
 132:       if D i = none then
 133:         complete (Round139.freshCache S (fresh S H D u p (fun _ => none) 0).1) H i
 134:       else (D i).getD (H i) := by
 135:   rw [hop12_point S H D u p na np]
 136:   by_cases hd : D i = none
 137:   · simp only [hd,ite_true,complete,Round142.replay_overlay,Option.or_none]
 138:     exact congrFun (full_log_completion S H D u p) i
 139:   · by_cases hs : S i
 140:     · have same := shared_answers S H D u p (fun _ => none) 0 (by simp) i
 141:       have init : D i = none ∨ D i = some (H i) := by
 142:         cases he : D i with
 143:         | none => exact Or.inl rfl
 144:         | some a => exact Or.inr (congrArg some (agree i a hs he))
 145:       have hc := replay_constant (fresh S H D u p (fun _ => none) 0).1 D i
 146:         (H i) init (fun a h => same a h hs)
 147:       have dv : (D i).getD (H i) = H i := by
 148:         rcases init with h | h <;> simp [h]
 149:       rcases hc with h | h <;> simp [hd,complete,h,dv]
 150:     · have untouched := prefix_untouched S H D u p (fun _ => none) 0 (by simp) np
 151:       have absent : ∀ a, (i,a) ∉ (fresh S H D u p (fun _ => none) 0).1 :=
 152:         fun a h => hd (untouched i a h hs)
 153:       simp only [hd,ite_false,complete,replay_absent _ D i absent]
 154:
 155: #print axioms prefix_agrees
 156: #print axioms prefix_untouched
 157: #print axioms suffix_oracle
 158: end AspisRR.Round146.Core
```

## AspisRR146Transfer.lean

SHA256: 6413e23d567a4e8c919745eb0a6b13ad4e47cd48b9f6d36a444be94de44dd5c7

```lean
   1: import AspisRR146Suffix
   2: import AspisRR146Bridge
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round146.Core
   7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   8: open AspisV8PairedCommitment
   9: open AspisRR.Round142 (Mode replay)
  10: open AspisRR.Round145 (SharedAgree prefix_agrees)
  11:
  12: attribute [local instance] Classical.propDecidable
  13: variable {I A O R Z : Type} [DecidableEq I]
  14:
  15: /-- Repaired suffix formula: D1 on its domain, completed fresh cache
  16: elsewhere. The full prefix is retained even on the bad branch. -/
  17: def freshGame (S : I → Prop) (H : I → A) (u : Nat → A)
  18:     (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z) :
  19:     CompleteView I A R O Z :=
  20:   let r := eval H pre
  21:   let D := Round139.cache r.1
  22:   let h := fresh S H D u p (fun _ => none) 0
  23:   let K := fun i => if D i = none then complete (Round139.freshCache S h.1) H i
  24:     else (D i).getD (H i)
  25:   (r,h,eval K (post h.2 r.2))
  26:
  27: def Bad (S : I → Prop) (H : I → A) (u : Nat → A)
  28:     (pre : Program I A R) (p : Code I A O) : Prop :=
  29:   Alias S H u p (fun _ => none) 0 ∨
  30:     PreAny (Round139.cache (eval H pre).1) S H u p (fun _ => none) 0
  31:
  32: theorem off_bad (S : I → Prop) (H : I → A) (u : Nat → A)
  33:     (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z)
  34:     (safe : ¬Bad S H u pre p) :
  35:     cachedGame S H u pre p post = freshGame S H u pre p post := by
  36:   have na : ¬Alias S H u p (fun _ => none) 0 := fun h => safe (Or.inl h)
  37:   have np : ¬PreAny (Round139.cache (eval H pre).1) S H u p (fun _ => none) 0 :=
  38:     fun h => safe (Or.inr h)
  39:   have he := hop12_point S H (Round139.cache (eval H pre).1) u p na np
  40:   have hk := funext (suffix_oracle S H (Round139.cache (eval H pre).1) u p
  41:     (prefix_agrees S H pre) na np)
  42:   simp only [cachedGame,freshGame]
  43:   rw [hk,he]
  44:
  45: def score {X : Type} (E : X → Prop) (x : X) : ℚ := if E x then 1 else 0
  46:
  47: private theorem avg_mono {X : Type} [Fintype X] (f g : X → ℚ)
  48:     (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  49:   unfold mean
  50:   exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)
  51:
  52: private theorem avg_add {X : Type} [Fintype X] (f g : X → ℚ) :
  53:     mean (fun x => f x + g x) = mean f + mean g := by
  54:   unfold mean; rw [Finset.sum_add_distrib,add_div]
  55:
  56: /-- Complete-view event transfer. EVERY premise is visible: finite nonempty
  57: answer alphabet, finite addresses, bounded honest program and structural CACHE
  58: validity. ONE union mass, with Alias charged once. No observer coins are used. -/
  59: theorem event_transfer [Fintype I] [Fintype A] [Nonempty A]
  60:     (S : I → Prop) (default : A) (n : Nat)
  61:     (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z)
  62:     (bound : Bounded n p) (valid : Valid p (fun _ => False) 0)
  63:     (E : CompleteView I A R O Z → Prop) :
  64:     mean (fun H => score E (actual H pre p post)) ≤
  65:       mean (fun H => mean (fun u : Fin n → A =>
  66:         score E (freshGame S H (Round141.extend default u) pre p post))) +
  67:       mean (fun H => mean (fun u : Fin n → A =>
  68:         score (fun v => Bad S H (Round141.extend default v) pre p) u)) := by
  69:   rw [hop01 S default n pre p post bound valid]
  70:   have point (H : I → A) (u : Fin n → A) :
  71:       score E (cachedGame S H (Round141.extend default u) pre p post) ≤
  72:         score E (freshGame S H (Round141.extend default u) pre p post) +
  73:           score (fun v => Bad S H (Round141.extend default v) pre p) u := by
  74:     by_cases hb : Bad S H (Round141.extend default u) pre p
  75:     · unfold score; split_ifs <;> norm_num
  76:     · rw [off_bad S H (Round141.extend default u) pre p post hb]
  77:       simp [score,hb]
  78:   have h := avg_mono _ _ (fun H => avg_mono _ _ (point H))
  79:   simpa only [avg_add] using h
  80:
  81: /-- The exact retained-prefix sampling law is unchanged: revised events
  82: occur only in the subsequent comparison. All tests of the full view. -/
  83: theorem retained_sampling [Fintype I] [Fintype A] [Nonempty A]
  84:     (S : I → Prop) (default : A) (n : Nat)
  85:     (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z)
  86:     (bound : Bounded n p) (valid : Valid p (fun _ => False) 0)
  87:     (test : CompleteView I A R O Z → ℚ) :
  88:     mean (fun H => test (actual H pre p post)) =
  89:       mean (fun H => mean (fun u : Fin n → A =>
  90:         test (cachedGame S H (Round141.extend default u) pre p post))) :=
  91:   hop01 S default n pre p post bound valid test
  92:
  93: #print axioms retained_sampling
  94: #print axioms off_bad
  95: #print axioms event_transfer
  96: end AspisRR.Round146.Core
```
