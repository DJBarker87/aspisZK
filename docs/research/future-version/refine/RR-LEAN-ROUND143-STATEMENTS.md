# Round 143 — complete source statements and definitions

Retained-prefix sampling and one-union event transfer; obligation 12 remains open. All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR143Bridge.lean

SHA256: 3c10e7b598a9885fdeef9e0e420a2e589add3199dc77cb98240db3f22f2d9a76

```lean
   1: import AspisRR143Prefix
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round143
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment AspisRR.Round142
   8: attribute [local instance] Classical.propDecidable
   9: variable {I A O R Z : Type} [DecidableEq I]
  10:
  11: def overlay (own D : Table I A) : Table I A := fun i => (own i).or (D i)
  12:
  13: private theorem overlay_put (own D : Table I A) (i : I) (a : A) :
  14:     overlay (put own i a) D = put (overlay own D) i a := by
  15:   funext x; by_cases h : x = i <;> simp [overlay,put,h]
  16:
  17: /-- Exact equivalence of the cache-first sampling implementation and round142.
  18: The invariant states only that prior shared answers equal the baseline. -/
  19: theorem sample_cached (m : Nat → Mode) (S : I → Prop) (H : I → A)
  20:     (D own : Table I A) (u : Nat → A) (p : Program I A O) (j : Nat)
  21:     (shared : ∀ i a, S i → overlay own D i = some a → a = H i) :
  22:     sample m S H (fun t => u (j+t)) p (overlay own D) own j =
  23:       let r := cached m S H D u p own j
  24:       (r,replay (overlay own D) r.1) := by
  25:   induction p generalizing own j with
  26:   | done o => rfl
  27:   | ask i k ih =>
  28:     have shift : (fun t => u (j+(t+1))) = (fun t => u ((j+1)+t)) := by
  29:       funext t; congr 1; omega
  30:     cases hm : m j with
  31:     | cache =>
  32:       cases hc : own i with
  33:       | none => simp [sample,cached,run,hm,hc,replay]
  34:       | some a =>
  35:         have hu : put (overlay own D) i a = overlay own D := by
  36:           funext x; by_cases h : x = i <;> simp [put,overlay,h,hc]
  37:         simpa only [sample,cached,run,hm,hc,shift,replay,List.foldl_cons,hu] using
  38:           congrArg (fun r : View I A (Option O) × Table I A =>
  39:             (((i,a)::r.1.1,r.1.2),r.2)) (ih a own (j+1) shared)
  40:     | renew =>
  41:       let a := (overlay own D i).getD (if S i then H i else u j)
  42:       have answer : a = if S i then H i else ((own i).or (D i)).getD (u j) := by
  43:         by_cases hs : S i
  44:         · cases hc : overlay own D i with
  45:           | none => simp [a,hs,hc]
  46:           | some b => simp [a,hs,hc,shared i b hs hc]
  47:         · simp [a,overlay,hs]
  48:       have inv : ∀ x b, S x → overlay (put own i a) D x = some b → b = H x := by
  49:         intro x b hs hb
  50:         rw [overlay_put] at hb
  51:         by_cases hi : x = i
  52:         · subst x
  53:           have ha : a = H i := by simp [answer,hs]
  54:           simpa [put,ha] using hb.symm
  55:         · exact shared x b hs (by simpa [put,hi] using hb)
  56:       have h := ih a (put own i a) (j+1) inv
  57:       rw [overlay_put] at h
  58:       simp only [sample,cached,run,hm,Nat.add_zero,shift,ite_true,← answer]
  59:       simpa only [replay,List.foldl_cons] using
  60:         congrArg (fun r : View I A (Option O) × Table I A =>
  61:           (((i,a)::r.1.1,r.1.2),r.2)) h
  62:
  63: /-- The observer retains the complete prefix view. The suffix gets the
  64: publication (including failure) and prefix state, and retains its own log. -/
  65: abbrev CompleteView (I A R O Z : Type) :=
  66:   View I A R × View I A (Option O) × View I A Z
  67:
  68: def actual (H : I → A) (pre : Program I A R) (p : Program I A O)
  69:     (post : Option O → R → Program I A Z) : CompleteView I A R O Z :=
  70:   let r := eval H pre
  71:   let h := eval H p
  72:   (r,(h.1,some h.2),eval H (post (some h.2) r.2))
  73:
  74: def cachedGame (m : Nat → Mode) (S : I → Prop) (H : I → A) (u : Nat → A)
  75:     (pre : Program I A R) (p : Program I A O) (post : Option O → R → Program I A Z) :
  76:     CompleteView I A R O Z :=
  77:   let r := eval H pre
  78:   let D := Round139.cache r.1
  79:   let h := cached m S H D u p (fun _ => none) 0
  80:   (r,h,eval (complete (replay D h.1) H) (post h.2 r.2))
  81:
  82: /-- hop01: actual SAME-oracle prefix/honest/suffix equals independent uniform
  83: baseline and honest tape, retaining all prefix answers. No bad-event premise. -/
  84: theorem hop01 [Fintype I] [Fintype A] [Nonempty A]
  85:     (m : Nat → Mode) (S : I → Prop) (default : A) (n : Nat)
  86:     (pre : Program I A R) (p : Program I A O) (post : Option O → R → Program I A Z)
  87:     (bound : Round141.Bounded n p) (valid : Valid m p (fun _ => False) 0)
  88:     (test : CompleteView I A R O Z → ℚ) :
  89:     mean (fun H => test (actual H pre p post)) =
  90:       mean (fun H => mean (fun u : Fin n → A =>
  91:         test (cachedGame m S H (Round141.extend default u) pre p post))) := by
  92:   have law := prefix_expectation m S default n pre p bound (fun _ => none)
  93:     (fun r => test (r.1,r.2.1,eval r.2.2 (post r.2.1.2 r.1.2)))
  94:   have pl (H : I → A) := plain_modes m H p (fun _ => False) (fun _ => none) 0 valid
  95:     (by simp) (by simp)
  96:   simp only [complete_empty,pl] at law
  97:   rw [mean_comm] at law
  98:   refine law.trans (mean_congr fun H => mean_congr fun u => ?_)
  99:   have ec := eager_complete H pre (fun _ => none)
 100:   have ee := eager_eval H pre (fun _ => none)
 101:   have er := eager_replay H pre (fun _ => none)
 102:   have ed : (eager H pre (fun _ => none)).2 = Round139.cache (eval H pre).1 := by
 103:     rw [er,ee]; rfl
 104:   have shared : ∀ i a, S i → overlay (fun _ => none)
 105:       (Round139.cache (eval H pre).1) i = some a → a = H i := by
 106:     intro i a _ ha
 107:     have e := congrFun ec i
 108:     rw [ed] at e
 109:     change Round139.cache (eval H pre).1 i = some a at ha
 110:     simpa [complete,ha] using e
 111:   have sc := sample_cached m S H (Round139.cache (eval H pre).1) (fun _ => none)
 112:     (Round141.extend default u) p 0 shared
 113:   have ov : overlay (fun _ => none) (Round139.cache (eval H pre).1) =
 114:       Round139.cache (eval H pre).1 := by
 115:     funext i; simp [overlay]
 116:   rw [ov] at sc
 117:   simpa only [pipeline,sampledView,ee,ed,complete_empty,Nat.zero_add,
 118:     cachedGame] using congrArg
 119:       (fun r : View I A (Option O) × Table I A =>
 120:         test (eval H pre,r.1,eval (complete r.2 H) (post r.1.2 (eval H pre).2))) sc
 121:
 122: #print axioms sample_cached
 123: #print axioms hop01
 124: end AspisRR.Round143
```

## AspisRR143Evidence.lean

SHA256: b26a04a565d5e0b8d6c1f3864969a78f305c529fbca1c995a7fdb48ad726b599

```lean
   1: import AspisRR143Transfer
   2: import AspisRR142Evidence
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round143.Evidence
   7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   8: open AspisV8PairedCommitment AspisRR.Round142
   9: open AspisRR.Round141.Seeded (A I Pi source leaf parent shared)
  10: open AspisRR.Round142.Evidence (modes honest)
  11: attribute [local instance] Classical.propDecidable
  12:
  13: /-- An adaptive prefix: its second address is chosen by its first answer.
  14: The entire pair of answers is retained. Its first address is an honest source. -/
  15: def pre : Program I A (A × A) :=
  16:   .ask (source 0 0) (fun a => .ask (leaf a) (fun b => .done (a,b)))
  17:
  18: def post (_ : Option Pi) (_ : A × A) : Program I A A :=
  19:   .ask (source 0 0) (fun a => .done a)
  20:
  21: def E (r : CompleteView I A (A × A) Pi A) : Prop :=
  22:   r.1.1.length = 2 ∧ r.2.1.1.length = 6 ∧ r.2.2.1.length = 1 ∧
  23:     r.1.1.getLast? = some (leaf r.1.2.1,r.1.2.2) ∧
  24:     r.2.1.2.map Prod.fst = some r.1.2.1 ∧
  25:     r.2.2.2 = r.1.2.1 ∧
  26:     r.2.2.1.head? = some (source 0 0,r.2.2.2)
  27:
  28: theorem valid : Valid modes (honest 0) (fun _ => False) 0 := by
  29:   simp [Valid,modes,honest]
  30:
  31: theorem bounded : Round141.Bounded 6 (honest 0) := by
  32:   simp [Round141.Bounded,honest]
  33:
  34: theorem actual_point (h : I → A) : E (actual h pre (honest 0) post) := by
  35:   simp [E,actual,pre,post,honest,eval]
  36:
  37: /-- One real-shaped satisfier of the WHOLE conjunction: finite alphabet,
  38: structural CACHE validity, bound, an adaptive prefix and nonempty suffix,
  39: plus exact actual/cached masses for a complete-view test. -/
  40: theorem joint_satisfier :
  41:     Valid modes (honest 0) (fun _ => False) 0 ∧
  42:     Round141.Bounded 6 (honest 0) ∧
  43:     (∀ h, (eval h pre).1.length = 2 ∧ (eval h (post none (0,0))).1.length = 1) ∧
  44:     mean (fun h => score E (actual h pre (honest 0) post)) = 1 ∧
  45:     mean (fun h => mean (fun u : Fin 6 → A =>
  46:       score E (cachedGame modes shared h (Round141.extend 0 u) pre (honest 0) post))) = 1 := by
  47:   have ha : mean (fun h => score E (actual h pre (honest 0) post)) = 1 := by
  48:     simp [score,actual_point,mean_const]
  49:   refine ⟨valid,bounded,?_,ha,?_⟩
  50:   · intro h; simp [pre,post,eval]
  51:   · rw [← hop01 modes shared 0 6 pre (honest 0) post bounded valid]; exact ha
  52:
  53: private theorem fresh_score (h : I → A) (u : Fin 6 → A) :
  54:     score E (freshGame modes shared h (Round141.extend 0 u) pre (honest 0) post) =
  55:       if u 0 = h (source 0 0) then 1 else 0 := by
  56:   by_cases hu : u 0 = u 1 <;>
  57:     simp [hu,score,E,freshGame,pre,post,eval,fresh,run,modes,honest,shared,
  58:     Round139.cache,put,source,leaf,parent,Round141.extend] <;>
  59:     split_ifs <;> simp_all
  60:
  61: theorem bad_point (h : I → A) (u : Nat → A) :
  62:     Bad modes shared h u pre (honest 0) := by
  63:   apply Or.inr
  64:   simp [PreAny,event,pre,eval,honest,modes,Round139.cache,put,source,leaf,parent]
  65:
  66: private theorem uniform_atom (a : A) :
  67:     mean (fun b : A => if b = a then (1:ℚ) else 0) = 1/8 := by
  68:   simp [mean,Fintype.card_fin]
  69:
  70: /-- Exact masses on the SAME joint satisfier: 1 <= 1/8 + 1 = 9/8.
  71: PreAny is certain because the honest source was in the prefix. -/
  72: theorem transfer_masses :
  73:     mean (fun h => score E (actual h pre (honest 0) post)) = 1 ∧
  74:     mean (fun h => mean (fun u : Fin 6 → A =>
  75:       score E (freshGame modes shared h (Round141.extend 0 u) pre (honest 0) post))) = 1/8 ∧
  76:     mean (fun h => mean (fun u : Fin 6 → A =>
  77:       score (fun v => Bad modes shared h (Round141.extend 0 v) pre (honest 0)) u)) = 1 ∧
  78:     (1:ℚ) ≤ 1/8 + 1 := by
  79:   refine ⟨joint_satisfier.2.2.2.1,?_,?_,by norm_num⟩
  80:   · simp_rw [fresh_score]
  81:     have atom (h : I → A) : mean (fun u : Fin 6 → A =>
  82:         if u 0 = h (source 0 0) then (1:ℚ) else 0) = 1/8 := by
  83:       rw [AspisGeneric.mean_vector_succ]
  84:       simp only [Fin.cons_zero,mean_const]
  85:       exact uniform_atom _
  86:     simp only [atom,mean_const]
  87:   · simp [score,bad_point,mean_const]
  88:
  89: /-- This is the actual instantiated corollary, as well as the exact masses. -/
  90: theorem transfer_instance :
  91:     mean (fun h => score E (actual h pre (honest 0) post)) ≤
  92:       mean (fun h => mean (fun u : Fin 6 → A =>
  93:         score E (freshGame modes shared h (Round141.extend 0 u) pre (honest 0) post))) +
  94:       mean (fun h => mean (fun u : Fin 6 → A =>
  95:         score (fun v => Bad modes shared h (Round141.extend 0 v) pre (honest 0)) u)) :=
  96:   event_transfer modes shared 0 6 pre (honest 0) post bounded valid E
  97:
  98: /-- One-bit one-read consistency diagnostic, the exact_hop_34_false shape:
  99: retained baseline read=true and subsequent same read=false has mass zero;
 100: an independent replacement oracle gives mass 1/4. -/
 101: theorem independent_suffix_violator :
 102:     mean (fun h : Unit → Bool =>
 103:       if h () = true ∧ h () = false then (1:ℚ) else 0) = 0 ∧
 104:     mean (fun h : Unit → Bool => mean (fun k : Unit → Bool =>
 105:       if h () = true ∧ k () = false then (1:ℚ) else 0)) = 1/4 := by
 106:   constructor
 107:   · apply (mean_congr (fun h => ?_)).trans (mean_const 0)
 108:     cases h () <;> simp
 109:   · have bit_mean (f : Bool → ℚ) : mean (fun h : Unit → Bool => f (h ())) = mean f := by
 110:       rw [resample_cell ()]
 111:       simp only [Function.update_self,mean_const]
 112:     calc
 113:       _ = mean (fun h : Unit → Bool => mean (fun b : Bool =>
 114:           if h () = true ∧ b = false then (1:ℚ) else 0)) :=
 115:         mean_congr (fun h => bit_mean (fun b => if h () = true ∧ b = false then 1 else 0))
 116:       _ = mean (fun a : Bool => mean (fun b : Bool =>
 117:           if a = true ∧ b = false then (1:ℚ) else 0)) :=
 118:         bit_mean (fun a => mean (fun b : Bool => if a = true ∧ b = false then 1 else 0))
 119:       _ = 1/4 := by norm_num [mean,Fintype.sum_bool,Finset.filter_insert,Finset.filter_singleton]
 120:
 121: /-- Dropping D1 on a prefix-address honest read destroys the exact law:
 122: the actual answers always agree; independent tape answers agree with mass1/2. -/
 123: theorem dropped_prefix_violator :
 124:     mean (fun h : Unit → Bool => if h () = h () then (1:ℚ) else 0) = 1 ∧
 125:     mean (fun h : Unit → Bool => mean (fun a : Bool =>
 126:       if (Round142.cached (fun _ => .renew) (fun _ : Unit => False) h
 127:         (fun _ => none) (fun _ => a)
 128:         (.ask () (fun b => .done b)) (fun _ => none) 0).2 = some (h ())
 129:       then (1:ℚ) else 0)) = 1/2 := by
 130:   constructor
 131:   · simp [mean_const]
 132:   · have inner (h : Unit → Bool) : mean (fun a : Bool =>
 133:         if (Round142.cached (fun _ => .renew) (fun _ : Unit => False) h
 134:           (fun _ => none) (fun _ => a)
 135:           (.ask () (fun b => .done b)) (fun _ => none) 0).2 = some (h ())
 136:         then (1:ℚ) else 0) = 1/2 := by
 137:       cases h () <;> norm_num [cached,run,mean,Fintype.sum_bool]
 138:     simp [inner,mean_const]
 139:
 140: /-- No observer coins occur in event_transfer. If a normalized additive error
 141: 1 is used after an unnormalized observer prefix of weight2, it becomes false.
 142: The homogeneous weighted union inequality itself does not require sum=1. -/
 143: theorem observer_weight_violator :
 144:     (∑ _ : Unit, (2:ℚ)) = 2 ∧
 145:     (∑ _ : Unit, (2:ℚ) * 1) = 2 ∧
 146:     (∑ _ : Unit, (2:ℚ) * 0) = 0 ∧
 147:     ¬ (∑ _ : Unit, (2:ℚ) * 1) ≤ (∑ _ : Unit, (2:ℚ) * 0) + 1 := by
 148:   norm_num
 149:
 150: #print axioms valid
 151: #print axioms bounded
 152: #print axioms actual_point
 153: #print axioms joint_satisfier
 154: #print axioms bad_point
 155: #print axioms transfer_masses
 156: #print axioms transfer_instance
 157: #print axioms independent_suffix_violator
 158: #print axioms dropped_prefix_violator
 159: #print axioms observer_weight_violator
 160: end AspisRR.Round143.Evidence
```

## AspisRR143Prefix.lean

SHA256: 00858b8c9d47f4c73f9813177ce9340a332bb0d9031090ce8a10a9fb2bba0f3f

```lean
   1: import AspisRR143Sampling
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round143
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment AspisRR.Round142
   8: attribute [local instance] Classical.propDecidable
   9: variable {I A O R : Type} [DecidableEq I]
  10:
  11: /-- Baseline prefix with its FULL log, arbitrary output state and full cache. -/
  12: def eager (H : I → A) : Program I A R → Table I A → View I A R × Table I A
  13:   | .done r, D => (([],r),D)
  14:   | .ask i k, D =>
  15:     let a := complete D H i
  16:     let r := eager H (k a) (put D i a)
  17:     (((i,a)::r.1.1,r.1.2),r.2)
  18:
  19: private theorem put_complete (D : Table I A) (H : I → A) (i : I) :
  20:     complete (put D i (complete D H i)) H = complete D H := by
  21:   funext x; by_cases h : x = i <;> simp [complete,put,h]
  22:
  23: theorem eager_complete (H : I → A) (pre : Program I A R) (D : Table I A) :
  24:     complete (eager H pre D).2 H = complete D H := by
  25:   induction pre generalizing D with
  26:   | done _ => rfl
  27:   | ask i k ih => simp only [eager]; rw [ih,put_complete]
  28:
  29: theorem eager_eval (H : I → A) (pre : Program I A R) (D : Table I A) :
  30:     (eager H pre D).1 = eval (complete D H) pre := by
  31:   induction pre generalizing D with
  32:   | done _ => rfl
  33:   | ask i k ih => simp only [eager,eval,ih,put_complete]
  34:
  35: theorem eager_replay (H : I → A) (pre : Program I A R) (D : Table I A) :
  36:     (eager H pre D).2 = replay D (eager H pre D).1.1 := by
  37:   induction pre generalizing D with
  38:   | done _ => rfl
  39:   | ask i k ih => simpa only [eager,replay,List.foldl_cons] using ih _ _
  40:
  41: private theorem eager_congr (H K : I → A) (pre : Program I A R) (D : Table I A)
  42:     (eq : complete D H = complete D K) : eager H pre D = eager K pre D := by
  43:   induction pre generalizing D with
  44:   | done _ => rfl
  45:   | ask i k ih =>
  46:     have he : complete (put D i (complete D K i)) H =
  47:         complete (put D i (complete D K i)) K := by
  48:       rw [← eq,put_complete,eq,put_complete]
  49:     simp only [eager,eq]
  50:     exact congrArg (fun r : View I A R × Table I A =>
  51:       (((i,complete D K i)::r.1.1,r.1.2),r.2)) (ih _ _ he)
  52:
  53: def pipeline (m : Nat → Mode) (S : I → Prop) (pre : Program I A R)
  54:     (p : Program I A O) (D : Table I A) (u : Nat → A) (H : I → A) :=
  55:   let r := eager H pre D
  56:   (r.1,sampledView m S H u p r.2 (fun _ => none) 0)
  57:
  58: private theorem pipeline_congr (m : Nat → Mode) (S : I → Prop)
  59:     (pre : Program I A R) (p : Program I A O) (D : Table I A)
  60:     (u : Nat → A) (H K : I → A) (eq : complete D H = complete D K) :
  61:     pipeline m S pre p D u H = pipeline m S pre p D u K := by
  62:   have he := eager_congr H K pre D eq
  63:   have hf : complete (eager K pre D).2 H = complete (eager K pre D).2 K := by
  64:     rw [← he,eager_complete,he,eager_complete]; exact eq
  65:   simp only [pipeline,he]
  66:   rw [sample_congr m S p _ _ u 0 H K hf]
  67:
  68: /-- Deferred sampling after any adaptive prefix; its entire log and arbitrary
  69: retained state are visible to the test. No prefix budget or freshness premise. -/
  70: theorem prefix_expectation [Fintype I] [Fintype A] [Nonempty A]
  71:     (m : Nat → Mode) (S : I → Prop) (default : A) (n : Nat)
  72:     (pre : Program I A R) (p : Program I A O) (bound : Round141.Bounded n p)
  73:     (D : Table I A)
  74:     (test : View I A R × (View I A (Option O) × (I → A)) → ℚ) :
  75:     mean (fun H => test (eval (complete D H) pre,
  76:       realModes m (complete D H) p (fun _ => none) 0,complete D H)) =
  77:       mean (fun u : Fin n → A => mean (fun H =>
  78:         test (pipeline m S pre p D (Round141.extend default u) H))) := by
  79:   induction pre generalizing D test with
  80:   | done r =>
  81:     exact cached_expectation m S default n p bound D (fun _ => none) 0
  82:       (fun z => test (([],r),z))
  83:   | ask i k ih =>
  84:     cases hd : D i with
  85:     | some a =>
  86:       have hu : put D i a = D := by
  87:         funext x; by_cases h : x = i <;> simp [put,h,hd]
  88:       simpa only [eval,complete,hd,Option.getD_some,pipeline,eager,hu] using
  89:         ih a D (fun z => test (((i,a)::z.1.1,z.1.2),z.2))
  90:     | none =>
  91:       have left : mean (fun H => test (eval (complete D H) (.ask i k),
  92:           realModes m (complete D H) p (fun _ => none) 0,complete D H)) =
  93:           mean (fun a => mean (fun H => test
  94:             (((i,a)::(eval (complete (put D i a) H) (k a)).1,
  95:               (eval (complete (put D i a) H) (k a)).2),
  96:               realModes m (complete (put D i a) H) p (fun _ => none) 0,
  97:               complete (put D i a) H))) := by
  98:         rw [resample_cell i]
  99:         apply mean_congr; intro a
 100:         apply mean_congr; intro H
 101:         rw [complete_resample D H i a hd]
 102:         simp only [eval,complete_put_at]
 103:       rw [left]
 104:       have step (a : A) := ih a (put D i a)
 105:         (fun z => test (((i,a)::z.1.1,z.1.2),z.2))
 106:       simp_rw [step]
 107:       rw [mean_comm (fun a (u : Fin n → A) => _)]
 108:       apply mean_congr; intro u
 109:       symm
 110:       rw [resample_cell i]
 111:       apply mean_congr; intro a
 112:       apply mean_congr; intro H
 113:       have eq : complete (put D i a) (Function.update H i a) =
 114:           complete (put D i a) H := by
 115:         funext x; by_cases h : x = i <;> simp [complete,put,h]
 116:       have pc := pipeline_congr m S (k a) p (put D i a)
 117:         (Round141.extend default u) _ _ eq
 118:       simpa only [pipeline,eager,complete,hd,Option.getD_none,Function.update_self] using
 119:         congrArg (fun z : View I A R × (View I A (Option O) × (I → A)) =>
 120:           test (((i,a)::z.1.1,z.1.2),z.2)) pc
 121:
 122: #print axioms eager_complete
 123: #print axioms eager_eval
 124: #print axioms eager_replay
 125: #print axioms prefix_expectation
 126: end AspisRR.Round143
```

## AspisRR143Sampling.lean

SHA256: d4862e6117aebe3449a077676dd2f673057921400c241bf8da92c8818645c70e

```lean
   1: import AspisRR142Suffix
   2: import AspisV8R19.OracleFiniteSupport
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round143
   7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   8: open AspisV8PairedCommitment AspisGeneric AspisRR.Round142
   9: attribute [local instance] Classical.propDecidable
  10: variable {I A O R : Type} [DecidableEq I]
  11:
  12: /-- Deterministic modes with baseline reads at every RENEW, including prefix
  13: hits. CACHE uses the honest own table and aborts on a miss. -/
  14: def realModes (m : Nat → Mode) (H : I → A) :
  15:     Program I A O → Table I A → Nat → View I A (Option O)
  16:   | .done o, _, _ => ([],some o)
  17:   | .ask i k, own, j => match m j with
  18:     | .cache => match own i with
  19:       | none => ([],none)
  20:       | some a => let r := realModes m H (k a) own (j+1)
  21:                   ((i,a)::r.1,r.2)
  22:     | .renew => let a := H i
  23:                 let r := realModes m H (k a) (put own i a) (j+1)
  24:                 ((i,a)::r.1,r.2)
  25:
  26: /-- A structural sufficient condition: every CACHE input has already occurred
  27: at a RENEW, on every answer branch. No oracle or distribution law is assumed. -/
  28: def Valid (m : Nat → Mode) : Program I A O → (I → Prop) → Nat → Prop
  29:   | .done _, _, _ => True
  30:   | .ask i k, seen, j => match m j with
  31:     | .cache => seen i ∧ ∀ a, Valid m (k a) seen (j+1)
  32:     | .renew => ∀ a, Valid m (k a) (fun x => x = i ∨ seen x) (j+1)
  33:
  34: /-- Generalized cache consistency bridge. In the actual game a prefix hit is
  35: just H i; prefix entries do not make an otherwise invalid CACHE valid. -/
  36: theorem plain_modes (m : Nat → Mode) (H : I → A) (p : Program I A O)
  37:     (seen : I → Prop) (own : Table I A) (j : Nat)
  38:     (valid : Valid m p seen j)
  39:     (dom : ∀ i, seen i → own i ≠ none)
  40:     (consistent : ∀ i a, own i = some a → a = H i) :
  41:     realModes m H p own j = ((eval H p).1,some (eval H p).2) := by
  42:   induction p generalizing seen own j with
  43:   | done o => rfl
  44:   | ask i k ih =>
  45:     cases hm : m j with
  46:     | cache =>
  47:       have hv : seen i ∧ ∀ a, Valid m (k a) seen (j+1) := by
  48:         simpa [Valid,hm] using valid
  49:       cases hc : own i with
  50:       | none => exact False.elim (dom i hv.1 hc)
  51:       | some a =>
  52:         have ha := consistent i a hc
  53:         subst a
  54:         simpa [realModes,eval,hm,hc] using
  55:           congrArg (fun r : View I A (Option O) => ((i,H i)::r.1,r.2))
  56:             (ih (H i) seen own (j+1) (hv.2 _) dom consistent)
  57:     | renew =>
  58:       have hv : ∀ a, Valid m (k a) (fun x => x = i ∨ seen x) (j+1) := by
  59:         simpa [Valid,hm] using valid
  60:       have hd : ∀ x, x = i ∨ seen x → put own i (H i) x ≠ none := by
  61:         intro x hx; rcases hx with rfl | hx
  62:         · simp [put]
  63:         · by_cases h : x = i <;> simp [put,h,dom x hx]
  64:       have hc : ∀ x a, put own i (H i) x = some a → a = H x := by
  65:         intro x a h; by_cases hi : x = i
  66:         · subst x; simpa [put] using h.symm
  67:         · exact consistent x a (by simpa [put,hi] using h)
  68:       simpa [realModes,eval,hm] using
  69:         congrArg (fun r : View I A (Option O) => ((i,H i)::r.1,r.2))
  70:           (ih (H i) _ _ (j+1) (hv _) hd hc)
  71:
  72: /-- Cache-first auxiliary interpreter. It consumes one coordinate on EVERY
  73: successful ask, including shared and CACHE asks, matching round142 exactly.
  74: The final table includes the initial prefix, never only the honest reads. -/
  75: def sample (m : Nat → Mode) (S : I → Prop) (H : I → A) (u : Nat → A) :
  76:     Program I A O → Table I A → Table I A → Nat → View I A (Option O) × Table I A
  77:   | .done o, D, _, _ => (([],some o),D)
  78:   | .ask i k, D, own, j => match m j with
  79:     | .cache => match own i with
  80:       | none => (([],none),D)
  81:       | some a => let r := sample m S H (fun t => u (t+1)) (k a) D own (j+1)
  82:                   (((i,a)::r.1.1,r.1.2),r.2)
  83:     | .renew =>
  84:       let a := (D i).getD (if S i then H i else u 0)
  85:       let r := sample m S H (fun t => u (t+1)) (k a) (put D i a) (put own i a) (j+1)
  86:       (((i,a)::r.1.1,r.1.2),r.2)
  87:
  88: def sampledView (m : Nat → Mode) (S : I → Prop) (H : I → A) (u : Nat → A)
  89:     (p : Program I A O) (D own : Table I A) (j : Nat) :=
  90:   let r := sample m S H u p D own j
  91:   (r.1,complete r.2 H)
  92:
  93: private theorem complete_put (D : Table I A) (H : I → A) (i : I) (a : A) :
  94:     complete (put D i a) H = Function.update (complete D H) i a := by
  95:   funext x; by_cases h : x = i <;> simp [complete,put,h]
  96:
  97: private theorem cached_coordinate (D : Table I A) (H : I → A) (i : I) (a v : A) :
  98:     complete (put D i a) (Function.update H i v) = complete (put D i a) H := by
  99:   funext x; by_cases h : x = i <;> simp [complete,put,h]
 100:
 101: /-- Only the completed cache matters, including for shared reads. -/
 102: theorem sample_congr (m : Nat → Mode) (S : I → Prop) (p : Program I A O)
 103:     (D own : Table I A) (u : Nat → A) (j : Nat) (H K : I → A)
 104:     (eq : complete D H = complete D K) :
 105:     sampledView m S H u p D own j = sampledView m S K u p D own j := by
 106:   induction p generalizing D own u j with
 107:   | done o => exact congrArg (fun f => (([],some o),f)) eq
 108:   | ask i k ih =>
 109:     cases hm : m j with
 110:     | cache =>
 111:       cases hc : own i with
 112:       | none => simpa [sampledView,sample,hm,hc] using
 113:           congrArg (fun f : I → A => ((([],none) : View I A (Option O)),f)) eq
 114:       | some a =>
 115:         simpa [sampledView,sample,hm,hc] using
 116:           congrArg (fun r : View I A (Option O) × (I → A) =>
 117:             (((i,a)::r.1.1,r.1.2),r.2)) (ih a D own _ (j+1) eq)
 118:     | renew =>
 119:       have hb : (D i).getD (if S i then H i else u 0) =
 120:           (D i).getD (if S i then K i else u 0) := by
 121:         cases hc : D i with
 122:         | some a => simp [hc]
 123:         | none =>
 124:           have he := congrFun eq i
 125:           simp only [complete,hc,Option.getD_none] at he
 126:           simp [hc,he]
 127:       have he (a : A) : complete (put D i a) H = complete (put D i a) K := by
 128:         rw [complete_put,complete_put,eq]
 129:       simp only [sampledView,sample,hm,hb]
 130:       exact congrArg (fun r : View I A (Option O) × (I → A) =>
 131:         (((i,(D i).getD (if S i then K i else u 0))::r.1.1,r.1.2),r.2))
 132:         (ih _ _ _ _ (j+1) (he _))
 133:
 134: /-- The new content beyond empty_oracle_law is retention of the final oracle.
 135: resample_cell is reused; no second finite-oracle uniformity proof is made. -/
 136: theorem cached_expectation [Fintype I] [Fintype A] [Nonempty A]
 137:     (m : Nat → Mode) (S : I → Prop) (default : A) (n : Nat)
 138:     (p : Program I A O) (bound : Round141.Bounded n p)
 139:     (D own : Table I A) (j : Nat)
 140:     (test : View I A (Option O) × (I → A) → ℚ) :
 141:     mean (fun H => test (realModes m (complete D H) p own j,complete D H)) =
 142:       mean (fun u : Fin n → A => mean (fun H =>
 143:         test (sampledView m S H (Round141.extend default u) p D own j))) := by
 144:   induction n generalizing p D own j test with
 145:   | zero =>
 146:     cases p with
 147:     | done o => simp [realModes,sampledView,sample,mean_const]
 148:     | ask i k => exact False.elim bound
 149:   | succ n ih =>
 150:     cases p with
 151:     | done o => simp [realModes,sampledView,sample,mean_const]
 152:     | ask i k =>
 153:       rw [mean_vector_succ]
 154:       have tail (u : Fin n → A) (a : A) :
 155:           (fun t => Round141.extend default (Fin.cons a u) (t+1)) = Round141.extend default u := by
 156:         funext t; simp [Round141.extend]
 157:       cases hm : m j with
 158:       | cache =>
 159:         cases hc : own i with
 160:         | none => simp [realModes,sampledView,sample,hm,hc,mean_const]
 161:         | some a =>
 162:           simp only [realModes,sampledView,sample,hm,hc,tail]
 163:           have step := ih (k a) (bound a) D own (j+1)
 164:             (fun r => test (((i,a)::r.1.1,r.1.2),r.2))
 165:           simpa only [sampledView,mean_const] using step
 166:       | renew =>
 167:         cases hd : D i with
 168:         | some a =>
 169:           have hu : put D i a = D := by
 170:             funext x; by_cases h : x = i <;> simp [put,h,hd]
 171:           simp only [realModes,sampledView,sample,hm,complete,hd,Option.getD_some,tail,hu]
 172:           have step := ih (k a) (bound a) D (put own i a) (j+1)
 173:             (fun r => test (((i,a)::r.1.1,r.1.2),r.2))
 174:           simpa only [sampledView,mean_const] using step
 175:         | none =>
 176:           let D' := fun a => put D i a
 177:           have left : mean (fun H => test
 178:               (realModes m (complete D H) (.ask i k) own j,complete D H)) =
 179:               mean (fun a => mean (fun H => test
 180:                 (((i,a)::(realModes m (complete (D' a) H) (k a) (put own i a) (j+1)).1,
 181:                   (realModes m (complete (D' a) H) (k a) (put own i a) (j+1)).2),
 182:                   complete (D' a) H))) := by
 183:             rw [resample_cell i]
 184:             apply mean_congr; intro a
 185:             apply mean_congr; intro H
 186:             rw [complete_resample D H i a hd]
 187:             simp [realModes,hm,complete_put_at,D']
 188:           rw [left]
 189:           have step (a : A) := ih (k a) (bound a) (D' a) (put own i a) (j+1)
 190:             (fun r => test (((i,a)::r.1.1,r.1.2),r.2))
 191:           simp_rw [step]
 192:           simp only [sampledView,sample,hm,hd,Option.getD_none,tail,Round141.extend,Fin.cons_zero,Fin.cons_succ]
 193:           by_cases hs : S i
 194:           · simp only [hs,ite_true,mean_const]
 195:             rw [mean_comm (fun a (u : Fin n → A) => _)]
 196:             apply mean_congr; intro u
 197:             symm
 198:             rw [resample_cell i]
 199:             apply mean_congr; intro a
 200:             apply mean_congr; intro H
 201:             simp only [Function.update_self]
 202:             exact congrArg (fun r : View I A (Option O) × (I → A) =>
 203:               test (((i,a)::r.1.1,r.1.2),r.2))
 204:               (sample_congr m S (k a) (D' a) (put own i a)
 205:                 (Round141.extend default u) (j+1) _ _ (cached_coordinate D H i a a))
 206:           · simp only [hs,ite_false]
 207:             rfl
 208:
 209: #print axioms plain_modes
 210: #print axioms sample_congr
 211: #print axioms cached_expectation
 212: end AspisRR.Round143
```

## AspisRR143Transfer.lean

SHA256: 8738be8b6a75cd4882474dfac154dbb4d6b3d983df45bb489ec0db586c4fc7a1

```lean
   1: import AspisRR143Bridge
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round143
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment AspisRR.Round142
   8: attribute [local instance] Classical.propDecidable
   9: variable {I A O R Z : Type} [DecidableEq I]
  10:
  11: /-- Exactly round142.suffix_oracle: D1 on its domain, completed fresh cache
  12: elsewhere. The full prefix is retained even on the bad branch. -/
  13: def freshGame (m : Nat → Mode) (S : I → Prop) (H : I → A) (u : Nat → A)
  14:     (pre : Program I A R) (p : Program I A O) (post : Option O → R → Program I A Z) :
  15:     CompleteView I A R O Z :=
  16:   let r := eval H pre
  17:   let D := Round139.cache r.1
  18:   let h := fresh m S H D u p (fun _ => none) 0
  19:   let K := fun i => if D i = none then complete (Round139.freshCache S h.1) H i
  20:     else (D i).getD (H i)
  21:   (r,h,eval K (post h.2 r.2))
  22:
  23: def Bad (m : Nat → Mode) (S : I → Prop) (H : I → A) (u : Nat → A)
  24:     (pre : Program I A R) (p : Program I A O) : Prop :=
  25:   Alias m S H u p (fun _ => none) 0 ∨
  26:     PreAny (Round139.cache (eval H pre).1) m S H u p (fun _ => none) 0
  27:
  28: theorem off_bad (m : Nat → Mode) (S : I → Prop) (H : I → A) (u : Nat → A)
  29:     (pre : Program I A R) (p : Program I A O) (post : Option O → R → Program I A Z)
  30:     (safe : ¬Bad m S H u pre p) :
  31:     cachedGame m S H u pre p post = freshGame m S H u pre p post := by
  32:   have na : ¬Alias m S H u p (fun _ => none) 0 := fun h => safe (Or.inl h)
  33:   have np : ¬PreAny (Round139.cache (eval H pre).1) m S H u p (fun _ => none) 0 :=
  34:     fun h => safe (Or.inr h)
  35:   have he := hop12_point m S H (Round139.cache (eval H pre).1) u p na np
  36:   have hk := funext (suffix_oracle m S H (Round139.cache (eval H pre).1) u p na np)
  37:   simp only [cachedGame,freshGame]
  38:   rw [hk,he]
  39:
  40: def score {X : Type} (E : X → Prop) (x : X) : ℚ := if E x then 1 else 0
  41:
  42: private theorem avg_mono {X : Type} [Fintype X] (f g : X → ℚ)
  43:     (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  44:   unfold mean
  45:   exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)
  46:
  47: private theorem avg_add {X : Type} [Fintype X] (f g : X → ℚ) :
  48:     mean (fun x => f x + g x) = mean f + mean g := by
  49:   unfold mean; rw [Finset.sum_add_distrib,add_div]
  50:
  51: /-- Complete-view event transfer. EVERY premise is visible: finite nonempty
  52: answer alphabet, finite addresses, bounded honest program and structural CACHE
  53: validity. ONE union mass, with Alias charged once. No observer coins are used. -/
  54: theorem event_transfer [Fintype I] [Fintype A] [Nonempty A]
  55:     (m : Nat → Mode) (S : I → Prop) (default : A) (n : Nat)
  56:     (pre : Program I A R) (p : Program I A O) (post : Option O → R → Program I A Z)
  57:     (bound : Round141.Bounded n p) (valid : Valid m p (fun _ => False) 0)
  58:     (E : CompleteView I A R O Z → Prop) :
  59:     mean (fun H => score E (actual H pre p post)) ≤
  60:       mean (fun H => mean (fun u : Fin n → A =>
  61:         score E (freshGame m S H (Round141.extend default u) pre p post))) +
  62:       mean (fun H => mean (fun u : Fin n → A =>
  63:         score (fun v => Bad m S H (Round141.extend default v) pre p) u)) := by
  64:   rw [hop01 m S default n pre p post bound valid]
  65:   have point (H : I → A) (u : Fin n → A) :
  66:       score E (cachedGame m S H (Round141.extend default u) pre p post) ≤
  67:         score E (freshGame m S H (Round141.extend default u) pre p post) +
  68:           score (fun v => Bad m S H (Round141.extend default v) pre p) u := by
  69:     by_cases hb : Bad m S H (Round141.extend default u) pre p
  70:     · unfold score; split_ifs <;> norm_num
  71:     · rw [off_bad m S H (Round141.extend default u) pre p post hb]
  72:       simp [score,hb]
  73:   have h := avg_mono _ _ (fun H => avg_mono _ _ (point H))
  74:   simpa only [avg_add] using h
  75:
  76: #print axioms off_bad
  77: #print axioms event_transfer
  78: end AspisRR.Round143
```

## AspisRR143Validity.lean

SHA256: 48c7e3ef9cf25815f3e41fbe5aa6c2134b2713bd9174a1f545ace7757af0abf3

```lean
   1: import AspisRR143Bridge
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round143
   6: open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment AspisRR.Round142
   7: attribute [local instance] Classical.propDecidable
   8: variable {I A O : Type} [DecidableEq I]
   9:
  10: /-- The sufficient condition actually rules out CACHE misses for BOTH
  11: interpreters, for every baseline, initial prefix table and tape. -/
  12: theorem valid_success (memo : Bool) (m : Nat → Mode) (S : I → Prop)
  13:     (H : I → A) (D : Table I A) (u : Nat → A) (p : Program I A O)
  14:     (seen : I → Prop) (own : Table I A) (j : Nat)
  15:     (valid : Valid m p seen j) (dom : ∀ i, seen i → own i ≠ none) :
  16:     (run memo m S H D u p own j).2 ≠ none := by
  17:   induction p generalizing seen own j with
  18:   | done o => simp [run]
  19:   | ask i k ih =>
  20:     cases hm : m j with
  21:     | cache =>
  22:       have hv : seen i ∧ ∀ a, Valid m (k a) seen (j+1) := by simpa [Valid,hm] using valid
  23:       cases hc : own i with
  24:       | none => exact False.elim (dom i hv.1 hc)
  25:       | some a => simpa [run,hm,hc] using ih a seen own (j+1) (hv.2 a) dom
  26:     | renew =>
  27:       have hv : ∀ a, Valid m (k a) (fun x => x = i ∨ seen x) (j+1) := by
  28:         simpa [Valid,hm] using valid
  29:       have hd (a : A) : ∀ x, x = i ∨ seen x → put own i a x ≠ none := by
  30:         intro x hx; rcases hx with rfl | hx
  31:         · simp [put]
  32:         · by_cases h : x = i <;> simp [put,h,dom x hx]
  33:       simpa only [run,hm] using ih _ _ _ (j+1) (hv _) (hd _)
  34:
  35: #print axioms valid_success
  36: end AspisRR.Round143
```
