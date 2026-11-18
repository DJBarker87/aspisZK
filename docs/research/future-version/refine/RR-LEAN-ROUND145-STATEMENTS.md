# Round 145 — complete source statements and definitions

Revised non-shared events, shared-consistent suffix, and retained sampling transfer; obligation 12 remains open. All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR145Coupling.lean

SHA256: 313d05b24f48b5d933eea447aa9a45093b95fc610f626404a330095b8744a63e

```lean
   1: import AspisRR143Validity
   2: import AspisRR144SharedObstruction
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round145
   7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   8: open AspisV8PairedCommitment
   9: open AspisRR.Round142 (Mode fresh cached run replay)
  10: attribute [local instance] Classical.propDecidable
  11: variable {I A O : Type} [DecidableEq I]
  12:
  13: /-- Revised events on the unchanged RENEW/CACHE interpreter. Only non-shared
  14: RENEW asks raise either event. CACHE remains read-own-or-fail. -/
  15: def event (test : Table I A → I → Prop) (m : Nat → Mode)
  16:     (S : I → Prop) (H : I → A) (u : Nat → A) :
  17:     Program I A O → Table I A → Nat → Prop
  18:   | .done _, _, _ => False
  19:   | .ask i k, own, j =>
  20:     match m j with
  21:     | .cache => match own i with
  22:       | none => False
  23:       | some a => event test m S H u (k a) own (j+1)
  24:     | .renew => (¬S i ∧ test own i) ∨ event test m S H u
  25:         (k (if S i then H i else u j))
  26:         (put own i (if S i then H i else u j)) (j+1)
  27:
  28: def Alias := @event I A O _ (fun own i => own i ≠ none)
  29: def PreAny (D : Table I A) := @event I A O _ (fun _ i => D i ≠ none)
  30:
  31: /-- Generalized common-space induction; the two premises are exactly the
  32: no-Alias and no-PreAny branches, with an arbitrary prior honest cache. -/
  33: theorem cached_fresh_safe (m : Nat → Mode)
  34:     (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
  35:     (p : Program I A O) (own : Table I A) (j : Nat)
  36:     (na : ¬Alias m shared H u p own j)
  37:     (np : ¬PreAny D m shared H u p own j) :
  38:     cached m shared H D u p own j = fresh m shared H D u p own j := by
  39:   induction p generalizing own j with
  40:   | done o => rfl
  41:   | ask i k ih =>
  42:     cases hm : m j with
  43:     | cache =>
  44:       cases hc : own i with
  45:       | none => simp [cached,fresh,run,hm,hc]
  46:       | some a =>
  47:         have ha : ¬Alias m shared H u (k a) own (j+1) := by
  48:           simpa [Alias,event,hm,hc] using na
  49:         have hp : ¬PreAny D m shared H u (k a) own (j+1) := by
  50:           simpa [PreAny,event,hm,hc] using np
  51:         simp only [cached,fresh,run,hm,hc]
  52:         exact congrArg (fun r : View I A (Option O) => ((i,a)::r.1,r.2))
  53:           (ih a own (j+1) ha hp)
  54:     | renew =>
  55:       have ho : ¬shared i → own i = none := by
  56:         intro hs; by_contra h; exact na (by simp [Alias,event,hm,h,hs])
  57:       have hd : ¬shared i → D i = none := by
  58:         intro hs; by_contra h; exact np (by simp [PreAny,event,hm,h,hs])
  59:       have ha : ¬Alias m shared H u
  60:           (k (if shared i then H i else u j))
  61:           (put own i (if shared i then H i else u j)) (j+1) := by
  62:         exact fun h => na (by simp only [Alias,event,hm]; exact Or.inr h)
  63:       have hp : ¬PreAny D m shared H u
  64:           (k (if shared i then H i else u j))
  65:           (put own i (if shared i then H i else u j)) (j+1) := by
  66:         exact fun h => np (by simp only [PreAny,event,hm]; exact Or.inr h)
  67:       have ans : (if shared i then H i else ((own i).or (D i)).getD (u j)) =
  68:           (if shared i then H i else u j) := by
  69:         by_cases hs : shared i
  70:         · simp [hs]
  71:         · simp [hs,ho hs,hd hs]
  72:       simpa only [cached,fresh,run,hm,Bool.false_eq_true,ite_true,ite_false,ans] using
  73:         congrArg (fun r : View I A (Option O) =>
  74:           ((i,if shared i then H i else u j)::r.1,r.2))
  75:           (ih _ _ (j+1) ha hp)
  76:
  77: theorem hop12_point (m : Nat → Mode)
  78:     (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
  79:     (p : Program I A O)
  80:     (na : ¬Alias m shared H u p (fun _ => none) 0)
  81:     (np : ¬PreAny D m shared H u p (fun _ => none) 0) :
  82:     cached m shared H D u p (fun _ => none) 0 =
  83:       fresh m shared H D u p (fun _ => none) 0 :=
  84:   cached_fresh_safe m shared H D u p _ 0 na np
  85:
  86: #print axioms cached_fresh_safe
  87: #print axioms hop12_point
  88: end AspisRR.Round145
```

## AspisRR145Evidence.lean

SHA256: 03fc6b20c169e2741860cca9966cd8872f839c18d5931a1230d17344381db518

```lean
   1: import AspisRR145Transfer
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round145.Evidence
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: open AspisRR.Round142 (Mode fresh cached run replay)
   9: open AspisRR.Round143 (CompleteView actual cachedGame Valid)
  10: open AspisRR.Round141.Seeded (A I Pi source leaf parent)
  11: attribute [local instance] Classical.propDecidable
  12:
  13: /-- The added shared read is present in BOTH prefix and honest program. -/
  14: def shared (i : I) : Prop := i = source 1 7
  15: def modes (j : Nat) : Mode := if j = 5 then .cache else .renew
  16:
  17: def honest : Program I A Pi :=
  18:   .ask (source 1 7) (fun _ =>
  19:   .ask (source 0 0) (fun l0 => .ask (source 1 0) (fun l1 =>
  20:     .ask (leaf l0) (fun a => .ask (leaf l1) (fun b =>
  21:       .ask (leaf l0) (fun _ =>
  22:         .ask (parent a b) (fun root => .done (l0,a,root))))))))
  23:
  24: def pre : Program I A (A × A × A) :=
  25:   .ask (source 1 7) (fun s => .ask (source 0 7) (fun a =>
  26:     .ask (leaf a) (fun b => .done (s,a,b))))
  27:
  28: def post (_ : Option Pi) (_ : A × A × A) : Program I A A :=
  29:   .ask (source 0 7) (fun a => .done a)
  30:
  31: /-- Complete-view predicate: logs, retained prefix answers, the shared
  32: answer, the honest publication, and suffix answer/log all participate. -/
  33: def E (r : CompleteView I A (A × A × A) Pi A) : Prop :=
  34:   r.1.1.length = 3 ∧ r.2.1.1.length = 7 ∧ r.2.2.1.length = 1 ∧
  35:     r.1.1.getLast? = some (leaf r.1.2.2.1,r.1.2.2.2) ∧
  36:     r.2.1.1.head? = some (source 1 7,r.1.2.1) ∧
  37:     r.2.1.2.map Prod.fst = some 0 ∧
  38:     r.2.2.2 = r.1.2.2.1 ∧
  39:     r.2.2.1.head? = some (source 0 7,r.2.2.2)
  40:
  41: theorem valid : Valid modes honest (fun _ => False) 0 := by
  42:   simp [Valid,modes,honest]
  43:
  44: theorem bounded : Round141.Bounded 7 honest := by
  45:   simp [Round141.Bounded,honest]
  46:
  47: theorem actual_score (h : I → A) :
  48:     score E (actual h pre honest post) = if h (source 0 0) = 0 then 1 else 0 := by
  49:   simp [score,E,actual,pre,post,honest,eval]
  50:
  51: theorem fresh_score (h : I → A) (u : Fin 7 → A) :
  52:     score E (freshGame modes shared h (Round141.extend 0 u) pre honest post) =
  53:       if u 1 = 0 then 1 else 0 := by
  54:   by_cases hu : u 1 = u 2 <;>
  55:     simp [hu,score,E,freshGame,pre,post,eval,fresh,run,modes,honest,shared,
  56:       Round139.cache,put,source,leaf,parent,Round141.extend]
  57:
  58: theorem bad_formula (h : I → A) (u : Fin 7 → A) :
  59:     Bad modes shared h (Round141.extend 0 u) pre honest ↔
  60:       u 1 = u 2 ∨ u 1 = h (source 0 7) ∨ u 2 = h (source 0 7) := by
  61:   simp [Bad,Alias,PreAny,event,pre,eval,honest,modes,shared,
  62:     Round139.cache,put,source,leaf,parent,Round141.extend]
  63:   aesop
  64:
  65: private theorem uniform_atom (a : A) :
  66:     mean (fun b : A => if b = a then (1:ℚ) else 0) = 1/8 := by
  67:   simp [mean,Fintype.card_fin]
  68:
  69: /-- Tiny 8-by-8 finite check after symbolic reduction of the seven-slot run;
  70: no table or recurrence is enumerated. -/
  71: private theorem bad_two (c : A) :
  72:     mean (fun a : A => mean (fun b : A =>
  73:       if a = b ∨ a = c ∨ b = c then (1:ℚ) else 0)) = 11/32 := by
  74:   simp only [mean,Fin.sum_univ_succ]
  75:   fin_cases c <;> norm_num
  76:
  77: theorem actual_mass : mean (fun h => score E (actual h pre honest post)) = 1/8 := by
  78:   simp_rw [actual_score]
  79:   rw [resample_cell (source 0 0)]
  80:   simp only [Function.update_self,mean_const]
  81:   exact uniform_atom 0
  82:
  83: theorem fresh_mass :
  84:     mean (fun h => mean (fun u : Fin 7 → A =>
  85:       score E (freshGame modes shared h (Round141.extend 0 u) pre honest post))) = 1/8 := by
  86:   simp_rw [fresh_score]
  87:   have inner : mean (fun u : Fin 7 → A => if u 1 = 0 then (1:ℚ) else 0) = 1/8 := by
  88:     rw [AspisGeneric.mean_vector_succ]
  89:     change mean (fun _ : A => mean (fun v : Fin 6 → A =>
  90:       if v 0 = 0 then (1:ℚ) else 0)) = 1/8
  91:     rw [mean_const,AspisGeneric.mean_vector_succ]
  92:     simp only [Fin.cons_zero,mean_const]
  93:     exact uniform_atom 0
  94:   simp only [inner,mean_const]
  95:
  96: theorem bad_mass :
  97:     mean (fun h => mean (fun u : Fin 7 → A =>
  98:       score (fun v => Bad modes shared h (Round141.extend 0 v) pre honest) u)) = 11/32 := by
  99:   simp only [score,bad_formula]
 100:   have inner (h : I → A) : mean (fun u : Fin 7 → A =>
 101:       if u 1 = u 2 ∨ u 1 = h (source 0 7) ∨ u 2 = h (source 0 7)
 102:       then (1:ℚ) else 0) = 11/32 := by
 103:     rw [AspisGeneric.mean_vector_succ]
 104:     change mean (fun _ : A => mean (fun v : Fin 6 → A =>
 105:       if v 0 = v 1 ∨ v 0 = h (source 0 7) ∨ v 1 = h (source 0 7)
 106:       then (1:ℚ) else 0)) = 11/32
 107:     rw [mean_const,AspisGeneric.mean_vector_succ]
 108:     change mean (fun a : A => mean (fun v : Fin 5 → A =>
 109:       if a = v 0 ∨ a = h (source 0 7) ∨ v 0 = h (source 0 7)
 110:       then (1:ℚ) else 0)) = 11/32
 111:     conv_lhs => arg 1; ext a; rw [AspisGeneric.mean_vector_succ]
 112:     change mean (fun a : A => mean (fun b : A => mean (fun _ : Fin 4 → A =>
 113:       if a = b ∨ a = h (source 0 7) ∨ b = h (source 0 7)
 114:       then (1:ℚ) else 0))) = 11/32
 115:     simp only [mean_const]
 116:     exact bad_two _
 117:   simp only [inner,mean_const]
 118:
 119: /-- WHOLE conjunction for the completed (1)/(4) RENEW/CACHE special case.
 120: The adaptive prefix retains three answers, CACHE follows its own RENEW,
 121: and one shared address is actually asked by both prefix and honest code.
 122: Exact law: 1/8=1/8. Corollary: 1/8 <= 1/8+11/32=15/32, Bad<1. -/
 123: theorem joint_satisfier :
 124:     Valid modes honest (fun _ => False) 0 ∧ Round141.Bounded 7 honest ∧
 125:     (∀ h, SharedAgree shared h (Round139.cache (eval h pre).1)) ∧
 126:     (∀ h, (eval h pre).1.head? = some (source 1 7,h (source 1 7)) ∧
 127:       (eval h honest).1.head? = some (source 1 7,h (source 1 7))) ∧
 128:     mean (fun h => score E (actual h pre honest post)) = 1/8 ∧
 129:     mean (fun h => mean (fun u : Fin 7 → A =>
 130:       score E (cachedGame modes shared h (Round141.extend 0 u) pre honest post))) = 1/8 ∧
 131:     mean (fun h => mean (fun u : Fin 7 → A =>
 132:       score E (freshGame modes shared h (Round141.extend 0 u) pre honest post))) = 1/8 ∧
 133:     mean (fun h => mean (fun u : Fin 7 → A =>
 134:       score (fun v => Bad modes shared h (Round141.extend 0 v) pre honest) u)) = 11/32 ∧
 135:     (11/32:ℚ) < 1 ∧ (1/8:ℚ) ≤ 1/8+11/32 := by
 136:   refine ⟨valid,bounded,fun h => prefix_agrees shared h pre,?_,actual_mass,?_,
 137:     fresh_mass,bad_mass,by norm_num,by norm_num⟩
 138:   · intro h; simp [eval,pre,honest]
 139:   · rw [← retained_sampling modes shared 0 7 pre honest post bounded valid]
 140:     exact actual_mass
 141:
 142: theorem transfer_instance :
 143:     mean (fun h => score E (actual h pre honest post)) ≤
 144:       mean (fun h => mean (fun u : Fin 7 → A =>
 145:         score E (freshGame modes shared h (Round141.extend 0 u) pre honest post))) +
 146:       mean (fun h => mean (fun u : Fin 7 → A =>
 147:         score (fun v => Bad modes shared h (Round141.extend 0 v) pre honest) u)) :=
 148:   event_transfer modes shared 0 7 pre honest post bounded valid E
 149:
 150: /-- Preserve the two round144 fixtures verbatim by application. Old Bad1,
 151: new Bad0 for a genuine shared prefix; arbitrary-D obstruction remains. -/
 152: theorem shared_witness :
 153:     mean (fun base : Unit → Bool => mean (fun u : Fin 1 → Bool =>
 154:       if Round142.PreAny (Round139.cache (eval base Round144.Shared.ask).1)
 155:         Round144.Shared.modes Round144.Shared.shared base (Round141.extend false u)
 156:         Round144.Shared.ask (fun _ => none) 0 then (1:ℚ) else 0)) = 1 ∧
 157:     mean (fun base : Unit → Bool => mean (fun u : Fin 1 → Bool =>
 158:       if Bad Round144.Shared.modes Round144.Shared.shared base (Round141.extend false u)
 159:         Round144.Shared.ask Round144.Shared.ask then (1:ℚ) else 0)) = 0 := by
 160:   constructor <;> simp [Bad,Alias,PreAny,event,Round142.PreAny,Round142.event,
 161:     Round144.Shared.modes,Round144.Shared.shared,Round144.Shared.ask,
 162:     Round139.cache,eval,put,mean_const]
 163: theorem shared_interpreters (base : Unit → Bool) (u : Nat → Bool) :
 164:     let d := Round139.cache (eval base Round144.Shared.ask).1
 165:     cached Round144.Shared.modes Round144.Shared.shared base d u Round144.Shared.ask
 166:       (fun _ => none) 0 =
 167:     fresh Round144.Shared.modes Round144.Shared.shared base d u Round144.Shared.ask
 168:       (fun _ => none) 0 := (Round144.Shared.genuine_prefix_point base u).2.2.1
 169: -- The unchanged arbitrary-prefix obstruction is cited in the record;
 170: -- its source and receipt remain the accepted round144 artifacts.
 171:
 172: theorem round140_collision :
 173:     Alias (fun _ => .renew) Round140.shared Round140.H (Round140.tape 0)
 174:       Round140.honest (fun _ => none) 0 := Round144.round140_collision
 175:
 176:
 177:
 178: #print axioms valid
 179: #print axioms bounded
 180: #print axioms actual_score
 181: #print axioms fresh_score
 182: #print axioms bad_formula
 183: #print axioms actual_mass
 184: #print axioms fresh_mass
 185: #print axioms bad_mass
 186: #print axioms joint_satisfier
 187: #print axioms transfer_instance
 188: #print axioms shared_witness
 189: #print axioms shared_interpreters
 190: #print axioms round140_collision
 191: #print axioms Round144.round143_violators
 192: end AspisRR.Round145.Evidence
```

## AspisRR145Suffix.lean

SHA256: b1b8f56ea3374a55b63282daaa1e45fad9c919b31077e8af70e696e78af93726

```lean
   1: import AspisRR145Coupling
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round145
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: open AspisRR.Round142 (Mode fresh cached run replay)
   9: attribute [local instance] Classical.propDecidable
  10: variable {I A O : Type} [DecidableEq I]
  11:
  12: /-- Structural prefix condition used by the suffix theorem: agreement only
  13: on shared entries. Non-shared entries remain arbitrary. -/
  14: def SharedAgree (S : I → Prop) (H : I → A) (D : Table I A) : Prop :=
  15:   ∀ i a, S i → D i = some a → a = H i
  16:
  17: /-- Any actual adaptive prefix cache agrees on ALL entries; in particular it
  18: satisfies SharedAgree for every shared set. Uses round143's eager lemmas. -/
  19: theorem prefix_agrees {R : Type} (S : I → Prop) (H : I → A)
  20:     (pre : Program I A R) : SharedAgree S H (Round139.cache (eval H pre).1) := by
  21:   have ec := Round143.eager_complete H pre (fun _ => none)
  22:   have ee := Round143.eager_eval H pre (fun _ => none)
  23:   have er := Round143.eager_replay H pre (fun _ => none)
  24:   have ed : (Round143.eager H pre (fun _ => none)).2 = Round139.cache (eval H pre).1 := by
  25:     rw [er,ee]; rfl
  26:   intro i a _ ha
  27:   have e := congrFun ec i
  28:   rw [ed] at e
  29:   simpa [complete,ha] using e
  30:
  31: private theorem replay_constant (log : List (I × A)) (D : Table I A)
  32:     (i : I) (a : A) (init : D i = none ∨ D i = some a)
  33:     (same : ∀ b, (i,b) ∈ log → b = a) :
  34:     replay D log i = none ∨ replay D log i = some a := by
  35:   induction log generalizing D with
  36:   | nil => exact init
  37:   | cons r log ih =>
  38:     apply ih (put D r.1 r.2)
  39:     · by_cases h : i = r.1
  40:       · right
  41:         have hv := same r.2 (by simp [h])
  42:         simp [put,h,hv]
  43:       · simpa [put,h] using init
  44:     · intro b hb; exact same b (by simp [hb])
  45:
  46: /-- Revised no-PreAny protects non-shared prefix entries. -/
  47: theorem prefix_untouched (m : Nat → Mode) (S : I → Prop) (H : I → A)
  48:     (D : Table I A) (u : Nat → A) (p : Program I A O) (own : Table I A) (j : Nat)
  49:     (inv : ∀ i, ¬S i → own i ≠ none → D i = none)
  50:     (np : ¬PreAny D m S H u p own j) :
  51:     ∀ i a, (i,a) ∈ (fresh m S H D u p own j).1 → ¬S i → D i = none := by
  52:   induction p generalizing own j with
  53:   | done o => simp [fresh,run]
  54:   | ask x k ih =>
  55:     cases hm : m j with
  56:     | cache =>
  57:       cases hc : own x with
  58:       | none => simp [fresh,run,hm,hc]
  59:       | some b =>
  60:         have np' : ¬PreAny D m S H u (k b) own (j+1) := by
  61:           simpa [PreAny,event,hm,hc] using np
  62:         intro i a hr hs
  63:         simp only [fresh,run,hm,hc,List.mem_cons,Prod.mk.injEq] at hr
  64:         rcases hr with ⟨rfl,rfl⟩ | hr
  65:         · exact inv i hs (by simp [hc])
  66:         · exact ih b own (j+1) inv np' i a hr hs
  67:     | renew =>
  68:       have hd : ¬S x → D x = none := by
  69:         intro hs; by_contra h; exact np (by simp [PreAny,event,hm,h,hs])
  70:       let b := if S x then H x else u j
  71:       have np' : ¬PreAny D m S H u (k b) (put own x b) (j+1) := by
  72:         exact fun h => np (by simp only [PreAny,event,hm]; exact Or.inr h)
  73:       have inv' : ∀ i, ¬S i → put own x b i ≠ none → D i = none := by
  74:         intro i hs hi
  75:         by_cases hx : i = x
  76:         · simpa [hx] using hd (by simpa [hx] using hs)
  77:         · apply inv i hs; simpa [put,hx] using hi
  78:       intro i a hr hs
  79:       simp only [fresh,run,hm,Bool.false_eq_true,ite_false,List.mem_cons,Prod.mk.injEq] at hr
  80:       rcases hr with ⟨rfl,rfl⟩ | hr
  81:       · exact hd hs
  82:       · exact ih b _ (j+1) inv' np' i a hr hs
  83:
  84: private theorem replay_absent (log : List (I × A)) (D : Table I A)
  85:     (i : I) (absent : ∀ a, (i,a) ∉ log) : replay D log i = D i := by
  86:   induction log generalizing D with
  87:   | nil => rfl
  88:   | cons r log ih =>
  89:     have hn : i ≠ r.1 := by intro h; exact absent r.2 (by simp [h])
  90:     simpa [replay,List.foldl_cons,put,hn] using
  91:       ih (put D r.1 r.2) (fun a h => absent a (by simp [h]))
  92:
  93: /-- Repaired round142 suffix formula. Shared prefix entries are allowed to
  94: be touched because their values already agree with H. -/
  95: theorem suffix_oracle (m : Nat → Mode) (S : I → Prop) (H : I → A)
  96:     (D : Table I A) (u : Nat → A) (p : Program I A O)
  97:     (agree : SharedAgree S H D)
  98:     (na : ¬Alias m S H u p (fun _ => none) 0)
  99:     (np : ¬PreAny D m S H u p (fun _ => none) 0) (i : I) :
 100:     complete (replay D (cached m S H D u p (fun _ => none) 0).1) H i =
 101:       if D i = none then
 102:         complete (Round139.freshCache S (fresh m S H D u p (fun _ => none) 0).1) H i
 103:       else (D i).getD (H i) := by
 104:   rw [hop12_point m S H D u p na np]
 105:   by_cases hd : D i = none
 106:   · simp only [hd,ite_true,complete,Round142.replay_overlay,Option.or_none]
 107:     exact congrFun (Round142.full_log_completion m S H D u p) i
 108:   · by_cases hs : S i
 109:     · have same := Round142.shared_answers m S H D u p (fun _ => none) 0 (by simp) i
 110:       have init : D i = none ∨ D i = some (H i) := by
 111:         cases he : D i with
 112:         | none => exact Or.inl rfl
 113:         | some a => exact Or.inr (congrArg some (agree i a hs he))
 114:       have hc := replay_constant (fresh m S H D u p (fun _ => none) 0).1 D i
 115:         (H i) init (fun a h => same a h hs)
 116:       have dv : (D i).getD (H i) = H i := by
 117:         rcases init with h | h <;> simp [h]
 118:       rcases hc with h | h <;> simp [hd,complete,h,dv]
 119:     · have untouched := prefix_untouched m S H D u p (fun _ => none) 0 (by simp) np
 120:       have absent : ∀ a, (i,a) ∉ (fresh m S H D u p (fun _ => none) 0).1 :=
 121:         fun a h => hd (untouched i a h hs)
 122:       simp only [hd,ite_false,complete,replay_absent _ D i absent]
 123:
 124: #print axioms prefix_agrees
 125: #print axioms prefix_untouched
 126: #print axioms suffix_oracle
 127: end AspisRR.Round145
```

## AspisRR145Transfer.lean

SHA256: 67b37045d00c00827144629da0ce27c8d34ecb4bcbb99be111b701b4c6433441

```lean
   1: import AspisRR145Suffix
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round145
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: open AspisRR.Round142 (Mode fresh cached run replay)
   9: open AspisRR.Round143 (CompleteView actual cachedGame Valid plain_modes hop01)
  10: attribute [local instance] Classical.propDecidable
  11: variable {I A O R Z : Type} [DecidableEq I]
  12:
  13: /-- Repaired suffix formula: D1 on its domain, completed fresh cache
  14: elsewhere. The full prefix is retained even on the bad branch. -/
  15: def freshGame (m : Nat → Mode) (S : I → Prop) (H : I → A) (u : Nat → A)
  16:     (pre : Program I A R) (p : Program I A O) (post : Option O → R → Program I A Z) :
  17:     CompleteView I A R O Z :=
  18:   let r := eval H pre
  19:   let D := Round139.cache r.1
  20:   let h := fresh m S H D u p (fun _ => none) 0
  21:   let K := fun i => if D i = none then complete (Round139.freshCache S h.1) H i
  22:     else (D i).getD (H i)
  23:   (r,h,eval K (post h.2 r.2))
  24:
  25: def Bad (m : Nat → Mode) (S : I → Prop) (H : I → A) (u : Nat → A)
  26:     (pre : Program I A R) (p : Program I A O) : Prop :=
  27:   Alias m S H u p (fun _ => none) 0 ∨
  28:     PreAny (Round139.cache (eval H pre).1) m S H u p (fun _ => none) 0
  29:
  30: theorem off_bad (m : Nat → Mode) (S : I → Prop) (H : I → A) (u : Nat → A)
  31:     (pre : Program I A R) (p : Program I A O) (post : Option O → R → Program I A Z)
  32:     (safe : ¬Bad m S H u pre p) :
  33:     cachedGame m S H u pre p post = freshGame m S H u pre p post := by
  34:   have na : ¬Alias m S H u p (fun _ => none) 0 := fun h => safe (Or.inl h)
  35:   have np : ¬PreAny (Round139.cache (eval H pre).1) m S H u p (fun _ => none) 0 :=
  36:     fun h => safe (Or.inr h)
  37:   have he := hop12_point m S H (Round139.cache (eval H pre).1) u p na np
  38:   have hk := funext (suffix_oracle m S H (Round139.cache (eval H pre).1) u p
  39:     (prefix_agrees S H pre) na np)
  40:   simp only [cachedGame,freshGame]
  41:   rw [hk,he]
  42:
  43: def score {X : Type} (E : X → Prop) (x : X) : ℚ := if E x then 1 else 0
  44:
  45: private theorem avg_mono {X : Type} [Fintype X] (f g : X → ℚ)
  46:     (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  47:   unfold mean
  48:   exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)
  49:
  50: private theorem avg_add {X : Type} [Fintype X] (f g : X → ℚ) :
  51:     mean (fun x => f x + g x) = mean f + mean g := by
  52:   unfold mean; rw [Finset.sum_add_distrib,add_div]
  53:
  54: /-- Complete-view event transfer. EVERY premise is visible: finite nonempty
  55: answer alphabet, finite addresses, bounded honest program and structural CACHE
  56: validity. ONE union mass, with Alias charged once. No observer coins are used. -/
  57: theorem event_transfer [Fintype I] [Fintype A] [Nonempty A]
  58:     (m : Nat → Mode) (S : I → Prop) (default : A) (n : Nat)
  59:     (pre : Program I A R) (p : Program I A O) (post : Option O → R → Program I A Z)
  60:     (bound : Round141.Bounded n p) (valid : Valid m p (fun _ => False) 0)
  61:     (E : CompleteView I A R O Z → Prop) :
  62:     mean (fun H => score E (actual H pre p post)) ≤
  63:       mean (fun H => mean (fun u : Fin n → A =>
  64:         score E (freshGame m S H (Round141.extend default u) pre p post))) +
  65:       mean (fun H => mean (fun u : Fin n → A =>
  66:         score (fun v => Bad m S H (Round141.extend default v) pre p) u)) := by
  67:   rw [hop01 m S default n pre p post bound valid]
  68:   have point (H : I → A) (u : Fin n → A) :
  69:       score E (cachedGame m S H (Round141.extend default u) pre p post) ≤
  70:         score E (freshGame m S H (Round141.extend default u) pre p post) +
  71:           score (fun v => Bad m S H (Round141.extend default v) pre p) u := by
  72:     by_cases hb : Bad m S H (Round141.extend default u) pre p
  73:     · unfold score; split_ifs <;> norm_num
  74:     · rw [off_bad m S H (Round141.extend default u) pre p post hb]
  75:       simp [score,hb]
  76:   have h := avg_mono _ _ (fun H => avg_mono _ _ (point H))
  77:   simpa only [avg_add] using h
  78:
  79: /-- The exact retained-prefix sampling law is unchanged: revised events
  80: occur only in the subsequent comparison. All tests of the full view. -/
  81: theorem retained_sampling [Fintype I] [Fintype A] [Nonempty A]
  82:     (m : Nat → Mode) (S : I → Prop) (default : A) (n : Nat)
  83:     (pre : Program I A R) (p : Program I A O) (post : Option O → R → Program I A Z)
  84:     (bound : Round141.Bounded n p) (valid : Valid m p (fun _ => False) 0)
  85:     (test : CompleteView I A R O Z → ℚ) :
  86:     mean (fun H => test (actual H pre p post)) =
  87:       mean (fun H => mean (fun u : Fin n → A =>
  88:         test (cachedGame m S H (Round141.extend default u) pre p post))) :=
  89:   hop01 m S default n pre p post bound valid test
  90:
  91: #print axioms retained_sampling
  92: #print axioms off_bad
  93: #print axioms event_transfer
  94: end AspisRR.Round145
```
