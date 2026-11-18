# Round 137 — complete source statements and definitions

All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisGenericVectorTransport.lean

SHA256: a8a00a8bb80bf3f7e2e0aa4a89a9d7cbf31dba0ab05e9cb6cad763dd6734a052

```lean
   1: import AspisRR128HiddenHistoryTransport
   2:
   3: /-! Joint finite-vector transport. No protocol-specific carrier or event. -/
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisGeneric
   7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   8: open AspisV8PairedCommitment
   9: variable {I A O V : Type}
  10:
  11: theorem mean_vector_succ [Fintype V] {B : Nat}
  12:     (f : (Fin (B+1) → V) → ℚ) :
  13:     mean f = mean (fun a : V => mean (fun v : Fin B → V => f (Fin.cons a v))) := by
  14:   let e : (V × (Fin B → V)) ≃ (Fin (B+1) → V) :=
  15:     { toFun := fun v => Fin.cons v.1 v.2
  16:       invFun := fun v => (v 0,fun j => v j.succ)
  17:       left_inv := fun _ => rfl
  18:       right_inv := fun v => by funext j; exact Fin.cases rfl (fun _ => rfl) j }
  19:   exact (mean_equiv e f).symm.trans (mean_prod (fun a v => f (Fin.cons a v)))
  20:
  21: /-- Explicit independent coordinate sampling, including the empty vector. -/
  22: def productMean [Fintype V] : {B : Nat} → ((Fin B → V) → ℚ) → ℚ
  23:   | 0, f => f (fun i => Fin.elim0 i)
  24:   | _+1, f => mean (fun a => productMean (fun v => f (Fin.cons a v)))
  25:
  26: theorem vector_uniform_product [Fintype V] (B : Nat) (f : (Fin B → V) → ℚ) :
  27:     mean f = productMean f := by
  28:   induction B with
  29:   | zero =>
  30:       have eq : f = fun _ => f (fun i => Fin.elim0 i) := by
  31:         funext v; congr 1; funext i; exact Fin.elim0 i
  32:       rw [eq,mean_const]; rfl
  33:   | succ B ih =>
  34:       rw [mean_vector_succ]
  35:       exact mean_congr (fun a => ih (fun v => f (Fin.cons a v)))
  36:
  37: /-- All coordinates are changed together in BOTH full histories. Baseline
  38: answers are retained in every initial table; FreshCoverage permits no repair
  39: of a cached baseline read. Publications and control are vector-oblivious.
  40: The equality for every rational test is the joint law view × uniform^B. -/
  41: theorem VectorHiddenHistoryTransport [Fintype A] [Fintype V] [Nonempty V]
  42:     [DecidableEq I] (B : Nat)
  43:     (D : (Fin B → V) → (Fin B → V) → I → I → (A ≃ A) → Prop)
  44:     (p : (Fin B → V) → Program I A O) (t : (Fin B → V) → Table I A)
  45:     (baseline : Table I A)
  46:     (_baseline : ∀ v i a, baseline i = some a → t v i = some a)
  47:     (control : ∀ v w, ControlOblivious (D v w) (p v) (p w))
  48:     (coverage : ∀ v w, FreshCoverage (D v w) (p v) (p w) (t v) (t w))
  49:     (f : O → (Fin B → V) → ℚ) :
  50:     mean (fun v => lazyMean (p v) (t v) (fun r => f r.2 v)) =
  51:     mean (fun v => productMean (fun w => lazyMean (p v) (t v) (fun r => f r.2 w))) := by
  52:   rw [HiddenHistoryTransport D p t control coverage f]
  53:   exact mean_congr (fun v => vector_uniform_product B _)
  54:
  55: #print axioms mean_vector_succ
  56: #print axioms vector_uniform_product
  57: #print axioms VectorHiddenHistoryTransport
  58: end AspisGeneric
```

## AspisGenericAdaptiveGuessing.lean

SHA256: b57ebd0225b504419d18821eff3bb0ab19016021c708219e04baad8df0711393

```lean
   1: import AspisGenericVectorTransport
   2: import Mathlib.Tactic.Linarith
   3: import Mathlib.Tactic.FieldSimp
   4:
   5: /-! A guesser sees an arbitrary independent view (which may include its coins).
   6: Before its first hit its feedback consists only of misses. Its next guess is
   7: an arbitrary function of that view and its complete previous miss history.
   8: None terminates. Each Some is ONE window guess, including repeated guesses.
   9: The hidden vector is sampled once, never resampled in the execution. -/
  10: set_option autoImplicit false
  11: noncomputable section
  12: namespace AspisGeneric
  13: open AspisV8R19.OracleResampling
  14: attribute [local instance] Classical.propDecidable
  15: variable {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
  16:
  17: /-- The all-miss branch; after None the history stays fixed forever. -/
  18: def past (choose : List A → Option A) : Nat → List A
  19:   | 0 => []
  20:   | j+1 => match choose (past choose j) with
  21:     | none => past choose j
  22:     | some q => q :: past choose j
  23:
  24: def available (choose : List A → Option A) (j : Nat) : Finset A :=
  25:   Finset.univ \ (past choose j).toFinset
  26:
  27: /-- Online first-hit execution. Once hit, subsequent choices are not read. -/
  28: def hits {B : Nat} (choose : List A → Option A) (v : Fin B → A) : Nat → Bool
  29:   | 0 => false
  30:   | j+1 => if hits choose v j then true else
  31:       match choose (past choose j) with
  32:       | none => false
  33:       | some q => decide (∃ i, v i = q)
  34:
  35: theorem misses_iff {B : Nat} (choose : List A → Option A) (v : Fin B → A) (j : Nat) :
  36:     hits choose v j = false ↔ ∀ i, v i ∈ available choose j := by
  37:   induction j with
  38:   | zero => simp [hits,available,past]
  39:   | succ j ih =>
  40:       cases h : hits choose v j <;> cases eq : choose (past choose j) <;>
  41:         simp_all [hits,available,past,not_exists]
  42:       obtain ⟨i,hi⟩ := ih
  43:       exact ⟨i,fun _ => hi⟩
  44:
  45: theorem mean_membership (S : Finset A) (B : Nat) :
  46:     mean (fun v : Fin B → A => if ∀ i, v i ∈ S then (1:ℚ) else 0) =
  47:       ((S.card:ℚ) / Fintype.card A)^B := by
  48:   induction B with
  49:   | zero => simp [mean_const]
  50:   | succ B ih =>
  51:       rw [mean_vector_succ]
  52:       have step : ∀ a : A,
  53:           mean (fun v : Fin B → A => if ∀ i, (Fin.cons a v : Fin (B+1) → A) i ∈ S then (1:ℚ) else 0) =
  54:             if a ∈ S then ((S.card:ℚ)/Fintype.card A)^B else 0 := by
  55:         intro a
  56:         simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  57:         by_cases h : a ∈ S
  58:         · simpa [h] using ih
  59:         · simp [h,mean_const]
  60:       rw [mean_congr step]
  61:       simp [mean,pow_succ]; ring
  62:
  63: /-- Exact survival mass in the original product experiment. -/
  64: def survival (B : Nat) (choose : List A → Option A) (j : Nat) : ℚ :=
  65:   ((available choose j).card / (Fintype.card A:ℚ))^B
  66:
  67: theorem survival_law (B : Nat) (choose : List A → Option A) (j : Nat) :
  68:     mean (fun v : Fin B → A => if hits choose v j = false then (1:ℚ) else 0) =
  69:       survival B choose j := by
  70:   simp_rw [misses_iff]
  71:   exact mean_membership _ B
  72:
  73: private theorem erase_step (choose : List A → Option A) (j : Nat) :
  74:     available choose (j+1) = match choose (past choose j) with
  75:       | none => available choose j
  76:       | some q => (available choose j).erase q := by
  77:   cases eq : choose (past choose j) <;> ext a <;> simp [available,past,eq,and_comm]
  78:
  79: theorem available_budget (choose : List A → Option A) (j : Nat) :
  80:     Fintype.card A ≤ (available choose j).card + j := by
  81:   induction j with
  82:   | zero => simp [available,past]
  83:   | succ j ih =>
  84:       rw [erase_step]
  85:       cases choose (past choose j) with
  86:       | none => simpa using (show Fintype.card A ≤ (available choose j).card + (j+1) by omega)
  87:       | some q =>
  88:           have := Finset.card_erase_eq_ite (s := available choose j) (a := q)
  89:           dsimp only
  90:           split_ifs at this <;> omega
  91:
  92: /-- Elementary power loss, proved symbolically by induction in B. -/
  93: theorem power_loss (x y d : ℚ) (B : Nat) (hy : 0 ≤ y) (hxy : y ≤ x)
  94:     (hd : x-y ≤ x*d) :
  95:     x^B-y^B ≤ x^B * (B:ℚ)*d := by
  96:   induction B with
  97:   | zero => simp
  98:   | succ B ih =>
  99:       have xp : 0 ≤ x^B := pow_nonneg (le_trans hy hxy) _
 100:       have yp : y^B ≤ x^B := pow_le_pow_left₀ hy hxy _
 101:       have diff : 0 ≤ x-y := sub_nonneg.mpr hxy
 102:       have a := mul_le_mul_of_nonneg_left ih (le_trans hy hxy)
 103:       have b := mul_le_mul_of_nonneg_left hd xp
 104:       have c := mul_le_mul_of_nonneg_right yp diff
 105:       simp only [pow_succ,Nat.cast_add,Nat.cast_one]
 106:       nlinarith
 107:
 108: /-- Survival-weighted one-guess loss. No conditional uniformity on the
 109: original alphabet is assumed. Repeated guesses and early termination cost 0. -/
 110: theorem weighted_step (B : Nat) (choose : List A → Option A) (j : Nat)
 111:     (budget : j < Fintype.card A) :
 112:     survival B choose j - survival B choose (j+1) ≤
 113:       survival B choose j * (B:ℚ) / (Fintype.card A - (j:ℚ)) := by
 114:   have N : (0:ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
 115:   have bj : (j:ℚ) < Fintype.card A := by exact_mod_cast budget
 116:   have lower : (Fintype.card A:ℚ) ≤ (available choose j).card + (j:ℚ) := by
 117:     exact_mod_cast available_budget choose j
 118:   have sub : available choose (j+1) ⊆ available choose j := by
 119:     rw [erase_step]; cases choose (past choose j)
 120:     · exact Finset.Subset.rfl
 121:     · exact Finset.erase_subset _ _
 122:   have small := Finset.card_le_card sub
 123:   have cap := Finset.card_le_univ (available choose j)
 124:   have loss : (available choose j).card ≤ (available choose (j+1)).card + 1 := by
 125:     rw [erase_step]
 126:     cases choose (past choose j) with
 127:     | none => simp
 128:     | some q =>
 129:         have := Finset.card_erase_eq_ite (s := available choose j) (a := q)
 130:         dsimp only
 131:         split_ifs at this <;> omega
 132:   have losq : ((available choose j).card:ℚ) ≤ (available choose (j+1)).card + 1 := by
 133:     exact_mod_cast loss
 134:   have smq : ((available choose (j+1)).card:ℚ) ≤ (available choose j).card := by
 135:     exact_mod_cast small
 136:   have capq : ((available choose j).card:ℚ) ≤ Fintype.card A := by exact_mod_cast cap
 137:   have pos : (0:ℚ) < Fintype.card A - (j:ℚ) := sub_pos.mpr bj
 138:   have key : ((available choose j).card:ℚ) / Fintype.card A -
 139:       (available choose (j+1)).card / Fintype.card A ≤
 140:       ((available choose j).card / (Fintype.card A:ℚ)) *
 141:         (1 / (Fintype.card A - (j:ℚ))) := by
 142:     rw [← sub_div, mul_one_div, div_div]
 143:     apply (div_le_div_iff₀ N (mul_pos N pos)).mpr
 144:     have diff : ((available choose j).card:ℚ) - (available choose (j+1)).card ≤ 1 := by linarith
 145:     have prod := mul_le_mul_of_nonneg_right diff (le_of_lt pos)
 146:     nlinarith
 147:
 148:   have h := power_loss
 149:     ((available choose j).card / (Fintype.card A:ℚ))
 150:     ((available choose (j+1)).card / (Fintype.card A:ℚ))
 151:     (1 / (Fintype.card A - (j:ℚ))) B
 152:     (div_nonneg (Nat.cast_nonneg _) N.le)
 153:     ((div_le_div_iff_of_pos_right N).mpr smq)
 154:     key
 155:   simpa [survival,div_eq_mul_inv,mul_assoc] using h
 156:
 157: /-- The conditional hit probability is the new first-hit mass divided by
 158: survival. This division is used only when its conditioning mass is positive. -/
 159: theorem conditional_step (B : Nat) (choose : List A → Option A) (j : Nat)
 160:     (budget : j < Fintype.card A) (positive : 0 < survival B choose j) :
 161:     (survival B choose j - survival B choose (j+1)) / survival B choose j ≤
 162:       (B:ℚ) / (Fintype.card A - (j:ℚ)) := by
 163:   apply (div_le_iff₀ positive).mpr
 164:   simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
 165:     weighted_step B choose j budget
 166:
 167: /-- Induction retains the survival weight at EACH step before bounding it by
 168: one. W < |A| is the necessary range for the stated positive denominator. -/
 169: theorem survival_weighted_induction (B W : Nat) (choose : List A → Option A)
 170:     (budget : W < Fintype.card A) (j : Nat) (hj : j ≤ W) :
 171:     1 - survival B choose j ≤ (j:ℚ)*B / (Fintype.card A - (W:ℚ)) := by
 172:   have N : (0:ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
 173:   have bw : (W:ℚ) < Fintype.card A := by exact_mod_cast budget
 174:   induction j with
 175:   | zero => simp [survival,available,past,ne_of_gt N]
 176:   | succ j ih =>
 177:       have jW : j ≤ W := by omega
 178:       have jN : j < Fintype.card A := by omega
 179:       have jq : (j:ℚ) ≤ W := by exact_mod_cast jW
 180:       have sj : survival B choose j ≤ 1 := by
 181:         unfold survival
 182:         apply pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) N.le)
 183:         apply (div_le_one₀ N).mpr
 184:         exact_mod_cast Finset.card_le_univ (available choose j)
 185:       have step := weighted_step B choose j jN
 186:       have denom : (B:ℚ)/(Fintype.card A-(j:ℚ)) ≤
 187:           (B:ℚ)/(Fintype.card A-(W:ℚ)) := by
 188:         apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
 189:       have weight : survival B choose j * ((B:ℚ)/(Fintype.card A-(j:ℚ))) ≤
 190:           (B:ℚ)/(Fintype.card A-(W:ℚ)) := by
 191:         calc
 192:           _ ≤ (B:ℚ)/(Fintype.card A-(j:ℚ)) :=
 193:             mul_le_of_le_one_left (div_nonneg (Nat.cast_nonneg B) (by linarith)) sj
 194:           _ ≤ _ := denom
 195:       have prev := ih jW
 196:       rw [mul_div_assoc] at step
 197:       calc
 198:         _ = (1-survival B choose j) +
 199:             (survival B choose j-survival B choose (j+1)) := by ring
 200:         _ ≤ (j:ℚ)*B/(Fintype.card A-(W:ℚ)) +
 201:             (B:ℚ)/(Fintype.card A-(W:ℚ)) := add_le_add prev (step.trans weight)
 202:         _ = _ := by push_cast; ring
 203:
 204: /-- Generic adaptive guessing lemma, for ONE original jointly uniform vector. -/
 205: theorem adaptive_guessing (B W : Nat) (choose : List A → Option A)
 206:     (budget : W < Fintype.card A) :
 207:     mean (fun v : Fin B → A => if hits choose v W = true then (1:ℚ) else 0) ≤
 208:       (W:ℚ)*B / (Fintype.card A - (W:ℚ)) := by
 209:   have complement : mean (fun v : Fin B → A =>
 210:       if hits choose v W = true then (1:ℚ) else 0) = 1 - survival B choose W := by
 211:     rw [← survival_law]
 212:     have point : ∀ v : Fin B → A,
 213:         (if hits choose v W = true then (1:ℚ) else 0) =
 214:           1 - (if hits choose v W = false then 1 else 0) := by
 215:       intro v; cases hits choose v W <;> norm_num
 216:     rw [mean_congr point]
 217:     simp [mean,Finset.sum_sub_distrib,sub_div]
 218:   rw [complement]
 219:   exact survival_weighted_induction B W choose budget W le_rfl
 220:
 221: #print axioms misses_iff
 222: #print axioms mean_membership
 223: #print axioms survival_law
 224: #print axioms available_budget
 225: #print axioms power_loss
 226: #print axioms weighted_step
 227: #print axioms conditional_step
 228: #print axioms survival_weighted_induction
 229: #print axioms adaptive_guessing
 230: end AspisGeneric
```

## AspisGenericGuessingView.lean

SHA256: 2975eb00d4e69c34dbff28a376a00bed652c725f66efade542571c24908aac87

```lean
   1: import AspisGenericAdaptiveGuessing
   2: import Mathlib.Algebra.Order.BigOperators.Group.Finset
   3:
   4: /-! Independent-view and transported-view corollaries. All carriers generic. -/
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisGeneric
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   9: open AspisV8PairedCommitment
  10: attribute [local instance] Classical.propDecidable
  11:
  12: private theorem mean_bound {T : Type} [Fintype T] [Nonempty T]
  13:     (f : T → ℚ) (c : ℚ) (bound : ∀ t, f t ≤ c) : mean f ≤ c := by
  14:   calc
  15:     _ ≤ mean (fun _ : T => c) := by
  16:       unfold mean
  17:       exact div_le_div_of_nonneg_right
  18:         (Finset.sum_le_sum (fun t _ => bound t)) (Nat.cast_nonneg _)
  19:     _ = c := mean_const c
  20:
  21: /-- Arbitrary finite view law; the vector is independently product-uniform.
  22: The view includes the guesser's coins and any independent feedback tape.
  23: Choices can depend arbitrarily on the view and every prior miss. -/
  24: theorem adaptive_guessing_view {A O : Type} [Fintype A] [Nonempty A] [DecidableEq A]
  25:     [Fintype O] (weight : O → ℚ) (nonnegative : ∀ o, 0 ≤ weight o)
  26:     (normalized : ∑ o, weight o = 1) (B W : Nat)
  27:     (choose : O → List A → Option A) (budget : W < Fintype.card A) :
  28:     (∑ o, weight o * mean (fun v : Fin B → A =>
  29:       if hits (choose o) v W = true then (1:ℚ) else 0)) ≤
  30:       (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
  31:   calc
  32:     _ ≤ ∑ o, weight o * ((W:ℚ)*B/(Fintype.card A-(W:ℚ))) := by
  33:       apply Finset.sum_le_sum
  34:       intro o _
  35:       exact mul_le_mul_of_nonneg_left (adaptive_guessing B W (choose o) budget) (nonnegative o)
  36:     _ = _ := by rw [← Finset.sum_mul,normalized,one_mul]
  37:
  38: /-- First-hit mass at position j in the ORIGINAL vector experiment. -/
  39: theorem first_hit_law {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
  40:     (B : Nat) (choose : List A → Option A) (j : Nat) :
  41:     mean (fun v : Fin B → A =>
  42:       if hits choose v j = false ∧ hits choose v (j+1) = true then (1:ℚ) else 0) =
  43:       survival B choose j - survival B choose (j+1) := by
  44:   rw [← survival_law,← survival_law]
  45:   have point : ∀ v : Fin B → A,
  46:       (if hits choose v j = false ∧ hits choose v (j+1) = true then (1:ℚ) else 0) =
  47:         (if hits choose v j = false then 1 else 0) -
  48:         (if hits choose v (j+1) = false then 1 else 0) := by
  49:     intro v
  50:     cases h : hits choose v j
  51:     · cases hn : hits choose v (j+1) <;> simp [h,hn]
  52:     · have hn : hits choose v (j+1) = true := by simp [hits,h]
  53:       simp [h,hn]
  54:   rw [mean_congr point]
  55:   simp [mean,Finset.sum_sub_distrib,sub_div]
  56:
  57: /-- The conditional bound explicitly on first-hit/reach masses. -/
  58: theorem conditional_first_hit {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
  59:     (B : Nat) (choose : List A → Option A) (j : Nat)
  60:     (budget : j < Fintype.card A) (positive : 0 < survival B choose j) :
  61:     mean (fun v : Fin B → A =>
  62:       if hits choose v j = false ∧ hits choose v (j+1) = true then (1:ℚ) else 0) /
  63:     mean (fun v : Fin B → A => if hits choose v j = false then (1:ℚ) else 0) ≤
  64:       (B:ℚ)/(Fintype.card A-(j:ℚ)) := by
  65:   rw [first_hit_law,survival_law]
  66:   exact conditional_step B choose j budget positive
  67:
  68: private theorem mean_public_comm {T I A O : Type} [Fintype T]
  69:     [DecidableEq I] [Fintype A] (p : Program I A O)
  70:     (t : Table I A) (score : T → O → ℚ) :
  71:     mean (fun s => lazyMean p t (fun r => score s r.2)) =
  72:       lazyMean p t (fun r => mean (fun s => score s r.2)) := by
  73:   induction p generalizing t with
  74:   | done o => rfl
  75:   | ask i next ih =>
  76:       cases hit : t i with
  77:       | some a => simp only [lazyMean,hit]; exact ih a t
  78:       | none =>
  79:           simp only [lazyMean,hit]
  80:           rw [mean_comm]
  81:           exact mean_congr (fun a => ih a (put t i a))
  82:
  83: private theorem lazy_public_bound {I A O : Type} [Fintype A] [Nonempty A]
  84:     [DecidableEq I] (p : Program I A O) (t : Table I A)
  85:     (score : O → ℚ) (c : ℚ) (bound : ∀ o, score o ≤ c) :
  86:     lazyMean p t (fun r => score r.2) ≤ c := by
  87:   induction p generalizing t with
  88:   | done o => exact bound o
  89:   | ask i next ih =>
  90:       cases hit : t i with
  91:       | some a => simpa only [lazyMean,hit] using ih a t
  92:       | none =>
  93:           simp only [lazyMean,hit]
  94:           exact mean_bound _ c (fun a => ih a (put t i a))
  95:
  96: /-- Composition of joint transport and adaptive guessing. The full histories
  97: may depend on the vector, but their public outputs obey the syntactic joint
  98: transport conditions. No posterior-uniformity or desired-bound premise. -/
  99: theorem transported_adaptive_guessing {I A O V : Type}
 100:     [Fintype A] [Nonempty A] [Fintype V] [Nonempty V] [DecidableEq V]
 101:     [DecidableEq I] (B W : Nat)
 102:     (D : (Fin B → V) → (Fin B → V) → I → I → (A ≃ A) → Prop)
 103:     (p : (Fin B → V) → Program I A O) (t : (Fin B → V) → Table I A)
 104:     (baseline : Table I A)
 105:     (base : ∀ v i a, baseline i = some a → t v i = some a)
 106:     (control : ∀ v w, ControlOblivious (D v w) (p v) (p w))
 107:     (coverage : ∀ v w, FreshCoverage (D v w) (p v) (p w) (t v) (t w))
 108:     (choose : O → List V → Option V) (budget : W < Fintype.card V) :
 109:     mean (fun v => lazyMean (p v) (t v) (fun r =>
 110:       if hits (choose r.2) v W = true then (1:ℚ) else 0)) ≤
 111:       (W:ℚ)*B/(Fintype.card V-(W:ℚ)) := by
 112:   rw [VectorHiddenHistoryTransport B D p t baseline base control coverage
 113:     (fun o v => if hits (choose o) v W = true then (1:ℚ) else 0)]
 114:   apply mean_bound
 115:   intro v
 116:   rw [← vector_uniform_product]
 117:   rw [mean_public_comm (p v) (t v)
 118:     (fun w o => if hits (choose o) w W = true then (1:ℚ) else 0)]
 119:   exact lazy_public_bound (p v) (t v) _ _ (fun o => adaptive_guessing B W (choose o) budget)
 120:
 121: /-- 256-bit alphabet instance, still generic and unrelated to a protocol type. -/
 122: theorem adaptive_guessing_256 {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
 123:     (card : Fintype.card A = 2^256) (B W : Nat) (choose : List A → Option A)
 124:     (budget : W < 2^256) :
 125:     mean (fun v : Fin B → A => if hits choose v W = true then (1:ℚ) else 0) ≤
 126:       (W:ℚ)*B/((2:ℚ)^256-(W:ℚ)) := by
 127:   have bound := adaptive_guessing B W choose (by simpa [card] using budget)
 128:   simpa only [card,Nat.cast_pow,Nat.cast_ofNat] using bound
 129:
 130: /-- The unrestricted formula is false at W = |A|. This tiny diagnostic
 131: records the necessary parameter range instead of silently asserting it. -/
 132: theorem zero_denominator_counterexample :
 133:     ¬ (mean (fun v : Fin 1 → Unit =>
 134:         if hits (fun _ => some ()) v 1 = true then (1:ℚ) else 0) ≤
 135:       (1:ℚ)*1/((Fintype.card Unit:ℚ)-1)) := by
 136:   have h : ∀ v : Fin 1 → Unit, hits (fun _ => some ()) v 1 = true := by
 137:     intro v
 138:     simp [hits,past]
 139:   simp [h,mean_const]
 140:
 141: #print axioms zero_denominator_counterexample
 142: #print axioms adaptive_guessing_view
 143: #print axioms first_hit_law
 144: #print axioms conditional_first_hit
 145: #print axioms transported_adaptive_guessing
 146: #print axioms adaptive_guessing_256
 147: end AspisGeneric
```
