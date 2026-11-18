# Round 139 — complete source statements and definitions

Fresh-tape design only; obligation 12 remains open. All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR139FreshTape.lean

SHA256: b6cac8229c0d5fb94ab828a1777324c8f53613321f9d5126ee5bf083baaa7198

```lean
   1: import AspisGenericGuessingView
   2:
   3: /-! Fresh-tape DESIGN port, on the existing RR Program. No PrivacyGame import.
   4: The complete run log is retained. No actual RR event inclusion is asserted. -/
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round139
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   9: open AspisV8PairedCommitment
  10: attribute [local instance] Classical.propDecidable
  11: variable {I A O : Type}
  12:
  13: /-- Every ask advances the tape position; shared reads use H. Non-shared
  14: reads NEVER consult a memo table, including a repeated input. -/
  15: def fresh (shared : I → Prop) (H : I → A) (u : Nat → A) :
  16:     Program I A O → Nat → View I A O
  17:   | .done o, _ => ([],o)
  18:   | .ask i next, j =>
  19:       let a := if shared i then H i else u j
  20:       let r := fresh shared H u (next a) (j+1)
  21:       ((i,a)::r.1,r.2)
  22:
  23: /-- Finite causal sampling law of fresh: each non-shared ask averages its own
  24: uniform answer, even on repeats. H is fixed here; the outer experiment averages
  25: H and independent prover/observer coins. No infinite-table probability law
  26: is required for the Nat-indexed execution representation. -/
  27: def freshMean [Fintype A] (shared : I → Prop) (H : I → A) :
  28:     Program I A O → (View I A O → ℚ) → ℚ
  29:   | .done o, test => test ([],o)
  30:   | .ask i next, test =>
  31:       if shared i then freshMean shared H (next (H i))
  32:         (fun r => test ((i,H i)::r.1,r.2))
  33:       else mean (fun a => freshMean shared H (next a)
  34:         (fun r => test ((i,a)::r.1,r.2)))
  35:
  36: /-- No cache-hit case occurs in the fresh sampling law. -/
  37: theorem fresh_read [Fintype A] (shared : I → Prop) (H : I → A)
  38:     (i : I) (next : A → Program I A O) (test : View I A O → ℚ)
  39:     (nonshared : ¬shared i) :
  40:     freshMean shared H (.ask i next) test =
  41:       mean (fun a => freshMean shared H (next a)
  42:         (fun r => test ((i,a)::r.1,r.2))) := by
  43:   simp only [freshMean,nonshared,ite_false]
  44:
  45: /-- Port to the existing memoised-program law: fresh coordinates have distinct
  46: addresses even when the underlying honest input repeats. -/
  47: def tapeProgram (shared : I → Prop) : Program I A O → Nat →
  48:     Program (Sum I Nat) A (View I A O)
  49:   | .done o, _ => .done ([],o)
  50:   | .ask i next, j => .ask (if shared i then Sum.inl i else Sum.inr j)
  51:       (fun a => prependRead i a (tapeProgram shared (next a) (j+1)))
  52: where
  53:   prependRead (i : I) (a : A) : Program (Sum I Nat) A (View I A O) →
  54:       Program (Sum I Nat) A (View I A O)
  55:     | .done r => .done ((i,a)::r.1,r.2)
  56:     | .ask x k => .ask x (fun b => prependRead i a (k b))
  57:
  58: private theorem eval_prefix (i : I) (a : A) (p : Program (Sum I Nat) A (View I A O))
  59:     (h : Sum I Nat → A) :
  60:     (eval h (tapeProgram.prependRead i a p)).2 =
  61:       ((i,a)::(eval h p).2.1,(eval h p).2.2) := by
  62:   induction p with
  63:   | done r => rfl
  64:   | ask x k ih => exact ih (h x)
  65:
  66: theorem tape_execution (shared : I → Prop) (H : I → A) (u : Nat → A)
  67:     (p : Program I A O) (j : Nat) :
  68:     (eval (Sum.elim H u) (tapeProgram shared p j)).2 = fresh shared H u p j := by
  69:   induction p generalizing j with
  70:   | done o => rfl
  71:   | ask i next ih =>
  72:       simp only [tapeProgram,eval]
  73:       rw [eval_prefix]
  74:       by_cases hs : shared i <;> simp [hs,fresh,ih]
  75:
  76: /-- H0 -> H1: exact lazy sampling for the WHOLE causal program, including
  77: observer prefix, retained state and suffix when encoded in its output. -/
  78: theorem hop01 [Fintype I] [Fintype A] [Nonempty A] [DecidableEq I]
  79:     (p : Program I A O) (test : View I A O → ℚ) :
  80:     mean (fun H => test (eval H p)) = lazyMean p (fun _ => none) test :=
  81:   empty_oracle_law p test
  82:
  83: /-- Literal consistent-cache tape interpreter for H1. Shared reads retain H;
  84: all other cache misses consume their query-position coordinate. -/
  85: def cached [DecidableEq I] (shared : I → Prop) (H : I → A) (u : Nat → A) :
  86:     Program I A O → Table I A → Nat → View I A O
  87:   | .done o, _, _ => ([],o)
  88:   | .ask i next, c, j =>
  89:       let a := if shared i then H i else (c i).getD (u j)
  90:       let r := cached shared H u (next a) (put c i a) (j+1)
  91:       ((i,a)::r.1,r.2)
  92:
  93: /-- Last-answer table reconstructed from the full fresh honest log. -/
  94: def cache [DecidableEq I] (log : List (I × A)) : Table I A :=
  95:   log.foldl (fun t r => put t r.1 r.2) (fun _ => none)
  96:
  97: def Alias (shared : I → Prop) (log : List (I × A)) : Prop :=
  98:   ¬((log.filter (fun r => ¬shared r.1)).map Prod.fst).Nodup
  99:
 100: def PreAny (shared : I → Prop) (pre honest : List (I × A)) : Prop :=
 101:   ∃ i a b, (i,a) ∈ honest ∧ ¬shared i ∧ (i,b) ∈ pre
 102:
 103: /-- Restoring H, rather than a new independent oracle, is essential. -/
 104: def removed (det : O → I → Option A) (pi : O) (c : Table I A) (H : I → A) : I → A :=
 105:   fun i => if (det pi i).isSome then complete c H i else H i
 106:
 107: def programmed (det : O → I → Option A) (pi : O) (H : I → A) : I → A :=
 108:   fun i => (det pi i).getD (H i)
 109:
 110: def Hidden (shared : I → Prop) (det : O → I → Option A)
 111:     (pi : O) (c : Table I A) (i : I) : Prop :=
 112:   ¬shared i ∧ c i ≠ none ∧ det pi i = none
 113:
 114: def touched (bad : I → Prop) (H : I → A) : Program I A O → Prop
 115:   | .done _ => False
 116:   | .ask i next => bad i ∨ touched bad H (next (H i))
 117:
 118: /-- The port's deterministic identical-until-bad engine. -/
 119: theorem off_run (bad : I → Prop) (H K : I → A) (p : Program I A O)
 120:     (agree : ∀ i, ¬bad i → H i = K i) (off : ¬touched bad H p) :
 121:     eval H p = eval K p := by
 122:   induction p with
 123:   | done o => rfl
 124:   | ask i next ih =>
 125:       have hi := agree i (fun h => off (Or.inl h))
 126:       have ht : ¬touched bad H (next (H i)) := fun h => off (Or.inr h)
 127:       simpa only [eval,← hi] using congrArg
 128:         (fun r : View I A O => ((i,H i)::r.1,r.2)) (ih (H i) ht)
 129:
 130: /-- Shared entries need no overlay: their fresh values are already H.
 131: Erasing them from the overlay gives an equivalent intended completed oracle;
 132: the log-to-cache equivalence is an explicitly remaining proof task. -/
 133: def freshCache [DecidableEq I] (shared : I → Prop) (log : List (I × A)) : Table I A :=
 134:   fun i => if shared i then none else cache log i
 135:
 136: /-- H2 -> H3, pointwise and with the complete suffix log retained. -/
 137: theorem hop23_point [DecidableEq I] (shared : I → Prop)
 138:     (det : O → I → Option A) (r : View I A O) (H : I → A)
 139:     (suffix : Program I A O)
 140:     (off : ¬touched (Hidden shared det r.2 (freshCache shared r.1))
 141:       (complete (freshCache shared r.1) H) suffix) :
 142:     eval (complete (freshCache shared r.1) H) suffix =
 143:       eval (removed det r.2 (freshCache shared r.1) H) suffix := by
 144:   apply off_run _ _ _ _ _ off
 145:   intro i hn
 146:   cases hd : det r.2 i with
 147:   | some a => simp [removed,hd]
 148:   | none =>
 149:       by_cases hs : shared i
 150:       · simp [removed,hd,complete,freshCache,hs]
 151:       · have hc : freshCache shared r.1 i = none := by
 152:           by_contra hc
 153:           exact hn ⟨hs,hc,hd⟩
 154:         simp [removed,hd,complete,hc]
 155:
 156: /-- Exact last-hop special case with no programmed publication coordinates.
 157: This retains D1's baseline correlation; it is NOT the general T1/B1 hop. -/
 158: theorem hop34_empty (pi : O) (c : Table I A) (H : I → A)
 159:     (suffix : Program I A O) :
 160:     eval (removed (fun _ _ => none) pi c H) suffix =
 161:       eval (programmed (fun _ _ => none) pi H) suffix := rfl
 162:
 163: /-- A fresh independent block and an arbitrary independent blind public view.
 164: No actual-game transport or full-cache coverage premise is needed here.
 165: Attaching the actual fresh publication to this blind view remains separate. -/
 166: theorem fresh_block_guessing {V : Type} [Fintype A] [Nonempty A] [DecidableEq A]
 167:     [Fintype V] (weight : V → ℚ) (nonnegative : ∀ v, 0 ≤ weight v)
 168:     (normalized : ∑ v, weight v = 1) (B W : Nat)
 169:     (choose : V → List A → Option A) (range : W < Fintype.card A) :
 170:     (∑ v, weight v * mean (fun u : Fin B → A =>
 171:       if AspisGeneric.hits (choose v) u W = true then (1:ℚ) else 0)) ≤
 172:       (W:ℚ)*B/(Fintype.card A-(W:ℚ)) :=
 173:   AspisGeneric.adaptive_guessing_view weight nonnegative normalized B W choose range
 174:
 175: #print axioms fresh_read
 176: #print axioms tape_execution
 177: #print axioms hop01
 178: #print axioms hop23_point
 179: #print axioms off_run
 180: #print axioms hop34_empty
 181: #print axioms fresh_block_guessing
 182: end AspisRR.Round139
```
