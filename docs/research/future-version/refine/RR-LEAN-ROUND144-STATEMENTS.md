# Round 144 — complete source statements and definitions

Shared-event arbitrary-prefix suffix obstruction; obligation 12 remains open. All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR144SharedObstruction.lean

SHA256: 5479469f94382a2d9717e7f7a61d0b145f6f2a9968bc9ced4db89d3941c958bb

```lean
   1: import AspisRR143Evidence
   2: import AspisRR142Compatibility
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round144
   7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   8: open AspisV8PairedCommitment
   9: open AspisRR.Round142 (Mode fresh cached run replay)
  10: attribute [local instance] Classical.propDecidable
  11: variable {I A O : Type} [DecidableEq I]
  12:
  13: /-- Round144 candidate events: only non-shared renewing asks are tested.
  14: The execution, abort behaviour and tape positions are exactly round142's.
  15: These definitions supersede the old events only in the statements below;
  16: this STOP does not establish the requested MEMO/adaptive-mode chain. -/
  17: def event (test : Table I A → I → Prop) (m : Nat → Mode)
  18:     (S : I → Prop) (H : I → A) (u : Nat → A) :
  19:     Program I A O → Table I A → Nat → Prop
  20:   | .done _, _, _ => False
  21:   | .ask i k, own, j =>
  22:     match m j with
  23:     | .cache => match own i with
  24:       | none => False
  25:       | some a => event test m S H u (k a) own (j+1)
  26:     | .renew => (¬S i ∧ test own i) ∨ event test m S H u
  27:         (k (if S i then H i else u j))
  28:         (put own i (if S i then H i else u j)) (j+1)
  29:
  30: def Alias := @event I A O _ (fun own i => own i ≠ none)
  31: def PreAny (D : Table I A) := @event I A O _ (fun _ i => D i ≠ none)
  32:
  33: /-- The unchanged round142 suffix conclusion, with the revised events.
  34: It quantifies over ARBITRARY D, as round142.suffix_oracle does. -/
  35: def ArbitraryPrefixSuffix : Prop :=
  36:   ∀ (m : Nat → Mode) (S : I → Prop) (H : I → A) (D : Table I A)
  37:     (u : Nat → A) (p : Program I A O),
  38:     ¬Alias m S H u p (fun _ => none) 0 →
  39:     ¬PreAny D m S H u p (fun _ => none) 0 →
  40:     ∀ i, complete (replay D (cached m S H D u p (fun _ => none) 0).1) H i =
  41:       if D i = none then
  42:         complete (Round139.freshCache S (fresh m S H D u p (fun _ => none) 0).1) H i
  43:       else (D i).getD (H i)
  44:
  45: namespace Shared
  46:
  47: def modes : Nat → Mode := fun _ => .renew
  48: def shared : Unit → Prop := fun _ => True
  49: def H : Unit → Bool := fun _ => false
  50: def D : Table Unit Bool := fun _ => some true
  51: def tape : Nat → Bool := fun _ => false
  52: def ask : Program Unit Bool Bool := .ask () (fun a => .done a)
  53:
  54: def actualSuffix (base : Unit → Bool) (d : Table Unit Bool) (u : Nat → Bool) :=
  55:   complete (replay d (cached modes shared base d u ask (fun _ => none) 0).1) base ()
  56: def claimedSuffix (base : Unit → Bool) (d : Table Unit Bool) (u : Nat → Bool) :=
  57:   if d () = none then
  58:     complete (Round139.freshCache shared
  59:       (fresh modes shared base d u ask (fun _ => none) 0).1) base ()
  60:   else (d ()).getD (base ())
  61:
  62: /-- ALL premises hold simultaneously; the honest views agree, but the
  63: unchanged suffix conclusion evaluates to false = true. D is deliberately
  64: arbitrary, not the answer cache of a prefix evaluated against this H. -/
  65: theorem suffix_counterexample :
  66:     ¬Alias modes shared H tape ask (fun _ => none) 0 ∧
  67:     ¬PreAny D modes shared H tape ask (fun _ => none) 0 ∧
  68:     cached modes shared H D tape ask (fun _ => none) 0 =
  69:       fresh modes shared H D tape ask (fun _ => none) 0 ∧
  70:     actualSuffix H D tape = false ∧ claimedSuffix H D tape = true := by
  71:   simp [Alias,PreAny,event,modes,shared,H,D,tape,ask,cached,fresh,run,
  72:     actualSuffix,claimedSuffix,replay,complete,put]
  73:
  74: theorem suffix_statement_false :
  75:     ¬ArbitraryPrefixSuffix (I := Unit) (A := Bool) (O := Bool) := by
  76:   intro h
  77:   have eq := h modes shared H D tape ask
  78:     suffix_counterexample.1 suffix_counterexample.2.1 ()
  79:   change actualSuffix H D tape = claimedSuffix H D tape at eq
  80:   rw [suffix_counterexample.2.2.2.1,suffix_counterexample.2.2.2.2] at eq
  81:   cases eq
  82:
  83: /-- Failure mass1 and revised Bad mass0 on an independent uniform tape.
  84: The full suffix view also differs: its only read returns these values. -/
  85: theorem counterexample_masses :
  86:     mean (fun u : Fin 1 → Bool => if
  87:       actualSuffix H D (Round141.extend false u) ≠
  88:         claimedSuffix H D (Round141.extend false u) then (1:ℚ) else 0) = 1 ∧
  89:     mean (fun u : Fin 1 → Bool => if
  90:       Alias modes shared H (Round141.extend false u) ask (fun _ => none) 0 ∨
  91:       PreAny D modes shared H (Round141.extend false u) ask (fun _ => none) 0
  92:       then (1:ℚ) else 0) = 0 := by
  93:   simp [actualSuffix,claimedSuffix,Alias,PreAny,event,modes,shared,H,D,ask,
  94:     cached,fresh,run,replay,complete,put,mean_const]
  95:
  96: /-- The requested genuine-prefix diagnostic. The prefix and honest program
  97: both ask the shared address. Its FULL prefix answer cache is consistent.
  98: Old Bad is certain, revised Bad is impossible, honest and suffix views agree. -/
  99: theorem genuine_prefix_point (base : Unit → Bool) (u : Nat → Bool) :
 100:     let d := Round139.cache (eval base ask).1
 101:     (Round142.Alias modes shared base u ask (fun _ => none) 0 ∨
 102:       Round142.PreAny d modes shared base u ask (fun _ => none) 0) ∧
 103:     ¬(Alias modes shared base u ask (fun _ => none) 0 ∨
 104:       PreAny d modes shared base u ask (fun _ => none) 0) ∧
 105:     cached modes shared base d u ask (fun _ => none) 0 =
 106:       fresh modes shared base d u ask (fun _ => none) 0 ∧
 107:     actualSuffix base d u = claimedSuffix base d u := by
 108:   simp [Round142.Alias,Round142.PreAny,Round142.event,Alias,PreAny,event,
 109:     Round139.cache,eval,ask,modes,shared,cached,fresh,run,put,
 110:     actualSuffix,claimedSuffix,replay,complete]
 111:
 112: theorem genuine_prefix_masses :
 113:     mean (fun base : Unit → Bool => mean (fun u : Fin 1 → Bool =>
 114:       if Round142.Alias modes shared base (Round141.extend false u) ask (fun _ => none) 0 ∨
 115:         Round142.PreAny (Round139.cache (eval base ask).1) modes shared base
 116:           (Round141.extend false u) ask (fun _ => none) 0 then (1:ℚ) else 0)) = 1 ∧
 117:     mean (fun base : Unit → Bool => mean (fun u : Fin 1 → Bool =>
 118:       if Alias modes shared base (Round141.extend false u) ask (fun _ => none) 0 ∨
 119:         PreAny (Round139.cache (eval base ask).1) modes shared base
 120:           (Round141.extend false u) ask (fun _ => none) 0 then (1:ℚ) else 0)) = 0 := by
 121:   constructor
 122:   · simp only [(genuine_prefix_point _ _).1,ite_true,mean_const]
 123:   · simp only [(genuine_prefix_point _ _).2.1,ite_false,mean_const]
 124:
 125: end Shared
 126:
 127: /-- Literal round140 collision remains a non-shared RENEW collision. -/
 128: theorem round140_collision :
 129:     Alias (fun _ => .renew) Round140.shared Round140.H (Round140.tape 0)
 130:       Round140.honest (fun _ => none) 0 := by
 131:   norm_num [Alias,event,Round140.honest,Round140.shared,Round140.tape,put]
 132:
 133: /-- Reuse the unchanged diagnostics by application, without replaying their
 134: source modules. These are their original masses, not a MEMO-mode lift. -/
 135: theorem round143_violators :
 136:     (mean (fun h : Unit → Bool =>
 137:       if h () = true ∧ h () = false then (1:ℚ) else 0) = 0 ∧
 138:     mean (fun h : Unit → Bool => mean (fun k : Unit → Bool =>
 139:       if h () = true ∧ k () = false then (1:ℚ) else 0)) = 1/4) ∧
 140:     (mean (fun h : Unit → Bool => if h () = h () then (1:ℚ) else 0) = 1 ∧
 141:     mean (fun h : Unit → Bool => mean (fun a : Bool =>
 142:       if (cached (fun _ => .renew) (fun _ : Unit => False) h
 143:         (fun _ => none) (fun _ => a) Shared.ask (fun _ => none) 0).2 = some (h ())
 144:       then (1:ℚ) else 0)) = 1/2) ∧
 145:     ((∑ _ : Unit, (2:ℚ)) = 2 ∧ (∑ _ : Unit, (2:ℚ) * 1) = 2 ∧
 146:       (∑ _ : Unit, (2:ℚ) * 0) = 0 ∧
 147:       ¬ (∑ _ : Unit, (2:ℚ) * 1) ≤ (∑ _ : Unit, (2:ℚ) * 0) + 1) :=
 148:   ⟨Round143.Evidence.independent_suffix_violator,
 149:     Round143.Evidence.dropped_prefix_violator,Round143.Evidence.observer_weight_violator⟩
 150:
 151: #print axioms Shared.suffix_counterexample
 152: #print axioms Shared.suffix_statement_false
 153: #print axioms Shared.counterexample_masses
 154: #print axioms Shared.genuine_prefix_point
 155: #print axioms Shared.genuine_prefix_masses
 156: #print axioms round140_collision
 157: #print axioms round143_violators
 158: end AspisRR.Round144
```
