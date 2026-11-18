# Round 136 — complete source statements and definitions

All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR136ExclusivePrefixAudit.lean

SHA256: 266ec2375c4c72a885bb5986a50b71f807b1ea256634b17ee3fc0c94d6cc1081

```lean
   1: import AspisRR134StoppedExecution
   2: import AspisRR104IndexedPrefixLaw
   3: import AspisRRReadScope
   4:
   5: /-! Exclusive stopping does not imply hidden-label independence of the stopped
   6: prefix. A survivor at the next read has excluded an earlier fixed guess.
   7: This audits the requested conditional claim, not the complete game bound. -/
   8: set_option autoImplicit false
   9: noncomputable section
  10: namespace AspisRR.Round136
  11: open FS FS2 AspisV8PairedCommitment
  12: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  13: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  14: open AspisV8R19.OracleResampling AspisRR.VisitTrace
  15: attribute [local instance] Classical.propDecidable
  16:
  17: /-- The triggering ask and answer are absent. Tests use the pre-read table.
  18: This changes no existing interpreter or event. -/
  19: def exclusive {Tape O : Type} (honest shown : Nat → List State)
  20:     (t : Table Bytes State) (n : Nat) :
  21:     Trace Tape O → Program Bytes State (List Round134.Read × Round134.Exit O)
  22:   | .done o => .done ([],.finished o)
  23:   | .visit _ _ _ next => exclusive honest shown t n next
  24:   | .ask origin input next =>
  25:       if Round134.hiddenAt honest shown n origin input then .done ([],.hidden)
  26:       else if Round134.cachedParent t origin input then .done ([],.cached)
  27:       else .ask input fun a => Round134.mapOutput
  28:         (fun r => ((origin,input,a)::r.1,r.2))
  29:         (exclusive honest shown (put t input a) (n+1) (next a))
  30:
  31: /-- A 32-byte query has exactly one window. -/
  32: theorem single_window (guess label : State) :
  33:     Round56.SuppliedLabel (bytes guess) label ↔ label = guess := by
  34:   constructor
  35:   · rintro ⟨i,hi,eq⟩
  36:     have len := bytes_length guess
  37:     have zero : i = 0 := by omega
  38:     subst i
  39:     have same : bytes guess = bytes label := by
  40:       simpa only [List.drop_zero, ← bytes_length guess, List.take_length] using eq
  41:     exact (ReadScope.bytes_injective same).symm
  42:   · rintro rfl
  43:     exact ⟨0,by simp [bytes_length],by simp [bytes_length]⟩
  44:
  45: def twoReads (a b : State) : Trace Unit Unit :=
  46:   .ask .adversary (bytes a) fun _ => .ask .adversary (bytes b) fun _ => .done ()
  47:
  48: theorem first_test (guess label : State) (n : Nat) :
  49:     Round134.hiddenAt (fun _ => [label]) (fun _ => []) n .adversary (bytes guess)
  50:       ↔ label = guess := by
  51:   simp [Round134.hiddenAt,Round133.QueryOrigin,Round80.NonHonest,single_window]
  52:
  53: /-- Round128 coverage cannot be inferred for exclusive stopping: in one run
  54: it terminates before the first ask; in the other it issues that ask. Neither
  55: run executes a bad read. No cache condition or table equality can repair the
  56: constructor mismatch. -/
  57: theorem exclusive_coverage_false
  58:     (a b : State) (different : b ≠ a) (t u : Table Bytes State)
  59:     (D : Bytes → Bytes → (State ≃ State) → Prop) :
  60:     ¬ FreshCoverage D
  61:       (exclusive (fun _ => [a]) (fun _ => []) t 0 (twoReads a b))
  62:       (exclusive (fun _ => [b]) (fun _ => []) u 0 (twoReads a b)) t u := by
  63:   have noCache : ¬ Round134.cachedParent u .adversary (bytes a) := by
  64:     simp [Round134.cachedParent]
  65:   simp only [twoReads,exclusive,first_test,ite_eq_right different,ite_eq_right noCache]
  66:   intro coverage
  67:   cases coverage
  68:
  69: /-- Uniform-label mass of reaching read position one without a hidden hit.
  70: The sole earlier input is bytes a and inventories are [label] / []. Answers
  71: are ignored, and adversary origins never trigger cachedParent. -/
  72: def reached (a label : State) : Prop := label ≠ a
  73:
  74: /-- The first read is in the actual exclusive interpreter log exactly
  75: when the two-read execution reaches its second attempted read. This connects
  76: the conditioning event to the unchanged hiddenAt test, not an entropy premise. -/
  77: theorem reaches_second (a b label : State) (H : Bytes → State)
  78:     (t : Table Bytes State) :
  79:     (eval H (exclusive (fun _ => [label]) (fun _ => []) t 0 (twoReads a b))).1 ≠ []
  80:       ↔ reached a label := by
  81:   by_cases first : label = a
  82:   · simp [twoReads,exclusive,first_test,first,eval,reached]
  83:   · by_cases second : label = b
  84:     · subst label
  85:       simp [twoReads,exclusive,first_test,first,Round134.cachedParent,
  86:         eval,Round134.mapOutput,reached]
  87:     · simp [twoReads,exclusive,first_test,first,second,Round134.cachedParent,
  88:         eval,Round134.mapOutput,reached]
  89:
  90: def indicator (p : Prop) [Decidable p] : ℚ := if p then 1 else 0
  91:
  92: theorem singleton_mass (a : State) :
  93:     mean (fun label : State => indicator (label = a)) = 1/(2:ℚ)^256 := by
  94:   have card : Fintype.card State = 2^256 := by
  95:     simp [State,AspisV8R19.DuplexFrames.Byte]
  96:   have generic {A : Type} [Fintype A] [DecidableEq A] (x : A) :
  97:       mean (fun y : A => indicator (y = x)) = 1/(Fintype.card A : ℚ) := by
  98:     simp [indicator,mean]
  99:   simpa only [card,Nat.cast_pow,Nat.cast_ofNat] using generic a
 100:
 101: theorem reach_mass (a : State) :
 102:     mean (fun label : State => indicator (reached a label)) = 1 - 1/(2:ℚ)^256 := by
 103:   have point (label : State) : indicator (reached a label) = 1 - indicator (label = a) := by
 104:     by_cases h : label = a <;> simp [reached,indicator,h]
 105:   simp_rw [point]
 106:   have sub {A : Type} [Fintype A] (f g : A → ℚ) :
 107:       mean (fun x => f x - g x) = mean f - mean g := by
 108:     simp only [mean,Finset.sum_sub_distrib,sub_div]
 109:   rw [sub,mean_const,singleton_mass]
 110:
 111: theorem joint_mass (a b : State) (different : b ≠ a) :
 112:     mean (fun label : State => indicator
 113:       (reached a label ∧ Round56.SuppliedLabel (bytes b) label)) = 1/(2:ℚ)^256 := by
 114:   have point (label : State) :
 115:       (reached a label ∧ Round56.SuppliedLabel (bytes b) label) ↔ label = b := by
 116:     rw [single_window]
 117:     exact ⟨And.right,fun h => ⟨by simpa [reached,h] using different,h⟩⟩
 118:   simp_rw [point]
 119:   exact singleton_mass b
 120:
 121: /-- Exact ordinary conditional probability at the second read, conditioned
 122: on its surviving prefix. One fixed label and window, no union or epsilon12.
 123: The conditioning event has positive mass. -/
 124: theorem per_read_conditional_false (a b : State) (different : b ≠ a) :
 125:     0 < mean (fun label : State => indicator (reached a label)) ∧
 126:     ¬ (mean (fun label : State => indicator
 127:         (reached a label ∧ Round56.SuppliedLabel (bytes b) label)) /
 128:       mean (fun label : State => indicator (reached a label)) ≤ 1/(2:ℚ)^256) := by
 129:   rw [reach_mass,joint_mass a b different]
 130:   have small : (0:ℚ) < 1/(2:ℚ)^256 ∧ 1/(2:ℚ)^256 < 1 := by norm_num
 131:   constructor
 132:   · linarith
 133:   · intro bound
 134:     have h := (div_le_iff₀ (by linarith : (0:ℚ) < 1 - 1/(2:ℚ)^256)).mp bound
 135:     nlinarith [sq_pos_of_pos small.1]
 136:
 137: /-- Explicit distinct labels discharge the diagnostic's only logical
 138: parameter. This is a concrete 256-bit-carrier counterexample. -/
 139: theorem concrete_conditional_false :
 140:     ¬ (mean (fun label : State => indicator
 141:         (reached (fun _ => 0) label ∧
 142:           Round56.SuppliedLabel (bytes (fun _ => 1)) label)) /
 143:       mean (fun label : State => indicator (reached (fun _ => 0) label))
 144:         ≤ 1/(2:ℚ)^256) := by
 145:   apply (per_read_conditional_false (fun _ => 0) (fun _ => 1) ?_).2
 146:   intro eq
 147:   have h := congrFun eq (0 : Fin 32)
 148:   norm_num at h
 149:
 150: /-- Round104's chronological law is retained verbatim. It is an exact
 151: weighted identity and supplies no conditional independence. -/
 152: theorem chronological_identity : Round104.IndexedPrefixDisintegration :=
 153:   Round104.indexedPrefixDisintegration
 154:
 155: #print axioms single_window
 156: #print axioms first_test
 157: #print axioms exclusive_coverage_false
 158: #print axioms reaches_second
 159: #print axioms singleton_mass
 160: #print axioms reach_mass
 161: #print axioms joint_mass
 162: #print axioms per_read_conditional_false
 163: #print axioms concrete_conditional_false
 164: #print axioms chronological_identity
 165: end AspisRR.Round136
```
