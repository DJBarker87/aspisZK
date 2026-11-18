# Round 99 audited statements

Status: target not yet established.

Full new source with line numbers; namespace AspisRR.Round99.
SHA256: d3519eba5813e6ac1a2859433b87067e6f7fc6d853af9cfe194e309b640aa9d2

```lean
  1: import AspisRR98Obligation8
  2: import R0C.V3.Q22Law
  3: 
  4: /-! Audit of the proposed per-paid-cut law. Paid occurrences include cached
  5: reads. More substantially, a first squeeze does not refresh later squeeze
  6: blocks already queried by the adversary. These results do not assert a
  7: campaign counterexample or change any accepted event. -/
  8: set_option autoImplicit false
  9: noncomputable section
 10: namespace AspisRR.Round99
 11: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 12: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 13: open AspisV8PairedCommitment AspisRR.VisitTrace AspisRR.Repaired
 14: open PVSim.Round23 PVSim.Round23.Provenance
 15: open AspisV8R19.Q22WordScan
 16: attribute [local instance] Classical.propDecidable
 17: 
 18: /-- The unchanged paid family retains the second query of the same address. -/
 19: def twice (a : Bytes) : Trace SRun Unit :=
 20:   .ask .adversary a (fun _ => .ask .adversary a (fun _ => .done ()))
 21: 
 22: theorem paid_cached (H : Bytes → State) (a : Bytes) :
 23:     let f : Round72.QueryCut := ⟨.adversary,a,H a,[(a,H a)],[]⟩
 24:     (Round75.paid H (twice a))[1]? = some f ∧
 25:     (a,f.answer) ∈ f.beforeLog := by
 26:   simp [twice,Round75.paid,Round72.cuts]
 27: 
 28: /-- A cached read has point mass one, not a new uniform answer. -/
 29: theorem cached_atom {I A : Type} [DecidableEq I] [Fintype A] [DecidableEq A]
 30:     (t : Table I A) (i : I) (a : A) (cached : t i = some a) :
 31:     lazyMean (.ask i (fun b => .done b)) t
 32:       (fun v => if v.2 = a then (1 : ℚ) else 0) = 1 := by
 33:   simp [lazyMean,cached]
 34: 
 35: /-- The joint-table law can hold while a paid cut is cached. No simulator
 36: call is needed for the counterexample; the law does not constrain adversary
 37: query order. -/
 38: theorem law_with_cached_paid (H : Bytes → State) (a : Bytes) :
 39:     ConditionalTableLawFixed (abortSimulator ()) 1 (abortCode ()) ∧
 40:     ∃ f, (Round75.paid H (twice a))[1]? = some f ∧ (a,f.answer) ∈ f.beforeLog := by
 41:   exact ⟨abort_joint_law (),_,paid_cached H a⟩
 42: 
 43: /-- A legal query order can prepare block 1 before asking for block 0. -/
 44: def prefetch (s : State) : Trace SRun Unit :=
 45:   .ask .adversary (Fixed.advanceInput s) (fun t =>
 46:     .ask .adversary (Fixed.challengeInput t) (fun _ =>
 47:       .ask .adversary (Fixed.challengeInput s) (fun _ => .done ())))
 48: 
 49: theorem prefetched_cut (H : Bytes → State) (s : State) :
 50:     let t := H (Fixed.advanceInput s)
 51:     let f : Round72.QueryCut := ⟨.adversary,Fixed.challengeInput s,
 52:       H (Fixed.challengeInput s),
 53:       [(Fixed.advanceInput s,t),(Fixed.challengeInput t,H (Fixed.challengeInput t))],[]⟩
 54:     (Round75.paid H (prefetch s))[2]? = some f ∧
 55:     (Fixed.challengeInput t,H (Fixed.challengeInput t)) ∈ f.beforeLog ∧
 56:     (f.address ∉ f.beforeLog.map Prod.fst ↔ s ≠ t) := by
 57:   intro t f
 58:   have cross : Fixed.challengeInput s ≠ Fixed.advanceInput s := cross_disjoint _ _
 59:   have inj : Fixed.challengeInput s = Fixed.challengeInput t ↔ s = t := by
 60:     constructor
 61:     · intro eq
 62:       exact List.ofFn_injective (squeeze_injective eq)
 63:     · intro eq; exact congrArg Fixed.challengeInput eq
 64:   simp [prefetch,Round75.paid,Round72.cuts,f,cross,inj]
 65:   exact ⟨rfl,rfl,rfl⟩
 66: 
 67: private theorem keep_preserves (xs : List Nat) (x y : Nat) (h : y ∈ xs) :
 68:     y ∈ keep xs x := by
 69:   unfold keep
 70:   split <;> simp_all
 71: 
 72: private theorem keep_new (xs : List Nat) (x : Nat) : x ∈ keep xs x := by
 73:   unfold keep
 74:   split <;> simp_all
 75: 
 76: /-- Scanner membership is monotone, including stopping and duplicate cases. -/
 77: theorem scan_preserves (s : ScanState) (xs : List Nat) (y : Nat)
 78:     (h : y ∈ s.accepted) : y ∈ (scan s xs).1.accepted := by
 79:   induction xs generalizing s with
 80:   | nil => exact h
 81:   | cons x xs ih =>
 82:       simp only [scan]
 83:       split
 84:       · exact h
 85:       · exact ih _ (keep_preserves _ _ _ h)
 86: 
 87: /-- A short first block cannot already finish 22 indices or exhaust 64 draws.
 88: This is symbolic in the block length. -/
 89: theorem scan_short (s : ScanState) (xs : List Nat)
 90:     (short : s.accepted.length + xs.length < 22)
 91:     (draws : s.draws + xs.length < 64) :
 92:     (scan s xs).2 = false ∧
 93:     (scan s xs).1.accepted.length ≤ s.accepted.length + xs.length ∧
 94:     (scan s xs).1.draws = s.draws + xs.length := by
 95:   induction xs generalizing s with
 96:   | nil => simp [scan]
 97:   | cons x xs ih =>
 98:       have nostop : ¬ (s.accepted.length = 22 ∨ s.draws = 64) := by
 99:         simp only [List.length_cons] at short draws
100:         omega
101:       have hk := keep_length s.accepted x
102:       have nextScan := ih ⟨keep s.accepted x,s.draws+1⟩ (by simp_all; omega) (by simp_all; omega)
103:       simp only [scan,if_neg nostop]
104:       refine ⟨nextScan.1,?_,?_⟩
105:       · have := nextScan.2.1
106:         simp only [List.length_cons] at *
107:         omega
108:       · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using nextScan.2.2
109: 
110: private theorem finish_preserves (s : ScanState) (ys : List Nat) (y : Nat)
111:     (mem : y ∈ s.accepted) (ok : finish s = .ok ys) : y ∈ ys := by
112:   unfold finish at ok
113:   split at ok
114:   · cases ok; exact mem
115:   · cases ok
116: 
117: /-- Once scanned, a word is retained by the actual bounded Q22 scanOut. -/
118: theorem scanOut_preserves (n : Nat) (q : ScanState) (bs xs : List State)
119:     (s : State) (ys : List Nat) (y : Nat) (mem : y ∈ q.accepted)
120:     (ok : (R0C.V3.Q22.scanOut n q bs xs s).1 = .ok ys) : y ∈ ys := by
121:   induction n generalizing q bs xs s with
122:   | zero => exact finish_preserves _ _ _ mem ok
123:   | succ n ih =>
124:       cases bs with
125:       | nil => exact finish_preserves _ _ _ mem ok
126:       | cons b bs =>
127:         cases xs with
128:         | nil => exact finish_preserves _ _ _ mem ok
129:         | cons x xs =>
130:           simp only [R0C.V3.Q22.scanOut] at ok
131:           split at ok
132:           · split at ok
133:             · exact finish_preserves _ _ _ (scan_preserves _ _ _ mem) ok
134:             · exact ih _ _ _ _ (scan_preserves _ _ _ mem) ok
135:           · exact finish_preserves _ _ _ mem ok
136: 
137: /-- The actual eight-block raw sampler: if the second block starts with y,
138: every successful output contains y, whatever the fresh first block is.
139: Later blocks may already be cached at the first-squeeze cut. -/
140: theorem prefetched_second_forces (b0 b1 x0 x1 s : State) (bs xs : List State)
141:     (tail ys : List Nat) (y : Nat)
142:     (head : AspisV8R19.SamplerWords.words 18 b1 = y :: tail)
143:     (ok : (R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0
144:       (b0 :: b1 :: bs) (x0 :: x1 :: xs) s).1 = .ok ys) : y ∈ ys := by
145:   let q := (scan R0C.V3.Q22.q0 (AspisV8R19.SamplerWords.words 18 b0)).1
146:   have len := AspisV8R19.SamplerWords.words_length 18 b0
147:   have short := scan_short R0C.V3.Q22.q0 (AspisV8R19.SamplerWords.words 18 b0)
148:     (by simpa [R0C.V3.Q22.q0,len]) (by simpa [R0C.V3.Q22.q0,len])
149:   have qlen : q.accepted.length ≤ 8 := by simpa [q,R0C.V3.Q22.q0,len] using short.2.1
150:   have qdraws : q.draws = 8 := by simpa [q,R0C.V3.Q22.q0,len] using short.2.2
151:   have notstop : ¬ (q.accepted.length = 22 ∨ q.draws = 64) := by omega
152:   have mem : y ∈ (scan q (AspisV8R19.SamplerWords.words 18 b1)).1.accepted := by
153:     rw [head,scan,if_neg notstop]
154:     exact scan_preserves _ _ _ (keep_new _ _)
155:   have first : R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0
156:       (b0 :: b1 :: bs) (x0 :: x1 :: xs) s =
157:       R0C.V3.Q22.scanOut 7 q (b1 :: bs) (x1 :: xs) x0 := by
158:     change (if (scan R0C.V3.Q22.q0 (AspisV8R19.SamplerWords.words 18 b0)).2 then
159:       (finish q,x0) else R0C.V3.Q22.scanOut 7 q (b1 :: bs) (x1 :: xs) x0) = _
160:     simp only [short.1,Bool.false_eq_true,ite_false]
161:   rw [first] at ok
162:   change (R0C.V3.Q22.scanOut 7 q (b1 :: bs) (x1 :: xs) x0).1 = .ok ys at ok
163:   simp only [R0C.V3.Q22.scanOut,show q.draws < 64 by omega,if_true] at ok
164:   split at ok
165:   · exact finish_preserves _ _ _ mem ok
166:   · exact scanOut_preserves _ _ _ _ _ _ _ mem ok
167: 
168: #print axioms paid_cached
169: #print axioms cached_atom
170: #print axioms law_with_cached_paid
171: #print axioms prefetched_cut
172: #print axioms scan_preserves
173: #print axioms scan_short
174: #print axioms scanOut_preserves
175: #print axioms prefetched_second_forces
176: end AspisRR.Round99
177: end
```
