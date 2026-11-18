# Round 127 exact source and statements

All definitions, complete theorem statements, proofs, and axiom audits below.
This is a generic oracle-interpreter diagnostic, not a client refinement.

```text
1: import AspisV8R19.MemoizedProgramLaw
2: 
3: /-! Fresh parent answers alone do not imply hidden-history transport for an
4: arbitrary memoised program. The public answer count can depend on the hidden
5: operand. This diagnostic does not claim a counterexample to the fixed-tree
6: client or to the missing-label mass bound. -/
7: set_option autoImplicit false
8: noncomputable section
9: namespace AspisV8R19.HiddenHistoryObstruction
10: open MemoizedProgramLaw OracleResampling AspisV8PairedCommitment
11: attribute [local instance] Classical.propDecidable
12: 
13: abbrev Address := Bool ⊕ (Bool × Bool)
14: def leaf : Address := .inl false
15: def baseline : Address := .inl true
16: def parent (v slot : Bool) : Address := .inr (v, slot)
17: abbrev Outcome := Bool × (List Bool × Bool)
18: abbrev Run := View Address Bool Outcome
19: 
20: /-- The baseline query is adversarial; leaf and parent queries are honest.
21: Only the baseline answer and the list of parent answers are published. -/
22: def program : Program Address Bool Outcome :=
23:   .ask baseline fun b => .ask leaf fun v =>
24:     .ask (parent v false) fun a =>
25:       if v then .done (b, [a], v) else
26:         .ask (parent v true) fun c => .done (b, [a,c], v)
27: 
28: def publicView (r : Run) : Bool × List Bool := (r.2.1, r.2.2.1)
29: def hidden (r : Run) : Bool := r.2.2.2
30: def short (r : Run) : Prop := (publicView r).2.length = 1
31: 
32: /-- D is exactly the parent reads that were actually executed, in both
33: directions. In particular no unread cell is programmed or classified as read. -/
34: def dependent (H : Address → Bool) : List Address :=
35:   if H leaf then [parent true false] else [parent false false, parent false true]
36: 
37: theorem exact_coverage (H : Address → Bool) :
38:     (eval H program).1.map Prod.fst = [baseline,leaf] ++ dependent H := by
39:   cases hv : H leaf <;> simp [program,eval,dependent,hv]
40: 
41: /-- All reads, including every parent read, are first reads in the shared
42: table. Hence they are fresh against earlier honest AND adversarial reads. -/
43: theorem all_reads_fresh (H : Address → Bool) :
44:     ((eval H program).1.map Prod.fst).Nodup := by
45:   rw [exact_coverage]
46:   cases hv : H leaf <;> simp only [dependent,hv,Bool.false_eq_true,
47:     ite_false,ite_true] <;> simp [baseline,leaf,parent]
48: 
49: theorem no_adversarial_parent (H : Address → Bool) (a : Address)
50:     (ha : a ∈ dependent H) : a ≠ baseline := by
51:   cases hv : H leaf
52:   · simp [dependent,hv] at ha
53:     rcases ha with rfl | rfl <;> simp [parent,baseline]
54:   · simp [dependent,hv] at ha
55:     subst a
56:     simp [parent,baseline]
57: 
58: /-- No adversarial answer is resampled by changing any honest coordinate. -/
59: theorem baseline_retained (H : Address → Bool) (v x : Bool) :
60:     Function.update (Function.update H leaf v) (parent v false) x baseline =
61:       H baseline := by
62:   simp [parent,baseline,leaf]
63: 
64: theorem count_reveals_hidden (H : Address → Bool) :
65:     short (eval H program) ↔ hidden (eval H program) = true := by
66:   cases hv : H leaf <;> simp [short,publicView,hidden,eval,program,hv]
67: 
68: theorem joint_mass :
69:     lazyMean program (fun _ => none)
70:       (fun r => if short r ∧ hidden r = true then 1 else 0) = 1/2 := by
71:   norm_num [program,lazyMean,put,short,publicView,hidden,baseline,leaf,parent,
72:     mean,Fintype.sum_bool]
73: 
74: theorem view_mass :
75:     lazyMean program (fun _ => none) (fun r => if short r then 1 else 0) = 1/2 := by
76:   norm_num [program,lazyMean,put,short,publicView,baseline,leaf,parent,
77:     mean,Fintype.sum_bool]
78: 
79: /-- The product law's corresponding rectangle has mass 1/4, not 1/2. -/
80: theorem product_mass :
81:     lazyMean program (fun _ => none) (fun r => if short r then 1 else 0) *
82:       mean (fun v : Bool => if v = true then (1:ℚ) else 0) = 1/4 := by
83:   rw [view_mass]
84:   norm_num [mean,Fintype.sum_bool]
85: 
86: theorem fresh_parent_transport_false :
87:     lazyMean program (fun _ => none)
88:       (fun r => if short r ∧ hidden r = true then 1 else 0) ≠
89:     lazyMean program (fun _ => none) (fun r => if short r then 1 else 0) *
90:       mean (fun v : Bool => if v = true then (1:ℚ) else 0) := by
91:   rw [joint_mass,product_mass]
92:   norm_num
93: 
94: /-- The same obstruction holds in the uniform complete-oracle semantics;
95: it is not an artifact of replacing the memoised interpreter. -/
96: theorem complete_oracle_obstruction :
97:     mean (fun H : Address → Bool =>
98:       if short (eval (complete (fun _ => none) H) program) ∧
99:         hidden (eval (complete (fun _ => none) H) program) = true then (1:ℚ) else 0) ≠
100:     mean (fun H : Address → Bool =>
101:       if short (eval (complete (fun _ => none) H) program) then (1:ℚ) else 0) *
102:       mean (fun v : Bool => if v = true then (1:ℚ) else 0) := by
103:   rw [exact_oracle_law program (fun _ => none)
104:     (fun r => if short r ∧ hidden r = true then 1 else 0),
105:     exact_oracle_law program (fun _ => none)
106:     (fun r => if short r then 1 else 0)]
107:   exact fresh_parent_transport_false
108: 
109: /-- Satisfier: a fixed honest read schedule, still at a label-dependent
110: parent input, with the same separate baseline adversarial query. -/
111: def fixed : Program Address Bool Outcome :=
112:   .ask baseline fun b => .ask leaf fun v =>
113:     .ask (parent v false) fun a => .done (b,[a],v)
114: 
115: theorem fixed_transport (f : (Bool × List Bool) → Bool → ℚ) :
116:     lazyMean fixed (fun _ => none) (fun r => f (publicView r) (hidden r)) =
117:     lazyMean fixed (fun _ => none) (fun r => mean (f (publicView r))) := by
118:   simp [fixed,lazyMean,put,publicView,hidden,baseline,leaf,parent,
119:     mean,Fintype.sum_bool]
120:   ring
121: 
122: /-- Without freshness, even a fixed schedule fails: the baseline adversary
123: queried one possible parent input. Its answer is retained, never resampled. -/
124: def cached : Program Address Bool Outcome :=
125:   .ask (parent false false) fun b => .ask leaf fun v =>
126:     .ask (parent v false) fun a => .done (b,[a],v)
127: 
128: theorem no_freshness_counterexample :
129:     lazyMean cached (fun _ => none)
130:       (fun r => if (publicView r).2 = [(publicView r).1] ∧ hidden r = false then 1 else 0) = 1/2 ∧
131:     lazyMean cached (fun _ => none)
132:       (fun r => if (publicView r).2 = [(publicView r).1] then 1 else 0) *
133:       mean (fun v : Bool => if v = false then (1:ℚ) else 0) = 3/8 := by
134:   norm_num [cached,lazyMean,put,publicView,hidden,parent,leaf,
135:     mean,Fintype.sum_bool]
136: 
137: #print axioms exact_coverage
138: #print axioms all_reads_fresh
139: #print axioms no_adversarial_parent
140: #print axioms baseline_retained
141: #print axioms count_reveals_hidden
142: #print axioms joint_mass
143: #print axioms view_mass
144: #print axioms product_mass
145: #print axioms fresh_parent_transport_false
146: #print axioms complete_oracle_obstruction
147: #print axioms fixed_transport
148: #print axioms no_freshness_counterexample
149: end AspisV8R19.HiddenHistoryObstruction
```
