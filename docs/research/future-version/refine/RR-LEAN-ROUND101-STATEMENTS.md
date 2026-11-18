# Round 101 complete symbolic source and statements

These are symbolic model counterexample/interpreter facts, not the requested distinct-chain domination or obligation 9.

```text
1: import AspisRR100EarliestAudit
2: 
3: /-! Statement audit for the round-101 generic claim. Freshness of every
4: reserved ADDRESS at its first read does not imply distinct COORDINATES.
5: This is a symbolic counterexample to the unrestricted family statement,
6: not a counterexample to the Q22 event intersected with no Coll. -/
7: set_option autoImplicit false
8: noncomputable section
9: namespace AspisRR.Round101
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
11: open AspisV8PairedCommitment AspisRR.Repaired
12: attribute [local instance] Classical.propDecidable
13: variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]
14: 
15: /-- Read all remaining coordinates, keeping the scanner's first two inputs. -/
16: def discard (n : Nat) (a : I) (out : O) : Program I A O :=
17:   match n with
18:   | 0 => .done out
19:   | n+1 => .ask a (fun _ => discard n a out)
20: 
21: theorem discard_mean (n : Nat) (a : I) (out : O) (t : Table I A)
22:     (score : O → ℚ) :
23:     lazyMean (discard n a out) t (fun r => score r.2) = score out := by
24:   induction n generalizing t with
25:   | zero => rfl
26:   | succ n ih =>
27:     simp only [discard,lazyMean]
28:     split
29:     · exact ih _
30:     · simpa only [ih] using mean_const (score out)
31: 
32: /-- Eight fixed coordinates, all naming the same initially absent address.
33: The scanner emits its first two received answers. No adaptivity is needed. -/
34: def repeatedEight (a : I) : Program I A (A × A) :=
35:   .ask a (fun x => .ask a (fun y => discard 6 a (x,y)))
36: 
37: def addressFamily (a : I) : Fin 8 → I := fun _ => a
38: 
39: omit [DecidableEq I] [Fintype A] [Nonempty A] in
40: /-- Every address in the family is absent before its (shared) first read. -/
41: theorem family_fresh (a : I) (t : Table I A) (fresh : t a = none) :
42:     ∀ b, t (addressFamily a b) = none := fun _ => fresh
43: 
44: omit [DecidableEq I] [Fintype A] [Nonempty A] in
45: /-- There really are eight reads, and every answer is the oracle's one value. -/
46: theorem repeatedEight_trace (a : I) (H : I → A) :
47:     (eval H (repeatedEight a)).1 = List.replicate 8 (a,H a) ∧
48:     (eval H (repeatedEight a)).2 = (H a,H a) := by
49:   simp [repeatedEight,discard,eval,List.replicate]
50: 
51: /-- Under the actual lazy interpreter the equality scanner succeeds surely.
52: This proof uses only one fresh step and cached-read semantics. -/
53: theorem repeated_mass (a : I) (t : Table I A) (fresh : t a = none) :
54:     lazyMean (repeatedEight a) t
55:       (fun r => if r.2.1 = r.2.2 then (1 : ℚ) else 0) = 1 := by
56:   simp only [repeatedEight,lazyMean,fresh]
57:   have step : ∀ x : A, lazyMean (discard 6 a (x,x)) (put t a x)
58:       (fun r => if r.2.1 = r.2.2 then (1 : ℚ) else 0) = 1 := by
59:     intro x
60:     simpa using discard_mean 6 a (x,x) (put t a x)
61:       (fun p => if p.1 = p.2 then (1 : ℚ) else 0)
62:   simpa [put,step] using (mean_const (X := A) (1 : ℚ))
63: 
64: /-- With independent coordinates, the same scanner has mass 1/card(A).
65: The unused six coordinates integrate to one. No finite enumeration occurs. -/
66: theorem independent_mass :
67:     mean (fun x : A => mean (fun y : A =>
68:       if x = y then (1 : ℚ) else 0)) = 1 / (Fintype.card A : ℚ) := by
69:   have inner : ∀ x : A, mean (fun y : A =>
70:       if x = y then (1 : ℚ) else 0) = 1 / (Fintype.card A : ℚ) := by
71:     intro x
72:     simp [mean]
73:   simp only [inner,mean_const]
74: 
75: /-- The actual eight-coordinate i.i.d. product law has the same mass.
76: Both resamplings are symbolic finite-oracle bijections. -/
77: theorem independent_eight_mass :
78:     mean (fun v : Fin 8 → A =>
79:       if v 0 = v 1 then (1 : ℚ) else 0) = 1 / (Fintype.card A : ℚ) := by
80:   calc
81:     _ = mean (fun x : A => mean (fun H : Fin 8 → A =>
82:         if x = H 1 then (1 : ℚ) else 0)) := by
83:       rw [resample_cell (0 : Fin 8)]
84:       apply mean_congr
85:       intro x
86:       apply mean_congr
87:       intro H
88:       simp
89:     _ = mean (fun x : A => mean (fun y : A => mean (fun _ : Fin 8 → A =>
90:         if x = y then (1 : ℚ) else 0))) := by
91:       apply mean_congr
92:       intro x
93:       rw [resample_cell (1 : Fin 8)]
94:       apply mean_congr
95:       intro y
96:       apply mean_congr
97:       intro H
98:       simp
99:     _ = _ := by simpa only [mean_const] using (independent_mass (A := A))
100: 
101: /-- Strict failure of domination for any nontrivial finite answer carrier.
102: Freshness is exactly an initially absent address, not a cached initial value.
103: The finite containment set can be {true}: the scanner returns equality. -/
104: theorem unrestricted_family_domination_false (a : I) (t : Table I A)
105:     (fresh : t a = none) (nontrivial : 1 < Fintype.card A) :
106:     ¬ (lazyMean (repeatedEight a) t
107:       (fun r => if r.2.1 = r.2.2 then (1 : ℚ) else 0) ≤
108:       mean (fun v : Fin 8 → A =>
109:         if v 0 = v 1 then (1 : ℚ) else 0)) := by
110:   rw [repeated_mass a t fresh,independent_eight_mass]
111:   have card : (1 : ℚ) < Fintype.card A := by exact_mod_cast nontrivial
112:   exact not_le_of_gt ((div_lt_one (lt_trans zero_lt_one card)).mpr card)
113: 
114: /-- The existing conditional honest-call law is satisfiable simultaneously
115: with this counterexample in adversary-continuation semantics. It cannot
116: repair coordinate aliasing by imposing an adversary query-order restriction. -/
117: theorem law_and_counterexample (a : I) (nontrivial : 1 < Fintype.card A) :
118:     ConditionalTableLawFixed (abortSimulator ()) 1 (abortCode ()) ∧
119:     ¬ (lazyMean (repeatedEight (A := A) a) (fun _ => none)
120:       (fun r => if r.2.1 = r.2.2 then (1 : ℚ) else 0) ≤
121:       mean (fun v : Fin 8 → A =>
122:         if v 0 = v 1 then (1 : ℚ) else 0)) :=
123:   ⟨abort_joint_law (),unrestricted_family_domination_false a _ rfl nontrivial⟩
124: 
125: /-- A closed, satisfiable two-answer witness; no Prop hypothesis remains. -/
126: theorem two_answer_counterexample :
127:     ConditionalTableLawFixed (abortSimulator ()) 1 (abortCode ()) ∧
128:     ¬ (lazyMean (repeatedEight (A := Fin 2) ()) (fun _ => none)
129:       (fun r => @ite ℚ (r.2.1 = r.2.2) (Classical.propDecidable _) 1 0) ≤
130:       mean (fun v : Fin 8 → Fin 2 =>
131:         @ite ℚ (v 0 = v 1) (Classical.propDecidable _) 1 0)) :=
132:   law_and_counterexample (I := Unit) (A := Fin 2) ()
133:     (by simp only [Fintype.card_fin]; omega)
134: 
135: /-- Candidate missing structural condition, stated only as a Prop.
136: Not assumed by a theorem claiming the requested domination. -/
137: def DistinctReservedCoordinates (address : Fin 8 → I) : Prop :=
138:   Function.Injective address
139: 
140: omit [DecidableEq I] in
141: theorem repeated_not_distinct (a : I) :
142:     ¬ DistinctReservedCoordinates (addressFamily a) := by
143:   intro distinct
144:   have impossible : (0 : Fin 8) = 1 := distinct rfl
145:   have := congrArg Fin.val impossible
146:   omega
147: 
148: #print axioms discard_mean
149: #print axioms family_fresh
150: #print axioms repeatedEight_trace
151: #print axioms repeated_mass
152: #print axioms independent_mass
153: #print axioms independent_eight_mass
154: #print axioms unrestricted_family_domination_false
155: #print axioms law_and_counterexample
156: #print axioms two_answer_counterexample
157: #print axioms repeated_not_distinct
158: end AspisRR.Round101
159: end
```
