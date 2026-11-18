# Round 122 exact statements

All results are finite model diagnostics/local oracle-helper results. No client counterexample or source-to-model refinement is claimed. All hypotheses and definitions are reproduced below.

SHA256 `d35d6ba60b54dddebcfe693d238e6c533176f4123be57c7c2735b4e3e56d1731`.

```lean
1: import AspisRR121SaltLawDiagnostic
2: 
3: /-! Round 122 statement audit. Non-honest avoidance is weaker than table
4: freshness: two independently seeded honest attempts can share an address.
5: No conclusion about the pinned client's global nonce discipline is made. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round122
9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
10: open AspisV8PairedCommitment
11: attribute [local instance] Classical.propDecidable
12: 
13: inductive ReadOrigin where
14:   | honest | adversary | sampler
15:   deriving DecidableEq
16: 
17: /-- Includes non-honest reads before OR after the honest derivation, and
18: all attempts (including ones later aborted). No conditioning is performed. -/
19: def SeedGuess {I : Type} (reads : List (ReadOrigin × I))
20:     (honestInputs : List I) : Prop :=
21:   ∃ origin input, (origin,input) ∈ reads ∧ origin ≠ .honest ∧ input ∈ honestInputs
22: 
23: theorem no_nonhonest_no_guess {I : Type} (inputs : List I) (targets : List I) :
24:     ¬ SeedGuess (inputs.map (fun i => (ReadOrigin.honest,i))) targets := by
25:   rintro ⟨origin,input,mem,nonhonest,_⟩
26:   obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
27:   cases eq
28:   exact nonhonest rfl
29: 
30: /-- The two reads are in DIFFERENT attempts; s and t below are independent
31: uniform seeds. Their public salt-frame prefix is fixed and shared. Using the
32: seed itself as the address is an injective encoding of that fixed prefix. -/
33: def honestPair {N : Nat} (s t : Fin N) : Program (Fin N) (Fin N) (Fin N × Fin N) :=
34:   .ask s (fun x => .ask t (fun y => .done (x,y)))
35: 
36: def realMass {N : Nat} [NeZero N] : ℚ :=
37:   mean (fun s : Fin N => mean (fun t : Fin N =>
38:     lazyMean (honestPair s t) (fun _ => none)
39:       (fun r => if r.2.1 = r.2.2 then 1 else 0)))
40: 
41: def idealMass {N : Nat} [NeZero N] : ℚ :=
42:   mean (fun x : Fin N => mean (fun y : Fin N =>
43:     if x = y then 1 else 0))
44: 
45: /-- Exact memoized semantics, not an assumed coupling kernel. -/
46: theorem pair_mass {N : Nat} [NeZero N] (s t : Fin N) :
47:     lazyMean (honestPair s t) (fun _ => none)
48:       (fun r => if r.2.1 = r.2.2 then (1 : ℚ) else 0) =
49:       if s = t then 1 else 1 / (N : ℚ) := by
50:   by_cases eq : s = t
51:   · subst t
52:     simp [honestPair,lazyMean,put,mean_const]
53:   · simp [honestPair,lazyMean,put,eq,Ne.symm eq,mean]
54: 
55: theorem real_mass {N : Nat} [NeZero N] :
56:     realMass (N := N) = 1/(N : ℚ) + (1-1/(N : ℚ))/(N : ℚ) := by
57:   unfold realMass
58:   simp_rw [pair_mass]
59:   have inner : ∀ s : Fin N, mean (fun t : Fin N =>
60:       if s = t then (1 : ℚ) else 1/(N : ℚ)) =
61:       1/(N : ℚ) + (1-1/(N : ℚ))/(N : ℚ) := by
62:     intro s
63:     have eq : (fun t : Fin N => if s = t then (1 : ℚ) else 1/(N : ℚ)) =
64:         (fun t => 1/(N : ℚ) + if s = t then 1-1/(N : ℚ) else 0) := by
65:       funext t; split <;> simp_all
66:     rw [eq]
67:     simp [mean,Finset.sum_add_distrib]
68:     field_simp
69:   simp only [inner,mean_const]
70: 
71: theorem ideal_mass {N : Nat} [NeZero N] :
72:     idealMass (N := N) = 1/(N : ℚ) := by
73:   simp [idealMass,mean]
74: 
75: /-- Strict UNCONDITIONED law separation. No posterior is used. -/
76: theorem hop_fails {N : Nat} [NeZero N] (large : 2 ≤ N) :
77:     idealMass (N := N) < realMass (N := N) := by
78:   rw [ideal_mass,real_mass]
79:   have hn : (1 : ℚ) < N := by exact_mod_cast large
80:   have hp : (0 : ℚ) < N := lt_trans (by norm_num) hn
81:   have hi : 1/(N : ℚ) < 1 := (div_lt_one hp).2 hn
82:   have : 0 < (1-1/(N : ℚ))/(N : ℚ) := div_pos (sub_pos.mpr hi) hp
83:   linarith
84: 
85: theorem actual_width_hop_fails :
86:     idealMass (N := 2^Round121.seedWidth) < realMass (N := 2^Round121.seedWidth) :=
87:   hop_fails (by norm_num [Round121.seedWidth])
88: 
89: /-- Both draws in realMass have exactly E3's conditional seed law: the
90: second context may include the first seed and all of the first attempt. -/
91: theorem e3_at_both_cuts :
92:     Round121.CoinLawE3 (fun (_ : Unit) score => mean score) ∧
93:     Round121.CoinLawE3 (fun (_ : Round121.Seed × Round121.Seed) score => mean score) :=
94:   ⟨Round121.coinLawE3_satisfier,Round121.coinLawE3_satisfier⟩
95: 
96: /-- Even a table containing an earlier HONEST answer violates the exact
97: fresh-cell premise of round 102. Non-honest avoidance does not fix this. -/
98: theorem honest_cache_not_fresh {N : Nat} (s x : Fin N) :
99:     put (fun _ : Fin N => none) s x s ≠ none := by
100:   simp [put]
101: 
102: /-- The bad event has ZERO mass in the counterexample. In particular its
103: requested bound holds at Q_H=Q_S=0 and A=2, yet the hop still fails. -/
104: theorem seedGuess_mass_zero {N : Nat} [NeZero N] :
105:     mean (fun s : Fin N => mean (fun t : Fin N =>
106:       if SeedGuess ([s,t].map (fun i => (ReadOrigin.honest,i))) [s,t]
107:         then (1 : ℚ) else 0)) = 0 := by
108:   simp only [if_neg (no_nonhonest_no_guess _ _),mean_const]
109: 
110: #print axioms no_nonhonest_no_guess
111: #print axioms pair_mass
112: #print axioms real_mass
113: #print axioms ideal_mass
114: #print axioms hop_fails
115: #print axioms actual_width_hop_fails
116: #print axioms e3_at_both_cuts
117: #print axioms honest_cache_not_fresh
118: #print axioms seedGuess_mass_zero
119: end AspisRR.Round122
120: end
```
