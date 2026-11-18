# Round 125 exact statements

All results are authored-model or local mathematical/oracle helpers. Every definition and hypothesis is reproduced below; no client refinement or endpoint is claimed.

## AspisRR125WindowAccounting

File `lean/refine/AspisRR125WindowAccounting.lean`; SHA256 `8f3cc5a2461ba0e1ff971c9109a315928dd1108a4ba27ed9c10e8c15bba89471`.

```lean
1: import AspisRR124LabelWindowDiagnostic
2: 
3: /-! Exact parser/window accounting and a fixed-submission mass kernel.
4: These results do not assert independence of adaptively submitted bytes from
5: historical labels, or a bound for the semantic MissingLabelSHA2 event. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round125
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
11: open AspisV8PairedCommitment FS FS2 AspisR1
12: attribute [local instance] Classical.propDecidable
13: 
14: def windows (stored : Bytes) : List Bytes :=
15:   (List.range (stored.length - 31)).map (fun i => (stored.drop i).take 32)
16: 
17: theorem windows_length (stored : Bytes) :
18:     (windows stored).length = stored.length - 31 := by
19:   simp [windows]
20: 
21: theorem window_width (stored q : Bytes) (mem : q ∈ windows stored) : q.length = 32 := by
22:   obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
23:   have bound := List.mem_range.mp hi
24:   simp only [List.length_take,List.length_drop]
25:   apply Nat.min_eq_left
26:   omega
27: 
28: theorem supplied_iff (stored : Bytes) (label : State) :
29:     Round56.SuppliedLabel stored label ↔ bytes label ∈ windows stored := by
30:   constructor
31:   · rintro ⟨offset,bound,eq⟩
32:     exact List.mem_map.mpr ⟨offset,List.mem_range.mpr (by omega),eq⟩
33:   · intro mem
34:     obtain ⟨offset,bound,eq⟩ := List.mem_map.mp mem
35:     refine ⟨offset,?_,eq⟩
36:     have := List.mem_range.mp bound
37:     omega
38: 
39: /-- The model parser accepts exactly 55815 bytes: hence exactly 55784
40: possible offsets for an in-bounds 32-byte window (and at most L=55815). -/
41: theorem parsed_windows (stored : Bytes) (p : AspisR1.OraclePortCompactDraft.Parsed)
42:     (parsed : AspisOneTx.parseSummed stored = some p) :
43:     stored.length = 55815 ∧ (windows stored).length = 55784 ∧
44:       (windows stored).length ≤ 55815 := by
45:   have wire := (AspisOneTx.parseSummed_header stored p parsed).2
46:   have len := AspisOneTx.parsedSummed_length stored p parsed
47:   rw [wire] at len
48:   exact ⟨len,by rw [windows_length,len],by rw [windows_length,len]; omega⟩
49: 
50: theorem candidate_windows (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
51:     (p : AspisR1.OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
52:     (kind k : Nat) (v : AspisRR.VisitTrace.Invocation PVSim.Round23.Provenance.SRun)
53:     (candidate : Round56.Candidate D z p q kind k v) :
54:     (windows z.2.1.1.forgery.stored).length ≤ 55815 :=
55:   (parsed_windows _ p candidate.1).2.2
56: 
57: /-- Pure counting, including duplicate stored proofs and overlapping windows. -/
58: theorem campaign_windows (proofs : List Bytes)
59:     (parsed : ∀ stored ∈ proofs, ∃ p, AspisOneTx.parseSummed stored = some p) :
60:     (proofs.flatMap windows).length ≤ proofs.length * 55815 := by
61:   induction proofs with
62:   | nil => simp
63:   | cons stored rest ih =>
64:     obtain ⟨p,hp⟩ := parsed stored (by simp)
65:     have head := (parsed_windows stored p hp).2.2
66:     have tail := ih (fun s hs => parsed s (by simp [hs]))
67:     simp only [List.flatMap_cons,List.length_append,List.length_cons]
68:     omega
69: 
70: /-- Fixed submitted bytes, independent of the explicit product-uniform label
71: vector. This is a kernel, not an adaptive semantic-event theorem. -/
72: theorem fixed_submissions (B k : Nat) (proofs : List Bytes)
73:     (count : proofs.length ≤ k)
74:     (parsed : ∀ stored ∈ proofs, ∃ p, AspisOneTx.parseSummed stored = some p) :
75:     mean (fun labels : Fin B → State =>
76:       if ∃ i stored, stored ∈ proofs ∧ Round56.SuppliedLabel stored (labels i)
77:       then (1:ℚ) else 0) ≤ (k:ℚ)*55815*B/(2:ℚ)^256 := by
78:   let qs := proofs.flatMap windows
79:   have equivalence : ∀ labels : Fin B → State,
80:       (∃ i stored, stored ∈ proofs ∧ Round56.SuppliedLabel stored (labels i)) ↔
81:       (∃ i q, q ∈ qs ∧ bytes (labels i) = Round123.seedSuffix q) := by
82:     intro labels
83:     constructor
84:     · rintro ⟨i,stored,hs,hit⟩
85:       have mem := (supplied_iff stored (labels i)).mp hit
86:       refine ⟨i,bytes (labels i),List.mem_flatMap.mpr ⟨stored,hs,mem⟩,?_⟩
87:       simp [Round123.seedSuffix,bytes_length]
88:     · rintro ⟨i,q,hq,eq⟩
89:       obtain ⟨stored,hs,hw⟩ := List.mem_flatMap.mp hq
90:       have len := window_width stored q hw
91:       have suffix : Round123.seedSuffix q = q := by simp [Round123.seedSuffix,len]
92:       rw [suffix] at eq
93:       refine ⟨i,stored,hs,(supplied_iff stored (labels i)).mpr ?_⟩
94:       rw [eq]
95:       exact hw
96:   have bound := Round123.campaign_seed_guess (a := B) qs
97:   have same : mean (fun labels : Fin B → State =>
98:       if ∃ i stored, stored ∈ proofs ∧ Round56.SuppliedLabel stored (labels i)
99:       then (1:ℚ) else 0) =
100:       mean (fun labels : Fin B → State =>
101:       if ∃ i q, q ∈ qs ∧ bytes (labels i) = Round123.seedSuffix q then (1:ℚ) else 0) := by
102:     apply mean_congr
103:     intro labels
104:     by_cases h : ∃ i stored, stored ∈ proofs ∧ Round56.SuppliedLabel stored (labels i)
105:     · simp only [if_pos h,if_pos ((equivalence labels).mp h)]
106:     · simp only [if_neg h,if_neg (fun hit => h ((equivalence labels).mpr hit))]
107:   rw [same]
108:   apply le_trans bound
109:   apply div_le_div_of_nonneg_right _ (by positivity)
110:   apply mul_le_mul_of_nonneg_right _ (by positivity)
111:   have size : qs.length ≤ k*55815 :=
112:     le_trans (campaign_windows proofs parsed) (Nat.mul_le_mul_right _ count)
113:   exact_mod_cast size
114: 
115: /-- Marginal uniformity alone cannot bound a window selected as a function
116: of the label. This exact MissingAt-body witness has mass one. It is NOT a
117: Candidate/Instance-bound or source-game counterexample. -/
118: theorem label_dependent_body (o : AspisRR.Outcome) (x : AspisRR.Public)
119:     (base : PVSim.Round23.Leaf) (salt : State) :
120:     mean (fun label : State =>
121:       if Round124.LabelWindowBody o x base label salt label then (1:ℚ) else 0) = 1 := by
122:   have all : ∀ label : State, Round124.LabelWindowBody o x base label salt label :=
123:     fun label => Round124.guessed_label_body o x base label salt
124:   simp only [if_pos (all _),mean_const]
125: 
126: #print axioms windows_length
127: #print axioms window_width
128: #print axioms supplied_iff
129: #print axioms parsed_windows
130: #print axioms candidate_windows
131: #print axioms campaign_windows
132: #print axioms fixed_submissions
133: #print axioms label_dependent_body
134: end AspisRR.Round125
135: end
```
