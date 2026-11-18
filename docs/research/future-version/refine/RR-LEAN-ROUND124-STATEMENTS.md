# Round 124 exact statements

All results are authored-model or local mathematical/oracle helpers. Every definition and hypothesis is reproduced below; no client refinement or endpoint is claimed.

## AspisRR124IdealMass

File `lean/refine/AspisRR124IdealMass.lean`; SHA256 `056345c1d0789fe4612cdab352269873aad372cbafc6671721fe450f779cf6ac`.

```lean
1: import AspisRR123SeedGuessBound
2: import AspisRR120AliasDesign
3: 
4: /-! Partial obligation 12: exact salted-address birthday kernel. This does not
5: identify the semantic MissingLabelSHA2 event with a hidden-salt guess. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round124
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
11: open AspisV8PairedCommitment PVSim.Round23
12: attribute [local instance] Classical.propDecidable
13: 
14: def honestLeaves (S_h : Nat) : Nat := 16*S_h*3*2^18
15: 
16: def epsilon12 (S_h Q_H Q_S : Nat) (seedGuess : ℚ) : ℚ :=
17:   (Nat.choose (honestLeaves S_h) 2 : ℚ)/(2:ℚ)^256 +
18:   ((Q_H+Q_S : Nat) : ℚ)*honestLeaves S_h/(2:ℚ)^256 + seedGuess
19: 
20: variable {A : Type} [Fintype A] [Nonempty A]
21: 
22: theorem coordinate {n : Nat} (i : Fin n) (f : A → ℚ) :
23:     mean (fun v : Fin n → A => f (v i)) = mean f := by
24:   induction n with
25:   | zero => exact Fin.elim0 i
26:   | succ n ih =>
27:     rw [Round102.mean_fin_succ]
28:     refine Fin.cases ?_ (fun j => ?_) i
29:     · simp [Fin.cons,mean_const]
30:     · simp only [Fin.cons_succ]
31:       rw [ih j,mean_const]
32: 
33: /-- Pair law for distinct coordinates of the product-uniform vector. -/
34: theorem pair_mass {n : Nat} (i j : Fin n) (ne : i ≠ j) :
35:     mean (fun salt : Fin n → A => if salt i = salt j then (1:ℚ) else 0) =
36:       1/(Fintype.card A : ℚ) := by
37:   induction n with
38:   | zero => exact Fin.elim0 i
39:   | succ n ih =>
40:     rw [Round102.mean_fin_succ]
41:     revert ne
42:     refine Fin.cases ?_ (fun i => ?_) i <;>
43:       refine Fin.cases ?_ (fun j => ?_) j
44:     · intro ne; exact False.elim (ne rfl)
45:     · intro _
46:       simp only [Fin.cons_zero,Fin.cons_succ]
47:       calc
48:         _ = mean (fun a : A => mean (fun b : A => if a = b then (1:ℚ) else 0)) := by
49:           apply mean_congr; intro a
50:           exact coordinate j (fun b => if a = b then (1:ℚ) else 0)
51:         _ = _ := by simp [mean]
52:     · intro _
53:       simp only [Fin.cons_zero,Fin.cons_succ]
54:       calc
55:         _ = mean (fun a : A => mean (fun b : A => if b = a then (1:ℚ) else 0)) := by
56:           apply mean_congr; intro a
57:           exact coordinate i (fun b => if b = a then (1:ℚ) else 0)
58:         _ = _ := by simp [mean]
59:     · intro ne
60:       have different : i ≠ j := fun h => ne (congrArg Fin.succ h)
61:       simp only [Fin.cons_succ,ih i j different,mean_const]
62: 
63: abbrev Pair (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}
64: 
65: theorem pair_count (n : Nat) : Fintype.card (Pair n) = Nat.choose n 2 := by
66:   change Fintype.card {p : Fin n × Fin n // p.1 < p.2} = _
67:   rw [Fintype.card_subtype]
68:   have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))
69:   simpa using h
70: 
71: /-- No independence premise is hidden in this event: its law is explicitly
72: mean over the entire finite vector. Count each unordered pair exactly once. -/
73: theorem birthday_generic (n : Nat) :
74:     mean (fun salt : Fin n → A =>
75:       if ∃ i j, i < j ∧ salt i = salt j then (1:ℚ) else 0) ≤
76:         (Nat.choose n 2 : ℚ)/(Fintype.card A : ℚ) := by
77:   have union : mean (fun salt : Fin n → A =>
78:       if ∃ p : Pair n, salt p.val.1 = salt p.val.2 then (1:ℚ) else 0) ≤
79:       ∑ p : Pair n, mean (fun salt : Fin n → A =>
80:         if salt p.val.1 = salt p.val.2 then (1:ℚ) else 0) :=
81:     Round123.finite_union (T := Fin n → A) (U := Pair n)
82:       (fun salt p => salt p.val.1 = salt p.val.2)
83:   have eq : ∀ salt : Fin n → A,
84:       (∃ i j, i < j ∧ salt i = salt j) ↔
85:         ∃ p : Pair n, salt p.val.1 = salt p.val.2 := by
86:     intro salt
87:     constructor
88:     · rintro ⟨i,j,lt,hit⟩; exact ⟨⟨(i,j),lt⟩,hit⟩
89:     · rintro ⟨p,hit⟩; exact ⟨p.val.1,p.val.2,p.property,hit⟩
90:   simp_rw [← eq] at union
91:   apply le_trans union
92:   have each : ∀ p : Pair n,
93:       mean (fun salt : Fin n → A => if salt p.val.1 = salt p.val.2 then (1:ℚ) else 0) =
94:         1/(Fintype.card A : ℚ) := fun p => pair_mass _ _ (ne_of_lt p.property)
95:   apply le_of_eq
96:   calc
97:     _ = ∑ _p : Pair n, 1/(Fintype.card A : ℚ) := by
98:       apply Finset.sum_congr rfl
99:       intro p _
100:       exact each p
101:     _ = _ := by simp [pair_count,div_eq_mul_inv]
102: 
103: theorem birthday (n : Nat) :
104:     mean (fun salt : Fin n → State =>
105:       if ∃ i j, i < j ∧ salt i = salt j then (1:ℚ) else 0) ≤
106:         (Nat.choose n 2 : ℚ)/(2:ℚ)^256 := by
107:   have card : Fintype.card State = 2^256 := by
108:     simp [State,AspisV8R19.DuplexFrames.Byte]
109:   convert birthday_generic (A := State) n using 1
110:   · apply mean_congr
111:     intro salt
112:     by_cases h : ∃ i j, i < j ∧ salt i = salt j <;> simp [h]
113:   · norm_num [card]
114: 
115: /-- Exact address equality implies equal last-32-byte salts, even with
116: arbitrary variable-length payloads. Equality of salts alone is not sufficient. -/
117: theorem address_salt (l m : Leaf) (eq : l.address = m.address) : l.salt = m.salt := by
118:   have suffix (l : Leaf) : Round123.seedSuffix l.address = bytes l.salt := by
119:     simp [Round123.seedSuffix,Leaf.address,AspisRR.Fixed.saltedLeafAddress,
120:       AspisR1.BinMerkle32Leaf.leafInput,List.append_assoc,bytes_length,List.drop_append]
121:   exact AspisRR.ReadScope.bytes_injective (by
122:     rw [← suffix l,← suffix m,eq])
123: 
124: /-- Payloads, tags and all other template fields may depend on the whole
125: salt vector. The event still compares the EXACT Leaf.address bytes. -/
126: def ExactAddressDuplicate {n : Nat} (template : (Fin n → State) → Fin n → Leaf)
127:     (salt : Fin n → State) : Prop :=
128:   ∃ i j, i < j ∧
129:     ({template salt i with salt := salt i} : Leaf).address =
130:       ({template salt j with salt := salt j} : Leaf).address
131: 
132: theorem exact_address_birthday {n : Nat}
133:     (template : (Fin n → State) → Fin n → Leaf) :
134:     mean (fun salt => if ExactAddressDuplicate template salt then (1:ℚ) else 0) ≤
135:       (Nat.choose n 2 : ℚ)/(2:ℚ)^256 := by
136:   apply le_trans (FS.mean_mono (fun salt => ?_)) (birthday n)
137:   by_cases hit : ExactAddressDuplicate template salt
138:   · obtain ⟨i,j,lt,eq⟩ := hit
139:     have same : salt i = salt j := address_salt _ _ eq
140:     simp [if_pos (show ExactAddressDuplicate template salt from ⟨i,j,lt,eq⟩),
141:       if_pos (show ∃ i j, i < j ∧ salt i = salt j from ⟨i,j,lt,same⟩)]
142:   · simp only [if_neg hit]
143:     split <;> norm_num
144: 
145: /-- A tree is explicit inventory data, independent of the leaf's tag. -/
146: def SaveInventory {n : Nat} (z : AspisRR.Round56.Observation)
147:     (tree : Fin n → PVSim.Round23.Provenance.Tree) (leaves : Fin n → Leaf) : Prop :=
148:   ∀ t l, Round67.HonestSave z.2.2.2 t l → ∃ i,
149:     Round67.coordinate t l = Round67.coordinate (tree i) (leaves i) ∧
150:     l.address = (leaves i).address
151: 
152: theorem duplicate_inventory {n : Nat} (z : AspisRR.Round56.Observation)
153:     (tree : Fin n → PVSim.Round23.Provenance.Tree) (leaves : Fin n → Leaf)
154:     (inventory : SaveInventory z tree leaves) (hit : Round67.DuplicateHonestLeaf z) :
155:     ∃ i j, i < j ∧ (leaves i).address = (leaves j).address := by
156:   obtain ⟨t,u,l,m,hl,hm,diff,eq⟩ := hit
157:   obtain ⟨i,ci,ai⟩ := inventory t l hl
158:   obtain ⟨j,cj,aj⟩ := inventory u m hm
159:   have ne : i ≠ j := by
160:     intro same; subst j
161:     exact diff (ci.trans cj.symm)
162:   have same : (leaves i).address = (leaves j).address := ai.symm.trans (eq.trans aj)
163:   rcases lt_or_gt_of_ne ne with lt | gt
164:   · exact ⟨i,j,lt,same⟩
165:   · exact ⟨j,i,gt,same.symm⟩
166: 
167: theorem duplicateHonestLeaf_bound (S_h : Nat)
168:     (z : (Fin (honestLeaves S_h) → State) → AspisRR.Round56.Observation)
169:     (tree : Fin (honestLeaves S_h) → PVSim.Round23.Provenance.Tree)
170:     (template : (Fin (honestLeaves S_h) → State) → Fin (honestLeaves S_h) → Leaf)
171:     (inventory : ∀ salt, SaveInventory (z salt) tree
172:       (fun i => {template salt i with salt := salt i})) :
173:     mean (fun salt => if Round67.DuplicateHonestLeaf (z salt) then (1:ℚ) else 0) ≤
174:       (Nat.choose (16*S_h*3*2^18) 2 : ℚ)/(2:ℚ)^256 := by
175:   have point : ∀ salt,
176:       (if Round67.DuplicateHonestLeaf (z salt) then (1:ℚ) else 0) ≤
177:       (if ExactAddressDuplicate template salt then (1:ℚ) else 0) := by
178:     intro salt
179:     by_cases h : Round67.DuplicateHonestLeaf (z salt)
180:     · have inc : ExactAddressDuplicate template salt :=
181:         duplicate_inventory _ tree _ (inventory salt) h
182:       simp only [if_pos h,if_pos inc,le_refl]
183:     · simp only [if_neg h]; split <;> norm_num
184:   exact le_trans (FS.mean_mono point) (exact_address_birthday template)
185: 
186: /-- Fixed-list hidden-salt guessing kernel. This is NOT an identification of
187: MissingLabelSHA2 with salt guessing, nor a posterior entropy assertion. -/
188: theorem hidden_salt_guesses (S_h Q_H Q_S : Nat) (qs : List Bytes)
189:     (budget : qs.length ≤ Q_H+Q_S) :
190:     mean (fun salt : Fin (honestLeaves S_h) → State =>
191:       if ∃ i q, q ∈ qs ∧ bytes (salt i) = Round123.seedSuffix q then (1:ℚ) else 0) ≤
192:         ((Q_H+Q_S : Nat) : ℚ)*honestLeaves S_h/(2:ℚ)^256 := by
193:   apply le_trans (Round123.campaign_seed_guess qs)
194:   apply div_le_div_of_nonneg_right _ (by positivity)
195:   apply mul_le_mul_of_nonneg_right _ (by positivity)
196:   exact_mod_cast budget
197: 
198: #print axioms duplicate_inventory
199: #print axioms duplicateHonestLeaf_bound
200: #print axioms hidden_salt_guesses
201: #print axioms coordinate
202: #print axioms birthday_generic
203: #print axioms pair_mass
204: #print axioms pair_count
205: #print axioms birthday
206: #print axioms address_salt
207: #print axioms exact_address_birthday
208: end AspisRR.Round124
209: end
```

## AspisRR124LabelWindowDiagnostic

File `lean/refine/AspisRR124LabelWindowDiagnostic.lean`; SHA256 `e121011623dc6aa661e6e1a0dc92c5a086749770b320f7b2efcc5ff0820a0d34`.

```lean
1: import AspisRR124IdealMass
2: 
3: /-! Exact retained label-window body. These are diagnostics, NOT a
4: counterexample to the complete Candidate/Instance-bound event in the game. -/
5: set_option autoImplicit false
6: noncomputable section
7: namespace AspisRR.Round124
8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
10: open AspisV8PairedCommitment PVSim.Round23 PVSim.Round23.Provenance
11: open AspisRR AspisRR.Repaired AspisRR.VisitTrace
12: attribute [local instance] Classical.propDecidable
13: 
14: /-- Stored bytes contain a fixed label guess, independent of both random
15: salt and random label. The private historical read remains fully recorded. -/
16: def labelObservation (o : Outcome) (x : Public) (base : Leaf)
17:     (guess salt label : State) : Round56.Observation :=
18:   let l := {base with salt := salt, label := label}
19:   Round56.testObservation {o with forgery := {o.forgery with stored := bytes guess}}
20:     [(l.address,l.label)] [.simulator] [Round56.hidden x l]
21: 
22: def LabelWindowBody (o : Outcome) (x : Public) (base : Leaf)
23:     (guess salt label : State) : Prop :=
24:   let l := {base with salt := salt, label := label}
25:   Round56.MissingAt (labelObservation o x base guess salt label)
26:     (Round56.hidden x l) l.instanceId .C1 l.root
27: 
28: /-- Equality to the supplied label guess suffices, with EVERY salt. No salt
29: or preimage appears in the stored proof in this diagnostic. -/
30: theorem guessed_label_body (o : Outcome) (x : Public) (base : Leaf)
31:     (guess salt : State) : LabelWindowBody o x base guess salt guess := by
32:   exact Round56.missing_satisfier o x {base with salt := salt,label := guess}
33: 
34: /-- Even independent uniform salt and label allow a label-only guess. This
35: is a lower bound on the exact MissingAt BODY, not on MissingLabelSHA2. The
36: Candidate/Instance and operational/source attachments remain to be proved. -/
37: theorem blind_label_body_positive (o : Outcome) (x : Public) (base : Leaf)
38:     (guess : State) :
39:     1/(2:ℚ)^256 ≤ mean (fun salt : State => mean (fun label : State =>
40:       if LabelWindowBody o x base guess salt label then (1:ℚ) else 0)) := by
41:   have card : Fintype.card State = 2^256 := by
42:     simp [State,AspisV8R19.DuplexFrames.Byte]
43:   have lower : ∀ salt : State,
44:       mean (fun label : State => if label = guess then (1:ℚ) else 0) ≤
45:       mean (fun label : State =>
46:         if LabelWindowBody o x base guess salt label then (1:ℚ) else 0) := by
47:     intro salt
48:     apply FS.mean_mono
49:     intro label
50:     by_cases eq : label = guess
51:     · subst label
52:       simp [guessed_label_body o x base guess salt]
53:     · simp only [if_neg eq]
54:       split <;> norm_num
55:   have mass : mean (fun label : State => if label = guess then (1:ℚ) else 0) =
56:       1/(2:ℚ)^256 := by norm_num [mean,card]
57:   have h := FS.mean_mono lower
58:   simpa only [mass,mean_const] using h
59: 
60: theorem inventory_empty (o : Outcome) :
61:     SaveInventory (Round56.testObservation o [] [] [])
62:       (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i) := by
63:   rintro t l ⟨v,mem,_⟩
64:   simp [Round56.testObservation] at mem
65: 
66: theorem inventory_violator (o : Outcome) (x : Public) (l : Leaf) :
67:     ¬ SaveInventory (Round56.testObservation o [(l.address,l.label)] [.simulator]
68:       [Round56.hidden x l])
69:       (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i) := by
70:   intro inv
71:   have read := Round56.hidden_read o x l
72:   have saved := Round120.leafRead_save _ 0 _ 0 .C1 l rfl read
73:   obtain ⟨i,_⟩ := inv .C1 l saved
74:   exact Fin.elim0 i
75: 
76: #print axioms guessed_label_body
77: #print axioms blind_label_body_positive
78: #print axioms inventory_empty
79: #print axioms inventory_violator
80: end AspisRR.Round124
81: end
```
