# Round 123 exact statements

All results are authored-model or local mathematical/oracle helpers. Every definition and hypothesis is reproduced below; no client refinement or endpoint is claimed.

## AspisRR123SaltInputs

File `lean/refine/AspisRR123SaltInputs.lean`; SHA256 `95c03bee9bcedf40ce20432fd4127ac3fafce7014b114956522f5f12c9535533`.

```lean
1: import AspisRR122SeedGuessDiagnostic
2: import AspisRR95InstancePerCall
3: 
4: /-! Byte-layout facts mirrored from CarrierFacts at 4c8cb2045cb, not imported.
5: Distinctness concerns logical salt coordinates, with cached re-reads retained.
6: No nonce filesystem or client execution refinement is asserted. -/
7: set_option autoImplicit false
8: noncomputable section
9: namespace AspisRR.Round123
10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
12: open AspisV8PairedCommitment AspisRR.Repaired AspisRR.Operational
13: open PVSim.Round23 PVSim.Round23.Provenance
14: open FS FS2 AspisRR.VisitTrace Round50
15: attribute [local instance] Classical.propDecidable
16: 
17: private theorem le_succ (n k : Nat) :
18:     (List.range (k+1)).map (fun j => (⟨n / 256^j % 256, by omega⟩ : Fin 256)) =
19:     ⟨n % 256, by omega⟩ :: (List.range k).map
20:       (fun j => (⟨(n/256) / 256^j % 256, by omega⟩ : Fin 256)) := by
21:   simp [List.range_succ_eq_map, List.map_map, Nat.pow_succ,
22:     Nat.div_div_eq_div_mul, Nat.mul_comm]
23: 
24: private theorem le_injective (k n m : Nat) (hn : n < 256^k) (hm : m < 256^k)
25:     (h : (List.range k).map (fun j => (⟨n / 256^j % 256, by omega⟩ : Fin 256)) =
26:       (List.range k).map (fun j => (⟨m / 256^j % 256, by omega⟩ : Fin 256))) : n = m := by
27:   induction k generalizing n m with
28:   | zero => simp at hn hm; omega
29:   | succ k ih =>
30:     rw [le_succ,le_succ] at h
31:     have hd := congrArg Fin.val (List.cons.inj h).1
32:     change n % 256 = m % 256 at hd
33:     have hn' : n/256 < 256^k := by
34:       apply (Nat.div_lt_iff_lt_mul (by omega)).2
35:       simpa [Nat.pow_succ,Nat.mul_comm] using hn
36:     have hm' : m/256 < 256^k := by
37:       apply (Nat.div_lt_iff_lt_mul (by omega)).2
38:       simpa [Nat.pow_succ,Nat.mul_comm] using hm
39:     have hq := ih _ _ hn' hm' (List.cons.inj h).2
40:     have := Nat.div_add_mod n 256
41:     have := Nat.div_add_mod m 256
42:     omega
43: 
44: theorem le32_injective : Function.Injective Round121.le32 := by
45:   intro i j h
46:   apply Fin.ext
47:   exact le_injective 4 i.val j.val (by simpa using i.isLt) (by simpa using j.isLt) h
48: 
49: /-- All fixed-width fields, not merely the last seed, are recoverable. -/
50: theorem salt_fields (a n b m s t : State) (tag other : Fin 256)
51:     (i j : Fin (2^32))
52:     (h : Round121.saltFrame a n tag i s = Round121.saltFrame b m other j t) :
53:     a = b ∧ n = m ∧ tag = other ∧ i = j ∧ s = t := by
54:   have body : bytes a ++ bytes n ++ [tag] ++ Round121.le32 i ++ bytes s =
55:       bytes b ++ bytes m ++ [other] ++ Round121.le32 j ++ bytes t := by
56:     apply List.append_cancel_left (by simpa only [Round121.saltFrame,List.append_assoc] using h)
57:   have ab := congrArg (fun l : Bytes => l.take 32) body
58:   have nm := congrArg (fun l : Bytes => (l.drop 32).take 32) body
59:   have tags := congrArg (fun l : Bytes => (l.drop 64).head?) body
60:   have ij := congrArg (fun l : Bytes => (l.drop 65).take 4) body
61:   have st := congrArg (fun l : Bytes => l.drop 69) body
62:   have len : ∀ i, (Round121.le32 i).length = 4 := fun _ => by simp [Round121.le32]
63:   simp [List.append_assoc,bytes_length,List.drop_append,len] at ab nm tags ij st
64:   exact ⟨ReadScope.bytes_injective ab,ReadScope.bytes_injective nm,
65:     tags,le32_injective ij,ReadScope.bytes_injective st⟩
66: 
67: theorem salt_seed_injective (a n : State) (tag : Fin 256) (i : Fin (2^32)) :
68:     Function.Injective (Round121.saltFrame a n tag i) := by
69:   intro s t h
70:   exact (salt_fields a n a n s t tag tag i i h).2.2.2.2
71: 
72: theorem salt_index_injective (a n s : State) (tag : Fin 256) :
73:     Function.Injective (fun i => Round121.saltFrame a n tag i s) := by
74:   intro i j h
75:   exact (salt_fields a n a n s s tag tag i j h).2.2.2.1
76: 
77: /-- Symbolic conversion avoids reducing a nested byte-array loop for each
78: literal byte. This is a Lean library helper, not an external contract. -/
79: theorem byteArray_list_data (bs : ByteArray) : bs.toList = bs.data.toList := by
80:   have aux : ∀ n i r, bs.size-i = n →
81:       ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
82:     intro n
83:     induction n using Nat.strong_induction_on with
84:     | h n ih =>
85:       intro i r measure
86:       rw [ByteArray.toList.loop]
87:       split
88:       · rename_i lt
89:         rw [ih (bs.size-(i+1)) (by omega) (i+1) (bs.get! i::r) rfl]
90:         have hi : i < bs.data.toList.length := by simpa using lt
91:         rw [List.drop_eq_getElem_cons hi]
92:         have get : bs.get! i = bs.data.toList[i] := by
93:           cases bs with
94:           | mk data =>
95:             change i < data.size at lt
96:             simpa only [ByteArray.get!,Array.getElem_toList] using getElem!_pos data i lt
97:         simp [List.reverse_cons,List.append_assoc,get]
98:       · rename_i ge
99:         have nil : bs.data.toList.drop i = [] := List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_gt ge)
100:         simp [nil]
101:   simpa only [ByteArray.toList,List.reverse_nil,List.nil_append,List.drop_zero] using
102:     aux bs.size 0 [] (by omega)
103: 
104: theorem salt_domain : Round121.ascii "aspis:state-only:private-leaf-salt:v1" =
105:     Round84.privateTag 6 := by
106:   unfold Round121.ascii
107:   rw [String.toUTF8_eq_toByteArray,← String.utf8Encode_toList]
108:   norm_num [Round84.privateTag,List.utf8Encode,String.utf8EncodeChar,
109:     byteArray_list_data,List.toList_data_toByteArray]
110: 
111: /-- Salt domain 6 has the exact production total width 138. -/
112: theorem salt_frame (x : Public) (a n s : State) (tag : Fin 256) (i : Fin (2^32)) :
113:     Round84.Frame x .tagged (Round121.saltFrame a n tag i s) := by
114:   have domain := salt_domain
115:   simp only [Round121.saltFrame,domain,List.append_assoc]
116:   change Round84.Frame x .tagged (Round84.privateTag 6 ++
117:     (bytes a ++ bytes n ++ [tag] ++ Round121.le32 i ++ bytes s))
118:   apply Round84.Frame.tagged
119:   simp [Round84.privateTag,Round84.privateTotal,bytes_length,Round121.le32]
120: 
121: /-- Every other private tag, including repeated attempt-binding reads. -/
122: theorem salt_other_tag (a n s : State) (tag : Fin 256) (i : Fin (2^32))
123:     (k : Fin 8) (tail : Bytes) (different : k ≠ 6) :
124:     Round121.saltFrame a n tag i s ≠ Round84.privateTag k ++ tail := by
125:   have domain := salt_domain
126:   simpa only [Round121.saltFrame,domain,List.append_assoc] using
127:     Round84.private_tags_separate 6 k (bytes a ++ bytes n ++ [tag] ++ Round121.le32 i ++ bytes s) tail (Ne.symm different)
128: 
129: /-- The two parts needed for presampling a run's coordinate inventory. -/
130: def SaltInputsDistinct {c : Nat} (address : Fin c → Bytes) (otherReads : List Bytes) : Prop :=
131:   Function.Injective address ∧ ∀ i q, q ∈ otherReads → address i ≠ q
132: 
133: /-- Layout/count source attachment: coordinates are (attempt, tree tag, u32
134: index). A repeated logical read uses the same coordinate, not a new salt.
135: This Prop contains no address-distinctness or probability conclusion. -/
136: def CoordinateInventory {a c : Nat} (owner : Fin c → Fin a)
137:     (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32)) : Prop :=
138:   Function.Injective (fun i => (owner i,tag i,index i))
139: 
140: theorem inventory_satisfier {a : Nat} :
141:     CoordinateInventory (fun i : Fin a => i) (fun _ => 0) (fun _ => 0) := by
142:   intro i j h
143:   exact congrArg Prod.fst h
144: 
145: theorem inventory_violator :
146:     ¬ CoordinateInventory (fun _ : Fin 2 => (0 : Fin 1)) (fun _ => 0) (fun _ => 0) := by
147:   intro h
148:   have bad := congrArg Fin.val (h (a₁ := 0) (a₂ := 1) rfl)
149:   norm_num at bad
150: 
151: /-- Remaining frame-source attachment. All other honest reads have either
152: another kind or another private domain. It is a syntax/width census, not
153: an oracle independence assumption. -/
154: def OtherHonestFrames (x : Public) (reads : List Bytes) : Prop :=
155:   ∀ q ∈ reads, (∃ k, k ≠ Round84.Kind.tagged ∧ Round84.Frame x k q) ∨
156:     ∃ k tail, k ≠ (6 : Fin 8) ∧ q = Round84.privateTag k ++ tail
157: 
158: theorem other_frames_satisfier (x : Public) (s : State) :
159:     OtherHonestFrames x [Fixed.challengeInput s] := by
160:   intro q h
161:   have eq := List.mem_singleton.mp h
162:   subst q
163:   exact Or.inl ⟨.squeeze,(by intro h; cases h),Round84.Frame.squeeze s⟩
164: 
165: theorem salt_inputs_distinct {a c : Nat} (x : Public)
166:     (binding nonce seed : Fin a → State) (owner : Fin c → Fin a)
167:     (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
168:     (inventory : CoordinateInventory owner tag index)
169:     (reserved : Function.Injective nonce) (otherReads : List Bytes)
170:     (frames : OtherHonestFrames x otherReads) :
171:     SaltInputsDistinct (fun i => Round121.saltFrame (binding (owner i))
172:       (nonce (owner i)) (tag i) (index i) (seed (owner i))) otherReads := by
173:   constructor
174:   · intro i j h
175:     have fields := salt_fields _ _ _ _ _ _ _ _ _ _ h
176:     apply inventory
177:     change (owner i,tag i,index i) = (owner j,tag j,index j)
178:     rw [reserved fields.2.1,fields.2.2.1,fields.2.2.2.1]
179:   · intro i q mem
180:     rcases frames q mem with ⟨k,ne,frame⟩ | ⟨k,tail,ne,eq⟩
181:     · exact Round84.frames_separate (salt_frame x _ _ _ _ _) frame (Ne.symm ne)
182:     · rw [eq]
183:       exact salt_other_tag _ _ _ _ _ k tail ne
184: 
185: /-- Nonce-as-instance source attachment to round95's existing ledger. It
186: only records occurrence, carried id, nonce encoding and call indexing. -/
187: def NonceAttachment {a : Nat} (calls : List (Invocation SRun))
188:     (nonce : Fin a → State) (nonceId : State → Nat) (callIndex : Fin a → Nat)
189:     (inv : Fin a → Invocation SRun) (id : Fin a → CommitmentId) : Prop :=
190:   Function.Injective callIndex ∧ ∀ i,
191:     calls[callIndex i]? = some (inv i) ∧
192:     Round95.Carries (inv i).call.privateRun (id i) ∧
193:     (id i).attempt = nonceId (nonce i)
194: 
195: theorem nonce_distinct {a : Nat} (calls : List (Invocation SRun))
196:     (nonce : Fin a → State) (nonceId : State → Nat) (callIndex : Fin a → Nat)
197:     (inv : Fin a → Invocation SRun) (id : Fin a → CommitmentId)
198:     (ledger : Round95.InstancePerCall calls)
199:     (attach : NonceAttachment calls nonce nonceId callIndex inv id) :
200:     Function.Injective nonce := by
201:   intro i j eq
202:   by_contra ne
203:   exact ledger _ _ _ _ _ _ (attach.2 i).1 (attach.2 j).1
204:     (attach.2 i).2.1 (attach.2 j).2.1 (fun h => ne (attach.1 h))
205:     (by rw [(attach.2 i).2.2,(attach.2 j).2.2,eq])
206: 
207: /-- A production-width salt cannot be misclassified as an OTHER read. -/
208: theorem other_frames_violator (x : Public) (a n s : State)
209:     (tag : Fin 256) (i : Fin (2^32)) :
210:     ¬ OtherHonestFrames x [Round121.saltFrame a n tag i s] := by
211:   intro h
212:   rcases h (Round121.saltFrame a n tag i s) (by simp) with ⟨k,ne,frame⟩ | ⟨k,tail,ne,eq⟩
213:   · exact Round84.frames_separate (salt_frame x a n s tag i) frame (Ne.symm ne) rfl
214:   · exact salt_other_tag a n s tag i k tail ne eq
215: 
216: /-- Nonempty witness on round95's actual singleton occurrence ledger. The
217: encoding is a model parameter; no byte-to-Nat implementation is asserted. -/
218: theorem nonce_attachment_satisfier (x : Public) (l : Leaf) (s : State) :
219:     NonceAttachment [Round56.hidden x l] (fun _ : Fin 1 => s)
220:       (fun _ => l.instanceId.attempt) (fun _ => 0)
221:       (fun _ => Round56.hidden x l) (fun _ => l.instanceId) := by
222:   refine ⟨fun _ _ _ => Subsingleton.elim _ _,?_⟩
223:   intro i
224:   refine ⟨rfl,?_,rfl⟩
225:   exact Round95.saved_carries _ .C1 l
226:     ⟨l.label,false,false,(l.label,[]),by simp [Round56.hidden,Round47.replay]⟩
227: 
228: /-- Mismatched nonce identity violates the source attachment even for one
229: otherwise valid honest call. -/
230: theorem nonce_attachment_violator (x : Public) (l : Leaf) (s : State) :
231:     ¬ NonceAttachment [Round56.hidden x l] (fun _ : Fin 1 => s)
232:       (fun _ => l.instanceId.attempt+1) (fun _ => 0)
233:       (fun _ => Round56.hidden x l) (fun _ => l.instanceId) := by
234:   intro h
235:   have bad := (h.2 0).2.2
236:   change l.instanceId.attempt = l.instanceId.attempt+1 at bad
237:   omega
238: 
239: #print axioms other_frames_violator
240: #print axioms nonce_attachment_satisfier
241: #print axioms nonce_attachment_violator
242: #print axioms byteArray_list_data
243: #print axioms salt_domain
244: #print axioms le32_injective
245: #print axioms salt_fields
246: #print axioms salt_seed_injective
247: #print axioms salt_index_injective
248: #print axioms salt_frame
249: #print axioms salt_other_tag
250: #print axioms inventory_satisfier
251: #print axioms inventory_violator
252: #print axioms other_frames_satisfier
253: #print axioms salt_inputs_distinct
254: #print axioms nonce_distinct
255: end AspisRR.Round123
256: end
```

## AspisRR123SeedHop

File `lean/refine/AspisRR123SeedHop.lean`; SHA256 `43cccdf46167efc0964f0ef0adfc29347abeaa52cc411fa072cb18ae555bbeee`.

```lean
1: import AspisRR123SaltInputs
2: 
3: /-! Exact identical-until-bad construction. Stop when two ACTUALLY executed
4: logical queries first map to the same physical input. No unused planned
5: coordinate is included in the bad event. Repeated reads of one logical cell
6: retain cache semantics in both games. -/
7: set_option autoImplicit false
8: noncomputable section
9: namespace AspisRR.Round123
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
11: open AspisV8PairedCommitment
12: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
13: attribute [local instance] Classical.propDecidable
14: variable {I J A O : Type} [DecidableEq I] [DecidableEq J] [Fintype A] [Nonempty A]
15: 
16: def lower (f : I → J) : Program I A O → Program J A O
17:   | .done o => .done o
18:   | .ask i next => .ask (f i) (fun a => lower f (next a))
19: 
20: def lowerView (f : I → J) (r : View I A O) : View J A O :=
21:   (r.1.map (fun av => (f av.1,av.2)),r.2)
22: 
23: def Alias (f : I → J) (seen : List I) (i : I) : Prop :=
24:   ∃ j ∈ seen, j ≠ i ∧ f j = f i
25: 
26: def HasAlias (f : I → J) (seen : List I) : Prop :=
27:   ∃ i ∈ seen, Alias f seen i
28: 
29: def aliasStopped (f : I → J) (seen : List I) : Program I A O → Program I A (Option O)
30:   | .done o => .done (some o)
31:   | .ask i next => if Alias f seen i then .done none else
32:       .ask i (fun a => aliasStopped f (i::seen) (next a))
33: 
34: def aliasView (f : I → J) (seen : List I) : View I A O → View I A (Option O)
35:   | ([],o) => ([],some o)
36:   | ((i,a)::tail,o) => if Alias f seen i then ([],none) else
37:       let r := aliasView f (i::seen) (tail,o)
38:       ((i,a)::r.1,r.2)
39: 
40: theorem lazyMean_const (p : Program I A O) (t : Table I A) (c : ℚ) :
41:     lazyMean p t (fun _ => c) = c := by
42:   induction p generalizing t with
43:   | done o => rfl
44:   | ask i next ih => cases hit : t i <;> simp [lazyMean,hit,ih,mean_const]
45: 
46: /-- Exact prefix and bad flag under every test, including aborted outputs. -/
47: theorem alias_stopping_law (f : I → J) (seen : List I) (p : Program I A O)
48:     (t : Table I A) (score : View I A (Option O) → ℚ) :
49:     lazyMean (aliasStopped f seen p) t score =
50:       lazyMean p t (fun r => score (aliasView f seen r)) := by
51:   induction p generalizing seen t score with
52:   | done o => simp [aliasStopped,lazyMean,aliasView]
53:   | ask i next ih =>
54:     by_cases h : Alias f seen i
55:     · simp only [aliasStopped,if_pos h,lazyMean]
56:       cases hit : t i with
57:       | some a => simp [hit,aliasView,h,lazyMean_const]
58:       | none => simp [hit,aliasView,h,lazyMean_const,mean_const]
59:     · simp only [aliasStopped,if_neg h,lazyMean]
60:       cases hit : t i with
61:       | some a =>
62:         simpa only [hit,aliasView,if_neg h] using
63:           (ih a (i::seen) t (fun r => score ((i,a)::r.1,r.2)))
64:       | none =>
65:         simp only [hit]
66:         apply mean_congr
67:         intro a
68:         simpa only [aliasView,if_neg h] using
69:           (ih a (i::seen) (put t i a) (fun r => score ((i,a)::r.1,r.2)))
70: 
71: /-- Relation only away from aliases of the executed prefix. On encountering
72: an alias both games stop BEFORE returning a possibly divergent answer. -/
73: theorem alias_lowering_law (f : I → J) (seen : List I) (p : Program I A O)
74:     (t : Table I A) (u : Table J A)
75:     (related : ∀ i, ¬ Alias f seen i → u (f i) = t i)
76:     (score : View J A (Option O) → ℚ) :
77:     lazyMean (lower f (aliasStopped f seen p)) u score =
78:       lazyMean (aliasStopped f seen p) t (fun r => score (lowerView f r)) := by
79:   induction p generalizing seen t u score with
80:   | done o => rfl
81:   | ask i next ih =>
82:     by_cases h : Alias f seen i
83:     · simp [aliasStopped,h,lower,lazyMean,lowerView]
84:     · have here := related i h
85:       have old : ∀ j, ¬ Alias f (i::seen) j → ¬ Alias f seen j := by
86:         intro j good bad
87:         obtain ⟨k,mem,ne,eq⟩ := bad
88:         exact good ⟨k,List.mem_cons_of_mem i mem,ne,eq⟩
89:       have update : ∀ a j, ¬ Alias f (i::seen) j →
90:           put u (f i) a (f j) = put t i a j := by
91:         intro a j good
92:         by_cases eq : j = i
93:         · subst j; simp [put]
94:         · have neq : f j ≠ f i := fun same =>
95:             good ⟨i,by simp,Ne.symm eq,same.symm⟩
96:           simp [put,eq,neq,related j (old j good)]
97:       simp only [aliasStopped,if_neg h,lower,lazyMean]
98:       cases hit : t i with
99:       | some a =>
100:         simp only [here,hit]
101:         exact ih a (i::seen) t u (fun j good => related j (old j good)) _
102:       | none =>
103:         simp only [here,hit]
104:         apply mean_congr
105:         intro a
106:         exact ih a (i::seen) _ _ (update a) _
107: 
108: /-- The real interpreter keeps the logical origin ledger while memoizing
109: by physical BYTES. This is the same byte-oracle execution as `lower`. -/
110: def mappedMean (f : I → J) : Program I A O → Table J A → (View I A O → ℚ) → ℚ
111:   | .done o, _, score => score ([],o)
112:   | .ask i next, t, score => match t (f i) with
113:     | some a => mappedMean f (next a) t (fun r => score ((i,a)::r.1,r.2))
114:     | none => mean (fun a => mappedMean f (next a) (put t (f i) a)
115:         (fun r => score ((i,a)::r.1,r.2)))
116: 
117: theorem mapped_lower_law (f : I → J) (p : Program I A O) (t : Table J A)
118:     (score : View J A O → ℚ) :
119:     lazyMean (lower f p) t score = mappedMean f p t (fun r => score (lowerView f r)) := by
120:   induction p generalizing t score with
121:   | done o => rfl
122:   | ask i next ih =>
123:     simp only [lower,lazyMean,mappedMean]
124:     cases hit : t (f i) with
125:     | some a => simp only [hit]; exact ih a t _
126:     | none => simp only [hit]; exact mean_congr (fun a => ih a (put t (f i) a) _)
127: 
128: theorem mappedMean_const (f : I → J) (p : Program I A O) (t : Table J A) (c : ℚ) :
129:     mappedMean f p t (fun _ => c) = c := by
130:   induction p generalizing t with
131:   | done o => rfl
132:   | ask i next ih => cases hit : t (f i) <;> simp [mappedMean,hit,ih,mean_const]
133: 
134: theorem mapped_stopping_law (f : I → J) (seen : List I) (p : Program I A O)
135:     (t : Table J A) (score : View I A (Option O) → ℚ) :
136:     mappedMean f (aliasStopped f seen p) t score =
137:       mappedMean f p t (fun r => score (aliasView f seen r)) := by
138:   induction p generalizing seen t score with
139:   | done o => simp [aliasStopped,mappedMean,aliasView]
140:   | ask i next ih =>
141:     by_cases h : Alias f seen i
142:     · simp only [aliasStopped,if_pos h,mappedMean]
143:       cases hit : t (f i) with
144:       | some a => simp [hit,aliasView,h,mappedMean_const]
145:       | none => simp [hit,aliasView,h,mappedMean_const,mean_const]
146:     · simp only [aliasStopped,if_neg h,mappedMean]
147:       cases hit : t (f i) with
148:       | some a =>
149:         simpa only [hit,aliasView,if_neg h] using
150:           (ih a (i::seen) t (fun r => score ((i,a)::r.1,r.2)))
151:       | none =>
152:         simp only [hit]
153:         apply mean_congr
154:         intro a
155:         simpa only [aliasView,if_neg h] using
156:           (ih a (i::seen) (put t (f i) a) (fun r => score ((i,a)::r.1,r.2)))
157: 
158: theorem hasAlias_congr (f : I → J) (s t : List I)
159:     (same : ∀ i, i ∈ s ↔ i ∈ t) : HasAlias f s ↔ HasAlias f t := by
160:   simp only [HasAlias,Alias]
161:   constructor <;> rintro ⟨i,hi,j,hj,ne,eq⟩
162:   · exact ⟨i,(same i).1 hi,j,(same j).1 hj,ne,eq⟩
163:   · exact ⟨i,(same i).2 hi,j,(same j).2 hj,ne,eq⟩
164: 
165: theorem hasAlias_cons (f : I → J) (seen : List I) (i : I) :
166:     HasAlias f (i::seen) ↔ HasAlias f seen ∨ Alias f seen i := by
167:   constructor
168:   · rintro ⟨j,hj,k,hk,ne,eq⟩
169:     rcases List.mem_cons.mp hj with rfl | hjTail
170:     · right
171:       refine ⟨k,?_,ne,eq⟩
172:       rcases List.mem_cons.mp hk with rfl | hkTail
173:       · exact False.elim (ne rfl)
174:       · exact hkTail
175:     · rcases List.mem_cons.mp hk with rfl | hkTail
176:       · exact Or.inr ⟨j,hjTail,Ne.symm ne,eq.symm⟩
177:       · exact Or.inl ⟨j,hjTail,k,hkTail,ne,eq⟩
178:   · rintro (⟨j,hj,k,hk,ne,eq⟩ | ⟨j,hj,ne,eq⟩)
179:     · exact ⟨j,by simp [hj],k,by simp [hk],ne,eq⟩
180:     · exact ⟨i,by simp,j,by simp [hj],ne,eq⟩
181: 
182: theorem aliasView_bad_iff (f : I → J) (seen : List I)
183:     (clean : ¬ HasAlias f seen) (r : View I A O) :
184:     (aliasView f seen r).2 = none ↔ HasAlias f (r.1.map Prod.fst ++ seen) := by
185:   rcases r with ⟨log,o⟩
186:   induction log generalizing seen with
187:   | nil => simp [aliasView,clean]
188:   | cons av tail ih =>
189:     rcases av with ⟨i,a⟩
190:     have perm : HasAlias f (((i,a)::tail).map Prod.fst ++ seen) ↔
191:         HasAlias f (tail.map Prod.fst ++ i::seen) := by
192:       apply hasAlias_congr
193:       intro i
194:       simp only [List.map_cons,List.cons_append,List.mem_cons,List.mem_append]
195:       tauto
196:     rw [perm]
197:     by_cases h : Alias f seen i
198:     · simp only [aliasView,if_pos h]
199:       constructor
200:       · intro _
201:         obtain ⟨j,hj,ne,eq⟩ := h
202:         exact ⟨i,by simp,j,by simp [hj],ne,eq⟩
203:       · intro _; trivial
204:     · have nextClean : ¬ HasAlias f (i::seen) := by
205:         rw [hasAlias_cons]; exact not_or.mpr ⟨clean,h⟩
206:       simpa only [aliasView,if_neg h] using ih (i::seen) nextClean
207: 
208: /-- Logical coordinate vs ordinary shared byte query. Honest other reads
209: cannot alias a salt coordinate by the separately proved frame census. -/
210: def physical {c : Nat} (address : Fin c → Bytes) : Sum (Fin c) Bytes → Bytes
211:   | .inl i => address i
212:   | .inr q => q
213: 
214: def SeedGuessTrace {c : Nat} (address : Fin c → Bytes)
215:     (log : List (Sum (Fin c) Bytes × State)) : Prop :=
216:   ∃ i salt q answer, (.inl i,salt) ∈ log ∧ (.inr q,answer) ∈ log ∧ address i = q
217: 
218: /-- Aliases in the logical oracle are EXACTLY the requested two-origin
219: input coincidences. Unexecuted coordinates are not included. -/
220: theorem alias_iff_seedGuess {c : Nat} (address : Fin c → Bytes)
221:     (distinct : Function.Injective address) (log : List (Sum (Fin c) Bytes × State)) :
222:     HasAlias (physical address) (log.map Prod.fst) ↔ SeedGuessTrace address log := by
223:   constructor
224:   · rintro ⟨u,hu,v,hv,ne,eq⟩
225:     obtain ⟨⟨u,a⟩,mu,rfl⟩ := List.mem_map.mp hu
226:     obtain ⟨⟨v,b⟩,mv,rfl⟩ := List.mem_map.mp hv
227:     cases u with
228:     | inl i => cases v with
229:       | inl j => exact False.elim (ne (congrArg Sum.inl (distinct eq)))
230:       | inr q => exact ⟨i,a,q,b,mu,mv,eq.symm⟩
231:     | inr q => cases v with
232:       | inl i => exact ⟨i,b,q,a,mv,mu,eq⟩
233:       | inr r => exact False.elim (ne (congrArg Sum.inr eq))
234:   · rintro ⟨i,a,q,b,mi,mq,eq⟩
235:     exact ⟨.inl i,List.mem_map.mpr ⟨_,mi,rfl⟩,
236:       .inr q,List.mem_map.mpr ⟨_,mq,rfl⟩,(by intro h; cases h),eq.symm⟩
237: 
238: /-- Identical until the SECOND matching read, in either chronological order.
239: All complete prefix tests agree. Salt cells in the ideal oracle (inl) have
240: independent uniform answers; shared byte reads (inr) retain their cache. -/
241: theorem identical_until_seedGuess {c : Nat} (address : Fin c → Bytes)
242:     (p : Program (Sum (Fin c) Bytes) State O)
243:     (score : View Bytes State (Option O) → ℚ) :
244:     lazyMean (lower (physical address) (aliasStopped (physical address) [] p))
245:       (fun _ => none) score =
246:     lazyMean (aliasStopped (physical address) [] p) (fun _ => none)
247:       (fun r => score (lowerView (physical address) r)) :=
248:   alias_lowering_law _ [] p _ _ (fun _ _ => rfl) score
249: 
250: /-- Equality of the EXACT bad-event masses in the FULL original runs. The
251: stopped games are an intermediate proof device, not the event definition. -/
252: theorem actual_bad_eq_ideal_bad {c : Nat} (address : Fin c → Bytes)
253:     (distinct : Function.Injective address) (p : Program (Sum (Fin c) Bytes) State O) :
254:     mappedMean (physical address) p (fun _ => none)
255:       (fun r => if SeedGuessTrace address r.1 then 1 else 0) =
256:     lazyMean p (fun _ => none) (fun r => if SeedGuessTrace address r.1 then 1 else 0) := by
257:   have test : ∀ r : View (Sum (Fin c) Bytes) State O,
258:       (aliasView (physical address) [] r).2 = none ↔ SeedGuessTrace address r.1 := by
259:     intro r
260:     rw [aliasView_bad_iff _ [] (by simp [HasAlias]),List.append_nil,alias_iff_seedGuess address distinct]
261:   calc
262:     _ = mappedMean (physical address) (aliasStopped (physical address) [] p)
263:         (fun _ => none) (fun r => if r.2 = none then 1 else 0) := by
264:       rw [mapped_stopping_law]
265:       congr 1
266:       funext r
267:       simp only [test]
268:     _ = lazyMean (lower (physical address) (aliasStopped (physical address) [] p))
269:         (fun _ => none) (fun r => if r.2 = none then 1 else 0) := by
270:       have map := mapped_lower_law (physical address)
271:         (aliasStopped (physical address) [] p) (fun _ => none)
272:         (fun r : View Bytes State (Option O) => if r.2 = none then (1:ℚ) else 0)
273:       apply Eq.trans ?_ map.symm
274:       congr 1
275:     _ = lazyMean (aliasStopped (physical address) [] p) (fun _ => none)
276:         (fun r => if r.2 = none then 1 else 0) := identical_until_seedGuess _ p _
277:     _ = _ := by
278:       rw [alias_stopping_law]
279:       congr 1
280:       funext r
281:       simp only [test]
282: 
283: #print axioms mapped_lower_law
284: #print axioms mappedMean_const
285: #print axioms mapped_stopping_law
286: #print axioms actual_bad_eq_ideal_bad
287: /-- Exact product-uniform ideal salt vector, sampled independently of the
288: shared-byte oracle; unused coordinates integrate out and cached repeats agree. -/
289: theorem ideal_independent_salts {c : Nat} (p : Program (Sum (Fin c) Bytes) State O)
290:     (score : View (Sum (Fin c) Bytes) State O → ℚ) :
291:     lazyMean p (fun _ => none) score = mean (fun salts : Fin c → State =>
292:       lazyMean p (Round102.install Sum.inl salts (fun _ => none)) score) := by
293:   exact Round102.presample_distinct Sum.inl (fun _ _ h => Sum.inl.inj h)
294:     p (fun _ => none) (fun _ => rfl) score
295: 
296: #print axioms ideal_independent_salts
297: /-- Executed salt targets only, retaining repeated logical reads. -/
298: def honestInputs {c : Nat} (address : Fin c → Bytes)
299:     (log : List (Sum (Fin c) Bytes × State)) : List Bytes :=
300:   log.filterMap fun av => match av.1 with
301:     | .inl i => some (address i) | .inr _ => none
302: 
303: def originReads {c : Nat} (address : Fin c → Bytes) (origin : Bytes → Round122.ReadOrigin)
304:     (log : List (Sum (Fin c) Bytes × State)) : List (Round122.ReadOrigin × Bytes) :=
305:   log.map fun av => match av.1 with
306:     | .inl i => (.honest,address i) | .inr q => (origin q,q)
307: 
308: /-- Shared honest reads must be in the audited OTHER-honest census. -/
309: def SharedOriginAttachment (origin : Bytes → Round122.ReadOrigin) (otherReads : List Bytes) : Prop :=
310:   ∀ q, origin q = .honest → q ∈ otherReads
311: 
312: theorem origin_satisfier (reads : List Bytes) :
313:     SharedOriginAttachment (fun _ => .adversary) reads := by
314:   intro q h; cases h
315: 
316: theorem origin_violator : ¬ SharedOriginAttachment (fun _ => .honest) [] := by
317:   intro h
318:   exact List.not_mem_nil (h [] rfl)
319: 
320: /-- Equality to ROUND122's unchanged bad event, including sampler origin,
321: forward guesses, aborted branches and repeated reads. -/
322: theorem seedGuessTrace_eq_origin {c : Nat} (address : Fin c → Bytes)
323:     (otherReads : List Bytes) (distinct : SaltInputsDistinct address otherReads)
324:     (origin : Bytes → Round122.ReadOrigin) (attach : SharedOriginAttachment origin otherReads)
325:     (log : List (Sum (Fin c) Bytes × State)) :
326:     SeedGuessTrace address log ↔
327:       Round122.SeedGuess (originReads address origin log) (honestInputs address log) := by
328:   constructor
329:   · rintro ⟨i,salt,q,answer,mi,mq,eq⟩
330:     refine ⟨origin q,q,?_,?_,?_⟩
331:     · exact List.mem_map.mpr ⟨(.inr q,answer),mq,rfl⟩
332:     · intro h
333:       exact distinct.2 i q (attach q h) eq
334:     · apply List.mem_filterMap.mpr
335:       exact ⟨(.inl i,salt),mi,congrArg some eq⟩
336:   · rintro ⟨o,q,mem,nonhonest,target⟩
337:     obtain ⟨⟨query,answer⟩,mq,eq⟩ := List.mem_map.mp mem
338:     obtain ⟨⟨saltQuery,salt⟩,mi,targetEq⟩ := List.mem_filterMap.mp target
339:     cases query with
340:     | inl i => simp only at eq; cases eq; exact False.elim (nonhonest rfl)
341:     | inr r =>
342:       cases eq
343:       cases saltQuery with
344:       | inl i => exact ⟨i,salt,_,answer,mi,mq,Option.some.inj targetEq⟩
345:       | inr r => cases targetEq
346: 
347: #print axioms origin_satisfier
348: #print axioms origin_violator
349: #print axioms seedGuessTrace_eq_origin
350: #print axioms lazyMean_const
351: #print axioms alias_stopping_law
352: #print axioms alias_lowering_law
353: #print axioms hasAlias_congr
354: #print axioms hasAlias_cons
355: #print axioms aliasView_bad_iff
356: #print axioms alias_iff_seedGuess
357: #print axioms identical_until_seedGuess
358: end AspisRR.Round123
359: end
```

## AspisRR123SeedGuessBound

File `lean/refine/AspisRR123SeedGuessBound.lean`; SHA256 `fbab906fc716c342226319707d0cee0852281e90dc734a26047de5243542fa25`.

```lean
1: import AspisRR123SeedHop
2: 
3: /-! Unconditioned first-guess charge in the seed-blind ideal experiment.
4: Attempts and secret coins remain separate budgets; a is bounded by 16*S_h.
5: No posterior salt entropy assertion is made. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round123
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
11: open AspisV8PairedCommitment
12: attribute [local instance] Classical.propDecidable
13: 
14: /-- A byte query can guess at most one seed PER attempt, irrespective of the
15: number of trees or leaves. This is the reason the loss is A, not leaf count. -/
16: def seedSuffix (q : Bytes) : Bytes := q.drop (q.length-32)
17: 
18: theorem salt_suffix (a n s : State) (tag : Fin 256) (i : Fin (2^32)) :
19:     seedSuffix (Round121.saltFrame a n tag i s) = bytes s := by
20:   simp [seedSuffix,Round121.saltFrame,salt_domain,Round84.privateTag,Round121.le32,
21:     List.append_assoc,bytes_length,List.drop_append]
22: 
23: def SaltShaped (q : Bytes) : Prop :=
24:   ∃ a n s tag i, q = Round121.saltFrame a n tag i s
25: 
26: def candidates {c : Nat} (log : List (Sum (Fin c) Bytes × State)) : List Bytes :=
27:   log.filterMap fun av => match av.1 with
28:     | .inl _ => none
29:     | .inr q => if SaltShaped q then some q else none
30: 
31: /-- E3 at successive seed cuts becomes this product mean in the authored
32: experiment. The program itself is seed-blind; it can observe arbitrary salt
33: answers, shared-oracle history, retries and aborts. Source attachment is open. -/
34: def SeedGuessIdeal {a c : Nat} {O : Type} (binding nonce : Fin a → State)
35:     (owner : Fin c → Fin a) (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
36:     (p : Program (Sum (Fin c) Bytes) State O) : ℚ :=
37:   mean (fun seed : Fin a → State => lazyMean p (fun _ => none) (fun r =>
38:     if SeedGuessTrace (fun i => Round121.saltFrame (binding (owner i))
39:         (nonce (owner i)) (tag i) (index i) (seed (owner i))) r.1
40:       then 1 else 0))
41: 
42: theorem mean_coordinate {a : Nat} (i : Fin a) (f : State → ℚ) :
43:     mean (fun seed : Fin a → State => f (seed i)) = mean f := by
44:   induction a with
45:   | zero => exact Fin.elim0 i
46:   | succ a ih =>
47:     rw [Round102.mean_fin_succ]
48:     refine Fin.cases ?_ (fun j => ?_) i
49:     · simp [Fin.cons,mean_const]
50:     · simp only [Fin.cons_succ]
51:       rw [ih j,mean_const]
52: 
53: theorem uniform_seed_guess (q : Bytes) :
54:     mean (fun s : State => if bytes s = q then (1 : ℚ) else 0) ≤ 1/(2:ℚ)^256 := by
55:   have card : Fintype.card State = 2^256 := by
56:     simp [State,AspisV8R19.DuplexFrames.Byte]
57:   by_cases hit : ∃ s, bytes s = q
58:   · obtain ⟨s,eq⟩ := hit
59:     have iff : ∀ t, bytes t = q ↔ t = s := fun t => by
60:       rw [← eq]
61:       exact ReadScope.bytes_injective.eq_iff
62:     simp_rw [iff]
63:     norm_num [mean,card]
64:   · have no : ∀ s, bytes s ≠ q := fun s h => hit ⟨s,h⟩
65:     simp only [if_neg (no _),mean_const]
66:     positivity
67: 
68: private theorem mean_add {T : Type} [Fintype T] [Nonempty T] (f g : T → ℚ) :
69:     mean (fun t => f t + g t) = mean f + mean g := by
70:   simp [mean,Finset.sum_add_distrib,add_div]
71: 
72: /-- A union over a finite carrier, without conditioning or independence. -/
73: theorem finite_union {T U : Type} [Fintype T] [Nonempty T] [Fintype U]
74:     (P : T → U → Prop) :
75:     mean (fun t => if ∃ u, P t u then (1 : ℚ) else 0) ≤
76:       ∑ u, mean (fun t => if P t u then (1 : ℚ) else 0) := by
77:   calc
78:     _ ≤ mean (fun t => ∑ u, if P t u then (1 : ℚ) else 0) := by
79:       apply FS.mean_mono
80:       intro t
81:       by_cases h : ∃ u, P t u
82:       · obtain ⟨u,hu⟩ := h
83:         rw [if_pos (show ∃ u, P t u from ⟨u,hu⟩)]
84:         have one : (if P t u then (1:ℚ) else 0) ≤
85:             ∑ v, if P t v then (1:ℚ) else 0 :=
86:           Finset.single_le_sum (f := fun v : U => if P t v then (1:ℚ) else 0)
87:             (fun v _ => by split <;> norm_num) (Finset.mem_univ u)
88:         simpa only [if_pos hu] using one
89:       · simp only [if_neg h]
90:         exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
91:     _ = _ := by
92:       simp only [mean,Finset.sum_div]
93:       rw [Finset.sum_comm]
94: 
95: /-- For one attempt, any fixed list of queries guesses its seed with mass at
96: most list-length / 2^256. Repeated query addresses remain in the count. -/
97: theorem list_seed_guess (qs : List Bytes) :
98:     mean (fun s : State => if ∃ q ∈ qs, bytes s = seedSuffix q then (1 : ℚ) else 0) ≤
99:       (qs.length : ℚ)/(2:ℚ)^256 := by
100:   induction qs with
101:   | nil => simp [mean_const]
102:   | cons q qs ih =>
103:     have point : ∀ s : State,
104:         (if ∃ r ∈ q::qs, bytes s = seedSuffix r then (1 : ℚ) else 0) ≤
105:         (if bytes s = seedSuffix q then 1 else 0) +
106:           (if ∃ r ∈ qs, bytes s = seedSuffix r then 1 else 0) := by
107:       intro s
108:       by_cases h : bytes s = seedSuffix q
109:       · have all : ∃ r ∈ q::qs, bytes s = seedSuffix r := ⟨q,by simp,h⟩
110:         rw [if_pos all,if_pos h]
111:         split <;> norm_num
112:       · by_cases k : ∃ r ∈ qs, bytes s = seedSuffix r
113:         · obtain ⟨r,mem,eq⟩ := k
114:           have all : ∃ r ∈ q::qs, bytes s = seedSuffix r := ⟨r,by simp [mem],eq⟩
115:           rw [if_pos all,if_neg h,if_pos ⟨r,mem,eq⟩]
116:           norm_num
117:         · have no : ¬ ∃ r ∈ q::qs, bytes s = seedSuffix r := by
118:             rintro ⟨r,mem,eq⟩
119:             rcases List.mem_cons.mp mem with eqr | tail
120:             · subst r; exact h eq
121:             · exact k ⟨r,tail,eq⟩
122:           simp only [if_neg no,if_neg h,if_neg k]
123:           norm_num
124:     calc
125:       _ ≤ _ := FS.mean_mono point
126:       _ = _ := mean_add _ _
127:       _ ≤ 1/(2:ℚ)^256 + (qs.length:ℚ)/(2:ℚ)^256 :=
128:         add_le_add (uniform_seed_guess _) ih
129:       _ = _ := by simp [List.length_cons,Nat.cast_add]; ring
130: 
131: theorem campaign_seed_guess {a : Nat} (qs : List Bytes) :
132:     mean (fun seed : Fin a → State =>
133:       if ∃ attempt q, q ∈ qs ∧ bytes (seed attempt) = seedSuffix q then (1:ℚ) else 0) ≤
134:       (qs.length : ℚ)*a/(2:ℚ)^256 := by
135:   have union := finite_union (fun (seed : Fin a → State) (attempt : Fin a) =>
136:     ∃ q ∈ qs, bytes (seed attempt) = seedSuffix q)
137:   have first : mean (fun seed : Fin a → State =>
138:       if ∃ attempt q, q ∈ qs ∧ bytes (seed attempt) = seedSuffix q then (1:ℚ) else 0) ≤
139:       ∑ i : Fin a, mean (fun seed : Fin a → State =>
140:         if ∃ q ∈ qs, bytes (seed i) = seedSuffix q then (1:ℚ) else 0) := by
141:     convert union using 1
142:     · apply mean_congr
143:       intro seed
144:       by_cases h : ∃ attempt q, q ∈ qs ∧ bytes (seed attempt) = seedSuffix q <;> simp [h]
145:     · apply Finset.sum_congr rfl
146:       intro i _
147:       apply mean_congr
148:       intro seed
149:       by_cases h : ∃ q ∈ qs, bytes (seed i) = seedSuffix q <;> simp [h]
150:   apply le_trans first
151:   calc
152:     _ = ∑ _i : Fin a, mean (fun s : State =>
153:         if ∃ q ∈ qs, bytes s = seedSuffix q then (1:ℚ) else 0) := by
154:       apply Finset.sum_congr rfl
155:       intro i _
156:       convert mean_coordinate i (fun s : State =>
157:         if ∃ q ∈ qs, bytes s = seedSuffix q then (1:ℚ) else 0) using 1 <;> congr 1
158:     _ ≤ ∑ _i : Fin a, (qs.length : ℚ)/(2:ℚ)^256 :=
159:       Finset.sum_le_sum (fun _ _ => list_seed_guess qs)
160:     _ = _ := by simp; ring
161: 
162: /-- Swapping the independent seed mean and an adaptive lazy run is proved by
163: recursion, rather than assuming the observed transcript has a uniform seed. -/
164: theorem mean_lazy_comm {T I A O : Type} [Fintype T] [Nonempty T]
165:     [DecidableEq I] [Fintype A] [Nonempty A] (p : Program I A O)
166:     (t : Table I A) (score : T → View I A O → ℚ) :
167:     mean (fun s => lazyMean p t (score s)) = lazyMean p t (fun r => mean (fun s => score s r)) := by
168:   induction p generalizing t score with
169:   | done o => rfl
170:   | ask i next ih =>
171:     cases hit : t i with
172:     | some a => simp only [lazyMean,hit]; exact ih a t _
173:     | none =>
174:       simp only [lazyMean,hit]
175:       rw [mean_comm]
176:       apply mean_congr
177:       intro a
178:       exact ih a (put t i a) _
179: 
180: /-- Count only shared queries with the salt domain/shape. Other honest read
181: kinds cannot be candidates by round84 separation. This budget is independent
182: of the seeds, and includes preprocessing, sampler reads and aborted branches. -/
183: def CandidateBudget {c : Nat} {O : Type}
184:     (p : Program (Sum (Fin c) Bytes) State O) (Q : Nat) : Prop :=
185:   ∀ H, (candidates (eval H p).1).length ≤ Q
186: 
187: theorem guess_implies_seed {a c : Nat} (binding nonce seed : Fin a → State)
188:     (owner : Fin c → Fin a) (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
189:     (log : List (Sum (Fin c) Bytes × State))
190:     (guess : SeedGuessTrace (fun i => Round121.saltFrame (binding (owner i))
191:       (nonce (owner i)) (tag i) (index i) (seed (owner i))) log) :
192:     ∃ attempt q, q ∈ candidates log ∧ bytes (seed attempt) = seedSuffix q := by
193:   obtain ⟨i,salt,q,answer,_,mem,eq⟩ := guess
194:   refine ⟨owner i,q,?_,?_⟩
195:   · apply List.mem_filterMap.mpr
196:     refine ⟨(.inr q,answer),mem,?_⟩
197:     simp only [if_pos (show SaltShaped q from ⟨_,_,_,_,_,eq.symm⟩)]
198:   · rw [← eq,salt_suffix]
199: 
200: /-- The advertised adaptive unconditioned mass bound in the authored ideal
201: experiment. It does not assert a law for the returned rejection-sampled seed. -/
202: theorem seedGuess_bound {a c : Nat} {O : Type} (binding nonce : Fin a → State)
203:     (owner : Fin c → Fin a) (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
204:     (p : Program (Sum (Fin c) Bytes) State O) (Q_H Q_S S_h : Nat)
205:     (budget : CandidateBudget p (Q_H+Q_S)) (attempts : a ≤ 16*S_h) :
206:     SeedGuessIdeal binding nonce owner tag index p ≤
207:       ((Q_H+Q_S : Nat) : ℚ)*16*S_h/(2:ℚ)^256 := by
208:   unfold SeedGuessIdeal
209:   rw [mean_lazy_comm]
210:   apply Round102.lazyMean_bound
211:   intro H
212:   have point : ∀ seed : Fin a → State,
213:       (if SeedGuessTrace (fun i => Round121.saltFrame (binding (owner i)) (nonce (owner i))
214:           (tag i) (index i) (seed (owner i))) (eval (complete (fun _ => none) H) p).1 then (1:ℚ) else 0) ≤
215:       (if ∃ attempt q, q ∈ candidates (eval (complete (fun _ => none) H) p).1 ∧
216:         bytes (seed attempt) = seedSuffix q then (1:ℚ) else 0) := by
217:     intro seed
218:     split
219:     · rename_i hit
220:       rw [if_pos (guess_implies_seed binding nonce seed owner tag index _ hit)]
221:     · split <;> norm_num
222:   apply le_trans (FS.mean_mono point)
223:   apply le_trans (campaign_seed_guess _)
224:   apply div_le_div_of_nonneg_right _ (by positivity)
225:   have hb : ((candidates (eval (complete (fun _ => none) H) p).1).length : ℚ) ≤ Q_H+Q_S :=
226:     by exact_mod_cast budget (complete (fun _ => none) H)
227:   have ha : (a : ℚ) ≤ 16*S_h := by exact_mod_cast attempts
228:   calc
229:     _ ≤ (Q_H+Q_S : ℚ) * (16*S_h) := mul_le_mul hb ha (by positivity) (by positivity)
230:     _ = _ := by push_cast; ring
231: 
232: /-- EXACT real-game bad mass on the complete executed origin ledger. -/
233: def SeedGuessReal {a c : Nat} {O : Type} (binding nonce : Fin a → State)
234:     (owner : Fin c → Fin a) (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
235:     (p : Program (Sum (Fin c) Bytes) State O) : ℚ :=
236:   mean (fun seed : Fin a → State =>
237:     let address := fun i => Round121.saltFrame (binding (owner i)) (nonce (owner i))
238:       (tag i) (index i) (seed (owner i))
239:     mappedMean (physical address) p (fun _ => none)
240:       (fun r => if SeedGuessTrace address r.1 then 1 else 0))
241: 
242: /-- Transfer of full bad mass through the proved stopping-game coupling. -/
243: theorem seedGuess_real_eq_ideal {a c : Nat} {O : Type} (x : Public)
244:     (binding nonce : Fin a → State) (owner : Fin c → Fin a)
245:     (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
246:     (inventory : CoordinateInventory owner tag index) (reserved : Function.Injective nonce)
247:     (otherReads : List Bytes) (frames : OtherHonestFrames x otherReads)
248:     (p : Program (Sum (Fin c) Bytes) State O) :
249:     SeedGuessReal binding nonce owner tag index p = SeedGuessIdeal binding nonce owner tag index p := by
250:   unfold SeedGuessReal SeedGuessIdeal
251:   apply mean_congr
252:   intro seed
253:   exact actual_bad_eq_ideal_bad _ (salt_inputs_distinct x binding nonce seed owner tag index
254:     inventory reserved otherReads frames).1 p
255: 
256: theorem real_seedGuess_bound {a c : Nat} {O : Type} (x : Public)
257:     (binding nonce : Fin a → State) (owner : Fin c → Fin a)
258:     (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
259:     (inventory : CoordinateInventory owner tag index) (reserved : Function.Injective nonce)
260:     (otherReads : List Bytes) (frames : OtherHonestFrames x otherReads)
261:     (p : Program (Sum (Fin c) Bytes) State O) (Q_H Q_S S_h : Nat)
262:     (budget : CandidateBudget p (Q_H+Q_S)) (attempts : a ≤ 16*S_h) :
263:     SeedGuessReal binding nonce owner tag index p ≤
264:       ((Q_H+Q_S : Nat) : ℚ)*16*S_h/(2:ℚ)^256 := by
265:   rw [seedGuess_real_eq_ideal x binding nonce owner tag index inventory reserved otherReads frames]
266:   exact seedGuess_bound binding nonce owner tag index p Q_H Q_S S_h budget attempts
267: 
268: /-- Named remaining source attachment: the source program must be the
269: seed-blind logical program lowered at the audited byte frames. This is a
270: program equality, not an independence or probability-law conclusion. -/
271: def SeedBlindCode {a c : Nat} {O : Type}
272:     (code : (Fin a → State) → Program Bytes State O)
273:     (binding nonce : Fin a → State) (owner : Fin c → Fin a)
274:     (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
275:     (p : Program (Sum (Fin c) Bytes) State O) : Prop :=
276:   ∀ seed, code seed = lower (physical (fun i => Round121.saltFrame (binding (owner i))
277:     (nonce (owner i)) (tag i) (index i) (seed (owner i)))) p
278: 
279: theorem seed_blind_satisfier {a c : Nat} {O : Type}
280:     (binding nonce : Fin a → State) (owner : Fin c → Fin a)
281:     (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
282:     (p : Program (Sum (Fin c) Bytes) State O) :
283:     SeedBlindCode (fun seed => lower (physical (fun i => Round121.saltFrame
284:       (binding (owner i)) (nonce (owner i)) (tag i) (index i) (seed (owner i)))) p)
285:       binding nonce owner tag index p := by
286:   intro seed; rfl
287: 
288: /-- Returning a secret seed directly is outside the permitted source shape. -/
289: theorem seed_blind_violator :
290:     ¬ SeedBlindCode (fun seed : Fin 1 → State => .done (seed 0))
291:       (fun _ => fun _ => 0) (fun _ => fun _ => 0)
292:       (fun i : Fin 0 => Fin.elim0 i) (fun _ => 0) (fun _ => 0)
293:       (.done (fun _ => 0)) := by
294:   intro h
295:   have bad := h (fun _ _ => 1)
296:   have eq : (fun _ : Fin 32 => (1 : Fin 256)) = (fun _ => 0) := Program.done.inj bad
297:   have point := congrArg (fun s => (s 0).val) eq
298:   norm_num at point
299: 
300: theorem candidate_budget_satisfier {c : Nat} {O : Type} (o : O) (Q : Nat) :
301:     CandidateBudget (.done o : Program (Sum (Fin c) Bytes) State O) Q := by
302:   intro H
303:   simp [eval,candidates]
304: 
305: theorem candidate_budget_violator (a n s : State) (tag : Fin 256) (i : Fin (2^32)) :
306:     ¬ CandidateBudget (.ask (.inr (Round121.saltFrame a n tag i s))
307:       (fun _ => .done ()) : Program (Sum (Fin 0) Bytes) State Unit) 0 := by
308:   intro h
309:   have bad := h (fun _ _ => 0)
310:   have shape : SaltShaped (Round121.saltFrame a n tag i s) := ⟨a,n,s,tag,i,rfl⟩
311:   simpa [eval,candidates,shape] using bad
312: 
313: #print axioms seedGuess_real_eq_ideal
314: #print axioms real_seedGuess_bound
315: #print axioms seed_blind_satisfier
316: #print axioms seed_blind_violator
317: #print axioms candidate_budget_satisfier
318: #print axioms candidate_budget_violator
319: #print axioms salt_suffix
320: #print axioms mean_coordinate
321: #print axioms uniform_seed_guess
322: #print axioms finite_union
323: #print axioms list_seed_guess
324: #print axioms campaign_seed_guess
325: #print axioms mean_lazy_comm
326: #print axioms guess_implies_seed
327: #print axioms seedGuess_bound
328: end AspisRR.Round123
329: end
```

## AspisRR123LedgerBridge

File `lean/refine/AspisRR123LedgerBridge.lean`; SHA256 `74b1b5ffaa438f638adf27f0cfd8a89b78856980dbaf39f55dc0bcf2d24bba55`.

```lean
1: import AspisRR123SeedGuessBound
2: 
3: /-! The ONE round123 deliverable, composed at the named source-attachment
4: boundary. No source attachment or Rust entropy law is claimed discharged. -/
5: set_option autoImplicit false
6: noncomputable section
7: namespace AspisRR.Round123
8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
10: open AspisV8PairedCommitment AspisRR.Repaired AspisRR.Operational
11: open PVSim.Round23 PVSim.Round23.Provenance FS FS2 AspisRR.VisitTrace Round50
12: attribute [local instance] Classical.propDecidable
13: 
14: /-- HW-SPEC R1: eight prover attempts per request, including rejected/aborted
15: attempts. Wallet cap: two requests per honest payment session. S_h is named,
16: separate from coverage k and from the entropy generator's raw-fill retries. -/
17: def SessionCaps (a H S_h : Nat) : Prop := a ≤ 8*H ∧ H ≤ 2*S_h
18: 
19: theorem attempts_sixteen (a H S_h : Nat) (caps : SessionCaps a H S_h) : a ≤ 16*S_h := by
20:   obtain ⟨ha,hh⟩ := caps
21:   omega
22: 
23: theorem session_caps_satisfier (S_h : Nat) : SessionCaps (16*S_h) (2*S_h) S_h := by
24:   constructor <;> omega
25: 
26: theorem session_caps_violator (S_h : Nat) : ¬ SessionCaps (16*S_h+1) (2*S_h) S_h := by
27:   intro h
28:   have := attempts_sixteen _ _ _ h
29:   omega
30: 
31: /-- Campaign census allows each read its OWN public context; a run need
32: not have a single public statement. Cross-context separation uses round84's
33: context-independent signatures. -/
34: def OtherHonestFramesAny (reads : List Bytes) : Prop :=
35:   ∀ q ∈ reads, (∃ x k, k ≠ Round84.Kind.tagged ∧ Round84.Frame x k q) ∨
36:     ∃ k tail, k ≠ (6 : Fin 8) ∧ q = Round84.privateTag k ++ tail
37: 
38: theorem frames_separate_cross {x y : Public} {k j : Round84.Kind} {a b : Bytes}
39:     (ha : Round84.Frame x k a) (hb : Round84.Frame y j b) (ne : k ≠ j) : a ≠ b := by
40:   intro eq
41:   subst b
42:   exact ne (Round84.signatures_separate k j a (Round84.frame_signature ha) (Round84.frame_signature hb))
43: 
44: theorem any_frames_satisfier (x : Public) (s : State) :
45:     OtherHonestFramesAny [Fixed.challengeInput s] := by
46:   intro q mem
47:   have eq := List.mem_singleton.mp mem
48:   subst q
49:   exact Or.inl ⟨x,.squeeze,(by intro h; cases h),Round84.Frame.squeeze s⟩
50: 
51: theorem any_frames_violator (x : Public) (a n s : State)
52:     (tag : Fin 256) (i : Fin (2^32)) :
53:     ¬ OtherHonestFramesAny [Round121.saltFrame a n tag i s] := by
54:   intro h
55:   rcases h (Round121.saltFrame a n tag i s) (by simp) with
56:     ⟨y,k,ne,frame⟩ | ⟨k,tail,ne,eq⟩
57:   · exact frames_separate_cross (salt_frame x a n s tag i) frame (Ne.symm ne) rfl
58:   · exact salt_other_tag a n s tag i k tail ne eq
59: 
60: /-- The layout theorem now consumes the EXISTING round95 ledger clause;
61: nonce injectivity is derived, not another campaign-freshness premise. -/
62: theorem ledger_salt_inputs_distinct {a c : Nat} (x : Public)
63:     (calls : List (Invocation SRun)) (binding nonce seed : Fin a → State)
64:     (nonceId : State → Nat) (callIndex : Fin a → Nat)
65:     (inv : Fin a → Invocation SRun) (id : Fin a → CommitmentId)
66:     (ledger : Round95.InstancePerCall calls)
67:     (attach : NonceAttachment calls nonce nonceId callIndex inv id)
68:     (owner : Fin c → Fin a) (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
69:     (inventory : CoordinateInventory owner tag index)
70:     (otherReads : List Bytes) (frames : OtherHonestFramesAny otherReads) :
71:     SaltInputsDistinct (fun i => Round121.saltFrame (binding (owner i))
72:       (nonce (owner i)) (tag i) (index i) (seed (owner i))) otherReads := by
73:   have base := salt_inputs_distinct x binding nonce seed owner tag index inventory
74:     (nonce_distinct calls nonce nonceId callIndex inv id ledger attach) []
75:     (by intro q mem; cases mem)
76:   refine ⟨base.1,?_⟩
77:   intro i q mem
78:   rcases frames q mem with ⟨y,k,ne,frame⟩ | ⟨k,tail,ne,eq⟩
79:   · exact frames_separate_cross (salt_frame x _ _ _ _ _) frame (Ne.symm ne)
80:   · rw [eq]
81:     exact salt_other_tag _ _ _ _ _ k tail ne
82: 
83: /-- Full exact-event mass in the shared byte-oracle model, at the requested
84: 16*S_h budget. Source program, entropy and ledger attachment remain explicit. -/
85: theorem ledger_seedGuess_bound {a c : Nat} {O : Type} (x : Public)
86:     (calls : List (Invocation SRun)) (binding nonce : Fin a → State)
87:     (nonceId : State → Nat) (callIndex : Fin a → Nat)
88:     (inv : Fin a → Invocation SRun) (id : Fin a → CommitmentId)
89:     (ledger : Round95.InstancePerCall calls)
90:     (attach : NonceAttachment calls nonce nonceId callIndex inv id)
91:     (owner : Fin c → Fin a) (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
92:     (inventory : CoordinateInventory owner tag index)
93:     (otherReads : List Bytes) (frames : OtherHonestFramesAny otherReads)
94:     (p : Program (Sum (Fin c) Bytes) State O) (Q_H Q_S H S_h : Nat)
95:     (budget : CandidateBudget p (Q_H+Q_S)) (caps : SessionCaps a H S_h) :
96:     SeedGuessReal binding nonce owner tag index p ≤
97:       ((Q_H+Q_S : Nat) : ℚ)*16*S_h/(2:ℚ)^256 := by
98:   exact real_seedGuess_bound x binding nonce owner tag index inventory
99:     (nonce_distinct calls nonce nonceId callIndex inv id ledger attach)
100:     [] (by intro q mem; cases mem) p Q_H Q_S S_h budget (attempts_sixteen a H S_h caps)
101: 
102: #print axioms frames_separate_cross
103: #print axioms any_frames_satisfier
104: #print axioms any_frames_violator
105: #print axioms attempts_sixteen
106: #print axioms session_caps_satisfier
107: #print axioms session_caps_violator
108: #print axioms ledger_salt_inputs_distinct
109: #print axioms ledger_seedGuess_bound
110: end AspisRR.Round123
111: end
```
