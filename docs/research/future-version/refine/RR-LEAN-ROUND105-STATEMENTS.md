# Round 105 exact statements and symbolic source

All results are authored oracle-interpreter/model theorems. Strict-prefix selection and exact earliest block/kind branch attachment are proved. Selection of a covered unparameterized branch and the campaign sum remain unproved. No obligation9 closure, source refinement or endpoint is claimed.

## AspisRR105PrefixSelector.lean

SHA256 `6c2e1c9fa328270d79b4cfb20e21953b965f1375f76854b9280efd26df01dc23`. Every binder and hypothesis is below.

```text
1: import AspisRR104TracePrefixLaw
2: 
3: /-! Prefix data and a total root/owner selector. No current answer,
4: Invocation.after suffix, residual program or terminal proof is an input.
5: The selector below does not yet test freshness of *all* coordinates of a
6: chain, and its nonempty output is not a campaign coverage theorem. -/
7: set_option autoImplicit false
8: noncomputable section
9: namespace AspisRR.Round105
10: open FS FS2 AspisV8PairedCommitment
11: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
12: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
13: open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
14: attribute [local instance] Classical.propDecidable
15: 
16: /-- Data available strictly before the current answer. -/
17: structure Prefix where
18:   origin : VisitTrace.Origin
19:   address : Bytes
20:   log : List (Bytes × State)
21:   past : Round96.Past
22: 
23: /-- Strip both the current answer and every invocation's future suffix. -/
24: def prefixOfCut (f : Round72.QueryCut) : Prefix :=
25:   ⟨f.origin,f.address,f.beforeLog,f.beforeCalls.map Round57.invocationData⟩
26: 
27: /-- This interpreter actually stops before query i, counting cache hits too.
28: Visits append only completed-call data, without evaluating their suffix. -/
29: def prefixProgram {O : Type} : Nat → Trace SRun O →
30:     List (Bytes × State) → Round96.Past → Program Bytes State (Option Prefix)
31:   | _, .done _, _, _ => .done none
32:   | 0, .ask origin a _, log, past => .done (some ⟨origin,a,log,past⟩)
33:   | i+1, .ask _ a next, log, past =>
34:       .ask a (fun v => prefixProgram i (next v) (log ++ [(a,v)]) past)
35:   | i, .visit x h call next, log, past =>
36:       prefixProgram i next log (past ++ [(x,h,call)])
37: 
38: /-- Exact agreement with the original chronological cut at deterministic i.
39: The proof evaluates no query after i and never inspects the answer at i. -/
40: theorem prefixProgram_eval {O : Type} (H : Bytes → State) (T : Trace SRun O)
41:     (i : Nat) (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
42:     (eval H (prefixProgram i T log (calls.map Round57.invocationData))).2 =
43:       ((Round72.cuts H T log calls)[i]?).map prefixOfCut := by
44:   induction T generalizing i log calls with
45:   | done o => simp only [prefixProgram,eval,Round72.cuts,List.getElem?_nil,Option.map_none]
46:   | ask origin a next ih =>
47:       cases i with
48:       | zero => rfl
49:       | succ i => exact ih (H a) i (log ++ [(a,H a)]) calls
50:   | visit x h call next ih =>
51:       have nextEq := ih i log (calls ++ [⟨x,h,call,(run H next).1⟩])
52:       rw [List.map_append] at nextEq
53:       exact nextEq
54: 
55: /-- Only data, with no eligibility or coverage proof field. -/
56: structure Selection where
57:   block : Fin 8
58:   kind : Fin 3
59:   root : State
60:   owner : Round96.Selection
61: 
62: /-- Prefix root/owner eligibility. Current-input freshness is explicit.
63: All-eight-coordinate freshness and chain uniqueness are still separate work. -/
64: def Eligible (f : Prefix) (s : Selection) : Prop :=
65:   (∀ value, (f.address,value) ∉ f.log) ∧
66:   Round103.decodeRootAt f.log f.address s.block.val s.kind.val = some s.root ∧
67:   Round96.selectOwner f.past s.root = some s.owner
68: 
69: def selector (f : Prefix) : Option Selection :=
70:   if h : ∃ s, Eligible f s then some (Classical.choose h) else none
71: 
72: theorem selector_spec (f : Prefix) (s : Selection)
73:     (selected : selector f = some s) : Eligible f s := by
74:   unfold selector at selected
75:   split at selected
76:   · rename_i existsSelection
77:     have eq := Option.some.inj selected
78:     rw [← eq]
79:     exact Classical.choose_spec existsSelection
80:   · contradiction
81: 
82: theorem selector_exists (f : Prefix) (eligible : ∃ s, Eligible f s) :
83:     ∃ s, selector f = some s ∧ Eligible f s := by
84:   exact ⟨Classical.choose eligible,by simp only [selector,dif_pos eligible],
85:     Classical.choose_spec eligible⟩
86: 
87: /-- Keep the block/kind branch explicit instead of choosing among branches.
88: This is useful for auditing exactly what the earliest-cut witness supplies. -/
89: def selectorFor (f : Prefix) (block : Fin 8) (kind : Nat) :
90:     Option (State × Round96.Selection) :=
91:   if ∀ value, (f.address,value) ∉ f.log then do
92:     let root ← Round103.decodeRootAt f.log f.address block.val kind
93:     let owner ← Round96.selectOwner f.past root
94:     pure (root,owner)
95:   else none
96: 
97: theorem selectorFor_of_eligible (f : Prefix) (s : Selection) (h : Eligible f s) :
98:     selectorFor f s.block s.kind.val = some (s.root,s.owner) := by
99:   rw [selectorFor,if_pos h.1]
100:   change (Round103.decodeRootAt f.log f.address s.block.val s.kind.val).bind _ = _
101:   rw [h.2.1]
102:   change (Round96.selectOwner f.past s.root).bind _ = _
103:   rw [h.2.2]
104:   rfl
105: 
106: /-- A deterministic-index selection program. No completed run is supplied
107: as a value to the selector; the only reads executed are before i. -/
108: def selectProgram {O : Type} (i : Nat) (T : Trace SRun O) :
109:     Program Bytes State (Option Selection) :=
110:   bind (prefixProgram i T [] []) (fun f => .done (f.bind selector))
111: 
112: theorem selectProgram_eval {O : Type} (H : Bytes → State) (T : Trace SRun O) (i : Nat) :
113:     (eval H (selectProgram i T)).2 =
114:       (((Round72.cuts H T [] [])[i]?).map prefixOfCut).bind selector := by
115:   simp only [selectProgram,eval_bind,eval]
116:   rw [show (eval H (prefixProgram i T [] [])).2 =
117:     ((Round72.cuts H T [] [])[i]?).map prefixOfCut from prefixProgram_eval H T i [] []]
118: 
119: #print axioms prefixProgram_eval
120: #print axioms selector_spec
121: #print axioms selector_exists
122: #print axioms selectorFor_of_eligible
123: #print axioms selectProgram_eval
124: end AspisRR.Round105
125: end
```

## AspisRR105EarliestPrefix.lean

SHA256 `b73c4918311813c67028ed605510744509e1027aae4476b1b2a50aa6cd7b3313`. Every binder and hypothesis is below.

```text
1: import AspisRR105PrefixSelector
2: 
3: /-! Connect the existing earliest cut to an actual stopped prefix program.
4: The same-candidate branch is exact. A nonempty branch search is proved;
5: coverage for its unparameterized chosen branch is not asserted. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round105
9: open FS FS2 AspisV8PairedCommitment AspisR1
10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
12: open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
13: open PVSim.Round23 PVSim.Round23.Provenance
14: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
15: attribute [local instance] Classical.propDecidable
16: 
17: /-- No selection antecedent is added: the existing accepted-run premises
18: produce an actual stopped-prefix selection at the earliest query index.
19: The exact block/kind branch retains the candidate's root and owner. -/
20: theorem earliest_prefix_attachment (H : Bytes → State) (x0 : Public) (iv : State)
21:     (n c Q Q_H Q_S : Nat)
22:     (sample : Nat → Fin n → Program Bytes State Public)
23:     (runs : Public → History → Law SRun)
24:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
25:     (provider : ChronologicalProviderFixed n c code)
26:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
27:     (sourceBudget : Round71.SourceOpeningBudget code)
28:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
29:     (coins : HonestIdeal.Coins) :
30:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
31:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
32:     let z := run H T
33:     Round95.HonestRunsClassified code z.2.2.2 →
34:     (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
35:     RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
36:     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
37:     ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
38:     (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
39:     ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
40:       Round56.Candidate D z p q kind k v →
41:       ∃ (d : Fin 8) (i j : Nat) (f : Round72.QueryCut) (s : Round96.Selection)
42:         (chosen : Selection),
43:         (Round72.cuts H T [] [])[j]? = some f ∧
44:         f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val ∧
45:         f.beforeLog.length = j ∧
46:         (∀ block : Fin 8, ∀ b, b < j → ∀ value,
47:           z.1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val,value)) ∧
48:         (eval H (prefixProgram j T [] [])).2 = some (prefixOfCut f) ∧
49:         selectorFor (prefixOfCut f) d kind = some (committedRoot p kind,s) ∧
50:         selector (prefixOfCut f) = some chosen ∧ Eligible (prefixOfCut f) chosen ∧
51:         (eval H (selectProgram j T)).2 = some chosen ∧
52:         i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
53:         ((Round75.paid H T)[i]? = some f ∨
54:           (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
55:         Round96.selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s ∧
56:         Round69.openedPositions f.beforeCalls f.beforeCalls.length s.2.1 =
57:           Round69.openedPositions z.2.2.2 z.2.2.2.length s.2.1 ∧
58:         (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length s.2.1
59:           (index q kind pos.val)) ∧
60:         Round96.rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
61:         Round96.rawChoice q ⊆ Round73.opened f (s.2.1,kind) ∧
62:         (Round73.opened f (s.2.1,kind)).card ≤
63:           264 * Round71.k f.beforeCalls f.beforeCalls.length s.2.1 := by
64:   intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
65:     hashBudget samplerTotal p q kind k v candidate
66:   obtain ⟨d,i,j,f,s,atCut,address,len,allFresh,decoded,family,count,slot,
67:     selected,owner,inventory,available,choice,covered,cap⟩ :=
68:     Round103.earliest_attachment H x0 iv n c Q Q_H Q_S sample runs code provider law sourceBudget
69:       nc pc adv D coins honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
70:       hashBudget samplerTotal p q kind k v candidate
71:   have fresh : ∀ value, (f.address,value) ∉ f.beforeLog := by
72:     intro value mem
73:     obtain ⟨b,hit⟩ := List.mem_iff_getElem?.mp mem
74:     have bound := (List.getElem?_eq_some_iff.mp hit).1
75:     obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).1
76:     have whole : z.1 = f.beforeLog ++ (f.address,f.answer)::tail := by simpa using split
77:     have atWhole : z.1[b]? = some (f.address,value) := by
78:       rw [whole,List.getElem?_append_left bound]
79:       exact hit
80:     exact allFresh d b (by omega) value (by simpa only [address] using atWhole)
81:   let branch : Selection := ⟨d,⟨kind,candidate.2.2.1⟩,committedRoot p kind,s⟩
82:   have eligible : Eligible (prefixOfCut f) branch := ⟨fresh,decoded,selected⟩
83:   obtain ⟨chosen,choiceSelected,choiceEligible⟩ := selector_exists (prefixOfCut f) ⟨branch,eligible⟩
84:   have prefixEq : (eval H (prefixProgram j T [] [])).2 = some (prefixOfCut f) := by
85:     rw [show (eval H (prefixProgram j T [] [])).2 =
86:       ((Round72.cuts H T [] [])[j]?).map prefixOfCut from prefixProgram_eval H T j [] [],atCut]
87:     rfl
88:   refine ⟨d,i,j,f,s,chosen,atCut,address,len,allFresh,prefixEq,
89:     selectorFor_of_eligible _ branch eligible,choiceSelected,choiceEligible,?_,
90:     family,count,slot,selected,inventory,available,choice,covered,cap⟩
91:   rw [selectProgram_eval,atCut]
92:   exact choiceSelected
93: 
94: #print axioms earliest_prefix_attachment
95: end AspisRR.Round105
96: end
```
