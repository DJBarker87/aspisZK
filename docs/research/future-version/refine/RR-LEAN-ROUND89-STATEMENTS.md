# Round 89 exact statements and proofs

All are authored model results. No emitted refinement or client conformance is claimed.

## AspisRR89CompletedTree.lean

SHA256 23c8cfd455ae4d0e2a3e98326841b204867a47d230e3abd4966eb713926e0af0

```lean
1: import AspisRR89TreeCoverage
2: 
3: set_option autoImplicit false
4: noncomputable section
5: namespace AspisRR.Round89
6: open FS FS2 AspisV8PairedCommitment AspisR1
7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
9: open AspisRR.Repaired AspisRR.Operational
10: open PVSim.Round23 PVSim.Round23.Provenance
11: open AspisRR.VisitTrace Round50 Round84
12: attribute [local instance] Classical.propDecidable
13: 
14: def uniformRun (base : Leaf) (K : Bytes → State) (n : Nat) : SRun :=
15:   ⟨[],uniformEvents base K (uniformValue base K n) n 0 0 ++
16:     [.treeBuilt base.instanceId .C1 n
17:       (uniformBuild base K (uniformValue base K n) n 0 0).event (uniformValue base K n)],none⟩
18: 
19: theorem uniform_marker (base : Leaf) (K : Bytes → State) (n : Nat) :
20:     (uniformRun base K n).eventAt (cellCount n) =
21:       some (.treeBuilt base.instanceId .C1 n
22:         (uniformBuild base K (uniformValue base K n) n 0 0).event (uniformValue base K n)) := by
23:   simp [uniformRun,SRun.eventAt,List.getElem?_append_right,uniform_events_length]
24: 
25: theorem uniform_run_lookup (base : Leaf) (K : Bytes → State) (n j : Nat) (e : SEvent)
26:     (hit : (uniformRun base K n).eventAt j = some e) :
27:     UniformReceipt base K (uniformValue base K n) n 0 0 j e ∨
28:       j = cellCount n ∧ e = .treeBuilt base.instanceId .C1 n
29:         (uniformBuild base K (uniformValue base K n) n 0 0).event (uniformValue base K n) := by
30:   change (uniformRun base K n).events[j]? = some e at hit
31:   by_cases bound : j < cellCount n
32:   · rw [uniformRun,List.getElem?_append_left (by rw [uniform_events_length]; exact bound)] at hit
33:     exact Or.inl (uniform_lookup base K _ n 0 0 j e hit)
34:   · rw [uniformRun,List.getElem?_append_right (by rw [uniform_events_length]; omega),uniform_events_length] at hit
35:     have len := (List.getElem?_eq_some_iff.mp hit).1
36:     have eq : j-cellCount n = 0 := by change _ < 1 at len; omega
37:     rw [eq] at hit
38:     exact Or.inr ⟨by omega,(Option.some.inj hit).symm⟩
39: 
40: theorem uniform_run_reads (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) :
41:     allReads x (uniformRun base K n).erase.events = uniformLog base K n := by
42:   simpa only [uniformRun,SRun.erase,List.flatMap_append,List.flatMap_cons,
43:     List.flatMap_nil,SEvent.erase,List.nil_append,List.append_nil] using
44:     uniform_raw_reads base K (uniformValue base K n) n 0 0 x
45: 
46: theorem uniform_run_wellformed (base : Leaf) (K : Bytes → State) (n : Nat)
47:     (x : Public) (h : History) (agree : TableAgrees K h.table) :
48:     WellFormedTree x h (uniformRun base K n) := by
49:   let b := uniformBuild base K (uniformValue base K n) n 0 0
50:   have consistent : ∀ av ∈ allReads x (uniformRun base K n).erase.events, av.2 = K av.1 := by
51:     rw [uniform_run_reads]; exact uniform_log_consistent base K n
52:   have valid : b.valid x h (uniformRun base K n) base.instanceId .C1 (uniformValue base K n) 0 :=
53:     uniform_valid base K _ x h _ agree consistent n 0 0 [] _ rfl rfl
54:   have prior : b.event < cellCount n := by
55:     have ev := uniform_build_event base K (uniformValue base K n) n 0 0
56:     change b.event+1 = 0+cellCount n at ev
57:     omega
58:   have root : b.root = uniformValue base K n := uniform_build_root ..
59:   refine ⟨?_,?_,?_⟩
60:   · intro t l saved
61:     obtain ⟨v,p,c,o,mem⟩ := saved
62:     obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
63:     rcases uniform_run_lookup base K n j _ hit with own | ⟨_,bad⟩
64:     · obtain ⟨rfl,id,rt,lmem⟩ := own
65:       refine ⟨n,b,cellCount n,root.trans rt.symm,?_,prior,?_,?_⟩
66:       · simpa only [id,rt] using valid
67:       · simpa only [id,rt] using uniform_marker base K n
68:       · intro k q
69:         constructor
70:         · rintro ⟨v,p,c,o,hit,_⟩
71:           rcases uniform_run_lookup base K n k _ hit with own | ⟨_,bad⟩
72:           · simpa only [Nat.zero_add] using own.2.2.2
73:           · cases bad
74:         · intro mem
75:           obtain ⟨ids,_,v,p,c,o,hit,_⟩ := covered_leaf_receipt x h _ base.instanceId .C1 _ b 0 k q valid mem
76:           exact ⟨v,p,c,o,hit,ids.trans id.symm⟩
77:     · cases bad
78:   · intro j id t level index le re left right v p c o hit
79:     rcases uniform_run_lookup base K n j _ hit with own | ⟨_,bad⟩
80:     · obtain ⟨rfl,rfl,mem⟩ := own
81:       exact ⟨n,b,cellCount n,uniformValue base K n,root,valid,prior,uniform_marker base K n,by simpa using mem⟩
82:     · cases bad
83:   · intro done id t height e rootValue hit
84:     rcases uniform_run_lookup base K n done _ hit with own | ⟨idx,eq⟩
85:     · exact False.elim own
86:     · subst done
87:       cases eq
88:       exact ⟨b,rfl,root,valid,prior⟩
89: 
90: #print axioms uniform_marker
91: #print axioms uniform_run_lookup
92: #print axioms uniform_run_reads
93: #print axioms uniform_run_wellformed
94: end AspisRR.Round89
95: end
```

## AspisRR89JointChain.lean

SHA256 7af3d356dec14859b5d56323dad4db63e654abd712d674a21351536eaf9be504

```lean
1: import AspisRR89JointTreeReads
2: 
3: set_option autoImplicit false
4: noncomputable section
5: namespace AspisRR.Round89
6: open FS FS2 AspisV8PairedCommitment AspisR1
7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
9: open AspisRR.Repaired AspisRR.Operational
10: open PVSim.Round23 PVSim.Round23.Provenance
11: open AspisRR.VisitTrace Round50 Round84
12: attribute [local instance] Classical.propDecidable
13: 
14: theorem uniform_leaf_mem (base : Leaf) (K : Bytes → State) (n : Nat) :
15:     (uniformAddress base,K (uniformAddress base)) ∈ uniformLog base K n := by
16:   induction n with
17:   | zero => exact List.mem_cons_self
18:   | succ n ih => exact List.mem_append_left _ (List.mem_append_left _ ih)
19: 
20: theorem joint_marker (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
21:     (jointRun base n K x).eventAt (cellCount n) = some (.treeBuilt base.instanceId .C1 n
22:       (uniformBuild base K (uniformValue base K n) n 0 0).event (uniformValue base K n)) :=
23:   (Round87.extended_structure (uniformRun base K n) _ _ _ (by intro a eq; cases eq)).mpr
24:     (uniform_marker base K n)
25: 
26: theorem joint_chain_read (base : Leaf) (n : Nat) (height : n = 18)
27:     (x : Public) (pub : SourcePublic x) (h : History) (K : Bytes → State)
28:     (i : Nat) (a : Bytes) (v : State)
29:     (hit : (Round77.buildLog K x (uniformValue base K n) Round87.payload 71)[i]? = some (a,v)) :
30:     ∃ k, ReadOfKind x h (Round47.replay x h (jointRun base n K x))
31:       (jointLog base n K x) (cellCount n+i) a v k := by
32:   obtain ⟨le,value,addr⟩ := Round87.build_read K x (uniformValue base K n) Round87.payload 71 i a v hit
33:   have source : ∃ k, Round87.TranscriptKind k ∧ Frame x k a := by
34:     rcases addr with ⟨zero,addr⟩ | ⟨j,eq,addr⟩
35:     · rw [addr]; exact ⟨.initial,Or.inl rfl,Frame.initial _ pub⟩
36:     · rw [addr]; exact Round87.producing_source x pub _ _ i le
37:   obtain ⟨k,kind,frame⟩ := source
38:   refine ⟨k,⟨Round87.own_transcript_read x h _ _ _ _ _ k kind frame ?_,joint_heights base K x n height⟩⟩
39:   refine ⟨uniformValue base K n,Round87.payload,i,Round87.source_payloads,
40:     ⟨cellCount n,base.instanceId,n,(uniformBuild base K (uniformValue base K n) n 0 0).event,joint_marker base n K x⟩,Or.inl ?_⟩
41:   rw [value]
42:   have chain := Round87.chain_prepend x (uniformLog base K n)
43:     (Round77.buildLog K x (uniformValue base K n) Round87.payload 71) _ Round87.payload i i _
44:     (Round87.build_chain_prefix K x _ Round87.payload i 71 le (by omega))
45:   rw [uniform_log_length] at chain
46:   exact Round77.chain_append x _ _ _ Round87.payload i (cellCount n+i) _ chain
47: 
48: theorem joint_log_classified (base : Leaf) (n : Nat) (height : n = 18)
49:     (x : Public) (pub : SourcePublic x) (h : History) (H : Bytes → State)
50:     (i : Nat) (a : Bytes) (v : State)
51:     (hit : (jointLog base n (complete h.table H) x)[i]? = some (a,v)) :
52:     ∃ k, ReadOfKind x h (Round47.replay x h (jointRun base n (complete h.table H) x))
53:       (jointLog base n (complete h.table H) x) i a v k := by
54:   let K := complete h.table H
55:   have prelen := uniform_log_length base K n
56:   have midlen := Round77.build_length K x (uniformValue base K n) Round87.payload 71
57:   change (jointLog base n K x)[i]? = some (a,v) at hit
58:   simp only [jointLog,List.append_assoc] at hit
59:   by_cases pre : i < cellCount n
60:   · rw [List.getElem?_append_left (by omega)] at hit
61:     exact joint_tree_read base n height x h H i a v (List.mem_of_getElem? hit)
62:   · rw [List.getElem?_append_right (by omega)] at hit
63:     simp only [prelen] at hit
64:     by_cases mid : i-cellCount n < 72
65:     · rw [List.getElem?_append_left (by omega)] at hit
66:       have good := joint_chain_read base n height x pub h K (i-cellCount n) a v hit
67:       simpa only [show cellCount n+(i-cellCount n)=i by omega] using good
68:     · rw [List.getElem?_append_right (by omega)] at hit
69:       simp only [midlen] at hit
70:       have bound := (List.getElem?_eq_some_iff.mp hit).1
71:       change i-cellCount n-72 < 3 at bound
72:       have casesI : i=cellCount n+72 ∨ i=cellCount n+73 ∨ i=cellCount n+74 := by omega
73:       rcases casesI with eq | eq | eq
74:       · subst i
75:         have ix : cellCount n+72-cellCount n-72=0 := by omega
76:         rw [ix] at hit
77:         cases Option.some.inj hit
78:         refine ⟨.squeeze,⟨Round87.own_transcript_read x h _ _ _ _ _ .squeeze
79:           (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (Frame.squeeze _) ?_,joint_heights base K x n height⟩⟩
80:         refine ⟨uniformValue base K n,Round87.payload,71,Round87.source_payloads,
81:           ⟨cellCount n,base.instanceId,n,(uniformBuild base K (uniformValue base K n) n 0 0).event,joint_marker base n K x⟩,
82:           Or.inr ⟨cellCount n+71,Round77.buildState K x (uniformValue base K n) Round87.payload 71,
83:             Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)),by omega,?_,rfl⟩⟩
84:         apply Round77.chain_append
85:         have ch := Round87.chain_prepend x (uniformLog base K n)
86:           (Round77.buildLog K x (uniformValue base K n) Round87.payload 71) _ Round87.payload 71 71 _
87:           (Round77.build_chain K x _ Round87.payload 71 (by omega))
88:         simpa only [uniform_log_length] using ch
89:       · subst i
90:         have ix : cellCount n+73-cellCount n-72=1 := by omega
91:         rw [ix] at hit
92:         cases Option.some.inj hit
93:         exact joint_tree_read base n height x h H _ _ _ (uniform_leaf_mem base K n)
94:       · subst i
95:         have ix : cellCount n+74-cellCount n-72=2 := by omega
96:         rw [ix] at hit
97:         cases Option.some.inj hit
98:         exact joint_tree_read base n height x h H _ _ _ (uniform_leaf_mem base K n)
99: 
100: theorem joint_log_chained (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
101:     Round77.LogTranscriptChained x (jointLog base n K x) := by
102:   have middle := (Round77.chained_satisfier (uniformValue base K n) Round87.payload).2 () x
103:     Provenance.empty.history K
104:   simp only [Round77.chainedCode,eval_bind,Round77.build_eval,eval,
105:     Provenance.empty,complete,Option.getD_none] at middle
106:   have post : ∀ s v, (Fixed.challengeInput s,v) ∉
107:       [(uniformAddress base,K (uniformAddress base)),(uniformAddress base,K (uniformAddress base))] := by
108:     intro s v mem
109:     apply uniform_no_challenge base K n x s v
110:     simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at mem
111:     rw [mem]
112:     exact uniform_leaf_mem base K n
113:   have result := Round87.chained_extend x (uniformLog base K n)
114:     (Round77.buildLog K x (uniformValue base K n) Round87.payload 71 ++
115:       [(Fixed.challengeInput (Round77.buildState K x (uniformValue base K n) Round87.payload 71),
116:         K (Fixed.challengeInput (Round77.buildState K x (uniformValue base K n) Round87.payload 71)))])
117:     [(uniformAddress base,K (uniformAddress base)),(uniformAddress base,K (uniformAddress base))]
118:     middle (uniform_no_challenge base K n x) post
119:   simpa only [jointLog,List.append_assoc,List.singleton_append] using result
120: 
121: #print axioms uniform_leaf_mem
122: #print axioms joint_marker
123: #print axioms joint_chain_read
124: #print axioms joint_log_classified
125: #print axioms joint_log_chained
126: end AspisRR.Round89
127: end
```

## AspisRR89JointConstruction.lean

SHA256 b464aa113451027b0b4578023f4327e362edf54f983edda9cde0a380ac069743

```lean
1: import AspisRR89CompletedTree
2: 
3: set_option autoImplicit false
4: noncomputable section
5: namespace AspisRR.Round89
6: open FS FS2 AspisV8PairedCommitment AspisR1
7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
9: open AspisRR.Repaired AspisRR.Operational
10: open PVSim.Round23 PVSim.Round23.Provenance
11: open AspisRR.VisitTrace Round50 Round84
12: attribute [local instance] Classical.propDecidable
13: 
14: def replayOracle (log : List (Bytes × State)) (a : Bytes) : State :=
15:   if h : ∃ v, (a,v) ∈ log then Classical.choose h else fun _ => 0
16: 
17: theorem replayOracle_eq (K : Bytes → State) (log : List (Bytes × State))
18:     (consistent : ∀ av ∈ log, av.2 = K av.1) (a : Bytes) (v : State)
19:     (mem : (a,v) ∈ log) : replayOracle log a = K a := by
20:   have ex : ∃ v, (a,v) ∈ log := ⟨v,mem⟩
21:   simp only [replayOracle,dif_pos ex]
22:   exact consistent _ (Classical.choose_spec ex)
23: 
24: theorem uniform_recover (base : Leaf) (K J : Bytes → State) (n : Nat)
25:     (agree : ∀ a v, (a,v) ∈ uniformLog base K n → J a = K a) :
26:     uniformValue base J n = uniformValue base K n ∧
27:     ∀ root i off,
28:       uniformBuild base J root n i off = uniformBuild base K root n i off ∧
29:       uniformEvents base J root n i off = uniformEvents base K root n i off := by
30:   induction n with
31:   | zero =>
32:     have value := agree _ _ List.mem_cons_self
33:     exact ⟨value,fun root i off => by simp only [uniformBuild,uniformEvents,uniformValue,value]; exact ⟨True.intro,True.intro⟩⟩
34:   | succ n ih =>
35:     have child := ih (fun a v mem => agree a v (List.mem_append_left _ (List.mem_append_left _ mem)))
36:     have value : uniformValue base J (n+1) = uniformValue base K (n+1) := by
37:       simp only [uniformValue,child.1]
38:       exact agree _ _ (List.mem_append_right _ List.mem_cons_self)
39:     refine ⟨value,?_⟩
40:     intro root i off
41:     have l := child.2 root (2*i) off
42:     have r := child.2 root (2*i+1) (off+cellCount n)
43:     simp only [uniformBuild,uniformEvents,l.1,r.1,l.2,r.2,child.1,value]
44:     exact ⟨True.intro,True.intro⟩
45: 
46: def jointLog (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) : List (Bytes × State) :=
47:   uniformLog base K n ++ Round77.buildLog K x (uniformValue base K n) Round87.payload 71 ++
48:     [(Fixed.challengeInput (Round77.buildState K x (uniformValue base K n) Round87.payload 71),
49:       K (Fixed.challengeInput (Round77.buildState K x (uniformValue base K n) Round87.payload 71))),
50:      (uniformAddress base,K (uniformAddress base)),(uniformAddress base,K (uniformAddress base))]
51: 
52: def jointRun (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) : SRun :=
53:   Round87.extend (uniformRun base K n)
54:     ((Round77.buildLog K x (uniformValue base K n) Round87.payload 71).map (Round87.queryEvent x) ++
55:       [Round87.queryEvent x (Fixed.challengeInput
56:           (Round77.buildState K x (uniformValue base K n) Round87.payload 71),
57:         K (Fixed.challengeInput (Round77.buildState K x (uniformValue base K n) Round87.payload 71))),
58:        .opening (uniformLeaf base 0 (K (uniformAddress base)) (uniformValue base K n)),
59:        .opening (uniformLeaf base 1 (K (uniformAddress base)) (uniformValue base K n))])
60: 
61: def jointFinish (base : Leaf) (n : Nat) (x : Public) (h : History)
62:     (tr chain : List (Bytes × State)) (s v : State) : JointCall SRun :=
63:   let J := replayOracle tr
64:   Round47.replay x h (Round87.extend (uniformRun base J n)
65:     (chain.map (Round87.queryEvent x) ++
66:       [Round87.queryEvent x (Fixed.challengeInput s,v),
67:        .opening (uniformLeaf base 0 (J (uniformAddress base)) (uniformValue base J n)),
68:        .opening (uniformLeaf base 1 (J (uniformAddress base)) (uniformValue base J n))]))
69: 
70: def jointProgram (base : Leaf) (n : Nat) (x : Public) (h : History) : Program Bytes State (JointCall SRun) :=
71:   bind (Round87.capture (uniformProgram base n)) fun tr =>
72:     bind (Round87.capture (Round77.buildProgram x tr.2 Round87.payload 71)) fun chain =>
73:       .ask (Fixed.challengeInput chain.2) fun v =>
74:         .ask (uniformAddress base) fun _ => .ask (uniformAddress base) fun _ =>
75:           .done (jointFinish base n x h tr.1 chain.1 chain.2 v)
76: 
77: def jointCode (base : Leaf) (n : Nat) : Unit → Public → History → Program Bytes State (JointCall SRun) :=
78:   fun _ x h => if SourcePublic x then jointProgram base n x h
79:     else .done (Round47.replay x h ⟨[],[],none⟩)
80: 
81: theorem joint_eval (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) (h : History) :
82:     eval K (jointProgram base n x h) = (jointLog base n K x,Round47.replay x h (jointRun base n K x)) := by
83:   have agree := replayOracle_eq K (uniformLog base K n) (uniform_log_consistent base K n)
84:   have recovery := uniform_recover base K (replayOracle (uniformLog base K n)) n agree
85:   have leafRead : (uniformAddress base,K (uniformAddress base)) ∈ uniformLog base K n := by
86:     clear recovery agree
87:     induction n with
88:     | zero => exact List.mem_cons_self
89:     | succ n ih => exact List.mem_append_left _ (List.mem_append_left _ ih)
90:   have leafEq := agree _ _ leafRead
91:   simp only [jointProgram,eval_bind,Round87.capture_eval,uniform_eval,Round77.build_eval,eval,
92:     jointFinish,jointRun,jointLog,uniformRun,recovery.1,recovery.2,leafEq,List.append_assoc]
93: 
94: #print axioms replayOracle_eq
95: #print axioms uniform_recover
96: #print axioms joint_eval
97: end AspisRR.Round89
98: end
```

## AspisRR89JointSatisfier.lean

SHA256 f73466af02170f107ac85f2325aa38cf0ef5d8604f6caa93ae9fdfe298e576cb

```lean
1: import AspisRR89JointChain
2: 
3: set_option autoImplicit false
4: noncomputable section
5: namespace AspisRR.Round89
6: open FS FS2 AspisV8PairedCommitment AspisR1
7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
9: open AspisRR.Repaired AspisRR.Operational
10: open PVSim.Round23 PVSim.Round23.Provenance
11: open AspisRR.VisitTrace Round50 Round84
12: attribute [local instance] Classical.propDecidable
13: 
14: theorem joint_wellformed (base : Leaf) (n : Nat) (x : Public) (h : History) (H : Bytes → State) :
15:     WellFormedTree x h (jointRun base n (complete h.table H) x) := by
16:   apply Round87.extended_wellformed
17:   apply uniform_run_wellformed
18:   intro a v hit
19:   simp [complete,hit]
20: 
21: theorem joint_structured (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
22:     Round68.RunSavesStructured (jointRun base n K x) := by
23:   intro l mem
24:   simp only [jointRun,Round87.extend,List.mem_append] at mem
25:   rcases mem with mem | tail
26:   · obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
27:     rcases uniform_run_lookup base K n j _ hit with own | ⟨_,eq⟩
28:     · exact own
29:     · cases eq
30:   · simp [Round87.queryEvent] at tail
31: 
32: /-- One code, ALL histories and oracles, including planted cache hits.
33: The only height premise is the fixed source classification, n=18. -/
34: theorem joint_satisfier (base : Leaf) (n : Nat) (height : n = 18) :
35:     HonestRunsClassified (jointCode base n) := by
36:   have wf : Round50.HonestCodeWellFormed (jointCode base n) := by
37:     intro seed x h H
38:     by_cases pub : SourcePublic x
39:     · simp only [jointCode,if_pos pub,joint_eval]
40:       have tree := joint_wellformed base n x h H
41:       exact ⟨Round86.tree_implies_commit x h _ tree,tree⟩
42:     · simpa only [jointCode,if_neg pub,Round49.emptyCode,eval,Round47.replay] using
43:         (Round54.honest_satisfier.1 seed x h H)
44:   refine ⟨⟨⟨(Round86.h2_corrected_iff (jointCode base n)).mpr wf,?_⟩,?_⟩,?_⟩
45:   · intro seed x h H
46:     by_cases pub : SourcePublic x
47:     · simpa only [jointCode,if_pos pub,joint_eval,Round47.replay] using joint_structured base n (complete h.table H) x
48:     · simpa only [jointCode,if_neg pub,Round49.emptyCode,eval,Round47.replay] using
49:         (Round68.honest_satisfier.2 seed x h H)
50:   · intro seed x h H
51:     by_cases pub : SourcePublic x
52:     · simpa only [jointCode,if_pos pub,joint_eval] using joint_log_chained base n (complete h.table H) x
53:     · intro i s v hit; simp [jointCode,pub,eval] at hit
54:   · intro seed x h H i a v
55:     dsimp only
56:     intro hit
57:     by_cases pub : SourcePublic x
58:     · simp only [jointCode,if_pos pub,joint_eval] at hit ⊢
59:       obtain ⟨k,hk⟩ := joint_log_classified base n height x pub h H i a v hit
60:       exact ⟨k,hk,fun j hj => Round84.read_kind_unique x h _ _ i a v j k hj.1 hk.1⟩
61:     · simp [jointCode,pub,eval] at hit
62: 
63: theorem query_events_reads (x : Public) (log : List (Bytes × State))
64:     (frameable : ∀ av ∈ log, ∃ f : OwnFrame, frameAddress x f = av.1) :
65:     allReads x (log.map (Round87.queryEvent x)) = log := by
66:   induction log with
67:   | nil => rfl
68:   | cons av log ih =>
69:     have addr := Round87.frameFor_address x av.1 (frameable av (by simp))
70:     have rest := ih (fun q mem => frameable q (by simp [mem]))
71:     simpa only [List.map_cons,allReads,List.flatMap_cons,Round87.queryEvent,eventReads,addr,
72:       List.singleton_append] using congrArg (List.cons av) rest
73: 
74: theorem joint_raw_log (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) (pub : SourcePublic x) :
75:     allReads x (jointRun base n K x).erase.events = jointLog base n K x := by
76:   have frameable : ∀ av ∈ Round77.buildLog K x (uniformValue base K n) Round87.payload 71,
77:       ∃ f : OwnFrame, frameAddress x f = av.1 := by
78:     intro av mem
79:     obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
80:     obtain ⟨le,value,addr⟩ := Round87.build_read K x (uniformValue base K n) Round87.payload 71 i av.1 av.2 hit
81:     rcases addr with ⟨zero,addr⟩ | ⟨j,eq,addr⟩
82:     · exact ⟨.start _,addr.symm⟩
83:     · obtain ⟨k,kind,fr⟩ := Round87.producing_source x pub (uniformValue base K n)
84:         (Round77.buildState K x (uniformValue base K n) Round87.payload j) i le
85:       rw [← addr] at fr
86:       exact Round87.frameable x av.1 k kind fr
87:   have chain := query_events_reads x _ frameable
88:   have challenge := Round87.frameFor_address x
89:     (Fixed.challengeInput (Round77.buildState K x (uniformValue base K n) Round87.payload 71))
90:     ⟨.challenge _,rfl⟩
91:   have preReads := uniform_run_reads base K n x
92:   simp only [allReads] at chain preReads
93:   simp only [SRun.erase] at preReads
94:   have labels (i : Nat) : (uniformLeaf base i (K (uniformAddress base)) (uniformValue base K n)).label =
95:       K (uniformAddress base) := rfl
96:   simp only [jointRun,Round87.extend,SRun.erase,List.flatMap_append,Round87.ordinary_erasure,
97:     allReads,List.flatMap_append,chain,preReads,List.flatMap_cons,List.flatMap_nil,eventReads,
98:     Round87.queryEvent,challenge,uniform_leaf_address,labels,jointLog,
99:     List.singleton_append,List.nil_append,List.append_assoc]
100: 
101: theorem joint_replay_log (base : Leaf) (n : Nat) (x : Public) (pub : SourcePublic x)
102:     (h : History) (H : Bytes → State) :
103:     (eval (complete h.table H) (jointCode base n () x h)).2.log =
104:       (eval (complete h.table H) (jointCode base n () x h)).1 := by
105:   let K := complete h.table H
106:   have agree : TableAgrees K h.table := by intro a v hit; simp [K,complete,hit]
107:   have consistent : ∀ av ∈ jointLog base n K x, av.2 = K av.1 := by
108:     have raw := FS.eval_consistent K (jointProgram base n x h)
109:     rw [joint_eval] at raw
110:     exact raw
111:   have raw := joint_raw_log base n K x pub
112:   have exactRun := Round87.events_exact K x ⟨h.table,[],[],[],false⟩ (jointRun base n K x).erase.events
113:     agree (by rw [raw]; exact consistent)
114:   simp only [jointCode,if_pos pub,joint_eval,Round47.replay,PVSim.Round23.replay,execute]
115:   simpa only [List.nil_append,raw] using exactRun.2
116: 
117: #print axioms joint_wellformed
118: #print axioms joint_structured
119: #print axioms joint_satisfier
120: #print axioms query_events_reads
121: #print axioms joint_raw_log
122: #print axioms joint_replay_log
123: end AspisRR.Round89
124: end
```

## AspisRR89JointTreeReads.lean

SHA256 0c5c3b9a058bc2921d4139bbab2fb1bf19cb64efbf2d3d9528540ab493d508bf

```lean
1: import AspisRR89JointConstruction
2: 
3: set_option autoImplicit false
4: noncomputable section
5: namespace AspisRR.Round89
6: open FS FS2 AspisV8PairedCommitment AspisR1
7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
9: open AspisRR.Repaired AspisRR.Operational
10: open PVSim.Round23 PVSim.Round23.Provenance
11: open AspisRR.VisitTrace Round50 Round84
12: attribute [local instance] Classical.propDecidable
13: 
14: theorem uniform_first (base : Leaf) (K : Bytes → State) (root : State) (n : Nat) :
15:     (0,uniformLeaf base 0 (K (uniformAddress base)) root) ∈
16:       (uniformBuild base K root n 0 0).leaves := by
17:   induction n with
18:   | zero => exact List.mem_cons_self
19:   | succ n ih => exact List.mem_append_left _ ih
20: 
21: theorem uniform_second (base : Leaf) (K : Bytes → State) (root : State) (n : Nat) :
22:     (1,uniformLeaf base 1 (K (uniformAddress base)) root) ∈
23:       (uniformBuild base K root (n+1) 0 0).leaves := by
24:   induction n with
25:   | zero => exact List.mem_append_right _ List.mem_cons_self
26:   | succ n ih => exact List.mem_append_left _ ih
27: 
28: theorem uniform_log_receipts (base : Leaf) (K : Bytes → State) (root : State)
29:     (n i off : Nat) (x : Public) (a : Bytes) (v : State) (mem : (a,v) ∈ uniformLog base K n) :
30:     (a = uniformAddress base ∧ v = K a) ∨
31:       ∃ q : NodeReceipt, q ∈ (uniformBuild base K root n i off).nodes 0 base.instanceId .C1 i ∧
32:         a = q.address x ∧ v = K a := by
33:   induction n generalizing i off with
34:   | zero =>
35:     have eq := List.mem_singleton.mp mem
36:     cases eq
37:     exact Or.inl ⟨rfl,rfl⟩
38:   | succ n ih =>
39:     rcases List.mem_append.mp mem with old | last
40:     · rcases List.mem_append.mp old with left | right
41:       · rcases ih (2*i) off left with leaf | ⟨q,qmem,addr,value⟩
42:         · exact Or.inl leaf
43:         · exact Or.inr ⟨q,List.mem_cons_of_mem _ (List.mem_append_left _ qmem),addr,value⟩
44:       · rcases ih (2*i+1) (off+cellCount n) right with leaf | ⟨q,qmem,addr,value⟩
45:         · exact Or.inl leaf
46:         · exact Or.inr ⟨q,List.mem_cons_of_mem _ (List.mem_append_right _ qmem),addr,value⟩
47:     · have eq := List.mem_singleton.mp last
48:       cases eq
49:       refine Or.inr ⟨⟨0,off+cellCount n+cellCount n,base.instanceId,.C1,n,i,
50:         uniformValue base K n,uniformValue base K n⟩,?_,rfl,rfl⟩
51:       change _ ∈ NodeReceipt.mk _ _ _ _ _ _
52:         (uniformBuild base K root n (2*i) off).root
53:         (uniformBuild base K root n (2*i+1) (off+cellCount n)).root :: _
54:       rw [uniform_build_root,uniform_build_root]
55:       exact List.mem_cons_self
56: 
57: theorem uniform_no_challenge (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) (s v : State) :
58:     (Fixed.challengeInput s,v) ∉ uniformLog base K n := by
59:   intro mem
60:   rcases uniform_log_receipts base K (uniformValue base K n) n 0 0 x _ _ mem with leaf | ⟨q,_,eq,_⟩
61:   · have len := congrArg List.length leaf.1
62:     change (bytes s ++ [1]).length =
63:       ([16,treeTag .C1] ++ List.replicate 480 0 ++ bytes base.salt).length at len
64:     simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length] at len
65:     omega
66:   · have len := congrArg List.length eq
67:     simp [Fixed.challengeInput,NodeReceipt.address,Fixed.nodeAddress,Repaired.frameAddress,bytes_length] at len
68: 
69: theorem joint_heights (base : Leaf) (K : Bytes → State) (x : Public) (n : Nat) (eq : n = 18) :
70:     SourceHeights (jointRun base n K x) := by
71:   intro done id t height e root hit
72:   have old := (Round87.extended_structure (uniformRun base K n) _ done _
73:     (by intro a bad; cases bad)).mp hit
74:   rcases uniform_run_lookup base K n done _ old with own | ⟨_,marker⟩
75:   · exact False.elim own
76:   · cases marker
77:     exact eq
78: 
79: theorem joint_tree_read (base : Leaf) (n : Nat) (height : n = 18)
80:     (x : Public) (h : History) (H : Bytes → State) (i : Nat) (a : Bytes) (v : State)
81:     (mem : (a,v) ∈ uniformLog base (complete h.table H) n) :
82:     ∃ k, ReadOfKind x h (Round47.replay x h (jointRun base n (complete h.table H) x))
83:       (jointLog base n (complete h.table H) x) i a v k := by
84:   let K := complete h.table H
85:   let r := uniformRun base K n
86:   have agree : TableAgrees K h.table := by intro a v hit; simp [K,complete,hit]
87:   have wf := uniform_run_wellformed base K n x h agree
88:   have valid : (uniformBuild base K (uniformValue base K n) n 0 0).valid x h r
89:       base.instanceId .C1 (uniformValue base K n) 0 :=
90:     uniform_valid base K _ x h r agree (by rw [uniform_run_reads]; exact uniform_log_consistent base K n)
91:       n 0 0 [] _ rfl rfl
92:   let tail : List Event :=
93:     (Round77.buildLog K x (uniformValue base K n) Round87.payload 71).map (Round87.queryEvent x) ++
94:       [Round87.queryEvent x (Fixed.challengeInput
95:           (Round77.buildState K x (uniformValue base K n) Round87.payload 71),
96:         K (Fixed.challengeInput (Round77.buildState K x (uniformValue base K n) Round87.payload 71))),
97:        .opening (uniformLeaf base 0 (K (uniformAddress base)) (uniformValue base K n)),
98:        .opening (uniformLeaf base 1 (K (uniformAddress base)) (uniformValue base K n))]
99:   have validFull : (uniformBuild base K (uniformValue base K n) n 0 0).valid x h (jointRun base n K x)
100:       base.instanceId .C1 (uniformValue base K n) 0 :=
101:     Round87.extended_valid x h r tail base.instanceId .C1 _ _ 0 valid
102:   have heights := joint_heights base K x n height
103:   rcases uniform_log_receipts base K (uniformValue base K n) n 0 0 x a v mem with leaf | ⟨q,qmem,addr,value⟩
104:   · obtain ⟨rfl,rfl⟩ := leaf
105:     let l := uniformLeaf base 0 (K (uniformAddress base)) (uniformValue base K n)
106:     obtain ⟨_,_,f,p,c,o,hit,recv⟩ := covered_leaf_receipt x h _ base.instanceId .C1 _ _ 0 0 l
107:       validFull (uniform_first base K _ n)
108:     have saved : Round49.Saved (jointRun base n K x) .C1 l :=
109:       ⟨f,p,c,o,List.mem_of_getElem? hit⟩
110:     exact ⟨.leaf,⟨⟨Frame.leaf .C1 l (uniform_leaf_source ..),.C1,l,uniform_leaf_source ..,rfl,rfl,saved⟩,heights⟩⟩
111:   · obtain ⟨_,le,re,f,p,c,o,hit⟩ := covered_node_event x h _ 0 base.instanceId .C1 _ _ 0 q validFull qmem
112:     obtain ⟨_,id,tree⟩ := Round55.nodes_metadata _ 0 base.instanceId .C1 0 q qmem
113:     have recv : receivedAt x h (jointRun base n K x) q.event (q.address x) f = v := by
114:       have old := (Round87.extended_structure r tail q.event _ (by intro a bad; cases bad)).mp hit
115:       change receivedAt x h (Round87.extend r tail) q.event (q.address x) f = v
116:       rw [Round87.extended_received x h r tail q.event (by
117:         have := (List.getElem?_eq_some_iff.mp old).1; omega)]
118:       have rr := raw_received K x h r agree
119:         (by rw [uniform_run_reads]; exact uniform_log_consistent base K n) q.event (q.address x)
120:       have fallback : f = K (q.address x) := by
121:         have rawmem : (q.address x,f) ∈ allReads x r.erase.events := by
122:           obtain ⟨pre,post,split,len⟩ := eventAt_split r q.event _ old
123:           simp only [SRun.erase,split,List.flatMap_append,SEvent.erase,List.flatMap_cons,
124:             allReads,List.flatMap_append,List.flatMap_cons,eventReads] 
125:           exact List.mem_append_right _ (List.mem_cons_self)
126:         exact (by rw [uniform_run_reads] at rawmem; exact uniform_log_consistent base K n _ rawmem)
127:       rw [fallback,rr]
128:       exact (by simpa only [NodeReceipt.address,Repaired.frameAddress] using (show K (q.address x) = v by rw [← addr]; exact value.symm))
129:     have addrX : a = q.address x := by simpa only [NodeReceipt.address,Repaired.frameAddress] using addr
130:     refine ⟨.node,⟨⟨?_,q.event,q.instanceId,q.tree,q.level,q.index,le,re,q.left,q.right,f,p,c,o,
131:       hit,addrX,?_⟩,heights⟩⟩
132:     · rw [addrX]; exact Frame.node _ _
133:     · change receivedAt x h (jointRun base n K x) q.event a f = v
134:       rw [addrX]
135:       exact recv
136: 
137: #print axioms uniform_first
138: #print axioms uniform_second
139: #print axioms uniform_log_receipts
140: #print axioms uniform_no_challenge
141: #print axioms joint_heights
142: #print axioms joint_tree_read
143: end AspisRR.Round89
144: end
```

## AspisRR89JointWitness.lean

SHA256 8a09f49095ed12090d9aa03bddcc1bcfd28351a2a7a6a7c9cb0777e416c917bb

```lean
1: import AspisRR89JointSatisfier
2: import AspisRR87JointWitness
3: 
4: set_option autoImplicit false
5: noncomputable section
6: namespace AspisRR.Round89
7: open FS FS2 AspisV8PairedCommitment AspisR1
8: open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
11: open AspisRR.Repaired AspisRR.Operational
12: open PVSim.Round23 PVSim.Round23.Provenance
13: open AspisRR.VisitTrace Round50 Round84
14: attribute [local instance] Classical.propDecidable
15: 
16: theorem cell_count_closed (n : Nat) : cellCount n + 1 = 2^(n+1) := by
17:   induction n with
18:   | zero => rfl
19:   | succ n ih => rw [cellCount,pow_succ]; omega
20: 
21: theorem production_length (base : Leaf) (K : Bytes → State) (x : Public) (h : History) :
22:     (eval K (jointProgram base 18 x h)).1.length = 524362 := by
23:   rw [joint_eval]
24:   simp only [jointLog,List.length_append,uniform_log_length,Round77.build_length,
25:     List.length_cons,List.length_nil]
26:   have count := cell_count_closed 18
27:   norm_num only [Nat.reduceAdd,Nat.reducePow] at count
28:   omega
29: 
30: theorem production_budget (base : Leaf) (x : Public) (h : History) (K : Bytes → State) :
31:     firstReads emptyTable (eval K (jointProgram base 18 x h)).1 ≤ 524362 :=
32:   (VerifierCallBudget.firstReads_le_length _ _).trans (le_of_eq (production_length base K x h))
33: 
34: theorem program_off_coll {O : Type} (P : Program Bytes State O) (iv : State) (Q : Nat)
35:     (budget : ∀ H, firstReads emptyTable (eval H P).1 ≤ Q)
36:     (small : BinCombinedMerkleCollision.kappa Q < 1) :
37:     ∃ H : Bytes → State, ¬ BinCombinedMerkleCollision.Coll iv Q (eval H P) := by
38:   by_contra! all
39:   have mass := BinCombinedMerkleCollision.mass iv Q P budget
40:   have one : lazyMean P emptyTable (fun v => indicator (BinCombinedMerkleCollision.Coll iv Q v)) = 1 := by
41:     calc
42:       _ = lazyMean P emptyTable (fun _ => (1 : ℚ)) :=
43:         OracleProgramLawExt.lazyMean_eq_of_eval P P _ _ (fun H => by simp only [indicator,if_pos (all H)])
44:       _ = 1 := FS.lazyMean_const P emptyTable 1
45:   rw [one] at mass
46:   exact (not_le_of_gt small) mass
47: 
48: theorem production_off_coll (base : Leaf) (x : Public) (h : History) (iv : State) :
49:     ∃ H : Bytes → State, ¬ BinCombinedMerkleCollision.Coll iv 524362 (eval H (jointProgram base 18 x h)) :=
50:   program_off_coll (jointProgram base 18 x h) iv 524362 (production_budget base x h)
51:     (by norm_num [BinCombinedMerkleCollision.kappa])
52: 
53: theorem joint_saved (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) (h : History)
54:     (agree : TableAgrees K h.table) (j : Nat) (l : Leaf)
55:     (member : (j,l) ∈ (uniformBuild base K (uniformValue base K n) n 0 0).leaves) :
56:     Round49.Saved (jointRun base n K x) .C1 l := by
57:   have valid := uniform_valid base K (uniformValue base K n) x h (uniformRun base K n) agree
58:     (by rw [uniform_run_reads]; exact uniform_log_consistent base K n) n 0 0 [] _ rfl rfl
59:   obtain ⟨_,_,v,p,c,o,hit,_⟩ := covered_leaf_receipt x h _ base.instanceId .C1 _ _ 0 j l valid member
60:   apply (Round87.extended_saved _ _ _ _).mpr
61:   exact ⟨v,p,c,o,List.mem_of_getElem? hit⟩
62: 
63: theorem joint_unequal (base : Leaf) (n Q : Nat) (x : Public) (h : History) (iv : State) (H : Bytes → State)
64:     (budget : firstReads emptyTable (eval H (jointProgram base (n+1) x h)).1 ≤ Q)
65:     (off : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (jointProgram base (n+1) x h))) :
66:     H (uniformAddress base) ≠ uniformValue base H (n+1) := by
67:   intro same
68:   let view := eval H (jointProgram base (n+1) x h)
69:   have leafRead : (uniformAddress base,H (uniformAddress base)) ∈ view.1 := by
70:     rw [show view.1 = jointLog base (n+1) H x from congrArg Prod.fst (joint_eval base (n+1) H x h)]
71:     exact List.mem_append_left _ (List.mem_append_left _ (uniform_leaf_mem base H (n+1)))
72:   have rootRead : (Fixed.nodeAddress (uniformValue base H n) (uniformValue base H n),uniformValue base H (n+1)) ∈ view.1 := by
73:     rw [show view.1 = jointLog base (n+1) H x from congrArg Prod.fst (joint_eval base (n+1) H x h)]
74:     apply List.mem_append_left
75:     apply List.mem_append_left
76:     change _ ∈ uniformLog base H n ++ uniformLog base H n ++ [_]
77:     exact List.mem_append_right _ List.mem_cons_self
78:   rcases recorded_equal_or_collision iv Q H view (FS.eval_consistent H _)
79:       budget _ _ leafRead rootRead same with eq | coll
80:   · exact Round86.leaf_parent_inputs_differ (uniformLeaf base 0 base.label base.root) _ _ eq
81:   · exact off coll
82: 
83: /-- ONE source-height positive call, and the WHOLE universal strengthened
84: classification, with exact replay, two saves/openings, transcript and off-Coll.
85: The uniform leaves deliberately reuse their byte input: this does NOT assert
86: off-DuplicateHonestLeaf, salt freshness, or actual-client conformance. -/
87: def JointWitness (base : Leaf) (n : Nat) (x : Public) (iv : State) : Prop :=
88:     HonestRunsClassified (jointCode base n) ∧
89:     ∃ H : Bytes → State,
90:       let out := eval H (jointCode base n () x Provenance.empty.history)
91:       let l := uniformLeaf base 0 (H (uniformAddress base)) (uniformValue base H n)
92:       let m := uniformLeaf base 1 (H (uniformAddress base)) (uniformValue base H n)
93:       out.2.log = out.1 ∧ out.1.length = cellCount n+75 ∧
94:       SourceLeaf .C1 l ∧ SourceLeaf .C1 m ∧ l.label ≠ l.root ∧
95:       Round49.Saved out.2.privateRun .C1 l ∧ Round49.Saved out.2.privateRun .C1 m ∧
96:       out.2.privateRun.eventAt (cellCount n) = some (.treeBuilt base.instanceId .C1 n
97:         (uniformBuild base H (uniformValue base H n) n 0 0).event l.root) ∧
98:       .ordinary (.opening l) ∈ out.2.privateRun.events ∧
99:       .ordinary (.opening m) ∈ out.2.privateRun.events ∧
100:       ¬ BinCombinedMerkleCollision.Coll iv (cellCount n+75) out
101: 
102: theorem positive_joint (base : Leaf) (n : Nat) (x : Public) (pub : SourcePublic x) (iv : State)
103:     (height : n+1 = 18) : JointWitness base (n+1) x iv := by
104:   have count : cellCount (n+1)+75 = 524362 := by
105:     have cc := cell_count_closed (n+1)
106:     rw [height] at cc ⊢
107:     norm_num only [Nat.reduceAdd,Nat.reducePow] at cc
108:     omega
109:   have length (K : Bytes → State) : (eval K (jointProgram base (n+1) x Provenance.empty.history)).1.length =
110:       cellCount (n+1)+75 := by
111:     rw [joint_eval]
112:     simp only [jointLog,List.length_append,uniform_log_length,Round77.build_length,List.length_cons,List.length_nil]
113:   have budget (K : Bytes → State) : firstReads emptyTable
114:       (eval K (jointProgram base (n+1) x Provenance.empty.history)).1 ≤ cellCount (n+1)+75 :=
115:     (VerifierCallBudget.firstReads_le_length _ _).trans (le_of_eq (length K))
116:   refine ⟨joint_satisfier base (n+1) height,?_⟩
117:   obtain ⟨H,off⟩ := program_off_coll (jointProgram base (n+1) x Provenance.empty.history) iv
118:     (cellCount (n+1)+75) budget (by rw [count]; norm_num [BinCombinedMerkleCollision.kappa])
119:   refine ⟨H,?_⟩
120:   simp only [jointCode,if_pos pub,joint_eval,Round47.replay]
121:   refine ⟨?_,(by simpa only [joint_eval] using length H),uniform_leaf_source ..,uniform_leaf_source ..,
122:     joint_unequal base n (cellCount (n+1)+75) x Provenance.empty.history iv H (budget H) off,
123:     joint_saved base H (n+1) x Provenance.empty.history (by intro a v hit; cases hit) 0 _ (uniform_first ..),
124:     joint_saved base H (n+1) x Provenance.empty.history (by intro a v hit; cases hit) 1 _ (uniform_second base H _ n),
125:     joint_marker base (n+1) H x,?_,?_,?_⟩
126:   · have replay := joint_replay_log base (n+1) x pub Provenance.empty.history H
127:     have empty : complete Provenance.empty.history.table H = H := by funext a; rfl
128:     rw [empty] at replay
129:     simpa only [jointCode,if_pos pub,joint_eval,Round47.replay] using replay
130:   · simp only [jointRun,Round87.extend,List.map_append,List.map_cons,List.map_nil]
131:     exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
132:   · simp only [jointRun,Round87.extend,List.map_append,List.map_cons,List.map_nil]
133:     exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
134:   · simpa only [joint_eval,Round47.replay] using off
135: 
136: theorem source_height_joint (base : Leaf) (x : Public) (pub : SourcePublic x) (iv : State) :
137:     JointWitness base 18 x iv := positive_joint base 17 x pub iv rfl
138: 
139: #print axioms cell_count_closed
140: #print axioms production_length
141: #print axioms production_budget
142: #print axioms production_off_coll
143: #print axioms joint_saved
144: #print axioms program_off_coll
145: #print axioms joint_unequal
146: #print axioms positive_joint
147: #print axioms source_height_joint
148: end AspisRR.Round89
149: end
```

## AspisRR89NodeCore.lean

SHA256 a4f9e02cb3a0896c9c110b4a9ab3786451cfc223a4ce4982bb058786ff567bea

```lean
1: import AspisRR89SourceHeights
2: import AspisRR55AcceptedAlignment
3: 
4: set_option autoImplicit false
5: noncomputable section
6: namespace AspisRR.Round89
7: open FS FS2 AspisV8PairedCommitment AspisR1 BinMerkle32Path
8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
10: open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
11: open AspisV8R19.UniformStateFirstHit
12: open AspisRR.Repaired AspisRR.Operational
13: open PVSim.Round23 PVSim.Round23.Provenance
14: open AspisRR.VisitTrace Round50 Round51 Round55 Round84
15: attribute [local instance] Classical.propDecidable
16: 
17: /-- Extract the subtree of a node receipt. Its height is the CHILD level+1;
18: if it has the full height, its answer is the full root. -/
19: theorem node_subtree (H : Bytes → State) (x : Public) (h : History) (r : SRun)
20:     (consistent : ∀ av ∈ Round49.sharedLog x h r, av.2 = H av.1)
21:     (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : TreeBuild n)
22:     (i : Nat) (valid : b.valid x h r id t root i) (q : NodeReceipt)
23:     (member : q ∈ b.nodes 0 id t i) :
24:     q.level+1 ≤ n ∧ ∃ sub : TreeBuild (q.level+1),
25:       sub.valid x h r id t root q.index ∧ sub.root = H (q.address x) ∧
26:       (q.level+1 = n → b.root = H (q.address x)) := by
27:   induction b generalizing i with
28:   | leaf j l => cases member
29:   | @node n j a b value ia ib =>
30:     rcases List.mem_cons.mp member with eq | mem
31:     · subst q
32:       obtain ⟨v,p,c,o,hit,recv⟩ := valid.2.2.1
33:       have logged := node_logged x h r j id t n i a.event b.event a.root b.root v p c o hit
34:       rw [recv] at logged
35:       have answer : value = H (Fixed.nodeAddress a.root b.root) := consistent _ logged
36:       exact ⟨by simp,TreeBuild.node j a b value,valid,answer,fun _ => answer⟩
37:     · rcases List.mem_append.mp mem with mem | mem
38:       · obtain ⟨bound,sub,sv,sr,_⟩ := ia (2*i) valid.2.2.2.1 mem
39:         exact ⟨by omega,sub,sv,sr,fun eq => by omega⟩
40:       · obtain ⟨bound,sub,sv,sr,_⟩ := ib (2*i+1) valid.2.2.2.2 mem
41:         exact ⟨by omega,sub,sv,sr,fun eq => by omega⟩
42: 
43: /-- A recorded 18-level accepted path ending at an honest node's received
44: answer forces that node to be the full height18 root, or gives existing Coll.
45: No leaf duplication or Outside2 alternative is necessary: all kinds are18. -/
46: theorem node_answer_completed {O : Type} (iv : State) (Q : Nat)
47:     (H : Bytes → State) (view : View Bytes State O)
48:     (consistent : ∀ av ∈ view.1, av.2 = H av.1)
49:     (budget : firstReads emptyTable view.1 ≤ Q)
50:     (x : Public) (h : History) (r : SRun)
51:     (included : (Round49.sharedLog x h r).Sublist view.1)
52:     (good : WellFormedTree x h r) (heights : SourceHeights r)
53:     (j : Nat) (id : CommitmentId) (t : Tree) (level index le re : Nat)
54:     (left right fallback : State) (pole commit : Bool) (origin : State × List Bytes)
55:     (hit : r.eventAt j = some (.buildNode id t level index le re left right fallback pole commit origin))
56:     (tag : Fin 256) (packed salt : Bytes) (ss : List (Fin 2)) (length : ss.length = 18)
57:     (path : Path ss)
58:     (recorded : RecordedInputs H view.1
59:       (BinMerkle32Leaf.fullTrace H path (BinMerkle32Leaf.leafInput tag packed salt)))
60:     (same : foldPath H path (H (BinMerkle32Leaf.leafInput tag packed salt)) =
61:       receivedAt x h r j (Fixed.nodeAddress left right) fallback) :
62:     Round54.BuiltRoot r (foldPath H path (H (BinMerkle32Leaf.leafInput tag packed salt))) ∨
63:       BinCombinedMerkleCollision.Coll iv Q view := by
64:   obtain ⟨n,b,done,root,br,valid,prior,marker,member⟩ :=
65:     good.2.1 j id t level index le re left right fallback pole commit origin hit
66:   have n18 := (heights done id t n b.event root marker).trans (height_eq t)
67:   let q : NodeReceipt := ⟨0,j,id,t,level,index,left,right⟩
68:   have localCons : ∀ av ∈ Round49.sharedLog x h r, av.2 = H av.1 :=
69:     fun av mem => consistent av (included.subset mem)
70:   obtain ⟨bound,sub,sv,sr,top⟩ := node_subtree H x h r localCons id t root b 0 valid q member
71:   have recv : receivedAt x h r j (Fixed.nodeAddress left right) fallback = H (q.address x) :=
72:     localCons _ (node_logged x h r j id t level index le re left right fallback pole commit origin hit)
73:   have aligned := build_alignment iv Q H view consistent budget x h r included id t root
74:     sub q.index sv tag packed salt path recorded (same.trans (recv.trans sr.symm))
75:   rcases aligned with route | coll
76:   · have subHeight := (route_positions x h r 0 id t root sub q.index route sv).1
77:     have eq : q.level+1 = n := subHeight.trans (length.trans n18.symm)
78:     have rootEq := top eq
79:     have endRoot : foldPath H path (H (BinMerkle32Leaf.leafInput tag packed salt)) = root :=
80:       (same.trans recv).trans (rootEq.symm.trans br)
81:     rw [endRoot]
82:     exact Or.inl ⟨done,id,t,n,b.event,marker⟩
83:   · exact Or.inr coll
84: 
85: #print axioms node_subtree
86: #print axioms node_answer_completed
87: end AspisRR.Round89
88: end
```

## AspisRR89OperationalCore.lean

SHA256 f1f762944143d880fee418ab393910215b5b030632539464f5d61038393b8bf0

```lean
1: import AspisRR89ReadCore
2: import AspisRR77ActualCalls
3: 
4: set_option autoImplicit false
5: noncomputable section
6: namespace AspisRR.Round89
7: open FS FS2 AspisV8PairedCommitment AspisR1 BinMerkle32Path
8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
10: open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
11: open AspisV8R19.UniformStateFirstHit
12: open AspisRR.Repaired AspisRR.Operational
13: open PVSim.Round23 PVSim.Round23.Provenance
14: open AspisRR.VisitTrace Round50 Round51 Round55 Round84 Round77
15: open OraclePortAllSelectedRecoveryC6
16: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortBatchDraft OraclePortSelectedDraft
17: attribute [local instance] Classical.propDecidable
18: 
19: theorem drawn_answer_logged (x : Public) (h : History) (call : JointCall SRun)
20:     (replayed : call = Round47.replay x h call.privateRun) (root : State)
21:     (drawn : root ∈ (Round47.drawn x h call).roots) :
22:     ∃ a, (a,root) ∈ call.log := by
23:   obtain ⟨pre,f,v,p,c,o,post,split,value⟩ := Round45.received_query x
24:     ⟨h.table,[],[],[],false⟩ call.privateRun.erase.events root drawn
25:   have logged := query_logged x h call.privateRun.erase.events pre post f v p c o split
26:   rw [← value] at logged
27:   refine ⟨frameAddress x f,?_⟩
28:   have logs := congrArg (fun c : JointCall SRun => c.log) replayed
29:   rw [logs]
30:   exact logged
31: 
32: /-- EVERY accepted reused drawn root, not just the selected witness, has an
33: actual completed owning build off Coll under fixed source heights. This is a
34: conditional operational-model result; it does not establish source conformance
35: or the joint satisfier. Round62's semantic consumer is deliberately separate. -/
36: theorem accepted_drawn_core (H : Bytes → State) (iv : State) (n c Q : Nat)
37:     (sample : Nat → Fin n → Program Bytes State Public)
38:     (runs : Public → History → Law SRun)
39:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
40:     (honest : HonestRunsClassified code)
41:     (provider : ChronologicalProviderFixed n c code)
42:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
43:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
44:     (coins : HonestIdeal.Coins) :
45:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
46:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
47:     (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
48:     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
49:     ∃ p, AspisOneTx.parseSummed (eval H (VisitTrace.erase G)).2.forgery.stored = some p ∧
50:       (BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T)) ∨
51:         ∀ kind, kind < 3 → committedRoot p kind ∈ Round47.own T (eval H (VisitTrace.erase T)) →
52:           ∃ v ∈ (VisitTrace.run H T).2.2.2,
53:             Round54.BuiltRoot v.call.privateRun (committedRoot p kind)) := by
54:   intro G T budget accepted
55:   have projection := VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G
56:   have accept : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 (VisitTrace.erase G))).2.2 = true := by
57:     rw [← projection]; exact accepted.1
58:   obtain ⟨p,q,parsed,paths⟩ := accepted_paths D (VisitTrace.erase G) H accept
59:   refine ⟨p,parsed,?_⟩
60:   by_cases coll : BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T))
61:   · exact Or.inl coll
62:   right
63:   intro kind bound reused
64:   change committedRoot p kind ∈ Round37.produced T Round47.drawn (eval H (VisitTrace.erase T)) at reused
65:   rw [Round37.produced_at] at reused
66:   obtain ⟨v,invoked,drawn⟩ := List.mem_flatMap.mp reused
67:   obtain ⟨weight,supported,_⟩ := VisitTrace.operational_visit_support H n sample
68:     (Round47.simulator runs) code law nc pc adv D AspisR33.dV_aspisR33 v invoked
69:   have replayed := supported_replay runs v.publicInput v.history v.call weight supported
70:   obtain ⟨a,logged⟩ := drawn_answer_logged v.publicInput v.history v.call replayed _ drawn
71:   obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp logged
72:   have initialAgree : TableAgrees H emptyTable := by intro a w hit; cases hit
73:   have executed := executed_experiment H code D AspisR33.dV_aspisR33 G
74:     (executed_game H n c sample code provider nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩ initialAgree)
75:   obtain ⟨seed,agree,callEq,logEq⟩ := executed_member H code T executed v invoked
76:   have classified := honest.2 seed v.publicInput v.history H i a (committedRoot p kind)
77:   dsimp only at classified
78:   rw [complete_agrees H v.history.table agree,callEq,logEq] at classified
79:   obtain ⟨k,hk,_⟩ := classified read
80:   have included := operational_shared_log H n c sample runs code provider law nc pc adv
81:     D AspisR33.dV_aspisR33 v invoked
82:   have logMem : (a,committedRoot p kind) ∈ Round49.sharedLog v.publicInput v.history v.call.privateRun := by
83:     change _ ∈ v.history.log ++ (Round47.replay v.publicInput v.history v.call.privateRun).log
84:     rw [← replayed]
85:     exact List.mem_append_right _ logged
86:   have wfVisits : WellFormedVisits H T := by
87:     apply wellformed_seq H _ _ (wellformed_game H sample code
88:       (retained code honest).1.1.1.1 nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩ initialAgree)
89:     apply wellformed_lift
90:     trivial
91:   have good := (wellformed_member H T wfVisits v invoked).2
92:   obtain ⟨path,root,recorded⟩ := paths kind bound 0 (by omega)
93:   rw [← projection] at recorded
94:   have leafEq := (AspisOneTx.leaf_fields_summed _ p parsed kind 0 bound (by omega)).1
95:   have sourceReads : RecordedInputs H (eval H (VisitTrace.erase T)).1
96:       (BinMerkle32Leaf.fullTrace H path
97:         (BinMerkle32Leaf.leafInput (tag kind) (OraclePortPackedChoiceC4.payload p kind 0) (salt p kind 0))) := by
98:     rw [← leafEq]; exact recorded
99:   have result := read_answer_completed iv Q H (eval H (VisitTrace.erase T))
100:     (FS.eval_consistent H _) (budget H) v.publicInput v.history v.call included good
101:     v.call.log i a (committedRoot p kind) k hk (included.subset logMem)
102:     (tag kind) (OraclePortPackedChoiceC4.payload p kind 0) (salt p kind 0)
103:     (BinMultiproof.slots 18 (index q kind 0)) (BinMultiproof.slots_length _ _) path sourceReads
104:     (by rw [← leafEq]; exact root)
105:   exact ⟨v,invoked,result.resolve_right coll⟩
106: 
107: #print axioms drawn_answer_logged
108: #print axioms accepted_drawn_core
109: end AspisRR.Round89
110: end
```

## AspisRR89ReadCore.lean

SHA256 5d1403c9f2a8a3082a5e025a57538cc54091808e3fcd0805005c5d05c3625c21

```lean
1: import AspisRR89NodeCore
2: 
3: set_option autoImplicit false
4: noncomputable section
5: namespace AspisRR.Round89
6: open FS FS2 AspisV8PairedCommitment AspisR1 BinMerkle32Path
7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
9: open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
10: open AspisV8R19.UniformStateFirstHit
11: open AspisRR.Repaired AspisRR.Operational
12: open PVSim.Round23 PVSim.Round23.Provenance
13: open AspisRR.VisitTrace Round50 Round51 Round55 Round84
14: open AspisRefine.HonestMerkleTree (appendPath fold_append)
15: attribute [local instance] Classical.propDecidable
16: 
17: theorem path_top (H : Bytes → State) (log : List (Bytes × State))
18:     (tag : Fin 256) (packed salt : Bytes) (ss : List (Fin 2)) (length : ss.length = 18)
19:     (path : Path ss)
20:     (recorded : RecordedInputs H log
21:       (BinMerkle32Leaf.fullTrace H path (BinMerkle32Leaf.leafInput tag packed salt))) :
22:     ∃ left right, (Fixed.nodeAddress left right,H (Fixed.nodeAddress left right)) ∈ log ∧
23:       H (Fixed.nodeAddress left right) =
24:         foldPath H path (H (BinMerkle32Leaf.leafInput tag packed salt)) := by
25:   rcases slots_cases ss with eq | ⟨ts,s,eq⟩
26:   · subst ss; simp at length
27:   subst ss
28:   obtain ⟨stem,siblings,eq⟩ := path_unsnoc path
29:   subst path
30:   let children := fillChild s siblings (foldPath H stem (H (BinMerkle32Leaf.leafInput tag packed salt)))
31:   have eta : children = ![children 0,children 1] := by
32:     funext k; fin_cases k <;> rfl
33:   have addr : nodeInput children = Fixed.nodeAddress (children 0) (children 1) := by
34:     conv_lhs => rw [eta]
35:     exact node_address _ _
36:   refine ⟨children 0,children 1,?_,?_⟩
37:   · have mem := recorded (nodeInput children) (by
38:       simp only [BinMerkle32Leaf.fullTrace,trace_append,inputTrace,List.append_nil]
39:       exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [children])))
40:     simpa only [addr] using mem
41:   · simpa only [fold_append,foldPath,children,addr]
42: 
43: /-- Core for ANY classified received answer, not just a completion-filtered
44: observer. Equality with the accepted path's top answer first forces NODE
45: classification off Coll, then node_answer_completed forces the completion.
46: The fixed-height source rules eliminate the taller-tree case for every kind. -/
47: theorem read_answer_completed {O : Type} (iv : State) (Q : Nat)
48:     (H : Bytes → State) (view : View Bytes State O)
49:     (consistent : ∀ av ∈ view.1, av.2 = H av.1)
50:     (budget : firstReads emptyTable view.1 ≤ Q)
51:     (x : Public) (h : History) (call : JointCall SRun)
52:     (included : (Round49.sharedLog x h call.privateRun).Sublist view.1)
53:     (good : WellFormedTree x h call.privateRun)
54:     (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind)
55:     (classified : ReadOfKind x h call log i a v k)
56:     (actual : (a,v) ∈ view.1)
57:     (tag : Fin 256) (packed salt : Bytes) (ss : List (Fin 2)) (length : ss.length = 18)
58:     (path : Path ss)
59:     (recorded : RecordedInputs H view.1
60:       (BinMerkle32Leaf.fullTrace H path (BinMerkle32Leaf.leafInput tag packed salt)))
61:     (same : foldPath H path (H (BinMerkle32Leaf.leafInput tag packed salt)) = v) :
62:     Round54.BuiltRoot call.privateRun v ∨ BinCombinedMerkleCollision.Coll iv Q view := by
63:   by_cases coll : BinCombinedMerkleCollision.Coll iv Q view
64:   · exact Or.inr coll
65:   obtain ⟨left,right,read,answer⟩ := path_top H view.1 tag packed salt ss length path recorded
66:   have value : v = H a := consistent _ actual
67:   have addresses := recorded_equal_or_collision iv Q H view consistent budget
68:     a (Fixed.nodeAddress left right) (by simpa only [value] using actual) read
69:     (value.symm.trans (same.symm.trans answer.symm))
70:   have eq : a = Fixed.nodeAddress left right := addresses.resolve_right coll
71:   subst a
72:   have kindEq := signatures_separate k .node _ (frame_signature classified.1.1)
73:     (frame_signature (Frame.node (x := x) left right))
74:   subst k
75:   obtain ⟨j,id,t,level,index,le,re,l,r,f,p,c,o,hit,addr,recv⟩ := classified.1.2
76:   have sameRecv : foldPath H path (H (BinMerkle32Leaf.leafInput tag packed salt)) =
77:       receivedAt x h call.privateRun j (Fixed.nodeAddress l r) f := by
78:     rw [addr] at recv
79:     exact same.trans recv.symm
80:   have result := node_answer_completed iv Q H view consistent budget x h call.privateRun
81:     included good classified.2 j id t level index le re l r f p c o hit
82:     tag packed salt ss length path recorded sameRecv
83:   simpa only [same] using result
84: 
85: #print axioms path_top
86: #print axioms read_answer_completed
87: end AspisRR.Round89
88: end
```

## AspisRR89SourceHeights.lean

SHA256 d8a0d414b00d3495ae3aa9652f4a4cd59cf4018715222559ea1e37c6fff3d295

```lean
1: import AspisRR87JointSatisfier
2: 
3: /-! Source attachment at client aee17fea8c4: multiproof.rs:17-18 fixes
4: LEAF_BITS=18 for C1, C2 and the padded folded tree. Binary arity has one
5: bit/level (:32-44); r0/mod.rs:33-34 fixes WORD_LEN=2^20,FIBRE_COUNT=2^18.
6: This authored classifier does not prove client execution conformance. -/
7: set_option autoImplicit false
8: noncomputable section
9: namespace AspisRR.Round89
10: open FS FS2 AspisV8PairedCommitment AspisR1
11: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
12: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
13: open AspisRR.Repaired AspisRR.Operational
14: open PVSim.Round23 PVSim.Round23.Provenance
15: open AspisRR.VisitTrace Round50 Round84
16: attribute [local instance] Classical.propDecidable
17: 
18: def treeHeight : Tree → Nat
19:   | .C1 => 18 | .C2 => 18 | .folded => 18
20: 
21: /-- All completions in this same call, including other kinds. No root-read
22: coverage, accepted-path routing, or collision exclusion is encoded here. -/
23: def SourceHeights (r : SRun) : Prop :=
24:   ∀ done id t n e root, r.eventAt done = some (.treeBuilt id t n e root) →
25:     n = treeHeight t
26: 
27: /-- Height is attached to the source-width read classification, including
28: cache hits. The retained per-kind byte grammar and ownership are unchanged. -/
29: def ReadOfKind (x : Public) (h : History) (call : JointCall SRun)
30:     (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind) : Prop :=
31:   Round84.ReadOfKind x h call log i a v k ∧ SourceHeights call.privateRun
32: 
33: def HonestReadsClassified {Seed : Type}
34:     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
35:   Round82.EveryReadExactlyOne code ReadOfKind
36: 
37: def HonestRunsClassified {Seed : Type}
38:     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
39:   Round86.HonestCodeWellFormed4' code ∧ HonestReadsClassified code
40: 
41: theorem height_eq (t : Tree) : treeHeight t = 18 := by cases t <;> rfl
42: 
43: theorem no_taller_kind (t : Tree) : ¬ 18 < treeHeight t := by rw [height_eq]; omega
44: 
45: theorem retained {Seed : Type}
46:     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
47:     (good : HonestRunsClassified code) : Round86.HonestRunsClassified' code := by
48:   refine ⟨good.1,?_⟩
49:   intro seed x h H i a v
50:   dsimp only
51:   intro hit
52:   obtain ⟨k,hk,_⟩ := good.2 seed x h H i a v hit
53:   exact ⟨k,hk.1,fun j hj => Round84.read_kind_unique x h _ _ i a v j k hj hk.1⟩
54: 
55: theorem classified_height (x : Public) (h : History) (call : JointCall SRun)
56:     (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind)
57:     (read : ReadOfKind x h call log i a v k)
58:     (done : Nat) (id : CommitmentId) (t : Tree) (n e : Nat) (root : State)
59:     (marker : call.privateRun.eventAt done = some (.treeBuilt id t n e root)) : n = 18 :=
60:   (read.2 done id t n e root marker).trans (height_eq t)
61: 
62: /-- The old miniature cannot be offered as the new joint satisfier. -/
63: theorem round87_not_source_height (base : Leaf) (x : Public) (pub : SourcePublic x)
64:     (h : History) (H : Bytes → State) :
65:     ¬ HonestRunsClassified (Round87.code base) := by
66:   intro good
67:   have hit : (eval (complete h.table H) (Round87.code base () x h)).1[0]? =
68:       some (Round87.leafA base,complete h.table H (Round87.leafA base)) := by
69:     simp only [Round87.code,if_pos pub,Round87.real_eval]
70:     rfl
71:   obtain ⟨k,hk,_⟩ := good.2 () x h H 0 _ _ hit
72:   have marker := (Round87.joint_nonempty base x pub h H).2
73:   have bad := classified_height x h _ _ 0 _ _ k hk 3 base.instanceId .C1 1 2 _ marker
74:   omega
75: 
76: #print axioms height_eq
77: #print axioms no_taller_kind
78: #print axioms retained
79: #print axioms classified_height
80: #print axioms round87_not_source_height
81: end AspisRR.Round89
82: end
```

## AspisRR89SymbolicTree.lean

SHA256 4afa3a391f91f0c8237f4b218a47e9ac5e06198ed9dd24721ee9cb1c2ab673bf

```lean
1: import AspisRR89SourceHeights
2: import AspisRR87ReplayGuard
3: 
4: /-! Symbolic complete-tree construction. No concrete height18 tree is reduced.
5: This file is construction infrastructure; it is NOT the joint satisfier. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round89
9: open FS FS2 AspisV8PairedCommitment AspisR1
10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
12: open AspisRR.Repaired AspisRR.Operational
13: open PVSim.Round23 PVSim.Round23.Provenance
14: open AspisRR.VisitTrace Round50 Round84
15: attribute [local instance] Classical.propDecidable
16: 
17: def cellCount : Nat → Nat
18:   | 0 => 1
19:   | n+1 => cellCount n + cellCount n + 1
20: 
21: def uniformLeaf (base : Leaf) (position : Nat) (label root : State) : Leaf :=
22:   {base with position := position, tag := treeTag .C1, payload := List.replicate 480 0, label := label, root := root}
23: 
24: def uniformAddress (base : Leaf) : Bytes := (uniformLeaf base 0 base.label base.root).address
25: 
26: def uniformValue (base : Leaf) (K : Bytes → State) : Nat → State
27:   | 0 => K (uniformAddress base)
28:   | n+1 => K (Fixed.nodeAddress (uniformValue base K n) (uniformValue base K n))
29: 
30: def uniformLog (base : Leaf) (K : Bytes → State) : Nat → List (Bytes × State)
31:   | 0 => [(uniformAddress base,K (uniformAddress base))]
32:   | n+1 => uniformLog base K n ++ uniformLog base K n ++
33:       [(Fixed.nodeAddress (uniformValue base K n) (uniformValue base K n),uniformValue base K (n+1))]
34: 
35: def uniformProgram (base : Leaf) : Nat → Program Bytes State State
36:   | 0 => .ask (uniformAddress base) fun v => .done v
37:   | n+1 => bind (uniformProgram base n) fun a =>
38:       bind (uniformProgram base n) fun b => .ask (Fixed.nodeAddress a b) fun v => .done v
39: 
40: def uniformBuild (base : Leaf) (K : Bytes → State) (root : State) :
41:     (n : Nat) → Nat → Nat → TreeBuild n
42:   | 0, i, off => .leaf off (uniformLeaf base i (uniformValue base K 0) root)
43:   | n+1, i, off => .node (off+cellCount n+cellCount n)
44:       (uniformBuild base K root n (2*i) off)
45:       (uniformBuild base K root n (2*i+1) (off+cellCount n)) (uniformValue base K (n+1))
46: 
47: def uniformEvents (base : Leaf) (K : Bytes → State) (root : State) :
48:     Nat → Nat → Nat → List SEvent
49:   | 0, i, off => [.commit .C1 (uniformLeaf base i (uniformValue base K 0) root)
50:       (uniformValue base K 0) false false (uniformValue base K 0,[])]
51:   | n+1, i, off => uniformEvents base K root n (2*i) off ++
52:       uniformEvents base K root n (2*i+1) (off+cellCount n) ++
53:       [.buildNode base.instanceId .C1 n i
54:         (uniformBuild base K root n (2*i) off).event
55:         (uniformBuild base K root n (2*i+1) (off+cellCount n)).event
56:         (uniformValue base K n) (uniformValue base K n) (uniformValue base K (n+1))
57:         false false (uniformValue base K (n+1),[])]
58: 
59: theorem uniform_leaf_source (base : Leaf) (i : Nat) (label root : State) :
60:     SourceLeaf .C1 (uniformLeaf base i label root) := ⟨rfl,List.length_replicate ..⟩
61: 
62: theorem uniform_leaf_address (base : Leaf) (i : Nat) (label root : State) :
63:     (uniformLeaf base i label root).address = uniformAddress base := rfl
64: 
65: theorem uniform_eval (base : Leaf) (K : Bytes → State) (n : Nat) :
66:     eval K (uniformProgram base n) = (uniformLog base K n,uniformValue base K n) := by
67:   induction n with
68:   | zero => rfl
69:   | succ n ih => simp only [uniformProgram,eval_bind,ih,eval,uniformLog,uniformValue,List.append_assoc]
70: 
71: theorem uniform_log_length (base : Leaf) (K : Bytes → State) (n : Nat) :
72:     (uniformLog base K n).length = cellCount n := by
73:   induction n with
74:   | zero => rfl
75:   | succ n ih => simp only [uniformLog,List.length_append,List.length_singleton,ih,cellCount]
76: 
77: theorem uniform_events_length (base : Leaf) (K : Bytes → State) (root : State)
78:     (n i off : Nat) : (uniformEvents base K root n i off).length = cellCount n := by
79:   induction n generalizing i off with
80:   | zero => rfl
81:   | succ n ih => simp only [uniformEvents,List.length_append,List.length_singleton,ih,cellCount]
82: 
83: theorem uniform_build_root (base : Leaf) (K : Bytes → State) (root : State)
84:     (n i off : Nat) : (uniformBuild base K root n i off).root = uniformValue base K n := by
85:   cases n <;> rfl
86: 
87: theorem uniform_build_event (base : Leaf) (K : Bytes → State) (root : State)
88:     (n i off : Nat) : (uniformBuild base K root n i off).event + 1 = off+cellCount n := by
89:   cases n <;> simp only [uniformBuild,TreeBuild.event,cellCount] <;> omega
90: 
91: theorem uniform_raw_reads (base : Leaf) (K : Bytes → State) (root : State)
92:     (n i off : Nat) (x : Public) :
93:     allReads x ((uniformEvents base K root n i off).flatMap SEvent.erase) = uniformLog base K n := by
94:   induction n generalizing i off with
95:   | zero => rfl
96:   | succ n ih =>
97:     simp only [uniformEvents,List.flatMap_append,allReads,List.flatMap_append] at ih ⊢
98:     simp only [ih,uniformLog,List.flatMap_cons,List.flatMap_nil,SEvent.erase,
99:       eventReads,Repaired.frameAddress,uniformValue,List.singleton_append]
100: 
101: theorem uniform_log_consistent (base : Leaf) (K : Bytes → State) (n : Nat) :
102:     ∀ av ∈ uniformLog base K n, av.2 = K av.1 := by
103:   simpa only [uniform_eval] using FS.eval_consistent K (uniformProgram base n)
104: 
105: #print axioms uniform_leaf_source
106: #print axioms uniform_leaf_address
107: #print axioms uniform_eval
108: #print axioms uniform_log_length
109: #print axioms uniform_events_length
110: #print axioms uniform_build_root
111: #print axioms uniform_build_event
112: #print axioms uniform_raw_reads
113: #print axioms uniform_log_consistent
114: end AspisRR.Round89
115: end
```

## AspisRR89TreeCoverage.lean

SHA256 03e54aed5b46705597ce6424252e6b6a584a4c346ab355031a65167931c1c054

```lean
1: import AspisRR89TreeValidity
2: 
3: set_option autoImplicit false
4: noncomputable section
5: namespace AspisRR.Round89
6: open FS FS2 AspisV8PairedCommitment AspisR1
7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
9: open AspisRR.Repaired AspisRR.Operational
10: open PVSim.Round23 PVSim.Round23.Provenance
11: open AspisRR.VisitTrace Round50 Round84
12: attribute [local instance] Classical.propDecidable
13: 
14: def UniformReceipt (base : Leaf) (K : Bytes → State) (root : State)
15:     (n i off j : Nat) (e : SEvent) : Prop :=
16:   match e with
17:   | .commit t l _ _ _ _ => t = .C1 ∧ l.instanceId = base.instanceId ∧ l.root = root ∧
18:       (off+j,l) ∈ (uniformBuild base K root n i off).leaves
19:   | .buildNode id t level index _ _ left right _ _ _ _ =>
20:       id = base.instanceId ∧ t = .C1 ∧
21:         NodeReceipt.mk 0 (off+j) id t level index left right ∈
22:           (uniformBuild base K root n i off).nodes 0 base.instanceId .C1 i
23:   | _ => False
24: 
25: theorem uniform_lookup (base : Leaf) (K : Bytes → State) (root : State)
26:     (n i off j : Nat) (e : SEvent)
27:     (hit : (uniformEvents base K root n i off)[j]? = some e) :
28:     UniformReceipt base K root n i off j e := by
29:   induction n generalizing i off j with
30:   | zero =>
31:     cases j with
32:     | zero => cases Option.some.inj hit; exact ⟨rfl,rfl,rfl,by simp [uniformBuild,TreeBuild.leaves]⟩
33:     | succ j => simp [uniformEvents] at hit
34:   | succ n ih =>
35:     have lenL := uniform_events_length base K root n (2*i) off
36:     have lenR := uniform_events_length base K root n (2*i+1) (off+cellCount n)
37:     simp only [uniformEvents,List.append_assoc] at hit
38:     by_cases first : j < cellCount n
39:     · rw [List.getElem?_append_left (by omega)] at hit
40:       have receipt := ih (2*i) off j hit
41:       cases e <;> simp only [UniformReceipt] at receipt ⊢
42:       · obtain ⟨rfl,id,rt,mem⟩ := receipt
43:         exact ⟨rfl,id,rt,List.mem_append_left _ mem⟩
44:       · obtain ⟨rfl,rfl,mem⟩ := receipt
45:         exact ⟨rfl,rfl,List.mem_cons_of_mem _ (List.mem_append_left _ mem)⟩
46:     · rw [List.getElem?_append_right (by omega)] at hit
47:       simp only [lenL] at hit
48:       by_cases second : j-cellCount n < cellCount n
49:       · rw [List.getElem?_append_left (by omega)] at hit
50:         have receipt := ih (2*i+1) (off+cellCount n) (j-cellCount n) hit
51:         have idx : off+cellCount n+(j-cellCount n) = off+j := by omega
52:         cases e <;> simp only [UniformReceipt] at receipt ⊢
53:         · obtain ⟨rfl,id,rt,mem⟩ := receipt
54:           rw [idx] at mem
55:           exact ⟨rfl,id,rt,List.mem_append_right _ mem⟩
56:         · obtain ⟨rfl,rfl,mem⟩ := receipt
57:           rw [idx] at mem
58:           exact ⟨rfl,rfl,List.mem_cons_of_mem _ (List.mem_append_right _ mem)⟩
59:       · rw [List.getElem?_append_right (by omega)] at hit
60:         simp only [lenR] at hit
61:         have bound := (List.getElem?_eq_some_iff.mp hit).1
62:         have atEnd : j-cellCount n-cellCount n = 0 := by change _ < 1 at bound; omega
63:         rw [atEnd] at hit
64:         cases Option.some.inj hit
65:         have idx : off+j = off+cellCount n+cellCount n := by omega
66:         refine ⟨rfl,rfl,?_⟩
67:         change NodeReceipt.mk 0 (off+j) base.instanceId .C1 n i
68:           (uniformValue base K n) (uniformValue base K n) ∈
69:           NodeReceipt.mk 0 (off+cellCount n+cellCount n) base.instanceId .C1 n i
70:             (uniformBuild base K root n (2*i) off).root
71:             (uniformBuild base K root n (2*i+1) (off+cellCount n)).root :: _
72:         rw [idx,uniform_build_root,uniform_build_root]
73:         exact List.mem_cons_self
74: 
75: #print axioms uniform_lookup
76: end AspisRR.Round89
77: end
```

## AspisRR89TreeValidity.lean

SHA256 d85714fd713b9021fb9619e8e8b1e85bd025f4fc54f06be2f4dea1fdc44279d3

```lean
1: import AspisRR89SymbolicTree
2: 
3: set_option autoImplicit false
4: noncomputable section
5: namespace AspisRR.Round89
6: open FS FS2 AspisV8PairedCommitment AspisR1
7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
9: open AspisRR.Repaired AspisRR.Operational
10: open PVSim.Round23 PVSim.Round23.Provenance
11: open AspisRR.VisitTrace Round50 Round84
12: attribute [local instance] Classical.propDecidable
13: 
14: theorem raw_received (K : Bytes → State) (x : Public) (h : History) (r : SRun)
15:     (agree : TableAgrees K h.table)
16:     (consistent : ∀ av ∈ allReads x r.erase.events, av.2 = K av.1)
17:     (j : Nat) (a : Bytes) : receivedAt x h r j a (K a) = K a := by
18:   have sub : (allReads x ((r.events.take j).flatMap SEvent.erase)).Sublist
19:       (allReads x r.erase.events) := by
20:     exact ((List.take_sublist j r.events).flatMap SEvent.erase).flatMap (eventReads x)
21:   have ag := (Round87.events_exact K x ⟨h.table,[],[],[],false⟩
22:     ((r.events.take j).flatMap SEvent.erase) agree
23:     (fun av mem => consistent av (sub.subset mem))).1
24:   change ((((r.events.take j).flatMap SEvent.erase).foldl (PVSim.Round23.step x)
25:     ⟨h.table,[],[],[],false⟩).table a).getD (K a) = K a
26:   cases hit : (((r.events.take j).flatMap SEvent.erase).foldl (PVSim.Round23.step x)
27:     ⟨h.table,[],[],[],false⟩).table a with
28:   | none => rfl
29:   | some v => exact ag a v hit
30: 
31: theorem slice_event (r : SRun) (before after : List SEvent) (e : SEvent)
32:     (eq : r.events = before ++ e :: after) : r.eventAt before.length = some e := by
33:   simp [SRun.eventAt,eq]
34: 
35: theorem uniform_valid (base : Leaf) (K : Bytes → State) (root : State)
36:     (x : Public) (h : History) (r : SRun)
37:     (agree : TableAgrees K h.table)
38:     (consistent : ∀ av ∈ allReads x r.erase.events, av.2 = K av.1)
39:     (n i off : Nat) (before after : List SEvent) (offset : before.length = off)
40:     (eq : r.events = before ++ uniformEvents base K root n i off ++ after) :
41:     (uniformBuild base K root n i off).valid x h r base.instanceId .C1 root i := by
42:   induction n generalizing i off before after with
43:   | zero =>
44:     refine ⟨rfl,rfl,rfl,uniformValue base K 0,false,false,(uniformValue base K 0,[]),?_,?_⟩
45:     · rw [← offset]
46:       exact slice_event r before after _ (by simpa only [uniformEvents,List.append_assoc,List.singleton_append] using eq)
47:     · exact raw_received K x h r agree consistent off (uniformAddress base)
48:   | succ n ih =>
49:     have leftLen := uniform_events_length base K root n (2*i) off
50:     have rightLen := uniform_events_length base K root n (2*i+1) (off+cellCount n)
51:     have countPos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
52:     have leftEvent := uniform_build_event base K root n (2*i) off
53:     have rightEvent := uniform_build_event base K root n (2*i+1) (off+cellCount n)
54:     refine ⟨?_,?_,?_,?_,?_⟩
55:     · change (uniformBuild base K root n (2*i) off).event < off+cellCount n+cellCount n
56:       omega
57:     · change (uniformBuild base K root n (2*i+1) (off+cellCount n)).event < off+cellCount n+cellCount n
58:       omega
59:     · refine ⟨uniformValue base K (n+1),false,false,(uniformValue base K (n+1),[]),?_,?_⟩
60:       · change r.eventAt (off+cellCount n+cellCount n) = some
61:           (.buildNode base.instanceId .C1 n i
62:             (uniformBuild base K root n (2*i) off).event
63:             (uniformBuild base K root n (2*i+1) (off+cellCount n)).event
64:             (uniformBuild base K root n (2*i) off).root
65:             (uniformBuild base K root n (2*i+1) (off+cellCount n)).root
66:             (uniformValue base K (n+1)) false false (uniformValue base K (n+1),[]))
67:         rw [uniform_build_root,uniform_build_root]
68:         have hit := slice_event r
69:           (before ++ uniformEvents base K root n (2*i) off ++
70:             uniformEvents base K root n (2*i+1) (off+cellCount n)) after _
71:           (by simpa only [uniformEvents,List.append_assoc,List.singleton_append] using eq)
72:         simpa only [List.length_append,leftLen,rightLen,offset] using hit
73:       · simpa only [uniformBuild,uniform_build_root,uniformValue] using
74:           raw_received K x h r agree consistent (off+cellCount n+cellCount n)
75:             (Fixed.nodeAddress (uniformValue base K n) (uniformValue base K n))
76:     · exact ih (2*i) off before
77:         (uniformEvents base K root n (2*i+1) (off+cellCount n) ++
78:           [SEvent.buildNode base.instanceId .C1 n i
79:             (uniformBuild base K root n (2*i) off).event
80:             (uniformBuild base K root n (2*i+1) (off+cellCount n)).event
81:             (uniformValue base K n) (uniformValue base K n) (uniformValue base K (n+1))
82:             false false (uniformValue base K (n+1),[])] ++ after) offset
83:         (by simpa only [uniformEvents,List.append_assoc] using eq)
84:     · exact ih (2*i+1) (off+cellCount n)
85:         (before ++ uniformEvents base K root n (2*i) off)
86:         ([SEvent.buildNode base.instanceId .C1 n i
87:             (uniformBuild base K root n (2*i) off).event
88:             (uniformBuild base K root n (2*i+1) (off+cellCount n)).event
89:             (uniformValue base K n) (uniformValue base K n) (uniformValue base K (n+1))
90:             false false (uniformValue base K (n+1),[])] ++ after)
91:         (by simp only [List.length_append,leftLen,offset])
92:         (by simpa only [uniformEvents,List.append_assoc] using eq)
93: 
94: #print axioms raw_received
95: #print axioms slice_event
96: #print axioms uniform_valid
97: end AspisRR.Round89
98: end
```
